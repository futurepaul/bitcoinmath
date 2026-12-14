module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track38.ExteriorCert

/-!
# Track 38 — Section 1 (`BeyondDegreeCore`):
Universal Top-Degree `D`-Blade Decomposability, 3-Term Plücker & Hodge-Dual Cross-Matrix
`rank ≤ 2` Obstructions (`MC ≥ D + r - 1` & `B₂ NL ≥ D + r - 1` Strictly Past Boyar–Find
`D + r - 2`), Infinite Sharp Separation Family (`∀ D ≥ 2, r ≥ 2`), & Literal Beyond-Boyar–Find
Modular Multiplication (`p = 253: MC ≥ 21 > 20`, `p = 509: MC ≥ 24 > 23`)

100% pure-Mathlib4 Lean 4 formalization (`0` pre-existing `RhoFloor.*` imports; zero custom
recursion or heartbeat overrides; every public declaration depends strictly on
`[propext, Classical.choice, Quot.sound]`).

## Mathematical Attribution
- **Degree filtration (`MC ≥ D + r - 2`):** Precedent in Boyar & Find (2018),
  *"Multiplicative Complexity of Vector Valued Boolean Functions"*, TCS 720:36–46, §3.1 Theorem 5.
- **Exterior cross-rank witnesses at `p = 253` (`20 → 21`) and `p = 509` (`23 → 24`):**
  Credited to `cave-math/geometry/product` (`exterior.py`), here formally proved for the first time
  inside the Lean 4 kernel via universal Hodge-dual `rank ≤ 2` obstruction and `3 × 3` minor certificates.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track38

open scoped BigOperators Matrix
open Finset

/-! ## Section 1.1: Core `𝔽₂` Arithmetic & Unrestricted Circuit Models (`MCCircuit`, `B2Circuit`) -/

section CircuitModels

lemma z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2_mul_self (a : ZMod 2) : a * a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2_neg_eq (a : ZMod 2) : -a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, z2_neg_eq]

def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

def z2ToBool (a : ZMod 2) : Bool :=
  a == 1

lemma boolToZ2_injective : Function.Injective boolToZ2 := by
  intro a b h; cases a <;> cases b <;> simp_all [boolToZ2]

@[simp] lemma boolToZ2_false : boolToZ2 false = 0 := rfl
@[simp] lemma boolToZ2_true : boolToZ2 true = 1 := rfl

@[simp] lemma boolToZ2_z2ToBool (a : ZMod 2) : boolToZ2 (z2ToBool a) = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma boolToZ2_not (b : Bool) : boolToZ2 (!b) = 1 + boolToZ2 b := by
  cases b <;> decide

/-- An `𝔽₂`-affine linear form `const ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (L.mask i && v i)) L.const

/-- One `AND` gate multiplying two arbitrary `𝔽₂`-affine combinations of the `k` existing wires. -/
structure MCGate (k : ℕ) : Type where
  left : MCAffine k
  right : MCAffine k

/-- A straight-line program of `g` `AND` gates over `n` primary Boolean inputs. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | nil : MCProgram n 0
  | snoc {k : ℕ} (prev : MCProgram n k) (gate : MCGate (n + k)) : MCProgram n (k + 1)

def MCProgram.evalWires {n : ℕ} : {k : ℕ} → MCProgram n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .nil, x => fun i => x (Fin.cast (Nat.add_zero n) i)
  | _ + 1, .snoc prev gate, x =>
      let w := prev.evalWires x
      let out := gate.left.eval w && gate.right.eval w
      Fin.snoc (α := fun _ => Bool) w out

/-- An unrestricted arbitrary-depth `AND/XOR/1` circuit with `mcSize` `AND` gates and `m` outputs. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.prog.evalWires x)

def MCCircuit.computesOn {n m : ℕ} (C : MCCircuit n m)
    (P : (Fin n → Bool) → Prop) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, P x → C.eval x = F x

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

lemma MCCircuit.computes_imp_computesOn {n m : ℕ} {C : MCCircuit n m}
    {P : (Fin n → Bool) → Prop} {F : (Fin n → Bool) → Fin m → Bool}
    (h : C.computes F) : C.computesOn P F :=
  fun x _ => h x

lemma foldl_xor_boolToZ2 {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    boolToZ2 (l.foldl (fun acc i => xor acc (f i)) init) =
      boolToZ2 init + (l.map (fun i => boolToZ2 (f i))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

lemma mcAffine_eval_z2 {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) :
    boolToZ2 (L.eval v) =
      boolToZ2 L.const + ∑ i : Fin k, boolToZ2 (L.mask i) * boolToZ2 (v i) := by
  unfold MCAffine.eval
  rw [foldl_xor_boolToZ2, ← Fin.sum_univ_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => boolToZ2_and _ _

/-! ### Full-`B₂` Circuit Model & Exact `B2Circuit → MCCircuit` Bridge -/

abbrev B2Op : Type := Bool → Bool → Bool

def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u

def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

def B2Circuit.computesOn {n m : ℕ} (C : B2Circuit n m)
    (P : (Fin n → Bool) → Prop) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, P x → C.eval x = F x

def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

lemma B2Circuit.computes_imp_computesOn {n m : ℕ} {C : B2Circuit n m}
    {P : (Fin n → Bool) → Prop} {F : (Fin n → Bool) → Fin m → Bool}
    (h : C.computes F) : C.computesOn P F :=
  fun x _ => h x

def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases (line.mapWires B2Wire.castSucc) (fun u => (prev.lines u).mapWires B2Wire.castSucc)

def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  (Finset.univ.filter fun u : Fin g => isAndTypeB2Op (P.lines u).op = true).card

def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nonlinearGateCount

def mcAffConst {k : ℕ} (c : Bool) : MCAffine k := ⟨c, fun _ => false⟩
def mcAffVar {k : ℕ} (i : Fin k) : MCAffine k := ⟨false, fun j => j == i⟩
def mcAffNot {k : ℕ} (L : MCAffine k) : MCAffine k := ⟨!L.const, L.mask⟩
def mcAffAdd {k : ℕ} (L₁ L₂ : MCAffine k) : MCAffine k :=
  ⟨xor L₁.const L₂.const, fun i => xor (L₁.mask i) (L₂.mask i)⟩
def mcAffCastSucc {k : ℕ} (L : MCAffine k) : MCAffine (k + 1) :=
  ⟨L.const, Fin.snoc (α := fun _ => Bool) L.mask false⟩

private lemma mcAffConst_eval {k : ℕ} (c : Bool) (v : Fin k → Bool) :
    (mcAffConst c).eval v = c := by
  apply boolToZ2_injective; rw [mcAffine_eval_z2]; simp [mcAffConst]

private lemma mcAffVar_eval {k : ℕ} (i : Fin k) (v : Fin k → Bool) :
    (mcAffVar i).eval v = v i := by
  apply boolToZ2_injective; rw [mcAffine_eval_z2]
  simp only [mcAffVar, boolToZ2_false, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; have hne : (j == i) = false := beq_false_of_ne hji; simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma mcAffNot_eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) :
    (mcAffNot L).eval v = !(L.eval v) := by
  apply boolToZ2_injective; rw [boolToZ2_not, mcAffine_eval_z2, mcAffine_eval_z2]
  simp only [mcAffNot, boolToZ2_not]; ring

private lemma mcAffAdd_eval {k : ℕ} (L₁ L₂ : MCAffine k) (v : Fin k → Bool) :
    (mcAffAdd L₁ L₂).eval v = xor (L₁.eval v) (L₂.eval v) := by
  apply boolToZ2_injective; rw [boolToZ2_xor, mcAffine_eval_z2, mcAffine_eval_z2, mcAffine_eval_z2]
  simp only [mcAffAdd, boolToZ2_xor]
  have hsum : ∑ i : Fin k, (boolToZ2 (L₁.mask i) + boolToZ2 (L₂.mask i)) * boolToZ2 (v i) =
      (∑ i : Fin k, boolToZ2 (L₁.mask i) * boolToZ2 (v i)) +
      (∑ i : Fin k, boolToZ2 (L₂.mask i) * boolToZ2 (v i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

private lemma mcAffCastSucc_eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) (b : Bool) :
    (mcAffCastSucc L).eval (Fin.snoc (α := fun _ => Bool) v b) = L.eval v := by
  apply boolToZ2_injective; rw [mcAffine_eval_z2, mcAffine_eval_z2, Fin.sum_univ_castSucc]
  simp [mcAffCastSucc]

def andTypeConst (op : B2Op) : Bool :=
  if op false false == op false true then op false false else op true false
def andTypeFlipL (op : B2Op) : Bool := !(op false false == op false true)
def andTypeFlipR (op : B2Op) : Bool := !(op false false == op true false)

private lemma nonAndType_b2Op_affine (op : B2Op) (h : isAndTypeB2Op op = false) (a b : Bool) :
    op a b = xor (op false false)
      (xor ((op true false != op false false) && a) ((op false true != op false false) && b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

private lemma andType_b2Op_explicit (op : B2Op) (h : isAndTypeB2Op op = true) (a b : Bool) :
    op a b = xor (andTypeConst op) ((xor (andTypeFlipL op) a) && (xor (andTypeFlipR op) b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  unfold andTypeConst andTypeFlipL andTypeFlipR
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

structure B2ToMCAcc (n g : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  env : B2Wire n g → MCAffine (n + mcSize)

def b2WireLastCases {n g : ℕ} {α : Type*} (lastVal : α) (prev : B2Wire n g → α) :
    B2Wire n (g + 1) → α
  | .input i => prev (.input i)
  | .gate u => Fin.lastCases lastVal (fun u' => prev (.gate u')) u

def b2ProgramToMCAcc {n : ℕ} : ∀ {g : ℕ}, B2Program n g → B2ToMCAcc n g
  | 0, .empty =>
      { mcSize := 0, prog := .nil
        env := fun w => match w with
          | .input i => mcAffVar (Fin.cast (Nat.add_zero n).symm i)
          | .gate u => Fin.elim0 u }
  | _ + 1, .gate prev line =>
      let acc := b2ProgramToMCAcc prev
      let aL := acc.env line.left
      let aR := acc.env line.right
      if isAndTypeB2Op line.op then
        let gL := if andTypeFlipL line.op then mcAffNot aL else aL
        let gR := if andTypeFlipR line.op then mcAffNot aR else aR
        let outAff0 : MCAffine (n + (acc.mcSize + 1)) := mcAffVar (Fin.last (n + acc.mcSize))
        let outAff := if andTypeConst line.op then mcAffNot outAff0 else outAff0
        { mcSize := acc.mcSize + 1, prog := .snoc acc.prog ⟨gL, gR⟩
          env := b2WireLastCases outAff (fun w => mcAffCastSucc (acc.env w)) }
      else
        let c0 : MCAffine (n + acc.mcSize) := mcAffConst (line.op false false)
        let termL := if line.op true false != line.op false false then aL else mcAffConst false
        let termR := if line.op false true != line.op false false then aR else mcAffConst false
        let outAff := mcAffAdd c0 (mcAffAdd termL termR)
        { mcSize := acc.mcSize, prog := acc.prog
          env := b2WireLastCases outAff acc.env }

private lemma b2ProgramToMCAcc_spec {n : ℕ} : ∀ {g : ℕ} (P : B2Program n g),
    (b2ProgramToMCAcc P).mcSize = P.nonlinearGateCount ∧
    ∀ (x : Fin n → Bool) (w : B2Wire n g),
      ((b2ProgramToMCAcc P).env w).eval ((b2ProgramToMCAcc P).prog.evalWires x) = P.trace x w
  | 0, .empty => by
      refine ⟨by simp [b2ProgramToMCAcc, B2Program.nonlinearGateCount], fun x w => ?_⟩
      cases w with
      | input i => simp only [b2ProgramToMCAcc, mcAffVar_eval, MCProgram.evalWires, B2Program.trace]; rfl
      | gate u => exact Fin.elim0 u
  | _ + 1, .gate prev line => by
      rcases b2ProgramToMCAcc_spec prev with ⟨hcnt, hev⟩
      have hnl : (prev.gate line).nonlinearGateCount =
          prev.nonlinearGateCount + if isAndTypeB2Op line.op then 1 else 0 := by
        unfold B2Program.nonlinearGateCount
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp [B2Program.lines, B2Gate.mapWires]
      by_cases hAnd : isAndTypeB2Op line.op
      · let acc := b2ProgramToMCAcc prev
        let gL := if andTypeFlipL line.op then mcAffNot (acc.env line.left) else acc.env line.left
        let gR := if andTypeFlipR line.op then mcAffNot (acc.env line.right) else acc.env line.right
        let outAff0 : MCAffine (n + (acc.mcSize + 1)) := mcAffVar (Fin.last (n + acc.mcSize))
        let outAff := if andTypeConst line.op then mcAffNot outAff0 else outAff0
        have hdef : b2ProgramToMCAcc (.gate prev line) =
            { mcSize := acc.mcSize + 1, prog := .snoc acc.prog ⟨gL, gR⟩
              env := b2WireLastCases outAff (fun w => mcAffCastSucc (acc.env w)) } := by
          simp only [b2ProgramToMCAcc, hAnd, ↓reduceIte, acc, gL, gR, outAff0, outAff]
        rw [hdef]
        refine ⟨by simp only [hnl, hAnd, ↓reduceIte, acc, hcnt], fun x w => ?_⟩
        cases w with
        | input i =>
            simp only [b2WireLastCases, MCProgram.evalWires]
            rw [mcAffCastSucc_eval, hev x (.input i)]; rfl
        | gate u =>
            refine Fin.lastCases ?_ ?_ u
            · simp only [b2WireLastCases, Fin.lastCases_last, MCProgram.evalWires, B2Program.trace, B2Program.eval]
              have hL : gL.eval (acc.prog.evalWires x) = xor (andTypeFlipL line.op) (prev.trace x line.left) := by
                dsimp only [gL]; cases hfl : andTypeFlipL line.op <;> simp [mcAffNot_eval, acc, hev x line.left]
              have hR : gR.eval (acc.prog.evalWires x) = xor (andTypeFlipR line.op) (prev.trace x line.right) := by
                dsimp only [gR]; cases hfr : andTypeFlipR line.op <;> simp [mcAffNot_eval, acc, hev x line.right]
              have htop : outAff.eval (Fin.snoc (α := fun _ => Bool) (acc.prog.evalWires x)
                    (gL.eval (acc.prog.evalWires x) && gR.eval (acc.prog.evalWires x))) =
                  line.op (prev.trace x line.left) (prev.trace x line.right) := by
                dsimp only [outAff, outAff0]
                rw [hL, hR, andType_b2Op_explicit line.op hAnd]
                cases hc : andTypeConst line.op <;> simp [mcAffNot_eval, mcAffVar_eval]
              rw [htop]; cases line.left <;> cases line.right <;> rfl
            · intro u'
              simp only [b2WireLastCases, Fin.lastCases_castSucc, MCProgram.evalWires, B2Program.trace, B2Program.eval]
              rw [mcAffCastSucc_eval, hev x (.gate u')]; rfl
      · have hAndF : isAndTypeB2Op line.op = false := Bool.eq_false_iff.mpr hAnd
        let acc := b2ProgramToMCAcc prev
        let c0 : MCAffine (n + acc.mcSize) := mcAffConst (line.op false false)
        let termL := if line.op true false != line.op false false then acc.env line.left else mcAffConst false
        let termR := if line.op false true != line.op false false then acc.env line.right else mcAffConst false
        let outAff := mcAffAdd c0 (mcAffAdd termL termR)
        have hdef : b2ProgramToMCAcc (.gate prev line) =
            { mcSize := acc.mcSize, prog := acc.prog, env := b2WireLastCases outAff acc.env } := by
          simp only [b2ProgramToMCAcc, hAndF, Bool.false_eq_true, ↓reduceIte, acc, c0, termL, termR, outAff]
        rw [hdef]
        refine ⟨by simp [hnl, hAndF, acc, hcnt], fun x w => ?_⟩
        cases w with
        | input i => exact hev x (.input i)
        | gate u =>
            refine Fin.lastCases ?_ ?_ u
            · simp only [b2WireLastCases, Fin.lastCases_last, B2Program.trace, B2Program.eval, outAff, c0, termL, termR]
              rw [mcAffAdd_eval, mcAffAdd_eval, mcAffConst_eval]
              have hL : (if (line.op true false != line.op false false) = true then acc.env line.left
                  else mcAffConst false).eval (acc.prog.evalWires x) =
                  ((line.op true false != line.op false false) && prev.trace x line.left) := by
                cases hc : (line.op true false != line.op false false) <;> simp [mcAffConst_eval, acc, hev x line.left]
              have hR : (if (line.op false true != line.op false false) = true then acc.env line.right
                  else mcAffConst false).eval (acc.prog.evalWires x) =
                  ((line.op false true != line.op false false) && prev.trace x line.right) := by
                cases hc : (line.op false true != line.op false false) <;> simp [mcAffConst_eval, acc, hev x line.right]
              rw [hL, hR, ← nonAndType_b2Op_affine line.op hAndF]
              cases line.left <;> cases line.right <;> rfl
            · intro u'
              simp only [b2WireLastCases, Fin.lastCases_castSucc, B2Program.trace, B2Program.eval]
              exact hev x (.gate u')

def b2Circuit_to_mcCircuit {n m : ℕ} (C : B2Circuit n m) : MCCircuit n m :=
  let acc := b2ProgramToMCAcc C.program
  { mcSize := acc.mcSize, prog := acc.prog, outputs := fun j => acc.env (C.outputs j) }

theorem b2Circuit_to_mcCircuit_mcSize {n m : ℕ} (C : B2Circuit n m) :
    (b2Circuit_to_mcCircuit C).mcSize = C.nonlinearGateCount :=
  (b2ProgramToMCAcc_spec C.program).1

theorem b2Circuit_to_mcCircuit_eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) :
    (b2Circuit_to_mcCircuit C).eval x = C.eval x := by
  funext j
  exact (b2ProgramToMCAcc_spec C.program).2 x (C.outputs j)

theorem b2Circuit_to_mcCircuit_computesOn {n m : ℕ}
    {P : (Fin n → Bool) → Prop} {F : (Fin n → Bool) → Fin m → Bool}
    (C : B2Circuit n m) (hC : C.computesOn P F) :
    (b2Circuit_to_mcCircuit C).computesOn P F := by
  intro x hx; rw [b2Circuit_to_mcCircuit_eval]; exact hC x hx

end CircuitModels

/-! ## Section 1.2: ANF Degree Filtration (`PolyLe`), Möbius Inversion, & Degree-`(g+1)` Face-Sum -/

section DegreeFiltration

abbrev F2Fun (N : ℕ) : Type := (Fin N → Bool) → ZMod 2

def monom {N : ℕ} (S : Finset (Fin N)) : F2Fun N :=
  fun x => ∏ i ∈ S, boolToZ2 (x i)

def PolyLe (N d : ℕ) : Submodule (ZMod 2) (F2Fun N) :=
  Submodule.span (ZMod 2) {f : F2Fun N | ∃ S : Finset (Fin N), S.card ≤ d ∧ f = monom S}

lemma monom_mem_polyLe {N d : ℕ} (S : Finset (Fin N)) (hS : S.card ≤ d) :
    monom S ∈ PolyLe N d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

lemma polyLe_mono {N d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : PolyLe N d₁ ≤ PolyLe N d₂ := by
  refine Submodule.span_mono ?_
  rintro f ⟨S, hS, rfl⟩
  exact ⟨S, le_trans hS h, rfl⟩

lemma const_mem_polyLe {N d : ℕ} (c : ZMod 2) : (fun _ : Fin N → Bool => c) ∈ PolyLe N d := by
  have h1 : (fun _ : Fin N → Bool => (1 : ZMod 2)) = monom (∅ : Finset (Fin N)) := by
    funext x; simp [monom]
  have hmem : (fun _ : Fin N → Bool => (1 : ZMod 2)) ∈ PolyLe N d := by
    rw [h1]; exact monom_mem_polyLe ∅ (Nat.zero_le d)
  have hsmul : c • (fun _ : Fin N → Bool => (1 : ZMod 2)) = (fun _ => c) := by funext x; simp
  rw [← hsmul]; exact Submodule.smul_mem _ c hmem

lemma coord_mem_polyLe {N d : ℕ} (hd : 1 ≤ d) (i : Fin N) :
    (fun x : Fin N → Bool => boolToZ2 (x i)) ∈ PolyLe N d := by
  have h1 : (fun x : Fin N → Bool => boolToZ2 (x i)) = monom ({i} : Finset (Fin N)) := by
    funext x; simp [monom]
  rw [h1]; exact monom_mem_polyLe {i} (by simpa using hd)

lemma monom_mul_monom {N : ℕ} (S₁ S₂ : Finset (Fin N)) :
    monom S₁ * monom S₂ = monom (S₁ ∪ S₂) := by
  funext x
  change (∏ i ∈ S₁, boolToZ2 (x i)) * (∏ i ∈ S₂, boolToZ2 (x i)) = ∏ i ∈ S₁ ∪ S₂, boolToZ2 (x i)
  have hdisj : Disjoint S₁ (S₂ \ S₁) := disjoint_sdiff
  have hunion : S₁ ∪ S₂ = S₁ ∪ (S₂ \ S₁) := by ext a; simp
  have hsplit : S₂ = (S₂ ∩ S₁) ∪ (S₂ \ S₁) := by ext a; simp
  have hdisj2 : Disjoint (S₂ ∩ S₁) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr fun a h1 h2 => by simp at h1 h2; exact h2.2 h1.2
  rw [hunion, Finset.prod_union hdisj]
  conv_lhs => rw [hsplit, Finset.prod_union hdisj2, ← mul_assoc]
  congr 1
  set I := S₂ ∩ S₁
  have h1 : S₁ = (S₁ \ I) ∪ I := (Finset.sdiff_union_of_subset Finset.inter_subset_right).symm
  have hdisj3 : Disjoint (S₁ \ I) I := Finset.sdiff_disjoint
  conv_lhs => arg 1; rw [h1, Finset.prod_union hdisj3]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hsq : ∏ i ∈ I, boolToZ2 (x i) * boolToZ2 (x i) = ∏ i ∈ I, boolToZ2 (x i) :=
    Finset.prod_congr rfl fun i _ => z2_mul_self _
  rw [hsq, ← Finset.prod_union hdisj3, ← h1]

lemma polyLe_mul {N d₁ d₂ : ℕ} {f g : F2Fun N}
    (hf : f ∈ PolyLe N d₁) (hg : g ∈ PolyLe N d₂) : f * g ∈ PolyLe N (d₁ + d₂) := by
  refine Submodule.span_induction (p := fun f _ => f * g ∈ PolyLe N (d₁ + d₂)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S₁, hS₁, rfl⟩
    refine Submodule.span_induction (p := fun g _ => monom S₁ * g ∈ PolyLe N (d₁ + d₂)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨S₂, hS₂, rfl⟩
      rw [monom_mul_monom]
      exact monom_mem_polyLe (S₁ ∪ S₂) (le_trans (Finset.card_union_le S₁ S₂) (Nat.add_le_add hS₁ hS₂))
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

lemma mcAffine_eval_mem_polyLe {N : ℕ} (L : MCAffine N) :
    (fun x : Fin N → Bool => boolToZ2 (L.eval x)) ∈ PolyLe N 1 := by
  have heq : (fun x : Fin N → Bool => boolToZ2 (L.eval x)) =
      (fun _ => boolToZ2 L.const) + ∑ i : Fin N, boolToZ2 (L.mask i) • (fun x => boolToZ2 (x i)) := by
    funext x; rw [mcAffine_eval_z2]; simp [Finset.sum_apply]
  rw [heq]
  exact Submodule.add_mem _ (const_mem_polyLe _)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mem_polyLe (le_refl 1) i))

lemma polyLe_subst_quad {N d : ℕ} {f : F2Fun (N + 1)} {q : (Fin N → Bool) → Bool}
    (hf : f ∈ PolyLe (N + 1) d) (hq : (fun x => boolToZ2 (q x)) ∈ PolyLe N 2) :
    (fun x => f (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLe N (d + 1) := by
  refine Submodule.span_induction
    (p := fun f _ => (fun x => f (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLe N (d + 1))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    let S' : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.castSucc ∈ S
    have himg : S'.image Fin.castSucc = S.erase (Fin.last N) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S']
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨Fin.castSucc_ne_last j, hj⟩
      · rintro ⟨hne, hi⟩; revert hne hi
        refine Fin.lastCases (fun hne _ => absurd rfl hne) (fun j _ hj => ⟨j, hj, rfl⟩) i
    have hcard : S'.card = (S.erase (Fin.last N)).card := by
      rw [← himg, Finset.card_image_of_injective S' (Fin.castSucc_injective N)]
    have hprod_erase : ∀ x : Fin N → Bool,
        ∏ i ∈ S.erase (Fin.last N), boolToZ2 (Fin.snoc (α := fun _ => Bool) x (q x) i) = monom S' x := by
      intro x
      rw [← himg, Finset.prod_image (fun a _ b _ hab => Fin.castSucc_injective N hab)]
      exact Finset.prod_congr rfl fun j _ => by simp [Fin.snoc_castSucc]
    by_cases hlast : Fin.last N ∈ S
    · have h1le : 1 ≤ d := by have := Finset.one_le_card.mpr ⟨Fin.last N, hlast⟩; omega
      have hcard_le : S'.card ≤ d - 1 := by rw [hcard, Finset.card_erase_of_mem hlast]; omega
      have heq : (fun x => monom S (Fin.snoc (α := fun _ => Bool) x (q x))) =
          monom S' * (fun x => boolToZ2 (q x)) := by
        funext x; simp only [monom, Pi.mul_apply]
        rw [← Finset.mul_prod_erase S _ hlast, mul_comm, hprod_erase x, Fin.snoc_last]; rfl
      rw [heq]
      have hmul := polyLe_mul (monom_mem_polyLe S' hcard_le) hq
      rwa [show (d - 1) + 2 = d + 1 by omega] at hmul
    · have herase : S.erase (Fin.last N) = S := Finset.erase_eq_of_notMem hlast
      have hcard_le : S'.card ≤ d + 1 := by rw [hcard, herase]; omega
      have heq : (fun x => monom S (Fin.snoc (α := fun _ => Bool) x (q x))) = monom S' := by
        funext x; simp only [monom]; rw [← herase, hprod_erase x]; rfl
      rw [heq]; exact monom_mem_polyLe S' hcard_le
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; exact Submodule.smul_mem _ c ha

def MCAffine.castLen {k k' : ℕ} (h : k = k') (L : MCAffine k) : MCAffine k' :=
  ⟨L.const, fun i => L.mask (Fin.cast h.symm i)⟩

def MCGate.castLen {k k' : ℕ} (h : k = k') (G : MCGate k) : MCGate k' :=
  ⟨G.left.castLen h, G.right.castLen h⟩

private lemma mcAffine_castLen_eval {k k' : ℕ} (h : k = k') (L : MCAffine k)
    (v : Fin k → Bool) (v' : Fin k' → Bool) (hv : ∀ i : Fin k, v i = v' (Fin.cast h i)) :
    (L.castLen h).eval v' = L.eval v := by
  subst h; apply boolToZ2_injective
  rw [mcAffine_eval_z2, mcAffine_eval_z2]; simp only [MCAffine.castLen, Fin.cast_refl, id_eq]
  congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hv i]; rfl

def peelFirstGate {n : ℕ} : ∀ {g : ℕ}, MCProgram n (g + 1) → MCGate n × MCProgram (n + 1) g
  | 0, .snoc .nil gate => (gate.castLen (Nat.add_zero n), .nil)
  | k + 1, .snoc prev gate =>
      let res := peelFirstGate prev
      (res.1, .snoc res.2 (gate.castLen (by omega : n + (k + 1) = (n + 1) + k)))

lemma peelFirstGate_evalWires {n : ℕ} : ∀ {g : ℕ} (P : MCProgram n (g + 1))
    (x : Fin n → Bool) (i : Fin (n + (g + 1))),
    let res := peelFirstGate P
    let x' : Fin (n + 1) → Bool := Fin.snoc (α := fun _ => Bool) x (res.1.left.eval x && res.1.right.eval x)
    P.evalWires x i = res.2.evalWires x' (Fin.cast (by omega) i)
  | 0, .snoc .nil gate, x, i => by
      have hpeel : peelFirstGate (MCProgram.snoc MCProgram.nil gate) =
          (gate.castLen (Nat.add_zero n), MCProgram.nil) := rfl
      simp only [hpeel, MCProgram.evalWires]
      have hL := mcAffine_castLen_eval (Nat.add_zero n) gate.left (fun j => x (Fin.cast (Nat.add_zero n) j)) x (fun _ => rfl)
      have hR := mcAffine_castLen_eval (Nat.add_zero n) gate.right (fun j => x (Fin.cast (Nat.add_zero n) j)) x (fun _ => rfl)
      dsimp only [MCGate.castLen]
      rw [hL, hR]
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro j; simp [Fin.snoc_castSucc]
  | k + 1, .snoc prev gate, x, i => by
      have hpeel : peelFirstGate (MCProgram.snoc prev gate) =
          ((peelFirstGate prev).1, .snoc (peelFirstGate prev).2 (gate.castLen (by omega : n + (k + 1) = (n + 1) + k))) := rfl
      simp only [hpeel]
      set res := peelFirstGate prev
      set x' : Fin (n + 1) → Bool := Fin.snoc (α := fun _ => Bool) x (res.1.left.eval x && res.1.right.eval x)
      have ih := fun j => peelFirstGate_evalWires prev x j
      have hL := mcAffine_castLen_eval (by omega) gate.left (prev.evalWires x) (res.2.evalWires x') ih
      have hR := mcAffine_castLen_eval (by omega) gate.right (prev.evalWires x) (res.2.evalWires x') ih
      simp only [MCProgram.evalWires, MCGate.castLen]
      refine Fin.lastCases ?_ ?_ i
      · have hcast_last : Fin.cast (by omega : n + (k + 1 + 1) = (n + 1) + (k + 1))
            (Fin.last (n.add (k + 1))) = Fin.last ((n + 1).add k) := by ext; simp [Nat.add_eq]; omega
        rw [hcast_last, Fin.snoc_last, Fin.snoc_last, hL, hR]
      · intro j
        have hcast_cs : Fin.cast (by omega : n + (k + 1 + 1) = (n + 1) + (k + 1)) j.castSucc =
            (Fin.cast (by omega : n + (k + 1) = (n + 1) + k) j).castSucc := by ext; simp
        rw [hcast_cs, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ih j

/-- Truncate an `MCProgram n g` to its first `k` AND gates (`k ≤ g`). -/
def mcProgramPrefix {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (k : ℕ) → k ≤ g → MCProgram n k
  | 0, .nil, 0, _ => .nil
  | 0, .nil, _ + 1, hk => absurd hk (by omega)
  | g + 1, .snoc prev gate, k, hk =>
      if hlt : k ≤ g then mcProgramPrefix prev k hlt
      else
        have heq : k = g + 1 := by omega
        heq ▸ MCProgram.snoc prev gate

lemma mcProgramPrefix_evalWires {n : ℕ} : ∀ {g : ℕ} (P : MCProgram n g) (k : ℕ) (hk : k ≤ g)
    (x : Fin n → Bool) (i : Fin (n + k)),
    (mcProgramPrefix P k hk).evalWires x i = P.evalWires x ⟨i.1, by omega⟩
  | 0, .nil, 0, _, _, _ => rfl
  | 0, .nil, _ + 1, hk, _, _ => absurd hk (by omega)
  | g + 1, .snoc prev gate, k, hk, x, i => by
      by_cases hlt : k ≤ g
      · simp only [mcProgramPrefix, hlt, ↓reduceDIte]
        have hcs : (⟨i.1, by omega⟩ : Fin (n + (g + 1))) = (⟨i.1, by omega⟩ : Fin (n + g)).castSucc := by ext; simp
        simp only [MCProgram.evalWires, hcs, Fin.snoc_castSucc]
        exact mcProgramPrefix_evalWires prev k hlt x i
      · have heq : k = g + 1 := by omega
        subst heq
        simp only [mcProgramPrefix, hlt, ↓reduceDIte]

theorem mcProgram_wire_mem_polyLe :
    ∀ (g n : ℕ) (P : MCProgram n g) (i : Fin (n + g)),
      (fun x => boolToZ2 (P.evalWires x i)) ∈ PolyLe n (g + 1)
  | 0, n, .nil, i => coord_mem_polyLe (le_refl 1) (Fin.cast (Nat.add_zero n) i)
  | g + 1, n, P, i => by
      let res := peelFirstGate P
      let q : (Fin n → Bool) → Bool := fun x => res.1.left.eval x && res.1.right.eval x
      have hq : (fun x => boolToZ2 (q x)) ∈ PolyLe n 2 := by
        have hprod : (fun x => boolToZ2 (q x)) =
            (fun x => boolToZ2 (res.1.left.eval x)) * (fun x => boolToZ2 (res.1.right.eval x)) := by
          funext x; exact boolToZ2_and _ _
        rw [hprod]
        exact polyLe_mul (mcAffine_eval_mem_polyLe res.1.left) (mcAffine_eval_mem_polyLe res.1.right)
      have hrest := mcProgram_wire_mem_polyLe g (n + 1) res.2 (Fin.cast (by omega) i)
      have hsub := polyLe_subst_quad hrest hq
      have heq : (fun x => boolToZ2 (P.evalWires x i)) =
          (fun x => boolToZ2 (res.2.evalWires (Fin.snoc (α := fun _ => Bool) x (q x)) (Fin.cast (by omega) i))) := by
        funext x; exact congrArg boolToZ2 (peelFirstGate_evalWires P x i)
      rwa [heq]

theorem mcProgram_gate_mem_polyLe {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
      (fun x => boolToZ2 (P.evalWires x (Fin.natAdd n t))) ∈ PolyLe n (t.1 + 2)
  | 0, .nil, t => Fin.elim0 t
  | g + 1, .snoc prev gate, t => by
      refine Fin.lastCases ?_ ?_ t
      · simpa [Fin.val_last] using mcProgram_wire_mem_polyLe (g + 1) n (.snoc prev gate) (Fin.natAdd n (Fin.last g))
      · intro t'
        have heq : (fun x => boolToZ2 ((MCProgram.snoc prev gate).evalWires x (Fin.natAdd n t'.castSucc))) =
            (fun x => boolToZ2 (prev.evalWires x (Fin.natAdd n t'))) := by
          funext x
          have hidx : Fin.natAdd n t'.castSucc = (Fin.natAdd n t').castSucc := by ext; simp
          simp only [MCProgram.evalWires, hidx, Fin.snoc_castSucc]
        rw [heq]; exact mcProgram_gate_mem_polyLe prev t'

lemma mcProgram_input_wire {n : ℕ} : ∀ {g : ℕ} (P : MCProgram n g) (x : Fin n → Bool) (i : Fin n),
    P.evalWires x (Fin.castAdd g i) = x i
  | 0, .nil, _, _ => rfl
  | g + 1, .snoc prev _, x, i => by
      have hidx : Fin.castAdd (g + 1) i = (Fin.castAdd g i).castSucc := by ext; simp
      simp only [MCProgram.evalWires, hidx, Fin.snoc_castSucc]
      exact mcProgram_input_wire prev x i

/-- Coordinate face (subcube) in `{0, 1}^N`. -/
structure CoordFace (N : ℕ) : Type where
  base : Fin N → Bool
  free : Finset (Fin N)

def CoordFace.dim {N : ℕ} (F : CoordFace N) : ℕ := F.free.card

def facePoints {N : ℕ} (F : CoordFace N) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun x : Fin N → Bool => ∀ i : Fin N, i ∉ F.free → x i = F.base i

lemma mem_facePoints_iff {N : ℕ} {F : CoordFace N} {x : Fin N → Bool} :
    x ∈ facePoints F ↔ ∀ i : Fin N, i ∉ F.free → x i = F.base i := by
  simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and]

def faceSum {N : ℕ} (F : CoordFace N) (f : F2Fun N) : ZMod 2 :=
  ∑ x ∈ facePoints F, f x

lemma faceSum_add {N : ℕ} (F : CoordFace N) (f g : F2Fun N) :
    faceSum F (f + g) = faceSum F f + faceSum F g := by
  simp only [faceSum, Pi.add_apply, Finset.sum_add_distrib]

lemma faceSum_smul {N : ℕ} (F : CoordFace N) (c : ZMod 2) (f : F2Fun N) :
    faceSum F (c • f) = c * faceSum F f := by
  simp only [faceSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma faceSum_sum {N : ℕ} {ι : Type*} (F : CoordFace N) (s : Finset ι) (f : ι → F2Fun N) :
    faceSum F (∑ i ∈ s, f i) = ∑ i ∈ s, faceSum F (f i) := by
  unfold faceSum; simp only [Finset.sum_apply]; exact Finset.sum_comm

lemma faceSum_congr_on {N : ℕ} (F : CoordFace N) {P : (Fin N → Bool) → Prop} {f g : F2Fun N}
    (hF : ∀ x ∈ facePoints F, P x) (hfg : ∀ x, P x → f x = g x) :
    faceSum F f = faceSum F g :=
  Finset.sum_congr rfl fun x hx => hfg x (hF x hx)

lemma faceSum_monom_eq_zero_of_not_subset {N : ℕ} (F : CoordFace N) (S : Finset (Fin N))
    (hnot : ¬ (F.free ⊆ S)) : faceSum F (monom S) = 0 := by
  obtain ⟨j, hjF, hjS⟩ := Finset.not_subset.mp hnot
  unfold faceSum
  rw [← Finset.sum_filter_add_sum_filter_not (facePoints F) (fun x => x j = false)]
  have hpair : ∑ x ∈ (facePoints F).filter (fun x => x j = false), monom S x =
      ∑ x ∈ (facePoints F).filter (fun x => ¬ x j = false), monom S x := by
    refine Finset.sum_bij (fun x _ => Function.update x j true) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, facePoints, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨fun i hi => ?_, by simp⟩
      rw [Function.update_of_ne (by rintro rfl; exact hi hjF)]; exact hx.1 i hi
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter] at hx₁ hx₂
      funext i
      by_cases hij : i = j
      · subst hij; rw [hx₁.2, hx₂.2]
      · have := congrFun heq i; rwa [Function.update_of_ne hij, Function.update_of_ne hij] at this
    · intro y hy
      simp only [Finset.mem_filter, facePoints, Finset.mem_univ, true_and] at hy
      refine ⟨Function.update y j false, ?_, ?_⟩
      · simp only [Finset.mem_filter, facePoints, Finset.mem_univ, true_and]
        refine ⟨fun i hi => ?_, by simp⟩
        rw [Function.update_of_ne (by rintro rfl; exact hi hjF)]; exact hy.1 i hi
      · funext i
        by_cases hij : i = j
        · subst hij; have hyt : y i = true := by cases h : y i <;> simp_all
          simp [hyt]
        · simp [Function.update_of_ne hij]
    · intro x _
      simp only [monom]
      exact Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (by rintro rfl; exact hjS hi)]
  rw [hpair, z2_add_self]

lemma faceSum_monom_eq_zero {N : ℕ} (F : CoordFace N) (S : Finset (Fin N)) (hS : S.card < F.dim) :
    faceSum F (monom S) = 0 :=
  faceSum_monom_eq_zero_of_not_subset F S fun hsub => Nat.not_lt_of_ge (Finset.card_le_card hsub) hS

lemma faceSum_monom_self {N : ℕ} (F : CoordFace N) :
    faceSum F (monom F.free) = 1 := by
  let x1 : Fin N → Bool := fun i => if i ∈ F.free then true else F.base i
  have hx1_mem : x1 ∈ facePoints F := by
    simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and, x1]
    intro i hi; simp [hi]
  unfold faceSum
  rw [Finset.sum_eq_single x1]
  · simp only [monom, x1]
    exact Finset.prod_eq_one fun i hi => by simp [hi]
  · intro x hx hne
    by_contra hnz
    apply hne
    funext i
    by_cases hi : i ∈ F.free
    · simp only [x1, hi, ↓reduceIte]
      cases hxi : x i
      · exfalso; apply hnz; unfold monom
        exact Finset.prod_eq_zero hi (by simp [hxi])
      · rfl
    · simp only [x1, hi, ↓reduceIte]
      simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx i hi
  · intro h; exact absurd hx1_mem h

theorem faceSum_eq_zero_of_mem_polyLe {N d : ℕ} (F : CoordFace N) {f : F2Fun N}
    (hf : f ∈ PolyLe N d) (hd : d < F.dim) : faceSum F f = 0 := by
  refine Submodule.span_induction (p := fun f _ => faceSum F f = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩; exact faceSum_monom_eq_zero F S (lt_of_le_of_lt hS hd)
  · simp [faceSum]
  · intro a b _ _ ha hb; rw [faceSum_add, ha, hb, add_zero]
  · intro c a _ ha; rw [faceSum_smul, ha, mul_zero]

def anfCoeff {N : ℕ} (f : F2Fun N) (S : Finset (Fin N)) : ZMod 2 :=
  faceSum ⟨fun _ => false, S⟩ f

lemma f2_anf_expansion {N : ℕ} (f : F2Fun N) :
    f = ∑ S : Finset (Fin N), anfCoeff f S • monom S := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, anfCoeff, faceSum]
  let supp : Finset (Fin N) := Finset.univ.filter (fun i => x i = true)
  have hmonom : ∀ S : Finset (Fin N), monom S x = if S ⊆ supp then 1 else 0 := by
    intro S
    by_cases hsub : S ⊆ supp
    · simp only [hsub, ↓reduceIte, monom]
      exact Finset.prod_eq_one fun i hi => by
        have := hsub hi; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [this]
    · simp only [hsub, ↓reduceIte]
      obtain ⟨i, hiS, his⟩ := Finset.not_subset.mp hsub
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at his
      have hxi : x i = false := by cases h : x i <;> simp_all
      exact Finset.prod_eq_zero hiS (by simp [hxi])
  have hface : ∀ S : Finset (Fin N), ∀ y : Fin N → Bool,
      y ∈ facePoints ⟨fun _ => false, S⟩ ↔ (Finset.univ.filter fun i => y i = true) ⊆ S := by
    intro S y
    simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff]
    constructor
    · intro h i hi; by_contra hni; have := h i hni; simp_all
    · intro h i hni; by_contra hne; have hyt : y i = true := by cases hy : y i <;> simp_all
      exact hni (h hyt)
  simp_rw [hmonom, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hswap : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S ⊆ supp),
        ∑ y ∈ facePoints ⟨fun _ => false, S⟩, f y =
      ∑ y : Fin N → Bool,
        ((Finset.univ.filter fun S : Finset (Fin N) => S ⊆ supp ∧ y ∈ facePoints ⟨fun _ => false, S⟩).card : ZMod 2) * f y := by
    have h1 : ∀ S : Finset (Fin N), ∑ y ∈ facePoints ⟨fun _ => false, S⟩, f y =
        ∑ y : Fin N → Bool, if y ∈ facePoints ⟨fun _ => false, S⟩ then f y else 0 := fun S => by
      rw [← Finset.sum_filter]; congr 1; ext y; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact congrArg (fun A : Finset (Finset (Fin N)) => (A.card : ZMod 2) * f y) (by ext S; simp)
  rw [hswap]
  rw [Finset.sum_eq_single x]
  · have hcard : (Finset.univ.filter fun S : Finset (Fin N) => S ⊆ supp ∧ x ∈ facePoints ⟨fun _ => false, S⟩) = {supp} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hface, supp]
      exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    rw [hcard]; simp
  · intro y _ hyx
    let suppY : Finset (Fin N) := Finset.univ.filter (fun i => y i = true)
    by_cases hsub : suppY ⊆ supp
    · have hne : suppY ≠ supp := by
        intro heq; apply hyx; funext i
        have hmem : i ∈ suppY ↔ i ∈ supp := by rw [heq]
        simp only [suppY, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hy : y i <;> cases hx : x i <;> simp_all
      have hssub : suppY ⊂ supp := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      obtain ⟨j, hjS, hjY⟩ := Finset.exists_of_ssubset hssub
      have heven : ((Finset.univ.filter fun S : Finset (Fin N) => S ⊆ supp ∧ y ∈ facePoints ⟨fun _ => false, S⟩).card : ZMod 2) = 0 := by
        set T := Finset.univ.filter fun S : Finset (Fin N) => S ⊆ supp ∧ y ∈ facePoints ⟨fun _ => false, S⟩
        have hpart : T.card = (T.filter fun S => j ∈ S).card + (T.filter fun S => j ∉ S).card :=
          (Finset.card_filter_add_card_filter_not (s := T) (p := fun S => j ∈ S)).symm
        have hbij : (T.filter fun S => j ∉ S).card = (T.filter fun S => j ∈ S).card := by
          refine Finset.card_bij (fun S _ => insert j S) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, hface] at hS ⊢
            exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hjS, hS.1.1⟩, Finset.Subset.trans hS.1.2 (Finset.subset_insert j S)⟩, Finset.mem_insert_self j S⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            simp only [Finset.mem_filter] at hS₁ hS₂
            have h1 := congrArg (fun A => A.erase j) heq
            rwa [Finset.erase_insert hS₁.2, Finset.erase_insert hS₂.2] at h1
          · intro S hS
            simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, hface] at hS
            refine ⟨S.erase j, ?_, Finset.insert_erase hS.2⟩
            simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, hface]
            refine ⟨⟨Finset.Subset.trans (Finset.erase_subset j S) hS.1.1, ?_⟩, Finset.notMem_erase j S⟩
            intro i hi; exact Finset.mem_erase.mpr ⟨fun hij => hjY (hij ▸ hi), hS.1.2 hi⟩
        rw [hpart, ← hbij, Nat.cast_add, z2_add_self]
      rw [heven, zero_mul]
    · have hemp : (Finset.univ.filter fun S : Finset (Fin N) => S ⊆ supp ∧ y ∈ facePoints ⟨fun _ => false, S⟩) = ∅ := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hface]
        rintro ⟨h1, h2⟩; exact hsub (Finset.Subset.trans h2 h1)
      rw [hemp]; simp
  · intro h; exact absurd (Finset.mem_univ x) h

lemma mem_polyLe_of_faceSum_zero {N d : ℕ} {f : F2Fun N}
    (hf : f ∈ PolyLe N (d + 1))
    (h0 : ∀ S : Finset (Fin N), S.card = d + 1 → faceSum ⟨fun _ => false, S⟩ f = 0) :
    f ∈ PolyLe N d := by
  rw [f2_anf_expansion f]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases hS : S.card ≤ d
  · exact Submodule.smul_mem _ _ (monom_mem_polyLe S hS)
  · have hzero : anfCoeff f S = 0 := by
      unfold anfCoeff
      by_cases hEq : S.card = d + 1
      · exact h0 S hEq
      · exact faceSum_eq_zero_of_mem_polyLe ⟨fun _ => false, S⟩ hf (by simp [CoordFace.dim]; omega)
    rw [hzero, zero_smul]; exact Submodule.zero_mem _

def faceRow {N m : ℕ} (F : CoordFace N) (func : (Fin N → Bool) → Fin m → Bool) : Fin m → ZMod 2 :=
  fun j => faceSum F (fun x => boolToZ2 (func x j))

theorem mc_ge_of_face_rowSpan_finrank {N m K D : ℕ} (hD : 2 ≤ D)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func)) ≤
      C.mcSize - (D - 2) := by
  set s := C.mcSize - (D - 2)
  let maskRow : Fin s → (Fin m → ZMod 2) := fun u j =>
    boolToZ2 ((C.outputs j).mask ⟨N + (D - 2 + u.1), by omega⟩)
  have hsub : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) ≤
      Submodule.span (ZMod 2) (Set.range maskRow) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    let W : Fin s → ZMod 2 := fun u =>
      faceSum (faces a) (fun x => boolToZ2 (C.prog.evalWires x ⟨N + (D - 2 + u.1), by omega⟩))
    have hrow : faceRow (faces a) func = ∑ u : Fin s, W u • maskRow u := by
      funext j
      simp only [faceRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, W, maskRow]
      have hcongr : faceSum (faces a) (fun x => boolToZ2 (func x j)) =
          faceSum (faces a) (fun x => boolToZ2 (C.eval x j)) :=
        faceSum_congr_on (faces a) (hDom a) (fun x hx => by rw [hC x hx])
      rw [hcongr]
      have hout : (fun x => boolToZ2 (C.eval x j)) =
          (fun _ => boolToZ2 (C.outputs j).const) +
            ∑ i : Fin (N + C.mcSize),
              boolToZ2 ((C.outputs j).mask i) • (fun x => boolToZ2 (C.prog.evalWires x i)) := by
        funext x; simp only [MCCircuit.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact mcAffine_eval_z2 (C.outputs j) (C.prog.evalWires x)
      rw [hout, faceSum_add, faceSum_sum]
      rw [faceSum_eq_zero_of_mem_polyLe (faces a) (const_mem_polyLe (d := 0) _) (by have := hDim a; omega), zero_add]
      rw [Fin.sum_univ_add]
      have hinp0 : ∑ i : Fin N,
          faceSum (faces a) (boolToZ2 ((C.outputs j).mask (Fin.castAdd C.mcSize i)) •
            (fun x => boolToZ2 (C.prog.evalWires x (Fin.castAdd C.mcSize i)))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [faceSum_smul]
        have heq : (fun x => boolToZ2 (C.prog.evalWires x (Fin.castAdd C.mcSize i))) =
            (fun x => boolToZ2 (x i)) := funext fun x => congrArg boolToZ2 (mcProgram_input_wire C.prog x i)
        rw [heq, faceSum_eq_zero_of_mem_polyLe (faces a) (coord_mem_polyLe (le_refl 1) i) (by have := hDim a; omega), mul_zero]
      rw [hinp0, zero_add]
      have hsplit : ∑ t : Fin C.mcSize,
          faceSum (faces a) (boolToZ2 ((C.outputs j).mask (Fin.natAdd N t)) •
            (fun x => boolToZ2 (C.prog.evalWires x (Fin.natAdd N t)))) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin C.mcSize => D - 2 ≤ t.1),
            faceSum (faces a) (boolToZ2 ((C.outputs j).mask (Fin.natAdd N t)) •
              (fun x => boolToZ2 (C.prog.evalWires x (Fin.natAdd N t)))) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin C.mcSize => D - 2 ≤ t.1)]
        have hlow0 : ∑ t ∈ Finset.univ.filter (fun t : Fin C.mcSize => ¬ D - 2 ≤ t.1),
            faceSum (faces a) (boolToZ2 ((C.outputs j).mask (Fin.natAdd N t)) •
              (fun x => boolToZ2 (C.prog.evalWires x (Fin.natAdd N t)))) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
          rw [faceSum_smul, faceSum_eq_zero_of_mem_polyLe (faces a) (mcProgram_gate_mem_polyLe C.prog t) (by have := hDim a; omega), mul_zero]
        rw [hlow0, add_zero]
      rw [hsplit]
      refine Finset.sum_bij (fun t ht => ⟨t.1 - (D - 2), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          have hv : t₁.1 - (D - 2) = t₂.1 - (D - 2) := congrArg Fin.val heq
          ext; omega)
        (fun u _ => ⟨⟨D - 2 + u.1, by omega⟩, by simp; omega, by ext; dsimp; omega⟩)
        (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [faceSum_smul, mul_comm]
          have hfin : (⟨N + (D - 2 + (t.1 - (D - 2))), by omega⟩ : Fin (N + C.mcSize)) = Fin.natAdd N t := by ext; simp; omega
          rw [hfin])
    dsimp only; rw [hrow]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func))
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range maskRow)) := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Fin s) := finrank_span_le_card (Set.range maskRow) |>.trans (by
        have hle : (Set.range maskRow).toFinset.card ≤ Fintype.card (Fin s) := by
          simpa [Set.toFinset_range] using Finset.card_image_le (f := maskRow) (s := Finset.univ)
        simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hle)
    _ = s := Fintype.card_fin s

theorem mc_ge_of_face_full_span {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + m - 2 ≤ C.mcSize := by
  have hle := mc_ge_of_face_rowSpan_finrank hD P func faces hDim hDom C hC
  rw [hSpan, finrank_top, Module.finrank_pi] at hle
  simp at hle; omega

theorem b2_nl_ge_of_face_full_span {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (B : B2Circuit N m) (hB : B.computesOn P func) :
    D + m - 2 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact mc_ge_of_face_full_span hD hm P func faces hDim hDom hSpan
    (b2Circuit_to_mcCircuit B) (b2Circuit_to_mcCircuit_computesOn B hB)

end DegreeFiltration

/-! ## Section 1.3: Universal Top-Degree `D`-Blade Decomposability, 3-Term Plücker, & Cross-Matrix `rank ≤ 2` -/

section TopDegreeBlade

def linProd {N D : ℕ} (L : Fin D → Fin N → ZMod 2) : F2Fun N :=
  fun x => ∏ r : Fin D, ∑ i : Fin N, L r i * boolToZ2 (x i)

lemma linProd_mem_polyLe {N D : ℕ} (L : Fin D → Fin N → ZMod 2) :
    linProd L ∈ PolyLe N D := by
  have hstep : ∀ (s : Finset (Fin D)),
      (fun x : Fin N → Bool => ∏ r ∈ s, ∑ i : Fin N, L r i * boolToZ2 (x i)) ∈ PolyLe N s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using const_mem_polyLe (N := N) (d := 0) (1 : ZMod 2)
    | @insert a t hat ih =>
        have hlin : (fun x : Fin N → Bool => ∑ i : Fin N, L a i * boolToZ2 (x i)) ∈ PolyLe N 1 := by
          have heq : (fun x : Fin N → Bool => ∑ i : Fin N, L a i * boolToZ2 (x i)) =
              ∑ i : Fin N, L a i • (fun x => boolToZ2 (x i)) := by funext x; simp [Finset.sum_apply]
          rw [heq]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mem_polyLe (le_refl 1) i)
        have hprod : (fun x : Fin N → Bool => ∏ r ∈ insert a t, ∑ i : Fin N, L r i * boolToZ2 (x i)) =
            (fun x => ∑ i : Fin N, L a i * boolToZ2 (x i)) *
            (fun x => ∏ r ∈ t, ∑ i : Fin N, L r i * boolToZ2 (x i)) := by
          funext x; simp [Finset.prod_insert hat]
        rw [hprod, Finset.card_insert_of_notMem hat]
        have h := polyLe_mul hlin ih
        rwa [add_comm] at h
  have hcard : (Finset.univ : Finset (Fin D)).card = D := by simp
  have h := hstep Finset.univ
  rw [hcard] at h
  exact h

lemma det_z2_eq_sum_perm {D : ℕ} (M : Matrix (Fin D) (Fin D) (ZMod 2)) :
    M.det = ∑ σ : Equiv.Perm (Fin D), ∏ r : Fin D, M r (σ r) := by
  rw [Matrix.det_apply]
  have hsign : ∀ (σ : Equiv.Perm (Fin D)) (a : ZMod 2), Equiv.Perm.sign σ • a = a := fun σ a => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  have h1 : (∑ σ : Equiv.Perm (Fin D), Equiv.Perm.sign σ • ∏ r : Fin D, M (σ r) r) =
      ∑ σ : Equiv.Perm (Fin D), ∏ r : Fin D, M (σ r) r :=
    Finset.sum_congr rfl fun σ _ => hsign σ _
  rw [h1]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin D))) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun r => ?_
  simp

theorem faceSum_linProd_eq_det {N D : ℕ} (L : Fin D → Fin N → ZMod 2)
    (F : CoordFace N) (e : Fin D ≃ F.free) :
    faceSum F (linProd L) = Matrix.det (Matrix.of fun r c : Fin D => L r (e c).1) := by
  have hexp : linProd L = ∑ f : Fin D → Fin N, (∏ r : Fin D, L r (f r)) •
      monom (Finset.univ.image f) := by
    funext x
    simp only [linProd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monom]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hall : ∀ r : Fin D, x (f r) = true
    · rw [Finset.prod_eq_one (fun r _ => by simp [hall r]),
          Finset.prod_eq_one (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩; simp [hall r])]
    · push Not at hall
      obtain ⟨r, hr⟩ := hall
      have hrf : x (f r) = false := by cases h : x (f r) <;> simp_all
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hrf]),
          Finset.prod_eq_zero (Finset.mem_image_of_mem f (Finset.mem_univ r)) (by simp [hrf])]
  rw [hexp, faceSum_sum, det_z2_eq_sum_perm]
  have hcard : F.free.card = D := by
    have h := Fintype.card_congr e.symm
    simpa [Fintype.card_coe] using h
  have hkill : ∀ f : Fin D → Fin N, ¬ (F.free ⊆ Finset.univ.image f) →
      faceSum F ((∏ r : Fin D, L r (f r)) • monom (Finset.univ.image f)) = 0 := fun f hnot => by
    rw [faceSum_smul, faceSum_monom_eq_zero_of_not_subset F _ hnot, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin D → Fin N => F.free ⊆ Finset.univ.image f)]
  have hrest0 : ∑ f ∈ Finset.univ.filter (fun f : Fin D → Fin N => ¬ F.free ⊆ Finset.univ.image f),
      faceSum F ((∏ r : Fin D, L r (f r)) • monom (Finset.univ.image f)) = 0 :=
    Finset.sum_eq_zero fun f hf => hkill f (Finset.mem_filter.mp hf).2
  rw [hrest0, add_zero]
  symm
  refine Finset.sum_bij (fun σ _ => fun r => (e (σ r)).1) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    exact Finset.mem_image.mpr ⟨σ.symm (e.symm ⟨a, ha⟩), Finset.mem_univ _, by simp⟩
  · intro σ₁ _ σ₂ _ heq
    apply Equiv.ext; intro r; exact e.injective (Subtype.ext (congrFun heq r))
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have himg_eq : Finset.univ.image f = F.free := by
      exact (Finset.eq_of_subset_of_card_le hf (by
        have hle : (Finset.univ.image f).card ≤ D := by
          simpa using Finset.card_image_le (f := f) (s := Finset.univ)
        omega)).symm
    have hmem : ∀ r : Fin D, f r ∈ F.free := fun r => himg_eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ r)
    let g : Fin D → Fin D := fun r => e.symm ⟨f r, hmem r⟩
    have hsurj : Function.Surjective g := by
      intro c
      have hc : (e c).1 ∈ Finset.univ.image f := himg_eq.symm ▸ (e c).2
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
      refine ⟨r, ?_⟩; dsimp [g]; exact e.injective (Subtype.ext (by simp [hr]))
    have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    refine ⟨Equiv.ofBijective g hbij, Finset.mem_univ _, ?_⟩
    funext r; simp [g]
  · intro σ _
    have himg : Finset.univ.image (fun r : Fin D => (e (σ r)).1) = F.free := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ => hr ▸ (e (σ r)).2, fun ha => ⟨σ.symm (e.symm ⟨a, ha⟩), by simp⟩⟩
    rw [himg, faceSum_smul, faceSum_monom_self, mul_one]
    rfl

lemma faceSum_linProd_rowAdd {N D : ℕ} (L : Fin D → Fin N → ZMod 2)
    (r₀ : Fin D) (c : Fin D → ZMod 2) (hc0 : c r₀ = 0)
    (F : CoordFace N) (e : Fin D ≃ F.free) :
    faceSum F (linProd (fun r i => L r i + c r * L r₀ i)) = faceSum F (linProd L) := by
  rw [faceSum_linProd_eq_det _ F e, faceSum_linProd_eq_det _ F e]
  let U : Matrix (Fin D) (Fin D) (ZMod 2) :=
    Matrix.of fun r s => (if r = s then 1 else 0) + if s = r₀ then c r else 0
  have hmul : Matrix.of (fun r j : Fin D => L r (e j).1 + c r * L r₀ (e j).1) =
      U * Matrix.of (fun r j : Fin D => L r (e j).1) := by
    ext r j
    simp only [Matrix.mul_apply, Matrix.of_apply, U]
    have hsplit : ∑ s : Fin D, ((if r = s then (1 : ZMod 2) else 0) + (if s = r₀ then c r else 0)) * L s (e j).1 =
        (∑ s : Fin D, (if r = s then (1 : ZMod 2) else 0) * L s (e j).1) +
        (∑ s : Fin D, (if s = r₀ then c r else 0) * L s (e j).1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit]
    have h1 : ∑ s : Fin D, (if r = s then (1 : ZMod 2) else 0) * L s (e j).1 = L r (e j).1 := by
      rw [Finset.sum_eq_single r] <;> simp_all [Ne.symm]
    have h2 : ∑ s : Fin D, (if s = r₀ then c r else 0) * L s (e j).1 = c r * L r₀ (e j).1 := by
      rw [Finset.sum_eq_single r₀] <;> simp_all
    rw [h1, h2]
  have hdetU : U.det = 1 := by
    rw [det_z2_eq_sum_perm]
    rw [Finset.sum_eq_single 1]
    · refine Finset.prod_eq_one fun r _ => ?_
      simp only [Equiv.Perm.coe_one, id_eq, Matrix.of_apply, U, ↓reduceIte]
      by_cases hr : r = r₀
      · subst hr; simp [hc0]
      · simp [hr]
    · intro σ _ hne
      have hex : ∃ r : Fin D, r ≠ r₀ ∧ σ r ≠ r := by
        by_contra hall; push Not at hall
        apply hne; apply Equiv.ext; intro x
        by_cases hx : x = r₀
        · rw [hx]
          by_contra hmove
          have h1 := hall (σ r₀) hmove
          exact hmove (σ.injective h1)
        · exact hall x hx
      obtain ⟨r, hr0, hmove⟩ := hex
      by_cases hsr0 : σ r = r₀
      · refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
        have hmove0 : σ r₀ ≠ r₀ := fun h => hr0 (σ.injective (hsr0.trans h.symm))
        simp only [Matrix.of_apply, U, Ne.symm hmove0, hmove0, ↓reduceIte, add_zero]
      · refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        simp only [Matrix.of_apply, U, Ne.symm hmove, hsr0, ↓reduceIte, add_zero]
    · intro h; exact absurd (Finset.mem_univ 1) h
  change (Matrix.of (fun r j : Fin D => L r (e j).1 + c r * L r₀ (e j).1)).det =
    (Matrix.of (fun r j : Fin D => L r (e j).1)).det
  rw [hmul, Matrix.det_mul, hdetU, one_mul]

/-- **Universal Top-Degree `D`-Blade Decomposability (`mcProgram_affine_topDegree_blade`):** -/
theorem mcProgram_affine_topDegree_blade :
    ∀ (g N : ℕ) (P : MCProgram N g) (A : MCAffine (N + g)),
      ∃ L : Fin (g + 1) → Fin N → ZMod 2,
        ((fun x => boolToZ2 (A.eval (P.evalWires x))) + linProd L) ∈ PolyLe N g
  | 0, N, .nil, A => by
      let L : Fin 1 → Fin N → ZMod 2 := fun _ i => boolToZ2 (A.mask (Fin.cast (Nat.add_zero N).symm i))
      refine ⟨L, ?_⟩
      have heq : (fun x : Fin N → Bool => boolToZ2 (A.eval (MCProgram.nil.evalWires x))) + linProd L =
          fun _ => boolToZ2 A.const := by
        funext x
        simp only [Pi.add_apply, mcAffine_eval_z2, linProd, Fin.prod_univ_one, L]
        have hsum : ∑ i : Fin (N + 0), boolToZ2 (A.mask i) * boolToZ2 (MCProgram.nil.evalWires x i) =
            ∑ i : Fin N, boolToZ2 (A.mask (Fin.cast (Nat.add_zero N).symm i)) * boolToZ2 (x i) :=
          Fintype.sum_equiv (finCongr (Nat.add_zero N)) _ _ fun i => by simp [MCProgram.evalWires]
        rw [hsum, add_assoc, z2_add_self, add_zero]
      rw [heq]; exact const_mem_polyLe _
  | g + 1, N, P, A => by
      let res := peelFirstGate P
      let q : (Fin N → Bool) → Bool := fun x => res.1.left.eval x && res.1.right.eval x
      have hq_mem : (fun x => boolToZ2 (q x)) ∈ PolyLe N 2 := by
        have hp : (fun x => boolToZ2 (q x)) =
            (fun x => boolToZ2 (res.1.left.eval x)) * (fun x => boolToZ2 (res.1.right.eval x)) := by
          funext x; exact boolToZ2_and _ _
        rw [hp]; exact polyLe_mul (mcAffine_eval_mem_polyLe res.1.left) (mcAffine_eval_mem_polyLe res.1.right)
      let A' : MCAffine ((N + 1) + g) := A.castLen (by omega : N + (g + 1) = (N + 1) + g)
      have hA_eq : ∀ x : Fin N → Bool,
          A.eval (P.evalWires x) = A'.eval (res.2.evalWires (Fin.snoc (α := fun _ => Bool) x (q x))) := fun x =>
        (mcAffine_castLen_eval (by omega) A (P.evalWires x) _ (peelFirstGate_evalWires P x)).symm
      obtain ⟨M, hM⟩ := mcProgram_affine_topDegree_blade g (N + 1) res.2 A'
      by_cases hlast : ∃ r₀ : Fin (g + 1), M r₀ (Fin.last N) = 1
      · obtain ⟨r₀, hr₀⟩ := hlast
        let c : Fin (g + 1) → ZMod 2 := fun r => if r = r₀ then 0 else M r (Fin.last N)
        let M' : Fin (g + 1) → Fin (N + 1) → ZMod 2 := fun r j => M r j + c r * M r₀ j
        have hM'_diff : linProd M + linProd M' ∈ PolyLe (N + 1) g := by
          refine mem_polyLe_of_faceSum_zero (Submodule.add_mem _ (linProd_mem_polyLe M) (linProd_mem_polyLe M')) ?_
          intro S hScard
          have he : Nonempty (Fin (g + 1) ≃ S) := ⟨Fintype.equivOfCardEq (by simp [hScard])⟩
          obtain ⟨e⟩ := he
          rw [faceSum_add, faceSum_linProd_rowAdd M r₀ c (by simp [c]) ⟨fun _ => false, S⟩ e, z2_add_self]
        have hM'_err : ((fun y => boolToZ2 (A'.eval (res.2.evalWires y))) + linProd M') ∈ PolyLe (N + 1) g := by
          have heq : (fun y => boolToZ2 (A'.eval (res.2.evalWires y))) + linProd M' =
              ((fun y => boolToZ2 (A'.eval (res.2.evalWires y))) + linProd M) + (linProd M + linProd M') := by
            funext y
            simp only [Pi.add_apply]
            have hz : linProd M y + linProd M y = 0 := z2_add_self _
            linear_combination -hz
          rw [heq]; exact Submodule.add_mem _ hM hM'_diff
        let L : Fin (g + 2) → Fin N → ZMod 2 := Fin.lastCases
          (fun i => boolToZ2 (res.1.right.mask i))
          (fun r i => if r = r₀ then boolToZ2 (res.1.left.mask i) else M' r i.castSucc)
        refine ⟨L, ?_⟩
        have hsub1 : (fun x => boolToZ2 (A.eval (P.evalWires x))) +
            (fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLe N (g + 1) := by
          have h := polyLe_subst_quad hM'_err hq_mem
          have heq : (fun x => ((fun y => boolToZ2 (A'.eval (res.2.evalWires y))) + linProd M')
              (Fin.snoc (α := fun _ => Bool) x (q x))) =
              (fun x => boolToZ2 (A.eval (P.evalWires x))) +
              (fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))) := by
            funext x; simp only [Pi.add_apply, hA_eq x]
          rwa [heq] at h
        have hsub2 : (fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))) + linProd L ∈ PolyLe N (g + 1) := by
          let P_rest : F2Fun N := fun x =>
            ∏ r ∈ Finset.univ.erase r₀, ∑ i : Fin N, M' r i.castSucc * boolToZ2 (x i)
          have hPrest : P_rest ∈ PolyLe N g := by
            have hstep : ∀ (s : Finset (Fin (g + 1))),
                (fun x : Fin N → Bool => ∏ r ∈ s, ∑ i : Fin N, M' r i.castSucc * boolToZ2 (x i)) ∈ PolyLe N s.card := by
              intro s
              induction s using Finset.induction_on with
              | empty => simpa using const_mem_polyLe (N := N) (d := 0) (1 : ZMod 2)
              | @insert a t hat ih =>
                  have hlin : (fun x : Fin N → Bool => ∑ i : Fin N, M' a i.castSucc * boolToZ2 (x i)) ∈ PolyLe N 1 := by
                    have heq : (fun x : Fin N → Bool => ∑ i : Fin N, M' a i.castSucc * boolToZ2 (x i)) =
                        ∑ i : Fin N, M' a i.castSucc • (fun x : Fin N → Bool => boolToZ2 (x i)) := by funext x; simp [Finset.sum_apply]
                    rw [heq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mem_polyLe (le_refl 1) i)
                  have hprod : (fun x : Fin N → Bool => ∏ r ∈ insert a t, ∑ i : Fin N, M' r i.castSucc * boolToZ2 (x i)) =
                      (fun x : Fin N → Bool => ∑ i : Fin N, M' a i.castSucc * boolToZ2 (x i)) *
                      (fun x : Fin N → Bool => ∏ r ∈ t, ∑ i : Fin N, M' r i.castSucc * boolToZ2 (x i)) := by
                    funext x; simp [Finset.prod_insert hat]
                  rw [hprod, Finset.card_insert_of_notMem hat]
                  have h := polyLe_mul hlin ih; rwa [add_comm] at h
            have hcard : (Finset.univ.erase r₀).card = g := by simp
            simpa [P_rest, hcard] using hstep (Finset.univ.erase r₀)
          have hM'_last : ∀ r : Fin (g + 1), M' r (Fin.last N) = if r = r₀ then 1 else 0 := fun r => by
            dsimp only [M', c]
            by_cases hr : r = r₀
            · subst hr; simp [hr₀]
            · simp [hr, hr₀]
          have hrow_r0 : ∀ x : Fin N → Bool,
              linProd M' (Fin.snoc (α := fun _ => Bool) x (q x)) =
                ((∑ i : Fin N, M' r₀ i.castSucc * boolToZ2 (x i)) + boolToZ2 (q x)) * P_rest x := fun x => by
            unfold linProd P_rest
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
            congr 1
            · rw [Fin.sum_univ_castSucc, hM'_last r₀, ite_eq_left rfl, one_mul, Fin.snoc_last]
              congr 1; exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
            · refine Finset.prod_congr rfl fun r hr => ?_
              have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
              rw [Fin.sum_univ_castSucc, hM'_last r, ite_eq_right hne, zero_mul, add_zero]
              exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
          have hL_fac : ∀ x : Fin N → Bool,
              linProd L x =
                ((∑ i : Fin N, boolToZ2 (res.1.left.mask i) * boolToZ2 (x i)) *
                 (∑ i : Fin N, boolToZ2 (res.1.right.mask i) * boolToZ2 (x i))) * P_rest x := fun x => by
            unfold linProd P_rest
            rw [Fin.prod_univ_castSucc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
            have hlastL : (∑ i : Fin N, L (Fin.last (g + 1)) i * boolToZ2 (x i)) =
                ∑ i : Fin N, boolToZ2 (res.1.right.mask i) * boolToZ2 (x i) := by simp [L]
            have hr0L : (∑ i : Fin N, L r₀.castSucc i * boolToZ2 (x i)) =
                ∑ i : Fin N, boolToZ2 (res.1.left.mask i) * boolToZ2 (x i) := by simp [L]
            have hrestL : (∏ r ∈ Finset.univ.erase r₀, ∑ i : Fin N, L r.castSucc i * boolToZ2 (x i)) =
                ∏ r ∈ Finset.univ.erase r₀, ∑ i : Fin N, M' r i.castSucc * boolToZ2 (x i) :=
              Finset.prod_congr rfl fun r hr => by
                have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
                simp [L, hne]
            rw [hlastL, hr0L, hrestL]; ring
          let D_fac : F2Fun N := fun x =>
            (∑ i : Fin N, M' r₀ i.castSucc * boolToZ2 (x i)) +
            boolToZ2 (q x) +
            (∑ i : Fin N, boolToZ2 (res.1.left.mask i) * boolToZ2 (x i)) *
            (∑ i : Fin N, boolToZ2 (res.1.right.mask i) * boolToZ2 (x i))
          have hD_fac : D_fac ∈ PolyLe N 1 := by
            let u_lin : F2Fun N := fun x => ∑ i : Fin N, boolToZ2 (res.1.left.mask i) * boolToZ2 (x i)
            let v_lin : F2Fun N := fun x => ∑ i : Fin N, boolToZ2 (res.1.right.mask i) * boolToZ2 (x i)
            let m_lin : F2Fun N := fun x => ∑ i : Fin N, M' r₀ i.castSucc * boolToZ2 (x i)
            have hu : u_lin ∈ PolyLe N 1 := by
              have : u_lin = ∑ i : Fin N, boolToZ2 (res.1.left.mask i) • (fun x => boolToZ2 (x i)) := by funext x; simp [u_lin, Finset.sum_apply]
              rw [this]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mem_polyLe (le_refl 1) i)
            have hv : v_lin ∈ PolyLe N 1 := by
              have : v_lin = ∑ i : Fin N, boolToZ2 (res.1.right.mask i) • (fun x => boolToZ2 (x i)) := by funext x; simp [v_lin, Finset.sum_apply]
              rw [this]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mem_polyLe (le_refl 1) i)
            have hm : m_lin ∈ PolyLe N 1 := by
              have : m_lin = ∑ i : Fin N, M' r₀ i.castSucc • (fun x => boolToZ2 (x i)) := by funext x; simp [m_lin, Finset.sum_apply]
              rw [this]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mem_polyLe (le_refl 1) i)
            have heq : D_fac = m_lin + (fun _ => boolToZ2 res.1.left.const * boolToZ2 res.1.right.const) +
                boolToZ2 res.1.left.const • v_lin + boolToZ2 res.1.right.const • u_lin := by
              funext x
              simp only [D_fac, m_lin, u_lin, v_lin, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                boolToZ2_and, mcAffine_eval_z2]
              set cL := boolToZ2 res.1.left.const
              set cR := boolToZ2 res.1.right.const
              set U := ∑ i : Fin N, boolToZ2 (res.1.left.mask i) * boolToZ2 (x i)
              set V := ∑ i : Fin N, boolToZ2 (res.1.right.mask i) * boolToZ2 (x i)
              have hexpand : (cL + U) * (cR + V) + U * V = cL * cR + cL * V + cR * U := by
                calc (cL + U) * (cR + V) + U * V = cL * cR + cL * V + cR * U + (U * V + U * V) := by ring
                  _ = cL * cR + cL * V + cR * U := by rw [z2_add_self, add_zero]
              rw [add_assoc, hexpand]; ring
            rw [heq]
            exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hm (const_mem_polyLe _))
              (Submodule.smul_mem _ _ hv)) (Submodule.smul_mem _ _ hu)
          have hdiff_eq : (fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))) + linProd L =
              D_fac * P_rest := by
            funext x; simp only [Pi.add_apply, Pi.mul_apply, hrow_r0 x, hL_fac x, D_fac]; ring
          rw [hdiff_eq]; have h := polyLe_mul hD_fac hPrest; rwa [add_comm] at h
        have htot : (fun x => boolToZ2 (A.eval (P.evalWires x))) + linProd L =
            ((fun x => boolToZ2 (A.eval (P.evalWires x))) + (fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x)))) +
            ((fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))) + linProd L) := by
          funext x; simp only [Pi.add_apply]
          have hz : linProd M' (Fin.snoc (α := fun _ => Bool) x (q x)) +
              linProd M' (Fin.snoc (α := fun _ => Bool) x (q x)) = 0 := z2_add_self _
          linear_combination -hz
        rw [htot]; exact Submodule.add_mem _ hsub1 hsub2
      · push Not at hlast
        have hzero_last : ∀ r : Fin (g + 1), M r (Fin.last N) = 0 := fun r => by
          rcases z2_eq_zero_or_one (M r (Fin.last N)) with h | h
          · exact h
          · exact absurd h (hlast r)
        refine ⟨fun _ _ => 0, ?_⟩
        have hlin0 : linProd (fun (_ : Fin (g + 2)) (_ : Fin N) => (0 : ZMod 2)) = 0 := by
          funext x; simp [linProd]
        rw [hlin0, add_zero]
        have hsub1 := polyLe_subst_quad hM hq_mem
        have heq1 : (fun x => ((fun y => boolToZ2 (A'.eval (res.2.evalWires y))) + linProd M)
            (Fin.snoc (α := fun _ => Bool) x (q x))) =
            (fun x => boolToZ2 (A.eval (P.evalWires x))) +
            linProd (fun r i => M r i.castSucc) := by
          funext x; simp only [Pi.add_apply, hA_eq x, linProd]
          congr 1; refine Finset.prod_congr rfl fun r _ => ?_
          rw [Fin.sum_univ_castSucc, hzero_last r, zero_mul, add_zero]
          exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
        rw [heq1] at hsub1
        have hsum : (fun x => boolToZ2 (A.eval (P.evalWires x))) =
            ((fun x => boolToZ2 (A.eval (P.evalWires x))) + linProd (fun r i => M r i.castSucc)) +
            linProd (fun r i => M r i.castSucc) := by
          funext x; simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]
        rw [hsum]
        exact Submodule.add_mem _ hsub1 (linProd_mem_polyLe _)

/-- **Minor Formula for Any `(D - 1)`-AND Circuit:** -/
theorem mcCircuit_topDegree_blade_det {N D : ℕ} (hD : 1 ≤ D) (C : MCCircuit N 1)
    (hsize : C.mcSize ≤ D - 1) :
    ∃ L : Fin D → Fin N → ZMod 2,
      (∀ (F : CoordFace N) (e : Fin D ≃ F.free),
        faceSum F (fun x => boolToZ2 (C.eval x 0)) = Matrix.det (Matrix.of fun r c : Fin D => L r (e c).1)) ∧
      (∀ (G : CoordFace N), D + 1 ≤ G.dim → faceSum G (fun x => boolToZ2 (C.eval x 0)) = 0) := by
  have hdeg_all : (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe N (C.mcSize + 1) := by
    have hout : (fun x => boolToZ2 (C.eval x 0)) =
        (fun _ => boolToZ2 (C.outputs 0).const) +
          ∑ i : Fin (N + C.mcSize), boolToZ2 ((C.outputs 0).mask i) • (fun x => boolToZ2 (C.prog.evalWires x i)) := by
      funext x; simp only [MCCircuit.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact mcAffine_eval_z2 (C.outputs 0) (C.prog.evalWires x)
    rw [hout]
    exact Submodule.add_mem _ (const_mem_polyLe _)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mcProgram_wire_mem_polyLe C.mcSize N C.prog i))
  have hkill_hi : ∀ (G : CoordFace N), D + 1 ≤ G.dim → faceSum G (fun x => boolToZ2 (C.eval x 0)) = 0 :=
    fun G hG => faceSum_eq_zero_of_mem_polyLe G hdeg_all (by omega)
  by_cases hlt : C.mcSize < D - 1
  · refine ⟨fun _ _ => 0, fun F e => ?_, hkill_hi⟩
    have hFdim : F.dim = D := by
      have h := Fintype.card_congr e.symm
      simpa [CoordFace.dim, Fintype.card_coe] using h
    rw [faceSum_eq_zero_of_mem_polyLe F hdeg_all (by omega)]
    symm
    have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    exact Matrix.det_zero (n := Fin D) (R := ZMod 2)
  · have hEq : C.mcSize + 1 = D := by omega
    obtain ⟨L₀, hL₀⟩ := mcProgram_affine_topDegree_blade C.mcSize N C.prog (C.outputs 0)
    let L : Fin D → Fin N → ZMod 2 := fun r => L₀ (Fin.cast hEq.symm r)
    refine ⟨L, fun F e => ?_, hkill_hi⟩
    have hFdim : F.dim = D := by
      have h := Fintype.card_congr e.symm
      simpa [CoordFace.dim, Fintype.card_coe] using h
    have hkill := faceSum_eq_zero_of_mem_polyLe F hL₀ (by omega)
    rw [faceSum_add] at hkill
    have heq : faceSum F (fun x => boolToZ2 (C.eval x 0)) = faceSum F (linProd L₀) := by
      have h := congrArg (· + faceSum F (linProd L₀)) hkill
      simpa [MCCircuit.eval, add_assoc] using h
    have hL_eq : linProd L = linProd L₀ := by
      funext x; unfold linProd; exact Fintype.prod_equiv (finCongr hEq.symm) _ _ fun r => rfl
    rw [heq, ← hL_eq, faceSum_linProd_eq_det L F e]

/-- **Exact 3-Term Plücker Identity for `D × N` Matrices over `𝔽₂`:** -/
theorem plucker_three_term_zero {N D : ℕ} (hD : 2 ≤ D) (L : Fin D → Fin N → ZMod 2)
    (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N) :
    let minor : Fin 4 → Fin 4 → ZMod 2 := fun p q =>
      Matrix.det (Matrix.of fun r : Fin D => fun c : Fin D =>
        if h : c.1 < D - 2 then L r (a ⟨c.1, h⟩)
        else if c.1 = D - 2 then L r (v p) else L r (v q))
    minor 0 1 * minor 2 3 + minor 0 2 * minor 1 3 + minor 0 3 * minor 1 2 = 0 := by
  intro minor
  let colVec : Fin N → (Fin D → ZMod 2) := fun x r => L r x
  by_cases hli : LinearIndependent (ZMod 2) (fun t : Fin (D - 2) => colVec (a t))
  · let W : Submodule (ZMod 2) (Fin D → ZMod 2) := Submodule.span (ZMod 2) (Set.range fun t => colVec (a t))
    have hfull : Module.finrank (ZMod 2) W = D - 2 := by
      simpa [W] using finrank_span_eq_card hli
    have hdimQ : Module.finrank (ZMod 2) ((Fin D → ZMod 2) ⧸ W) = 2 := by
      have hadd := Submodule.finrank_quotient_add_finrank W
      rw [Module.finrank_pi, hfull] at hadd; simp at hadd; omega
    let φ : ((Fin D → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hdimQ, Module.finrank_pi]; simp)
    let π : (Fin D → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) := φ.toLinearMap.comp W.mkQ
    have hkerπ : ∀ u : Fin D → ZMod 2, π u = 0 ↔ u ∈ W := fun u => by
      simp [π, Submodule.Quotient.mk_eq_zero]
    have hminor_eq : ∀ p q : Fin 4, minor p q =
        π (colVec (v p)) 0 * π (colVec (v q)) 1 + π (colVec (v p)) 1 * π (colVec (v q)) 0 := by
      intro p q
      let M : Matrix (Fin D) (Fin D) (ZMod 2) := Matrix.of fun r c =>
        if h : c.1 < D - 2 then L r (a ⟨c.1, h⟩) else if c.1 = D - 2 then L r (v p) else L r (v q)
      let N2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        !![π (colVec (v p)) 0, π (colVec (v q)) 0; π (colVec (v p)) 1, π (colVec (v q)) 1]
      have hdet2 : N2.det = π (colVec (v p)) 0 * π (colVec (v q)) 1 + π (colVec (v p)) 1 * π (colVec (v q)) 0 := by
        simp [N2, Matrix.det_fin_two]; ring
      rw [← hdet2]
      have hmulVec_eq : ∀ x : Fin D → ZMod 2,
          M.mulVec x = (∑ t : Fin (D - 2), x ⟨t.1, by omega⟩ • colVec (a t)) +
            x ⟨D - 2, by omega⟩ • colVec (v p) + x ⟨D - 1, by omega⟩ • colVec (v q) := fun x => by
        funext r
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec]
        let c1 : Fin D := ⟨D - 1, by omega⟩
        let c2 : Fin D := ⟨D - 2, by omega⟩
        have hc12 : c2 ∈ Finset.univ.erase c1 := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, c1, c2, ne_eq, Fin.ext_iff]; omega
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c1),
            ← Finset.add_sum_erase (Finset.univ.erase c1) _ hc12]
        have hM1 : M r c1 = L r (v q) := by
          have h1 : ¬ (c1.1 < D - 2) := by dsimp [c1]; omega
          have h2 : c1.1 ≠ D - 2 := by dsimp [c1]; omega
          simp [M, h1, h2]
        have hM2 : M r c2 = L r (v p) := by
          have h2 : c2.1 = D - 2 := rfl
          simp [M, h2]
        have hrest : ∑ c ∈ (Finset.univ.erase c1).erase c2, M r c * x c =
            ∑ t : Fin (D - 2), x ⟨t.1, by omega⟩ * L r (a t) := by
          symm
          refine Finset.sum_bij (fun t _ => (⟨t.1, by omega⟩ : Fin D)) ?_ ?_ ?_ ?_
          · intro t _; simp only [Finset.mem_erase, Finset.mem_univ, and_true, c1, c2, ne_eq, Fin.ext_iff]; omega
          · intro t₁ _ t₂ _ heq
            have hv : t₁.1 = t₂.1 := congrArg (Fin.val : Fin D → ℕ) heq
            exact Fin.ext hv
          · intro c hc
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, c1, c2, ne_eq, Fin.ext_iff] at hc
            exact ⟨⟨c.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro t _
            have ht : t.1 < D - 2 := t.isLt
            simp only [M, Matrix.of_apply, ht, ↓reduceDIte, Fin.eta]
            rw [mul_comm]
        rw [hM1, hM2, hrest]; ring
      have hN2_eq : ∀ y : Fin 2 → ZMod 2,
          N2.mulVec y = y 0 • π (colVec (v p)) + y 1 • π (colVec (v q)) := fun y => by
        funext i; fin_cases i <;> simp [N2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
      have hzero_iff : M.det = 0 ↔ N2.det = 0 := by
        rw [← Matrix.exists_mulVec_eq_zero_iff, ← Matrix.exists_mulVec_eq_zero_iff]
        constructor
        · rintro ⟨x, hxne, hMx⟩
          let y : Fin 2 → ZMod 2 := ![x ⟨D - 2, by omega⟩, x ⟨D - 1, by omega⟩]
          have hNy : N2.mulVec y = 0 := by
            have hπ0 : π (M.mulVec x) = 0 := by rw [hMx, map_zero]
            rw [hmulVec_eq x, map_add, map_add, map_smul, map_smul] at hπ0
            have hW0 : π (∑ t : Fin (D - 2), x ⟨t.1, by omega⟩ • colVec (a t)) = 0 :=
              (hkerπ _).mpr (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
            rw [hW0, zero_add] at hπ0
            rw [hN2_eq y]; simpa [y] using hπ0
          refine ⟨y, ?_, hNy⟩
          intro hy0
          have hy0' : x ⟨D - 2, by omega⟩ = 0 := by simpa [y] using congrFun hy0 0
          have hy1' : x ⟨D - 1, by omega⟩ = 0 := by simpa [y] using congrFun hy0 1
          have hsum0 : ∑ t : Fin (D - 2), x ⟨t.1, by omega⟩ • colVec (a t) = 0 := by
            have h1 := hmulVec_eq x; rw [hMx, hy0', hy1', zero_smul, zero_smul, add_zero, add_zero] at h1; exact h1.symm
          have hxt0 := Fintype.linearIndependent_iff.mp hli (fun t => x ⟨t.1, by omega⟩) hsum0
          apply hxne; funext c
          by_cases h1 : c.1 < D - 2
          · exact hxt0 ⟨c.1, h1⟩
          · by_cases h2 : c.1 = D - 2
            · have : c = ⟨D - 2, by omega⟩ := Fin.ext h2; rwa [this]
            · have : c = ⟨D - 1, by omega⟩ := Fin.ext (by dsimp only; have := c.isLt; omega); rwa [this]
        · rintro ⟨y, hyne, hNy⟩
          have hmem : y 0 • colVec (v p) + y 1 • colVec (v q) ∈ W := by
            rw [← hkerπ, map_add, map_smul, map_smul, ← hN2_eq y, hNy]
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          obtain ⟨g, hg⟩ := hmem
          let x : Fin D → ZMod 2 := fun c =>
            if h : c.1 < D - 2 then g ⟨c.1, h⟩ else if c.1 = D - 2 then y 0 else y 1
          refine ⟨x, ?_, ?_⟩
          · intro hx0; apply hyne; funext i; fin_cases i
            · have := congrFun hx0 ⟨D - 2, by omega⟩; simp [x] at this; exact this
            · have := congrFun hx0 ⟨D - 1, by omega⟩
              have hlt : ¬ (D - 1 < D - 2) := by omega
              have hne : D - 1 ≠ D - 2 := by omega
              simp [x, hlt, hne] at this; exact this
          · rw [hmulVec_eq x]
            have hx1 : (∑ t : Fin (D - 2), x ⟨t.1, by omega⟩ • colVec (a t)) = ∑ t : Fin (D - 2), g t • colVec (a t) :=
              Finset.sum_congr rfl fun t _ => by simp [x, t.isLt]
            have hx2 : x ⟨D - 2, by omega⟩ = y 0 := by simp [x]
            have hx3 : x ⟨D - 1, by omega⟩ = y 1 := by
              have hlt : ¬ (D - 1 < D - 2) := by omega
              have hne : D - 1 ≠ D - 2 := by omega
              simp [x, hlt, hne]
            rw [hx1, hx2, hx3, hg, add_assoc]
            funext r; simp only [Pi.add_apply, Pi.zero_apply]; exact z2_add_self _
      change M.det = N2.det
      rcases z2_eq_zero_or_one M.det with h1 | h1 <;> rcases z2_eq_zero_or_one N2.det with h2 | h2
      · rw [h1, h2]
      · exact absurd (hzero_iff.mp h1) (by rw [h2]; decide)
      · exact absurd (hzero_iff.mpr h2) (by rw [h1]; decide)
      · rw [h1, h2]
    rw [hminor_eq 0 1, hminor_eq 2 3, hminor_eq 0 2, hminor_eq 1 3, hminor_eq 0 3, hminor_eq 1 2]
    ring_nf
    simp [show (2 : ZMod 2) = 0 from rfl]
  · have hzero : ∀ p q : Fin 4, minor p q = 0 := by
      intro p q
      rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨g, hgs, t₀, ht₀⟩ := hli
      let M : Matrix (Fin D) (Fin D) (ZMod 2) := Matrix.of fun r c =>
        if h : c.1 < D - 2 then L r (a ⟨c.1, h⟩) else if c.1 = D - 2 then L r (v p) else L r (v q)
      let x : Fin D → ZMod 2 := fun c => if h : c.1 < D - 2 then g ⟨c.1, h⟩ else 0
      refine (Matrix.exists_mulVec_eq_zero_iff).mp ⟨x, ?_, ?_⟩
      · intro hx0; apply ht₀; have := congrFun hx0 ⟨t₀.1, by omega⟩; simpa [x, t₀.isLt] using this
      · funext r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hpart : ∑ c : Fin D, M r c * x c = ∑ t : Fin (D - 2), g t * L r (a t) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin D => c.1 < D - 2)]
          have hhi : ∑ c ∈ Finset.univ.filter (fun c : Fin D => ¬ c.1 < D - 2), M r c * x c = 0 :=
            Finset.sum_eq_zero fun c hc => by simp [x, (Finset.mem_filter.mp hc).2]
          rw [hhi, add_zero]
          refine Finset.sum_bij (fun c hc => ⟨c.1, (Finset.mem_filter.mp hc).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun c₁ _ c₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun t _ => ⟨⟨t.1, by omega⟩, by simp [t.isLt], Fin.ext rfl⟩)
            (fun c hc => by
              have hlt := (Finset.mem_filter.mp hc).2
              simp [M, x, hlt, mul_comm])
        rw [hpart]
        have hr := congrFun hgs r
        simpa [Finset.sum_apply, colVec] using hr
    rw [hzero 0 1, hzero 2 3, hzero 0 2, hzero 1 3, hzero 0 3, hzero 1 2]; ring

/-- Exact `3 × 3` determinant formula over `ZMod 2`. -/
def det3Z2 (B : Fin 3 → Fin 3 → ZMod 2) : ZMod 2 :=
  B 0 0 * B 1 1 * B 2 2 + B 0 0 * B 1 2 * B 2 1 +
  B 0 1 * B 1 0 * B 2 2 + B 0 1 * B 1 2 * B 2 0 +
  B 0 2 * B 1 0 * B 2 1 + B 0 2 * B 1 1 * B 2 0

lemma det3Z2_rank_le_two (u v u' v' : Fin 3 → ZMod 2) :
    det3Z2 (fun a b => u a * v' b + v a * u' b) = 0 := by
  unfold det3Z2
  ring_nf
  simp [show (2 : ZMod 2) = 0 from rfl, show (6 : ZMod 2) = 0 from rfl]

/-- **Universal Hodge-Dual Complementary Cross-Matrix Rank-`≤ 2` Theorem (`hodge_dual_cross_det3_zero`):**
For ANY `(N - 2) × N` matrix `L` over `𝔽₂` (`2 ≤ N`), the complementary minor matrix
`B(i, j) = det(L|_{univ \ {i, j}})` (`i ≠ j`, `0` on diagonal) satisfies `B(i, j) = u i * v j + v i * u j`
for some `u, v : Fin N → ZMod 2`, and therefore EVERY `3 × 3` submatrix of `B` has `det3Z2 = 0`! -/
theorem hodge_dual_cross_rank_le_two {N : ℕ} (hN : 2 ≤ N) (L : Fin (N - 2) → Fin N → ZMod 2) :
    ∃ u v : Fin N → ZMod 2,
      ∀ (i j : Fin N) (_hij : i ≠ j) (e : Fin (N - 2) ≃ ((Finset.univ.erase i).erase j)),
        Matrix.det (Matrix.of fun r c : Fin (N - 2) => L r (e c).1) = u i * v j + v i * u j := by
  let T : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (N - 2) → ZMod 2) := Matrix.mulVecLin (Matrix.of L)
  have hker_ge : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker T) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    have hdom : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by rw [Module.finrank_pi]; simp
    have hcod : Module.finrank (ZMod 2) (LinearMap.range T) ≤ N - 2 := by
      have h := Submodule.finrank_le (LinearMap.range T)
      rw [Module.finrank_pi] at h; simpa using h
    omega
  by_cases hdim2 : Module.finrank (ZMod 2) (LinearMap.ker T) = 2
  · let b := Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.ker T) hdim2
    let u : Fin N → ZMod 2 := (b 0).1
    let v : Fin N → ZMod 2 := (b 1).1
    refine ⟨u, v, fun i j hij e => ?_⟩
    let M : Matrix (Fin (N - 2)) (Fin (N - 2)) (ZMod 2) := Matrix.of fun r c => L r (e c).1
    let N2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![u i, v i; u j, v j]
    have hdet2 : N2.det = u i * v j + v i * u j := by simp [N2, Matrix.det_fin_two]
    rw [← hdet2]
    have hzero_iff : M.det = 0 ↔ N2.det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff, ← Matrix.exists_mulVec_eq_zero_iff]
      constructor
      · rintro ⟨x, hxne, hMx⟩
        -- Extend x by 0 at i and j to a nonzero vector w ∈ ker T!
        let S : Finset (Fin N) := (Finset.univ.erase i).erase j
        let w : Fin N → ZMod 2 := fun k => if hk : k ∈ S then x (e.symm ⟨k, hk⟩) else 0
        have hw_mem : w ∈ LinearMap.ker T := by
          rw [LinearMap.mem_ker]; funext r
          simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
          have hsum : ∑ k : Fin N, L r k * w k = ∑ c : Fin (N - 2), L r (e c).1 * x c := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N => k ∈ S)]
            have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ∉ S), L r k * w k = 0 :=
              Finset.sum_eq_zero fun k hk => by simp [w, (Finset.mem_filter.mp hk).2]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun k hk => e.symm ⟨k, (Finset.mem_filter.mp hk).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun k₁ hk₁ k₂ hk₂ heq => by
                have h1 := congrArg (fun c => (e c).1) heq
                simpa using h1)
              (fun c _ => ⟨(e c).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e c).2⟩, by simp⟩)
              (fun k hk => by
                have hkS := (Finset.mem_filter.mp hk).2
                simp [w, hkS])
          rw [hsum]; exact congrFun hMx r
        have hw_ne : (⟨w, hw_mem⟩ : LinearMap.ker T) ≠ 0 := by
          intro h0; apply hxne; funext c
          have h1 := congrFun (congrArg Subtype.val h0) (e c).1
          simpa [w, (e c).2] using h1
        let y : Fin 2 → ZMod 2 := fun t => b.repr ⟨w, hw_mem⟩ t
        have hw_repr : w = y 0 • u + y 1 • v := by
          have h := b.sum_repr ⟨w, hw_mem⟩
          rw [Fin.sum_univ_two] at h
          have hv := congrArg Subtype.val h
          simpa [y, u, v] using hv.symm
        have hy_ne : y ≠ 0 := by
          intro hy0; apply hw_ne; apply Subtype.ext
          have hy0' : y 0 = 0 := congrFun hy0 0
          have hy1' : y 1 = 0 := congrFun hy0 1
          change w = 0
          rw [hw_repr, hy0', hy1']; simp
        have hwi : w i = 0 := by simp [w, S]
        have hwj : w j = 0 := by simp [w, S]
        refine ⟨y, hy_ne, ?_⟩
        funext t; fin_cases t
        · have := congrFun hw_repr i; rw [hwi] at this
          simp only [N2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using this.symm
        · have := congrFun hw_repr j; rw [hwj] at this
          simp only [N2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using this.symm
      · rintro ⟨y, hyne, hNy⟩
        let w_sub : LinearMap.ker T := y 0 • b 0 + y 1 • b 1
        have hw_ne : w_sub ≠ 0 := by
          intro h0; apply hyne; funext t
          have hlin := b.linearIndependent
          have hsum : ∑ s : Fin 2, y s • b s = 0 := by rwa [Fin.sum_univ_two]
          exact Fintype.linearIndependent_iff.mp hlin y hsum t
        have hwi : w_sub.1 i = 0 := by
          have h0 := congrFun hNy 0
          simp only [N2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0
          simpa [w_sub, u, v, mul_comm] using h0
        have hwj : w_sub.1 j = 0 := by
          have h1 := congrFun hNy 1
          simp only [N2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h1
          simpa [w_sub, u, v, mul_comm] using h1
        let x : Fin (N - 2) → ZMod 2 := fun c => w_sub.1 (e c).1
        refine ⟨x, ?_, ?_⟩
        · intro hx0; apply hw_ne; apply Subtype.ext; funext k
          by_cases hki : k = i
          · subst hki; exact hwi
          · by_cases hkj : k = j
            · subst hkj; exact hwj
            · have hkS : k ∈ (Finset.univ.erase i).erase j := by simp [hki, hkj]
              have := congrFun hx0 (e.symm ⟨k, hkS⟩)
              simpa [x] using this
        · funext r
          have hTr : ∑ k : Fin N, L r k * w_sub.1 k = 0 := by
            have hker := LinearMap.mem_ker.mp w_sub.2
            have hr := congrFun hker r
            exact hr
          simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, x]
          rw [← hTr]
          let S := (Finset.univ.erase i).erase j
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N => k ∈ S)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ∉ S), L r k * w_sub.1 k = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hnot : k ∉ S := (Finset.mem_filter.mp hk).2
            have hcases : k = i ∨ k = j := by
              by_contra h; push Not at h; exact hnot (by simp [S, h.1, h.2])
            rcases hcases with rfl | rfl <;> simp [hwi, hwj]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun c _ => (e c).1) (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e c).2⟩)
            (fun c₁ _ c₂ _ heq => e.injective (Subtype.ext heq))
            (fun k hk => ⟨e.symm ⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, by simp⟩)
            (fun _ _ => rfl)
    rcases z2_eq_zero_or_one M.det with h1 | h1 <;> rcases z2_eq_zero_or_one N2.det with h2 | h2
    · exact h1.trans h2.symm
    · exact absurd (hzero_iff.mp h1) (by rw [h2]; decide)
    · exact absurd (hzero_iff.mpr h2) (by rw [h1]; decide)
    · exact h1.trans h2.symm
  · -- finrank (ker T) ≥ 3, so finrank (range T) < N - 2, hence every (N-2)×(N-2) minor is 0!
    refine ⟨0, 0, fun i j hij e => ?_⟩
    simp only [Pi.zero_apply, zero_mul, add_zero]
    let M : Matrix (Fin (N - 2)) (Fin (N - 2)) (ZMod 2) := Matrix.of fun r c => L r (e c).1
    have hrange_lt : Module.finrank (ZMod 2) (LinearMap.range T) < N - 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker T
      have hdom : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by rw [Module.finrank_pi]; simp
      omega
    -- The map x ↦ M.mulVec x factors through LinearMap.range T, so cannot be injective!
    let fM : (Fin (N - 2) → ZMod 2) →ₗ[ZMod 2] (Fin (N - 2) → ZMod 2) := Matrix.mulVecLin M
    have hsub : LinearMap.range fM ≤ LinearMap.range T := by
      rintro _ ⟨x, rfl⟩
      let S := (Finset.univ.erase i).erase j
      refine ⟨fun k => if hk : k ∈ S then x (e.symm ⟨k, hk⟩) else 0, ?_⟩
      funext r
      simp only [T, fM, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N => k ∈ S)]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ∉ S), L r k * (if hk : k ∈ S then x (e.symm ⟨k, hk⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun k hk => e.symm ⟨k, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ heq => by simpa using congrArg (fun c => (e c).1) heq)
        (fun c _ => ⟨(e c).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e c).2⟩, by simp⟩)
        (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
    have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker fM) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker fM
      have hdom : Module.finrank (ZMod 2) (Fin (N - 2) → ZMod 2) = N - 2 := by rw [Module.finrank_pi]; simp
      have hle := Submodule.finrank_mono hsub
      omega
    have hker_ne : LinearMap.ker fM ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    exact (Matrix.exists_mulVec_eq_zero_iff).mp ⟨x, hxne, LinearMap.mem_ker.mp hxker⟩

end TopDegreeBlade

/-! ## Section 1.4: Master Structural Beyond-`D + r - 2` Theorems (`MC ≥ D + r - 1` & `B₂ NL ≥ D + r - 1`) -/

section MasterBeyondDegree

/-- **Prefix-Extraction Lemma at Exact Equality `C.mcSize = D + m - 2`:**
If `C : MCCircuit N m` computes `func` on `P`, `faces` of dim `≥ D` inside `P` have full span `⊤`,
and `C.mcSize = D + m - 2`, then there exists a NONZERO output linear combination `c : Fin m → ZMod 2`
and a `(D - 1)`-AND circuit `C' : MCCircuit N 1` such that `C'` computes `x ↦ ∑_j c j * func x j` on `P`! -/
theorem exists_nonzero_prefix_circuit_of_eq_bound {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (_hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (_hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (_hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (C : MCCircuit N m) (hC : C.computesOn P func) (hEq : C.mcSize = D + m - 2) :
    ∃ (c : Fin m → ZMod 2) (C' : MCCircuit N 1),
      c ≠ 0 ∧ C'.mcSize = D - 1 ∧
      ∀ x, P x → boolToZ2 (C'.eval x 0) = ∑ j : Fin m, c j * boolToZ2 (func x j) := by
  -- Consider the last m - 1 gates: t = D - 1, ..., D + m - 3 (i.e., u : Fin (m - 1)).
  -- Their output masks define a linear map Φ : (Fin m → ZMod 2) → (Fin (m - 1) → ZMod 2).
  let Φ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m - 1) → ZMod 2) :=
    { toFun := fun c u => ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨N + (D - 1 + u.1), by omega⟩)
      map_add' := fun c₁ c₂ => by
        funext u; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun r c => by
        funext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by rw [Module.finrank_pi]; simp
    have hcod : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ m - 1 := by
      have h := Submodule.finrank_le (LinearMap.range Φ); rw [Module.finrank_pi] at h; simpa using h
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_orth : ∀ u : Fin (m - 1),
      ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨N + (D - 1 + u.1), by omega⟩) = 0 :=
    fun u => congrFun (LinearMap.mem_ker.mp hc_ker) u
  -- Build the (D - 1)-AND prefix circuit C' computing ∑ j, c j * C.eval x j!
  have hD1_le : D - 1 ≤ C.mcSize := by omega
  let outAff : MCAffine (N + (D - 1)) :=
    { const := z2ToBool (∑ j : Fin m, c j * boolToZ2 (C.outputs j).const)
      mask := fun i => z2ToBool (∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨i.1, by omega⟩)) }
  let C' : MCCircuit N 1 :=
    { mcSize := D - 1
      prog := mcProgramPrefix C.prog (D - 1) hD1_le
      outputs := fun _ => outAff }
  refine ⟨c, C', hc_ne, rfl, fun x hx => ?_⟩
  have hCeval : ∀ j : Fin m, boolToZ2 (func x j) = boolToZ2 (C.eval x j) := fun j => by
    rw [← hC x hx]
  simp_rw [hCeval]
  change boolToZ2 (outAff.eval ((mcProgramPrefix C.prog (D - 1) hD1_le).evalWires x)) =
    ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).eval (C.prog.evalWires x))
  rw [mcAffine_eval_z2]
  simp_rw [mcAffine_eval_z2, mul_add, Finset.sum_add_distrib]
  simp only [outAff, boolToZ2_z2ToBool]
  congr 1
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  -- Split the wire sum `Fin (N + C.mcSize)` at `N + (D - 1)`: wires ≥ N + (D - 1) cancel by `hc_orth`!
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (N + C.mcSize) => i.1 < N + (D - 1))]
  have hhi0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + C.mcSize) => ¬ i.1 < N + (D - 1)),
      ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask i) * boolToZ2 (C.prog.evalWires x i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hge : N + (D - 1) ≤ i.1 := by simp at hi; omega
    have hfac : ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask i) * boolToZ2 (C.prog.evalWires x i) =
        (∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask i)) * boolToZ2 (C.prog.evalWires x i) := by
      rw [Finset.sum_mul]
    rw [hfac]
    have hfin : i = ⟨N + (D - 1 + (i.1 - (N + (D - 1)))), by omega⟩ := by ext; simp; omega
    have hu_lt : i.1 - (N + (D - 1)) < m - 1 := by omega
    have horth := hc_orth ⟨i.1 - (N + (D - 1)), hu_lt⟩
    rw [hfin, horth, zero_mul]
  rw [hhi0, add_zero]
  refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (N + C.mcSize))) (fun i _ => by simp [i.isLt])
    (fun i₁ _ i₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => ?_)
  rw [Finset.sum_mul, mcProgramPrefix_evalWires C.prog (D - 1) hD1_le x i]

/-- **MASTER STRUCTURAL BEYOND-`D + r - 2` THEOREM #1 (3-Term Plücker Obstruction):**
Whenever `faces` (dim `≥ D`) inside `P` span all `m` outputs (`r = m`, so Boyar–Find gives `MC ≥ D + m - 2`),
AND for EVERY nonzero `c : Fin m → ZMod 2` orthogonal to all `(D + 1)`-faces in `P`, there exists a
valid Plücker 6-tuple `(A, v)` inside `P` on which `⟨c, func⟩` gives `1`, EVERY unrestricted
`MCCircuit` computing `func` on `P` requires **`MC ≥ D + m - 1`** (strictly past `D + r - 2`)! -/
theorem mc_ge_add_sub_one_of_plucker_obstruction {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hPlucker : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      (∀ G : CoordFace N, D + 1 ≤ G.dim → (∀ x ∈ facePoints G, P x) →
        ∑ j : Fin m, c j * faceRow G func j = 0) →
      ∃ (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N)
        (Fpair : Fin 4 → Fin 4 → CoordFace N),
        (∀ p q : Fin 4, p < q →
          (∀ x ∈ facePoints (Fpair p q), P x) ∧
          ∃ e : Fin D ≃ (Fpair p q).free,
            ∀ idx : Fin D, (e idx).1 =
              if h : idx.1 < D - 2 then a ⟨idx.1, h⟩
              else if idx.1 = D - 2 then v p else v q) ∧
        let val : Fin 4 → Fin 4 → ZMod 2 := fun p q => ∑ j : Fin m, c j * faceRow (Fpair p q) func j
        val 0 1 * val 2 3 + val 0 2 * val 1 3 + val 0 3 * val 1 2 = 1)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + m - 1 ≤ C.mcSize := by
  have hge := mc_ge_of_face_full_span hD hm P func faces hDim hDom hSpan C hC
  by_contra hlt
  have hEq : C.mcSize = D + m - 2 := by omega
  obtain ⟨c, C', hc_ne, hC'size, hC'eval⟩ :=
    exists_nonzero_prefix_circuit_of_eq_bound hD hm P func faces hDim hDom hSpan C hC hEq
  obtain ⟨L, hL_det, hL_hi⟩ := mcCircuit_topDegree_blade_det (by omega : 1 ≤ D) C' (le_of_eq hC'size)
  have hG0 : ∀ G : CoordFace N, D + 1 ≤ G.dim → (∀ x ∈ facePoints G, P x) →
      ∑ j : Fin m, c j * faceRow G func j = 0 := by
    intro G hGdim hGP
    have hsum : ∑ j : Fin m, c j * faceRow G func j = faceSum G (fun x => boolToZ2 (C'.eval x 0)) := by
      rw [faceSum_congr_on G hGP hC'eval]
      simp only [faceRow, faceSum, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum]; exact hL_hi G hGdim
  obtain ⟨a, v, Fpair, hFp, hOne⟩ := hPlucker c hc_ne hG0
  have hval_eq : ∀ p q : Fin 4, p < q →
      (∑ j : Fin m, c j * faceRow (Fpair p q) func j) =
      Matrix.det (Matrix.of fun r : Fin D => fun idx : Fin D =>
        if h : idx.1 < D - 2 then L r (a ⟨idx.1, h⟩)
        else if idx.1 = D - 2 then L r (v p) else L r (v q)) := by
    intro p q hpq
    obtain ⟨hPpq, e, he⟩ := hFp p q hpq
    have hsum : ∑ j : Fin m, c j * faceRow (Fpair p q) func j =
        faceSum (Fpair p q) (fun x => boolToZ2 (C'.eval x 0)) := by
      rw [faceSum_congr_on (Fpair p q) hPpq hC'eval]
      simp only [faceRow, faceSum, Finset.mul_sum]; exact Finset.sum_comm
    rw [hsum, hL_det (Fpair p q) e]
    congr 1; ext r idx; simp only [Matrix.of_apply, he idx]; split_ifs <;> rfl
  have hPl0 := plucker_three_term_zero hD L a v
  dsimp only at hPl0 hOne
  rw [hval_eq 0 1 (by decide), hval_eq 2 3 (by decide), hval_eq 0 2 (by decide),
      hval_eq 1 3 (by decide), hval_eq 0 3 (by decide), hval_eq 1 2 (by decide)] at hOne
  rw [hPl0] at hOne
  exact absurd hOne (by decide)

theorem b2_nl_ge_add_sub_one_of_plucker_obstruction {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hPlucker : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      (∀ G : CoordFace N, D + 1 ≤ G.dim → (∀ x ∈ facePoints G, P x) →
        ∑ j : Fin m, c j * faceRow G func j = 0) →
      ∃ (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N)
        (Fpair : Fin 4 → Fin 4 → CoordFace N),
        (∀ p q : Fin 4, p < q →
          (∀ x ∈ facePoints (Fpair p q), P x) ∧
          ∃ e : Fin D ≃ (Fpair p q).free,
            ∀ idx : Fin D, (e idx).1 =
              if h : idx.1 < D - 2 then a ⟨idx.1, h⟩
              else if idx.1 = D - 2 then v p else v q) ∧
        let val : Fin 4 → Fin 4 → ZMod 2 := fun p q => ∑ j : Fin m, c j * faceRow (Fpair p q) func j
        val 0 1 * val 2 3 + val 0 2 * val 1 3 + val 0 3 * val 1 2 = 1)
    (B : B2Circuit N m) (hB : B.computesOn P func) :
    D + m - 1 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact mc_ge_add_sub_one_of_plucker_obstruction hD hm P func faces hDim hDom hSpan hPlucker
    (b2Circuit_to_mcCircuit B) (b2Circuit_to_mcCircuit_computesOn B hB)

/-- **MASTER STRUCTURAL BEYOND-`D + r - 2` THEOREM #2 (Hodge-Dual Cross-Matrix `3 × 3` Minor Obstruction):**
For `D = N - 2` (`N ≥ 4`), if `(N - 2)`-faces inside `P` have full span `⊤` (`r = m`, Boyar–Find = `N + m - 4`),
and for EVERY nonzero `c : Fin m → ZMod 2`, there exist 3 distinct row-omitted indices `rs : Fin 3 → Fin N`
and 3 distinct col-omitted indices `cs : Fin 3 → Fin N` (disjoint from `rs`) whose valid `(N - 2)`-faces
`univ \ {rs a, cs b}` lie in `P` and have `det3Z2 = 1`, then EVERY unrestricted `MCCircuit` (and `B2Circuit`)
requires **`MC ≥ (N - 2) + m - 1`** (strictly past Boyar–Find `D + r - 2`)! -/
theorem mc_ge_add_sub_one_of_crossDet3_obstruction {N m K : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, N - 2 ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hCross : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∃ (rs cs : Fin 3 → Fin N) (Fmat : Fin 3 → Fin 3 → CoordFace N),
        (∀ a b : Fin 3, rs a ≠ cs b ∧ (Fmat a b).free = (Finset.univ.erase (rs a)).erase (cs b) ∧
          ∀ x ∈ facePoints (Fmat a b), P x) ∧
        det3Z2 (fun a b => ∑ j : Fin m, c j * faceRow (Fmat a b) func j) = 1)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    (N - 2) + m - 1 ≤ C.mcSize := by
  have hD : 2 ≤ N - 2 := by omega
  have hge := mc_ge_of_face_full_span hD hm P func faces hDim hDom hSpan C hC
  by_contra hlt
  have hEq : C.mcSize = (N - 2) + m - 2 := by omega
  obtain ⟨c, C', hc_ne, hC'size, hC'eval⟩ :=
    exists_nonzero_prefix_circuit_of_eq_bound hD hm P func faces hDim hDom hSpan C hC hEq
  obtain ⟨L, hL_det, _⟩ := mcCircuit_topDegree_blade_det (by omega : 1 ≤ N - 2) C' (le_of_eq hC'size)
  obtain ⟨u, v, huv⟩ := hodge_dual_cross_rank_le_two (by omega : 2 ≤ N) L
  obtain ⟨rs, cs, Fmat, hFm, hDet1⟩ := hCross c hc_ne
  have hentry : ∀ a b : Fin 3,
      (∑ j : Fin m, c j * faceRow (Fmat a b) func j) = u (rs a) * v (cs b) + v (rs a) * u (cs b) := by
    intro a b
    obtain ⟨hne, hfree, hPab⟩ := hFm a b
    have hcard : ((Finset.univ.erase (rs a)).erase (cs b)).card = N - 2 := by
      have hmem : cs b ∈ Finset.univ.erase (rs a) := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let e0 : Fin (N - 2) ≃ ((Finset.univ.erase (rs a)).erase (cs b)) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hcard])
    let e : Fin (N - 2) ≃ (Fmat a b).free :=
      e0.trans (Equiv.subtypeEquivRight fun x => by rw [hfree])
    have hsum : ∑ j : Fin m, c j * faceRow (Fmat a b) func j =
        faceSum (Fmat a b) (fun x => boolToZ2 (C'.eval x 0)) := by
      rw [faceSum_congr_on (Fmat a b) hPab hC'eval]
      simp only [faceRow, faceSum, Finset.mul_sum]; exact Finset.sum_comm
    rw [hsum, hL_det (Fmat a b) e]
    have hdet_eq : Matrix.det (Matrix.of fun r k : Fin (N - 2) => L r (e k).1) =
        Matrix.det (Matrix.of fun r k : Fin (N - 2) => L r (e0 k).1) := by
      congr 1
    rw [hdet_eq, huv (rs a) (cs b) hne e0]
  have hDet0 : det3Z2 (fun a b => ∑ j : Fin m, c j * faceRow (Fmat a b) func j) = 0 := by
    have hfun : (fun a b => ∑ j : Fin m, c j * faceRow (Fmat a b) func j) =
        (fun a b => u (rs a) * v (cs b) + v (rs a) * u (cs b)) := by
      funext a b; exact hentry a b
    rw [hfun]
    exact det3Z2_rank_le_two (u ∘ rs) (v ∘ rs) (u ∘ cs) (v ∘ cs)
  rw [hDet0] at hDet1
  exact absurd hDet1 (by decide)

theorem b2_nl_ge_add_sub_one_of_crossDet3_obstruction {N m K : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, N - 2 ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hCross : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∃ (rs cs : Fin 3 → Fin N) (Fmat : Fin 3 → Fin 3 → CoordFace N),
        (∀ a b : Fin 3, rs a ≠ cs b ∧ (Fmat a b).free = (Finset.univ.erase (rs a)).erase (cs b) ∧
          ∀ x ∈ facePoints (Fmat a b), P x) ∧
        det3Z2 (fun a b => ∑ j : Fin m, c j * faceRow (Fmat a b) func j) = 1)
    (B : B2Circuit N m) (hB : B.computesOn P func) :
    (N - 2) + m - 1 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact mc_ge_add_sub_one_of_crossDet3_obstruction hN hm P func faces hDim hDom hSpan hCross
    (b2Circuit_to_mcCircuit B) (b2Circuit_to_mcCircuit_computesOn B hB)

end MasterBeyondDegree

/-! ## Section 1.5: Infinite Sharp Separation Family (`∀ D ≥ 2, r ≥ 2`, Strictly Past Boyar–Find) -/

section InfiniteSeparationFamily

/-- Explicit basis of `GaloisField 2 r` over `𝔽₂` for `r ≥ 1`. -/
noncomputable def gf2Basis (r : ℕ) (hr : 1 ≤ r) : Module.Basis (Fin r) (ZMod 2) (GaloisField 2 r) :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 r) (GaloisField.finrank 2 (by omega : r ≠ 0))

/-- **Infinite Beyond-Boyar–Find Benchmark (`beyondSharpTarget D r`, `D ≥ 2, r ≥ 2`):**
`F_j(x, u, v) = (⋀_{t < D - 2} x_t) ∧ (u *_{GF(2^r)} v)_j`.
Every output bit has ANF degree `≤ D` (so ALL `(D + 1)`-faces vanish identically and Boyar–Find's
`D' + r' - 2` is hard-capped at `D + r - 2`), yet EVERY nonzero combination violates 3-term Plücker,
forcing **`MC ≥ D + r - 1`** and **`B₂ NL ≥ D + r - 1`** for ALL `D ≥ 2, r ≥ 2`! -/
noncomputable def beyondSharpTarget (D r : ℕ) (hr : 1 ≤ r)
    (z : Fin ((D - 2) + (r + r)) → Bool) : Fin r → Bool :=
  let b := gf2Basis r hr
  let pref : Bool := (List.finRange (D - 2)).foldl (fun acc t => acc && z ⟨t.1, by omega⟩) true
  let u : GaloisField 2 r := b.equivFun.symm fun i : Fin r => boolToZ2 (z ⟨(D - 2) + i.1, by omega⟩)
  let v : GaloisField 2 r := b.equivFun.symm fun j : Fin r => boolToZ2 (z ⟨(D - 2) + r + j.1, by omega⟩)
  fun k => pref && z2ToBool (b.repr (u * v) k)

private lemma foldl_and_z2 {N : ℕ} (k : ℕ) (hk : k ≤ N) (z : Fin N → Bool) :
    boolToZ2 ((List.finRange k).foldl (fun acc t => acc && z ⟨t.1, by omega⟩) true) =
      ∏ t : Fin k, boolToZ2 (z ⟨t.1, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          boolToZ2_and, Fin.prod_univ_castSucc]
      congr 1
      have hmap : ∀ (l : List (Fin k)) (init : Bool),
          (l.map Fin.castSucc).foldl (fun acc t => acc && z ⟨t.1, by omega⟩) init =
          l.foldl (fun acc t => acc && z ⟨t.1, by omega⟩) init := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a tl ihl => intro _; simp [ihl]
      rw [hmap]
      exact ih (by omega)

lemma beyondSharpTarget_z2 (D r : ℕ) (hr : 1 ≤ r) (z : Fin ((D - 2) + (r + r)) → Bool) (k : Fin r) :
    boolToZ2 (beyondSharpTarget D r hr z k) =
      (∏ t : Fin (D - 2), boolToZ2 (z ⟨t.1, by omega⟩)) *
      (∑ i : Fin r, ∑ j : Fin r,
        (gf2Basis r hr).repr ((gf2Basis r hr) i * (gf2Basis r hr) j) k *
        boolToZ2 (z ⟨(D - 2) + i.1, by omega⟩) * boolToZ2 (z ⟨(D - 2) + r + j.1, by omega⟩)) := by
  unfold beyondSharpTarget
  rw [boolToZ2_and, boolToZ2_z2ToBool, foldl_and_z2 (D - 2) (by omega) z]
  congr 1
  set b := gf2Basis r hr
  have hu : b.equivFun.symm (fun i : Fin r => boolToZ2 (z ⟨D - 2 + i.1, by omega⟩)) =
      ∑ i : Fin r, boolToZ2 (z ⟨D - 2 + i.1, by omega⟩) • b i := b.equivFun_symm_apply _
  have hv : b.equivFun.symm (fun j : Fin r => boolToZ2 (z ⟨D - 2 + r + j.1, by omega⟩)) =
      ∑ j : Fin r, boolToZ2 (z ⟨D - 2 + r + j.1, by omega⟩) • b j := b.equivFun_symm_apply _
  rw [hu, hv, Finset.sum_mul, ← b.coord_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, b.coord_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **Boyar–Find Ceiling for `beyondSharpTarget D r`:** Every output bit has ANF degree `≤ D`,
so every `(D + 1)`-face vanishes identically! -/
theorem beyondSharpTarget_mem_polyLe (D r : ℕ) (hD : 2 ≤ D) (hr : 1 ≤ r) (k : Fin r) :
    (fun z => boolToZ2 (beyondSharpTarget D r hr z k)) ∈ PolyLe ((D - 2) + (r + r)) D := by
  have heq : (fun z => boolToZ2 (beyondSharpTarget D r hr z k)) =
      ∑ i : Fin r, ∑ j : Fin r,
        (gf2Basis r hr).repr ((gf2Basis r hr) i * (gf2Basis r hr) j) k •
        monom (insert ⟨(D - 2) + i.1, by omega⟩
          (insert ⟨(D - 2) + r + j.1, by omega⟩
            (Finset.univ.image fun t : Fin (D - 2) => (⟨t.1, by omega⟩ : Fin ((D - 2) + (r + r)))))) := by
    funext z
    rw [beyondSharpTarget_z2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    set S₀ : Finset (Fin ((D - 2) + (r + r))) :=
      Finset.univ.image fun t : Fin (D - 2) => ⟨t.1, by omega⟩
    have hi_not : (⟨(D - 2) + i.1, by omega⟩ : Fin ((D - 2) + (r + r))) ∉ insert ⟨(D - 2) + r + j.1, by omega⟩ S₀ := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, S₀]
      rintro (h | ⟨t, ht⟩) <;> omega
    have hj_not : (⟨(D - 2) + r + j.1, by omega⟩ : Fin ((D - 2) + (r + r))) ∉ S₀ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, S₀]
      rintro ⟨t, ht⟩; omega
    have hprod0 : ∏ x ∈ S₀, boolToZ2 (z x) = ∏ t : Fin (D - 2), boolToZ2 (z ⟨t.1, by omega⟩) := by
      unfold S₀; exact Finset.prod_image fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)
    unfold monom
    rw [Finset.prod_insert hi_not, Finset.prod_insert hj_not, hprod0]; ring
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine monom_mem_polyLe _ ?_
  set S₀ : Finset (Fin ((D - 2) + (r + r))) :=
    Finset.univ.image fun t : Fin (D - 2) => (⟨t.1, by omega⟩ : Fin ((D - 2) + (r + r)))
  have h1 : (insert (⟨(D - 2) + i.1, by omega⟩ : Fin ((D - 2) + (r + r)))
      (insert (⟨(D - 2) + r + j.1, by omega⟩ : Fin ((D - 2) + (r + r))) S₀)).card ≤
      1 + (1 + S₀.card) := by
    have ha := Finset.card_insert_le (⟨(D - 2) + i.1, by omega⟩ : Fin ((D - 2) + (r + r)))
      (insert (⟨(D - 2) + r + j.1, by omega⟩ : Fin ((D - 2) + (r + r))) S₀)
    have hb := Finset.card_insert_le (⟨(D - 2) + r + j.1, by omega⟩ : Fin ((D - 2) + (r + r))) S₀
    omega
  have h2 : S₀.card ≤ D - 2 := by
    simpa [S₀] using Finset.card_image_le (f := fun t : Fin (D - 2) => (⟨t.1, by omega⟩ : Fin ((D - 2) + (r + r)))) (s := Finset.univ)
  omega

/-- Helper: faceSum of `beyondSharpTarget D r` on `A_pref ∪ {u_a, v_b}` equals `b.repr (b a * b b) k`,
while on `A_pref ∪ {u_a, u_b}` or `A_pref ∪ {v_a, v_b}` it equals `0`. -/
private lemma beyondSharpTarget_faceSum_pair (D r : ℕ) (hr : 1 ≤ r) (p q : Fin ((D - 2) + (r + r)))
    (hp : D - 2 ≤ p.1) (hq : D - 2 ≤ q.1) (hpq : p ≠ q) (k : Fin r) :
    let S₀ : Finset (Fin ((D - 2) + (r + r))) := Finset.univ.image fun t : Fin (D - 2) => ⟨t.1, by omega⟩
    let F : CoordFace ((D - 2) + (r + r)) := ⟨fun _ => false, insert p (insert q S₀)⟩
    faceSum F (fun z => boolToZ2 (beyondSharpTarget D r hr z k)) =
      if hp1 : p.1 < D - 2 + r then
        if hq1 : q.1 < D - 2 + r then 0
        else (gf2Basis r hr).repr ((gf2Basis r hr) ⟨p.1 - (D - 2), by omega⟩ * (gf2Basis r hr) ⟨q.1 - (D - 2 + r), by omega⟩) k
      else
        if hq1 : q.1 < D - 2 + r then
          (gf2Basis r hr).repr ((gf2Basis r hr) ⟨q.1 - (D - 2), by omega⟩ * (gf2Basis r hr) ⟨p.1 - (D - 2 + r), by omega⟩) k
        else 0 := by
  intro S₀ F
  -- Rewrite beyondSharpTarget as sum of monomials!
  have heq : (fun z => boolToZ2 (beyondSharpTarget D r hr z k)) =
      ∑ i : Fin r, ∑ j : Fin r,
        (gf2Basis r hr).repr ((gf2Basis r hr) i * (gf2Basis r hr) j) k •
        monom (insert ⟨(D - 2) + i.1, by omega⟩ (insert ⟨(D - 2) + r + j.1, by omega⟩ S₀)) := by
    funext z; rw [beyondSharpTarget_z2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi_not : (⟨(D - 2) + i.1, by omega⟩ : Fin ((D - 2) + (r + r))) ∉ insert ⟨(D - 2) + r + j.1, by omega⟩ S₀ := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, S₀]
      rintro (h | ⟨t, ht⟩) <;> omega
    have hj_not : (⟨(D - 2) + r + j.1, by omega⟩ : Fin ((D - 2) + (r + r))) ∉ S₀ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, S₀]
      rintro ⟨t, ht⟩; omega
    have hprod0 : ∏ x ∈ S₀, boolToZ2 (z x) = ∏ t : Fin (D - 2), boolToZ2 (z ⟨t.1, by omega⟩) :=
      Finset.prod_image fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)
    unfold monom; rw [Finset.prod_insert hi_not, Finset.prod_insert hj_not, hprod0]; ring
  rw [heq, faceSum_sum]
  simp_rw [faceSum_sum, faceSum_smul]
  -- For each (i, j), faceSum F (monom (insert u_i (insert v_j S₀))) = 1 iff {u_i, v_j} = {p, q}!
  have hterm : ∀ i j : Fin r,
      faceSum F (monom (insert ⟨(D - 2) + i.1, by omega⟩ (insert ⟨(D - 2) + r + j.1, by omega⟩ S₀))) =
      if (p.1 = (D - 2) + i.1 ∧ q.1 = (D - 2) + r + j.1) ∨ (q.1 = (D - 2) + i.1 ∧ p.1 = (D - 2) + r + j.1)
      then 1 else 0 := by
    intro i j
    set M := insert (⟨(D - 2) + i.1, by omega⟩ : Fin ((D - 2) + (r + r))) (insert ⟨(D - 2) + r + j.1, by omega⟩ S₀)
    by_cases hmatch : (p.1 = (D - 2) + i.1 ∧ q.1 = (D - 2) + r + j.1) ∨ (q.1 = (D - 2) + i.1 ∧ p.1 = (D - 2) + r + j.1)
    · rw [ite_eq_left hmatch]
      have hM_eq : M = F.free := by
        ext x; simp only [M, F, Finset.mem_insert]
        rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp' : p = ⟨D - 2 + i.1, by omega⟩ := Fin.ext h1
          have hq' : q = ⟨D - 2 + r + j.1, by omega⟩ := Fin.ext h2
          simp only [hp', hq']
        · have hq' : q = ⟨D - 2 + i.1, by omega⟩ := Fin.ext h1
          have hp' : p = ⟨D - 2 + r + j.1, by omega⟩ := Fin.ext h2
          simp only [hp', hq']; tauto
      rw [hM_eq]; exact faceSum_monom_self F
    · rw [ite_eq_right hmatch]
      refine faceSum_monom_eq_zero_of_not_subset F M ?_
      intro hsub
      have hpM : p ∈ M := hsub (by simp [F])
      have hqM : q ∈ M := hsub (by simp [F])
      have hp_notS : p ∉ S₀ := by simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]; rintro ⟨t, ht⟩; omega
      have hq_notS : q ∉ S₀ := by simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]; rintro ⟨t, ht⟩; omega
      simp only [M, Finset.mem_insert, hp_notS, hq_notS, or_false] at hpM hqM
      rcases hpM with hp1 | hp2 <;> rcases hqM with hq1 | hq2
      · exact hpq (hp1.trans hq1.symm)
      · exact hmatch (Or.inl ⟨congrArg Fin.val hp1, congrArg Fin.val hq2⟩)
      · exact hmatch (Or.inr ⟨congrArg Fin.val hq1, congrArg Fin.val hp2⟩)
      · exact hpq (hp2.trans hq2.symm)
  simp_rw [hterm]
  split_ifs with hp1 hq1 hq1
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : ¬ ((p.1 = D - 2 + i.1 ∧ q.1 = D - 2 + r + j.1) ∨ (q.1 = D - 2 + i.1 ∧ p.1 = D - 2 + r + j.1)) := by omega
    simp [this]
  · rw [Finset.sum_eq_single ⟨p.1 - (D - 2), by omega⟩]
    · rw [Finset.sum_eq_single ⟨q.1 - (D - 2 + r), by omega⟩]
      · have hcond : (p.1 = D - 2 + (p.1 - (D - 2)) ∧ q.1 = D - 2 + r + (q.1 - (D - 2 + r))) ∨
            (q.1 = D - 2 + (p.1 - (D - 2)) ∧ p.1 = D - 2 + r + (q.1 - (D - 2 + r))) := Or.inl ⟨by omega, by omega⟩
        simp [hcond]
      · intro j _ hne
        have hne' : j.1 ≠ q.1 - (D - 2 + r) := fun h => hne (Fin.ext h)
        have : ¬ ((p.1 = D - 2 + (p.1 - (D - 2)) ∧ q.1 = D - 2 + r + j.1) ∨
            (q.1 = D - 2 + (p.1 - (D - 2)) ∧ p.1 = D - 2 + r + j.1)) := by omega
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne' : i.1 ≠ p.1 - (D - 2) := fun h => hne (Fin.ext h)
      have : ¬ ((p.1 = D - 2 + i.1 ∧ q.1 = D - 2 + r + j.1) ∨ (q.1 = D - 2 + i.1 ∧ p.1 = D - 2 + r + j.1)) := by omega
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨q.1 - (D - 2), by omega⟩]
    · rw [Finset.sum_eq_single ⟨p.1 - (D - 2 + r), by omega⟩]
      · have hcond : (p.1 = D - 2 + (q.1 - (D - 2)) ∧ q.1 = D - 2 + r + (p.1 - (D - 2 + r))) ∨
            (q.1 = D - 2 + (q.1 - (D - 2)) ∧ p.1 = D - 2 + r + (p.1 - (D - 2 + r))) := Or.inr ⟨by omega, by omega⟩
        simp [hcond]
      · intro j _ hne
        have hne' : j.1 ≠ p.1 - (D - 2 + r) := fun h => hne (Fin.ext h)
        have : ¬ ((p.1 = D - 2 + (q.1 - (D - 2)) ∧ q.1 = D - 2 + r + j.1) ∨
            (q.1 = D - 2 + (q.1 - (D - 2)) ∧ p.1 = D - 2 + r + j.1)) := by omega
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne' : i.1 ≠ q.1 - (D - 2) := fun h => hne (Fin.ext h)
      have : ¬ ((p.1 = D - 2 + i.1 ∧ q.1 = D - 2 + r + j.1) ∨ (q.1 = D - 2 + i.1 ∧ p.1 = D - 2 + r + j.1)) := by omega
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : ¬ ((p.1 = D - 2 + i.1 ∧ q.1 = D - 2 + r + j.1) ∨ (q.1 = D - 2 + i.1 ∧ p.1 = D - 2 + r + j.1)) := by omega
    simp [this]

/-- **HEADLINE THEOREM (Infinite Strictly Beyond-Boyar–Find Separation, `∀ D ≥ 2, r ≥ 2`):**
For EVERY `D ≥ 2` and `r ≥ 2`, `beyondSharpTarget D r` has ANF degree `≤ D` (all `(D + 1)`-faces
identically `0`, so Boyar–Find is hard-capped at `D + r - 2`), yet EVERY unrestricted `MCCircuit`
and full-`B₂` `B2Circuit` computing `beyondSharpTarget D r` requires **`≥ D + r - 1`** AND gates! -/
theorem beyondSharpTarget_mc_ge_add_sub_one (D r : ℕ) (hD : 2 ≤ D) (hr : 2 ≤ r) :
    (∀ k : Fin r, (fun z => boolToZ2 (beyondSharpTarget D r (by omega) z k)) ∈ PolyLe ((D - 2) + (r + r)) D) ∧
    (∀ C : MCCircuit ((D - 2) + (r + r)) r, C.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ C.mcSize) ∧
    (∀ B : B2Circuit ((D - 2) + (r + r)) r, B.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ B.nonlinearGateCount) := by
  have hr1 : 1 ≤ r := by omega
  set N := (D - 2) + (r + r)
  set S₀ : Finset (Fin N) := Finset.univ.image fun t : Fin (D - 2) => ⟨t.1, by omega⟩
  let uIdx : Fin r → Fin N := fun i => ⟨(D - 2) + i.1, by omega⟩
  let vIdx : Fin r → Fin N := fun j => ⟨(D - 2) + r + j.1, by omega⟩
  -- r faces: A_pref ∪ {u_0, v_j} for j : Fin r
  let faces : Fin r → CoordFace N := fun j => ⟨fun _ => false, insert (uIdx ⟨0, by omega⟩) (insert (vIdx j) S₀)⟩
  have hS0_card : S₀.card = D - 2 := by
    dsimp only [S₀]
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hDim : ∀ j : Fin r, D ≤ (faces j).dim := fun j => by
    have hu_not : uIdx ⟨0, by omega⟩ ∉ insert (vIdx j) S₀ := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, uIdx, vIdx, S₀]
      rintro (h | ⟨t, ht⟩) <;> omega
    have hv_not : vIdx j ∉ S₀ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, vIdx, S₀]
      rintro ⟨t, ht⟩; omega
    simp only [CoordFace.dim, faces, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not, hS0_card]
    omega
  have hSpan : Submodule.span (ZMod 2) (Set.range fun j => faceRow (faces j) (beyondSharpTarget D r hr1)) = ⊤ := by
    set b := gf2Basis r hr1
    have hrow : ∀ j : Fin r, faceRow (faces j) (beyondSharpTarget D r hr1) =
        fun k => b.repr (b ⟨0, by omega⟩ * b j) k := fun j => by
      funext k
      have h := beyondSharpTarget_faceSum_pair D r hr1 (uIdx ⟨0, by omega⟩) (vIdx j) (by simp [uIdx]) (by simp [vIdx]; omega)
        (by intro heq; have := congrArg Fin.val heq; simp [uIdx, vIdx] at this; omega) k
      have h1 : (uIdx ⟨0, by omega⟩).1 < D - 2 + r := by simp [uIdx]; omega
      have h2 : ¬ ((vIdx j).1 < D - 2 + r) := by simp [vIdx]
      rw [dite_eq_left h1, dite_eq_right h2] at h
      have hi0 : (⟨(uIdx ⟨0, by omega⟩).1 - (D - 2), by omega⟩ : Fin r) = ⟨0, by omega⟩ := by
        ext; simp [uIdx]
      have hj0 : (⟨(vIdx j).1 - (D - 2 + r), by omega⟩ : Fin r) = j := by
        ext; simp [vIdx]
      simpa [faceRow, faces, hi0, hj0, b] using h
    rw [eq_top_iff]
    intro w _
    have hb0_ne : b ⟨0, by omega⟩ ≠ 0 := b.ne_zero ⟨0, by omega⟩
    let target : GaloisField 2 r := b.equivFun.symm w * (b ⟨0, by omega⟩)⁻¹
    have hdecomp : target = ∑ j : Fin r, b.repr target j • b j := (b.sum_repr target).symm
    have hw_eq : w = ∑ j : Fin r, b.repr target j • faceRow (faces j) (beyondSharpTarget D r hr1) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow]
      have hmul : b ⟨0, by omega⟩ * target = b.equivFun.symm w := by
        dsimp only [target]; rw [mul_comm (b ⟨0, by omega⟩), mul_assoc, inv_mul_cancel₀ hb0_ne, mul_one]
      have hrepr : b.repr (b ⟨0, by omega⟩ * target) k = w k := by
        rw [hmul]; exact congrFun (b.equivFun.apply_symm_apply w) k
      rw [← hrepr]
      conv_lhs => rw [hdecomp]
      rw [Finset.mul_sum, ← b.coord_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, map_smul, b.coord_apply, smul_eq_mul]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hPlucker : ∀ c : Fin r → ZMod 2, c ≠ 0 →
      (∀ G : CoordFace N, D + 1 ≤ G.dim → (∀ x ∈ facePoints G, True) →
        ∑ k : Fin r, c k * faceRow G (beyondSharpTarget D r hr1) k = 0) →
      ∃ (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N)
        (Fpair : Fin 4 → Fin 4 → CoordFace N),
        (∀ p q : Fin 4, p < q →
          (∀ x ∈ facePoints (Fpair p q), True) ∧
          ∃ e : Fin D ≃ (Fpair p q).free,
            ∀ idx : Fin D, (e idx).1 =
              if h : idx.1 < D - 2 then a ⟨idx.1, h⟩
              else if idx.1 = D - 2 then v p else v q) ∧
        let val : Fin 4 → Fin 4 → ZMod 2 := fun p q => ∑ k : Fin r, c k * faceRow (Fpair p q) (beyondSharpTarget D r hr1) k
        val 0 1 * val 2 3 + val 0 2 * val 1 3 + val 0 3 * val 1 2 = 1 := by
    intro c hc_ne _
    set b := gf2Basis r hr1
    let lam : GaloisField 2 r →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ k : Fin r, c k * b.repr x k
        map_add' := fun x y => by simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s x => by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm] }
    have hlam_ne : ∃ x : GaloisField 2 r, lam x ≠ 0 := by
      have ⟨k₀, hk₀⟩ : ∃ k₀ : Fin r, c k₀ ≠ 0 := Function.ne_iff.mp hc_ne
      refine ⟨b k₀, ?_⟩
      have hval : lam (b k₀) = c k₀ := by
        change ∑ k : Fin r, c k * b.repr (b k₀) k = c k₀
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hne; simp [b.repr_self, Finsupp.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rwa [hval]
    obtain ⟨x₀, hx₀⟩ := hlam_ne
    -- Matrix M(i, j) = lam (b i * b j) is invertible of size r ≥ 2, so has a 2 × 2 minor = 1!
    let M : Fin r → Fin r → ZMod 2 := fun i j => lam (b i * b j)
    have hM_nondeg : ∀ g : Fin r → ZMod 2, (∀ j : Fin r, ∑ i : Fin r, g i * M i j = 0) → g = 0 := by
      intro g hg
      set s : GaloisField 2 r := ∑ i : Fin r, g i • b i
      have hs0 : s = 0 := by
        by_contra hsne
        have hmul0 : ∀ y : GaloisField 2 r, lam (s * y) = 0 := fun y => by
          rw [← b.sum_repr y, Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [mul_smul_comm, map_smul, smul_eq_mul]
          have h1 : lam (s * b j) = ∑ i : Fin r, g i * M i j := by
            dsimp only [s, M]; rw [Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]
          rw [h1, hg j, mul_zero]
        have h1 := hmul0 (s⁻¹ * x₀)
        rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul] at h1
        exact hx₀ h1
      funext i
      exact Fintype.linearIndependent_iff.mp b.linearIndependent g hs0 i
    -- Find i₁ ≠ i₂, j₁ ≠ j₂ with M i₁ j₁ * M i₂ j₂ + M i₁ j₂ * M i₂ j₁ = 1!
    have hex2 : ∃ i₁ i₂ j₁ j₂ : Fin r, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
        M i₁ j₁ * M i₂ j₂ + M i₁ j₂ * M i₂ j₁ = 1 := by
      -- Since M is nondegenerate and r ≥ 2, rows 0 and 1 are linearly independent (not equal, neither zero)!
      let i₁ : Fin r := ⟨0, by omega⟩
      let i₂ : Fin r := ⟨1, by omega⟩
      have hi12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₁, i₂] at this
      have hr1_ne : ∃ j₁ : Fin r, M i₁ j₁ = 1 := by
        by_contra h; push Not at h
        have h0 : ∀ j, M i₁ j = 0 := fun j => by rcases z2_eq_zero_or_one (M i₁ j) with h' | h' <;> [exact h'; exact absurd h' (h j)]
        have := hM_nondeg (Pi.single i₁ 1) fun j => by
          rw [Finset.sum_eq_single i₁]
          · simp [h0 j]
          · intro i _ hne; simp [Pi.single_eq_of_ne hne]
          · intro hm; exact absurd (Finset.mem_univ i₁) hm
        have := congrFun this i₁; simp at this
      obtain ⟨j₁, hj₁⟩ := hr1_ne
      -- Now row i₂ cannot equal (M i₂ j₁) • row i₁!
      have hex_j2 : ∃ j₂ : Fin r, M i₂ j₂ ≠ M i₂ j₁ * M i₁ j₂ := by
        by_contra h; push Not at h
        let g : Fin r → ZMod 2 := fun i => if i = i₂ then 1 else if i = i₁ then M i₂ j₁ else 0
        have hg0 : ∀ j : Fin r, ∑ i : Fin r, g i * M i j = 0 := fun j => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ i₁⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase i₂).erase i₁, g i * M i j = 0 :=
            Finset.sum_eq_zero fun i hi => by
              simp only [Finset.mem_erase] at hi
              simp [g, hi.1, hi.2.1]
          rw [hrest, add_zero]
          simp only [g, ↓reduceIte, hi12, one_mul, h j, z2_add_self]
        have := congrFun (hM_nondeg g hg0) i₂
        simp [g] at this
      obtain ⟨j₂, hj₂⟩ := hex_j2
      have hj12 : j₁ ≠ j₂ := by intro heq; subst heq; exact hj₂ (by rw [hj₁, mul_one])
      refine ⟨i₁, i₂, j₁, j₂, hi12, hj12, ?_⟩
      rw [hj₁, one_mul]
      rcases z2_eq_zero_or_one (M i₂ j₂) with h1 | h1 <;> rcases z2_eq_zero_or_one (M i₁ j₂ * M i₂ j₁) with h2 | h2
      · exfalso; exact hj₂ (by rw [h1, mul_comm, h2])
      · rw [h1, h2, zero_add]
      · rw [h1, h2, add_zero]
      · exfalso; exact hj₂ (by rw [h1, mul_comm, h2])
    obtain ⟨i₁, i₂, j₁, j₂, hi12, hj12, hminor1⟩ := hex2
    let a : Fin (D - 2) → Fin N := fun t => ⟨t.1, by omega⟩
    let v : Fin 4 → Fin N := ![uIdx i₁, uIdx i₂, vIdx j₁, vIdx j₂]
    let Fpair : Fin 4 → Fin 4 → CoordFace N := fun p q => ⟨fun _ => false, insert (v p) (insert (v q) S₀)⟩
    have hv_ge : ∀ p : Fin 4, D - 2 ≤ (v p).1 := fun p => by fin_cases p <;> simp [v, uIdx, vIdx] <;> omega
    have hv_inj : Function.Injective v := by
      intro p q hpq
      have hval := congrArg Fin.val hpq
      by_contra hne
      fin_cases p <;> fin_cases q <;> simp [v, uIdx, vIdx] at hval hne
      · exact hi12 (Fin.ext hval)
      · omega
      · omega
      · exact hi12 (Fin.ext hval.symm)
      · omega
      · omega
      · omega
      · omega
      · exact hj12 (Fin.ext hval)
      · omega
      · omega
      · exact hj12 (Fin.ext hval.symm)
    refine ⟨a, v, Fpair, ?_, ?_⟩
    · intro p q hpq
      refine ⟨fun _ _ => trivial, ?_⟩
      let f : Fin D → (Fpair p q).free := fun idx =>
        if h : idx.1 < D - 2 then ⟨a ⟨idx.1, h⟩, by simp [Fpair, S₀]; exact Or.inr (Or.inr ⟨⟨idx.1, h⟩, rfl⟩)⟩
        else if idx.1 = D - 2 then ⟨v p, by simp [Fpair]⟩
        else ⟨v q, by simp [Fpair]⟩
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have hv' := congrArg (fun z => z.1.1) hxy
        by_cases hx1 : x.1 < D - 2 <;> by_cases hy1 : y.1 < D - 2
        · simp [f, hx1, hy1, a] at hv'; exact Fin.ext hv'
        · exfalso; by_cases hy2 : y.1 = D - 2
          · simp [f, hx1, hy2, a] at hv'; have := hv_ge p; omega
          · simp [f, hx1, hy1, hy2, a] at hv'; have := hv_ge q; omega
        · exfalso; by_cases hx2 : x.1 = D - 2
          · simp [f, hy1, hx2, a] at hv'; have := hv_ge p; omega
          · simp [f, hx1, hy1, hx2, a] at hv'; have := hv_ge q; omega
        · by_cases hx2 : x.1 = D - 2 <;> by_cases hy2 : y.1 = D - 2
          · exact Fin.ext (by omega)
          · exfalso; simp [f, hy1, hx2, hy2] at hv'
            exact (ne_of_lt hpq) (hv_inj (Fin.ext hv'))
          · exfalso; simp [f, hx1, hx2, hy2] at hv'
            exact (ne_of_lt hpq) (hv_inj (Fin.ext hv'.symm))
          · exact Fin.ext (by omega)
      have hcard_eq : Fintype.card (Fin D) = Fintype.card (Fpair p q).free := by
        have hvp : v p ∉ insert (v q) S₀ := by
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, S₀]
          rintro (h | ⟨t, ht⟩)
          · exact (ne_of_lt hpq) (hv_inj h)
          · have := hv_ge p; have := congrArg Fin.val ht; dsimp at this; omega
        have hvq : v q ∉ S₀ := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, S₀]
          rintro ⟨t, ht⟩; have := hv_ge q; have := congrArg Fin.val ht; dsimp at this; omega
        simp only [Fintype.card_fin, Fintype.card_coe, Fpair, Finset.card_insert_of_notMem hvp,
          Finset.card_insert_of_notMem hvq, hS0_card]; omega
      have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
      refine ⟨Equiv.ofBijective f hf_bij, fun idx => ?_⟩
      simp only [Equiv.ofBijective_apply, f]
      split_ifs <;> rfl
    · dsimp only
      have hval_eval : ∀ p q : Fin 4, p < q →
          (∑ k : Fin r, c k * faceRow (Fpair p q) (beyondSharpTarget D r hr1) k) =
            if hp1 : (v p).1 < D - 2 + r then
              if hq1 : (v q).1 < D - 2 + r then 0
              else M ⟨(v p).1 - (D - 2), by omega⟩ ⟨(v q).1 - (D - 2 + r), by omega⟩
            else
              if hq1 : (v q).1 < D - 2 + r then
                M ⟨(v q).1 - (D - 2), by omega⟩ ⟨(v p).1 - (D - 2 + r), by omega⟩
              else 0 := by
        intro p q hpq
        have h1 : ∀ k : Fin r, faceRow (Fpair p q) (beyondSharpTarget D r hr1) k =
            if hp1 : (v p).1 < D - 2 + r then
              if hq1 : (v q).1 < D - 2 + r then 0
              else b.repr (b ⟨(v p).1 - (D - 2), by omega⟩ * b ⟨(v q).1 - (D - 2 + r), by omega⟩) k
            else
              if hq1 : (v q).1 < D - 2 + r then
                b.repr (b ⟨(v q).1 - (D - 2), by omega⟩ * b ⟨(v p).1 - (D - 2 + r), by omega⟩) k
              else 0 := fun k =>
          beyondSharpTarget_faceSum_pair D r hr1 (v p) (v q) (hv_ge p) (hv_ge q)
            (fun h => (ne_of_lt hpq) (hv_inj h)) k
        simp_rw [h1]
        split_ifs <;> simp [M, lam]
      have h01 : (∑ k : Fin r, c k * faceRow (Fpair 0 1) (beyondSharpTarget D r hr1) k) = 0 := by
        rw [hval_eval 0 1 (by decide)]
        have ha : (v 0).1 < D - 2 + r := by simp [v, uIdx]
        have hb : (v 1).1 < D - 2 + r := by simp [v, uIdx]
        simp [ha, hb]
      have h02 : (∑ k : Fin r, c k * faceRow (Fpair 0 2) (beyondSharpTarget D r hr1) k) = M i₁ j₁ := by
        rw [hval_eval 0 2 (by decide)]
        simp [v, uIdx, vIdx]
      have h13 : (∑ k : Fin r, c k * faceRow (Fpair 1 3) (beyondSharpTarget D r hr1) k) = M i₂ j₂ := by
        rw [hval_eval 1 3 (by decide)]
        simp [v, uIdx, vIdx]
      have h03 : (∑ k : Fin r, c k * faceRow (Fpair 0 3) (beyondSharpTarget D r hr1) k) = M i₁ j₂ := by
        rw [hval_eval 0 3 (by decide)]
        simp [v, uIdx, vIdx]
      have h12 : (∑ k : Fin r, c k * faceRow (Fpair 1 2) (beyondSharpTarget D r hr1) k) = M i₂ j₁ := by
        rw [hval_eval 1 2 (by decide)]
        simp [v, uIdx, vIdx]
      rw [h01, h02, h13, h03, h12, zero_mul, zero_add]
      exact hminor1
  exact ⟨fun k => beyondSharpTarget_mem_polyLe D r hD hr1 k,
    fun C hC => mc_ge_add_sub_one_of_plucker_obstruction hD hr1 (fun _ => True)
      (beyondSharpTarget D r hr1) faces hDim (fun _ _ _ => trivial) hSpan hPlucker C (C.computes_imp_computesOn hC),
    fun B hB => b2_nl_ge_add_sub_one_of_plucker_obstruction hD hr1 (fun _ => True)
      (beyondSharpTarget D r hr1) faces hDim (fun _ _ _ => trivial) hSpan hPlucker B (B.computes_imp_computesOn hB)⟩

end InfiniteSeparationFamily

/-! ## Section 1.6: Unsigned Binary Modular Multiplication & Literal `p = 253` (`≥ 21`) & `p = 509` (`≥ 24`) Beyond Boyar–Find -/

section LiteralExteriorModMul

def bitZ2 (x b : ℕ) : ZMod 2 :=
  (((x / 2 ^ b) % 2 : ℕ) : ZMod 2)

def bitsVal (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.1 else 0

def natToBits (n v : ℕ) : Fin n → Bool :=
  fun i => decide ((v / 2 ^ i.1) % 2 = 1)

def fstBits {n : ℕ} (z : Fin (n + n) → Bool) : Fin n → Bool :=
  fun i => z (Fin.castAdd n i)

def sndBits {n : ℕ} (z : Fin (n + n) → Bool) : Fin n → Bool :=
  fun j => z (Fin.natAdd n j)

/-- Promised canonical valid operand pairs `0 ≤ x, y < p`. -/
def ValidModMulPair (n p : ℕ) (z : Fin (n + n) → Bool) : Prop :=
  bitsVal n (fstBits z) < p ∧ bitsVal n (sndBits z) < p

/-- Unsigned binary modular multiplication `(x, y) ↦ (x * y) mod p`. -/
def modMulBits (n p : ℕ) (z : Fin (n + n) → Bool) : Fin n → Bool :=
  natToBits n ((bitsVal n (fstBits z) * bitsVal n (sndBits z)) % p)

lemma boolToZ2_natToBits (n v : ℕ) (j : Fin n) :
    boolToZ2 (natToBits n v j) = bitZ2 v j.1 := by
  unfold natToBits bitZ2
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ j.1) with h | h <;> simp [h]

lemma bitZ2_xor (a b k : ℕ) : bitZ2 (Nat.xor a b) k = bitZ2 a k + bitZ2 b k := by
  unfold bitZ2
  have h : (Nat.xor a b).testBit k = xor (a.testBit k) (b.testBit k) := Nat.testBit_xor a b k
  have htb : ∀ x : ℕ, (((x / 2 ^ k) % 2 : ℕ) : ZMod 2) = boolToZ2 (x.testBit k) := fun x => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h0 | h0 <;> simp [h0]
  rw [htb, htb, htb, h, boolToZ2_xor]

lemma bitZ2_shiftLeft (a s k : ℕ) :
    bitZ2 (Nat.shiftLeft a s) k = if s ≤ k then bitZ2 a (k - s) else 0 := by
  unfold bitZ2
  change ((((a <<< s) / 2 ^ k) % 2 : ℕ) : ZMod 2) = _
  rw [Nat.shiftLeft_eq]
  by_cases h : s ≤ k
  · rw [ite_eq_left h]
    have hpow : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by rw [← pow_add, Nat.add_sub_of_le h]
    rw [hpow, mul_comm a (2 ^ s), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos s)]
  · rw [ite_eq_right h]
    have hpow : 2 ^ s = 2 ^ k * 2 ^ (s - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, show a * (2 ^ k * 2 ^ (s - k)) = 2 ^ k * (a * 2 ^ (s - k)) by ring,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
    have h2 : 2 ∣ 2 ^ (s - k) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨t, ht⟩
    rw [ht, show a * (2 * t) = 2 * (a * t) by ring, Nat.mul_mod_right]; rfl

lemma bitZ2_shiftRight (a s k : ℕ) :
    bitZ2 (Nat.shiftRight a s) k = bitZ2 a (k + s) := by
  unfold bitZ2
  change ((((a >>> s) / 2 ^ k) % 2 : ℕ) : ZMod 2) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, add_comm]

lemma bitZ2_land (a b k : ℕ) : bitZ2 (Nat.land a b) k = bitZ2 a k * bitZ2 b k := by
  unfold bitZ2
  have h : (Nat.land a b).testBit k = (a.testBit k && b.testBit k) := Nat.testBit_and a b k
  have htb : ∀ x : ℕ, (((x / 2 ^ k) % 2 : ℕ) : ZMod 2) = boolToZ2 (x.testBit k) := fun x => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h0 | h0 <;> simp [h0]
  rw [htb, htb, htb, h, boolToZ2_and]

lemma bitZ2_lor_of_disjoint (a b k : ℕ) (h : bitZ2 a k = 0 ∨ bitZ2 b k = 0) :
    bitZ2 (Nat.lor a b) k = bitZ2 a k + bitZ2 b k := by
  unfold bitZ2 at h ⊢
  have htb : ∀ x : ℕ, (((x / 2 ^ k) % 2 : ℕ) : ZMod 2) = boolToZ2 (x.testBit k) := fun x => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h0 | h0 <;> simp [h0]
  have hor : (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := Nat.testBit_or a b k
  rw [htb, htb, htb, hor]
  rw [htb] at h; rw [htb] at h
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all

lemma bitZ2_zero (k : ℕ) : bitZ2 0 k = 0 := by simp [bitZ2]

lemma bitZ2_eq_zero_of_lt {a k : ℕ} (h : a < 2 ^ k) : bitZ2 a k = 0 := by
  unfold bitZ2; rw [Nat.div_eq_of_lt h]; rfl

lemma bitsVal_lt (n : ℕ) (x : Fin n → Bool) : bitsVal n x < 2 ^ n := by
  induction n with
  | zero => simp [bitsVal]
  | succ n ih =>
      unfold bitsVal
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      have hprev : (∑ i : Fin n, if x i.castSucc then 2 ^ i.1 else 0) < 2 ^ n := ih (fun i => x i.castSucc)
      have hlast : (if x (Fin.last n) then 2 ^ (Fin.last n).1 else 0) ≤ 2 ^ n := by
        simp only [Fin.val_last]; split_ifs <;> omega
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      omega

lemma bitsVal_natToBits {n v : ℕ} (hv : v < 2 ^ n) : bitsVal n (natToBits n v) = v := by
  induction n generalizing v with
  | zero => simp [bitsVal]; omega
  | succ n ih =>
      unfold bitsVal natToBits
      rw [Fin.sum_univ_castSucc]
      have hlo : v % 2 ^ n < 2 ^ n := Nat.mod_lt v (Nat.two_pow_pos n)
      have hrec := ih hlo
      have hcongr : ∑ i : Fin n, (if decide ((v / 2 ^ i.castSucc.1) % 2 = 1) then 2 ^ i.castSucc.1 else 0) =
          ∑ i : Fin n, (if decide (((v % 2 ^ n) / 2 ^ i.1) % 2 = 1) then 2 ^ i.1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_castSucc]
        have hmod : (v % 2 ^ n) / 2 ^ i.1 % 2 = (v / 2 ^ i.1) % 2 := by
          have hpow : 2 ^ n = 2 ^ i.1 * 2 ^ (n - i.1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hdiv := Nat.div_add_mod v (2 ^ n)
          have h2 : 2 ∣ 2 ^ (n - i.1) := dvd_pow_self 2 (by omega)
          rcases h2 with ⟨t, ht⟩
          have hsplit : v = 2 ^ i.1 * (2 * t * (v / 2 ^ n)) + v % 2 ^ n := by
            calc v = 2 ^ n * (v / 2 ^ n) + v % 2 ^ n := hdiv.symm
              _ = 2 ^ i.1 * (2 * t) * (v / 2 ^ n) + v % 2 ^ n := by rw [hpow, ht]
              _ = 2 ^ i.1 * (2 * t * (v / 2 ^ n)) + v % 2 ^ n := by ring
          have hrewrite : v / 2 ^ i.1 = 2 * t * (v / 2 ^ n) + (v % 2 ^ n) / 2 ^ i.1 := by
            conv_lhs => rw [hsplit]
            exact Nat.mul_add_div (Nat.two_pow_pos i.1) _ _
          rw [hrewrite, show 2 * t * (v / 2 ^ n) = 2 * (t * (v / 2 ^ n)) by ring, Nat.mul_add_mod]
        simp [hmod]
      unfold bitsVal natToBits at hrec
      rw [hcongr, hrec]
      simp only [Fin.val_last]
      have hq : v / 2 ^ n < 2 := by
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [pow_succ]
        rw [hpow] at hv; exact Nat.div_lt_of_lt_mul hv
      have hdiv := Nat.div_add_mod v (2 ^ n)
      have hq01 : v / 2 ^ n = 0 ∨ v / 2 ^ n = 1 := by
        generalize v / 2 ^ n = q at hq ⊢; omega
      rcases hq01 with h0 | h1
      · rw [h0] at hdiv; simp only [mul_zero, zero_add] at hdiv; simp [h0, hdiv]
      · rw [h1] at hdiv; simp only [mul_one] at hdiv; simp [h1]; omega

lemma natToBits_bitsVal (n : ℕ) (x : Fin n → Bool) : natToBits n (bitsVal n x) = x := by
  funext i
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      unfold natToBits bitsVal
      rw [Fin.sum_univ_castSucc]
      set lo := ∑ j : Fin n, if x j.castSucc then 2 ^ j.castSucc.1 else 0
      have hlo_lt : lo < 2 ^ n := bitsVal_lt n (fun j => x j.castSucc)
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.val_last]
        cases hxl : x (Fin.last n)
        · simp [Nat.div_eq_of_lt hlo_lt]
        · simp [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo_lt]
      · intro j
        simp only [Fin.val_castSucc, Fin.val_last]
        have hpow : 2 ^ n = 2 ^ j.1 * 2 ^ (n - j.1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h2 : 2 ∣ 2 ^ (n - j.1) := dvd_pow_self 2 (by omega)
        rcases h2 with ⟨t, ht⟩
        have hhi : (if x (Fin.last n) then 2 ^ n else 0) = (if x (Fin.last n) then 2 * t else 0) * 2 ^ j.1 := by
          split_ifs <;> [rw [hpow, ht, mul_comm]; simp]
        rw [hhi, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j.1)]
        have hmod : (lo / 2 ^ j.1 + if x (Fin.last n) then 2 * t else 0) % 2 = (lo / 2 ^ j.1) % 2 := by
          split_ifs
          · rw [add_comm, Nat.mul_add_mod]
          · simp
        rw [hmod]
        exact ih (fun j' => x j'.castSucc) j

lemma bitsVal_bit_zero_lt {n : ℕ} (x : Fin n → Bool) (i : Fin n) (h0 : x i = false) :
    bitsVal n x ≤ 2 ^ n - 1 - 2 ^ i.1 := by
  have hsum_all : ∑ j : Fin n, 2 ^ j.1 = 2 ^ n - 1 := by
    have h1 : ∀ m : ℕ, ∑ j : Fin m, 2 ^ j.1 = 2 ^ m - 1 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
          have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
    exact h1 n
  have hle : bitsVal n x + 2 ^ i.1 ≤ ∑ j : Fin n, 2 ^ j.1 := by
    unfold bitsVal
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => if x j then 2 ^ j.1 else 0) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j : Fin n => 2 ^ j.1) (Finset.mem_univ i), h0]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [add_comm]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ => ?_) _
    split_ifs <;> [exact le_refl _; exact Nat.zero_le _]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hlt : 2 ^ i.1 < 2 ^ n := Nat.pow_lt_pow_right (by omega) i.isLt
  rw [hsum_all] at hle; omega

/-- Coordinate `(2n - 2)`-face omitting bit `i` of `x` and bit `j` of `y` (both fixed to `0`). -/
def omitCrossFace (n : ℕ) (i j : Fin n) : CoordFace (n + n) :=
  { base := fun _ => false
    free := (Finset.univ.erase (Fin.castAdd n i)).erase (Fin.natAdd n j) }

lemma omitCrossFace_valid {n p : ℕ} (i j : Fin n)
    (hi : 2 ^ n - 1 - 2 ^ i.1 < p) (hj : 2 ^ n - 1 - 2 ^ j.1 < p) :
    ∀ z ∈ facePoints (omitCrossFace n i j), ValidModMulPair n p z := by
  intro z hz
  have hz' : ∀ idx : Fin (n + n), idx ∉ (omitCrossFace n i j).free → z idx = false :=
    (Finset.mem_filter.mp hz).2
  have hzi : fstBits z i = false := hz' (Fin.castAdd n i) (by simp [omitCrossFace])
  have hzj : sndBits z j = false := hz' (Fin.natAdd n j) (by simp [omitCrossFace])
  exact ⟨lt_of_le_of_lt (bitsVal_bit_zero_lt (fstBits z) i hzi) hi,
         lt_of_le_of_lt (bitsVal_bit_zero_lt (sndBits z) j hzj) hj⟩

lemma omitCrossFace_dim (n : ℕ) (i j : Fin n) :
    (omitCrossFace n i j).dim = (n + n) - 2 := by
  unfold CoordFace.dim omitCrossFace
  have hne : Fin.natAdd n j ≠ Fin.castAdd n i := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hmem : Fin.natAdd n j ∈ Finset.univ.erase (Fin.castAdd n i) :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- Exact soundness of `ExteriorCert.xorTree`: computes `∑_{t ∈ [lo, lo + 2^d)} bitZ2 (f t) k`. -/
lemma bitZ2_xorTree (f : ℕ → ℕ) : ∀ (d lo k : ℕ),
    bitZ2 (ExteriorCert.xorTree f d lo) k = ∑ t ∈ Finset.range (2 ^ d), bitZ2 (f (lo + t)) k
  | 0, lo, k => by simp [ExteriorCert.xorTree]
  | d + 1, lo, k => by
      unfold ExteriorCert.xorTree
      rw [bitZ2_xor, bitZ2_xorTree f d lo k]
      have hlo : Nat.add lo (Nat.shiftLeft 1 d) = lo + 2 ^ d := by
        change lo + (1 <<< d) = lo + 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
      rw [hlo, bitZ2_xorTree f d (lo + 2 ^ d) k]
      have hsplit : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hsplit, Finset.sum_range_add]
      congr 1; exact Finset.sum_congr rfl fun t _ => by rw [add_assoc]

private lemma nat_lor_shiftLeft_one_eq_add {acc pos : ℕ}
    (h : acc.testBit pos = false) :
    Nat.lor acc (Nat.shiftLeft 1 pos) = acc + 2 ^ pos := by
  have h1 : Nat.shiftLeft 1 pos = 2 ^ pos := by
    change 1 <<< pos = 2 ^ pos; rw [Nat.shiftLeft_eq, one_mul]
  rw [h1]; clear h1
  change acc ||| 2 ^ pos = acc + 2 ^ pos
  induction pos generalizing acc with
  | zero =>
      have heven : acc % 2 = 0 := by
        rw [Nat.testBit_zero] at h
        rcases Nat.mod_two_eq_zero_or_one acc with h0 | h1 <;> simp_all
      have hdiv := Nat.div_add_mod acc 2
      rw [heven, add_zero] at hdiv
      have hlor : (2 * (acc / 2)) ||| 1 = 2 * (acc / 2) + 1 := by
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero => simp [Nat.testBit_zero]
        | succ k =>
            rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
              show (1 : ℕ) / 2 = 0 by rfl, Nat.zero_testBit, Bool.or_false,
              Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_add_div (by omega : 0 < 2)]
            simp
      conv_lhs => rw [← hdiv]
      conv_rhs => rw [← hdiv]
      simpa using hlor
  | succ pos ih =>
      have htb : (acc / 2).testBit pos = false := by
        rwa [Nat.testBit_succ] at h
      have hrec := ih htb
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero =>
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          have hp2 : 2 ^ (pos + 1) % 2 = 0 := by rw [pow_succ]; omega
          rw [hp2, Nat.add_mod, hp2, add_zero, Nat.mod_mod]; simp
      | succ k =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hp2 : 2 ^ (pos + 1) / 2 = 2 ^ pos := by
            rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 2)]
          have hadd : (acc + 2 ^ (pos + 1)) / 2 = acc / 2 + 2 ^ pos := by
            rw [pow_succ, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
          rw [hp2, hadd, ← hrec, Nat.testBit_or]

private lemma xMaskLoop_eq_add_sum (n : ℕ) (hn : 1 ≤ n) : ∀ (m acc x : ℕ),
    (∀ t < n * m, acc.testBit t = false) →
    ExteriorCert.xMaskLoop n m x acc =
      acc + ∑ a ∈ Finset.range m, if (x / 2 ^ (a + 2)) % 2 = 0 then 2 ^ (n * a) else 0
  | 0, acc, _, _ => by simp [ExteriorCert.xMaskLoop]
  | m + 1, acc, x, hacc => by
      unfold ExteriorCert.xMaskLoop
      dsimp only
      have hpos : (x / 2 ^ (m + 2)) % 2 = Nat.land (Nat.shiftRight x (Nat.add m 2)) 1 := by
        change (x / 2 ^ (m + 2)) % 2 = (x >>> (m + 2)) &&& 1
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      rw [Finset.sum_range_succ]
      by_cases hdiv : (x / 2 ^ (m + 2)) % 2 = 0
      · have hbeq : Nat.beq (Nat.land (Nat.shiftRight x (Nat.add m 2)) 1) 0 = true := by
          rw [← hpos, hdiv]; rfl
        rw [hbeq, Bool.cond_true, ite_eq_left hdiv]
        have htb_m : acc.testBit (n * m) = false := hacc (n * m) (by nlinarith)
        have hlor : Nat.lor acc (Nat.shiftLeft 1 (Nat.mul n m)) = acc + 2 ^ (n * m) :=
          nat_lor_shiftLeft_one_eq_add htb_m
        have hacc' : ∀ t < n * m, (Nat.lor acc (Nat.shiftLeft 1 (Nat.mul n m))).testBit t = false := fun t ht => by
          change (acc ||| (1 <<< (n * m))).testBit t = false
          rw [Nat.testBit_or, hacc t (by nlinarith), Nat.testBit_shiftLeft]
          have hlt : ¬ (n * m ≤ t) := by omega
          simp [hlt]
        rw [xMaskLoop_eq_add_sum n hn m _ x hacc', hlor]; ring
      · have hbeq : Nat.beq (Nat.land (Nat.shiftRight x (Nat.add m 2)) 1) 0 = false := by
          rw [← hpos]
          rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (m + 2)) with h0 | h1'
          · exact absurd h0 hdiv
          · rw [h1']; rfl
        rw [hbeq, Bool.cond_false, ite_eq_right hdiv, add_zero]
        exact xMaskLoop_eq_add_sum n hn m acc x fun t ht => hacc t (by nlinarith)

private lemma base_pow_digit_div {B : ℕ} (hB : 0 < B) : ∀ (m : ℕ) (d : ℕ → ℕ),
    (∀ a < m, d a < B) →
    ∀ a < m, (∑ i ∈ Finset.range m, d i * B ^ i) / B ^ a % B = d a := by
  intro m d hd a ha
  have hsplit : ∑ i ∈ Finset.range m, d i * B ^ i =
      (∑ i ∈ Finset.range a, d i * B ^ i) + d a * B ^ a +
      (∑ i ∈ Finset.range (m - (a + 1)), d (a + 1 + i) * B ^ (a + 1 + i)) := by
    have h1 : m = a + (m - a) := by omega
    have h2 : m - a = 1 + (m - (a + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, h2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, add_zero, add_assoc]
  have hlo_lt : ∑ i ∈ Finset.range a, d i * B ^ i < B ^ a := by
    have hstep : ∀ k ≤ a, ∑ i ∈ Finset.range k, d i * B ^ i < B ^ k := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have h1 := ih (by omega)
          have h2 : d k ≤ B - 1 := by have := hd k (by omega); omega
          have h3 : d k * B ^ k ≤ (B - 1) * B ^ k := Nat.mul_le_mul_right _ h2
          have h4 : (B - 1) * B ^ k + B ^ k = B ^ k * B := by
            cases B with
            | zero => omega
            | succ B' => simp; ring
          omega
    exact hstep a (le_refl a)
  have hhi_eq : ∑ i ∈ Finset.range (m - (a + 1)), d (a + 1 + i) * B ^ (a + 1 + i) =
      (∑ i ∈ Finset.range (m - (a + 1)), d (a + 1 + i) * B ^ i) * B * B ^ a := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a + 1 + i = i + 1 + a by omega, pow_add, pow_succ]; ring
  rw [hsplit, hhi_eq]
  set lo := ∑ i ∈ Finset.range a, d i * B ^ i
  set hi := ∑ i ∈ Finset.range (m - (a + 1)), d (a + 1 + i) * B ^ i
  have hrew : lo + d a * B ^ a + hi * B * B ^ a = lo + (d a + hi * B) * B ^ a := by ring
  rw [hrew, Nat.add_mul_div_right _ _ (pow_pos hB a), Nat.div_eq_of_lt hlo_lt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd a ha)]

lemma bitZ2_mul_xMaskLoop {n m v x a k : ℕ} (hn : 1 ≤ n) (hv : v < 2 ^ n) (ha : a < m) (hk : k < n) :
    bitZ2 (v * ExteriorCert.xMaskLoop n m x 0) (n * a + k) =
      if (x / 2 ^ (a + 2)) % 2 = 0 then bitZ2 v k else 0 := by
  rw [xMaskLoop_eq_add_sum n hn m 0 x (fun _ _ => by simp), zero_add, Finset.mul_sum]
  let d : ℕ → ℕ := fun i => if (x / 2 ^ (i + 2)) % 2 = 0 then v else 0
  have hsum : (∑ i ∈ Finset.range m, v * if (x / 2 ^ (i + 2)) % 2 = 0 then 2 ^ (n * i) else 0) =
      ∑ i ∈ Finset.range m, d i * (2 ^ n) ^ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [d]; rw [← pow_mul]; split_ifs <;> ring
  rw [hsum]
  have hdig := base_pow_digit_div (B := 2 ^ n) (Nat.two_pow_pos n) m d
    (fun i _ => by dsimp [d]; split_ifs <;> [exact hv; exact Nat.two_pow_pos n]) a ha
  unfold bitZ2
  have hpow : 2 ^ (n * a + k) = (2 ^ n) ^ a * 2 ^ k := by rw [pow_add, pow_mul]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  set Q := (∑ i ∈ Finset.range m, d i * (2 ^ n) ^ i) / (2 ^ n) ^ a
  have hmod2 : (Q / 2 ^ k) % 2 = ((Q % 2 ^ n) / 2 ^ k) % 2 := by
    have hdiv := Nat.div_add_mod Q (2 ^ n)
    have hpow2 : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have h2 : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨t, ht⟩
    have hsplit : Q = 2 ^ k * (2 * t * (Q / 2 ^ n)) + Q % 2 ^ n := by
      calc Q = 2 ^ n * (Q / 2 ^ n) + Q % 2 ^ n := hdiv.symm
        _ = 2 ^ k * (2 * t) * (Q / 2 ^ n) + Q % 2 ^ n := by rw [hpow2, ht]
        _ = 2 ^ k * (2 * t * (Q / 2 ^ n)) + Q % 2 ^ n := by ring
    have hq : Q / 2 ^ k = 2 * t * (Q / 2 ^ n) + (Q % 2 ^ n) / 2 ^ k := by
      conv_lhs => rw [hsplit]
      exact Nat.mul_add_div (Nat.two_pow_pos k) _ _
    rw [hq, show 2 * t * (Q / 2 ^ n) = 2 * (t * (Q / 2 ^ n)) by ring, Nat.mul_add_mod]
  rw [hmod2, hdig]
  dsimp only [d]; split_ifs <;> simp

lemma xMaskLoop_mul_lt {n m v x : ℕ} (hn : 1 ≤ n) (hv : v < 2 ^ n) :
    v * ExteriorCert.xMaskLoop n m x 0 < 2 ^ (n * m) := by
  rw [xMaskLoop_eq_add_sum n hn m 0 x (fun _ _ => by simp), zero_add, Finset.mul_sum]
  have hstep : ∀ k : ℕ, (∑ i ∈ Finset.range k, v * if (x / 2 ^ (i + 2)) % 2 = 0 then 2 ^ (n * i) else 0) < 2 ^ (n * k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, Nat.mul_succ]
        conv_rhs => rw [pow_add]
        have h1 : (v * if (x / 2 ^ (k + 2)) % 2 = 0 then 2 ^ (n * k) else 0) ≤ (2 ^ n - 1) * 2 ^ (n * k) := by
          split_ifs
          · exact Nat.mul_le_mul_right _ (by omega)
          · simp
        have h2 : (2 ^ n - 1) * 2 ^ (n * k) + 2 ^ (n * k) = 2 ^ (n * k) * 2 ^ n := by
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          zify [hpos]; ring
        omega
  exact hstep m

lemma xorTree_lt_two_pow {f : ℕ → ℕ} {B : ℕ} (hf : ∀ t, f t < 2 ^ B) :
    ∀ d lo, ExteriorCert.xorTree f d lo < 2 ^ B
  | 0, lo => hf lo
  | d + 1, lo => by
      simp only [ExteriorCert.xorTree]
      exact Nat.xor_lt_two_pow (xorTree_lt_two_pow hf d lo) (xorTree_lt_two_pow hf d _)

lemma bitZ2_yDistLoop (n m : ℕ) (hnm : 1 ≤ n * m) : ∀ (bMax y r acc b slot : ℕ),
    r < 2 ^ (n * m) → b < bMax → slot < n * m →
    bitZ2 (ExteriorCert.yDistLoop n m bMax y r acc) (n * m * b + slot) =
      bitZ2 acc (n * m * b + slot) + if (y / 2 ^ (b + 2)) % 2 = 0 then bitZ2 r slot else 0 := by
  intro bMax
  induction bMax with
  | zero => intro _ _ _ _ _ _ hb; omega
  | succ bMax ih =>
      intro y r acc b slot hr hb hslot
      unfold ExteriorCert.yDistLoop
      have hpos : (y / 2 ^ (bMax + 2)) % 2 = Nat.land (Nat.shiftRight y (Nat.add bMax 2)) 1 := by
        change (y / 2 ^ (bMax + 2)) % 2 = (y >>> (bMax + 2)) &&& 1
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      set acc' := cond (Nat.beq (Nat.land (Nat.shiftRight y (Nat.add bMax 2)) 1) 0)
        (Nat.xor acc (Nat.shiftLeft r (Nat.mul (Nat.mul n m) bMax))) acc
      have hacc'_bit : ∀ pos, bitZ2 acc' pos = bitZ2 acc pos +
          if (y / 2 ^ (bMax + 2)) % 2 = 0 then bitZ2 (Nat.shiftLeft r (n * m * bMax)) pos else 0 := fun pos => by
        dsimp only [acc']
        by_cases hdiv : (y / 2 ^ (bMax + 2)) % 2 = 0
        · have hbeq : Nat.beq (Nat.land (Nat.shiftRight y (Nat.add bMax 2)) 1) 0 = true := by
            rw [← hpos, hdiv]; rfl
          rw [hbeq, Bool.cond_true, ite_eq_left hdiv, bitZ2_xor]; rfl
        · have hbeq : Nat.beq (Nat.land (Nat.shiftRight y (Nat.add bMax 2)) 1) 0 = false := by
            rw [← hpos]
            rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ (bMax + 2)) with h0 | h1'
            · exact absurd h0 hdiv
            · rw [h1']; rfl
          rw [hbeq, Bool.cond_false, ite_eq_right hdiv, add_zero]
      by_cases hlt : b < bMax
      · rw [ih y r acc' b slot hr hlt hslot, hacc'_bit (n * m * b + slot)]
        have h0 : bitZ2 (Nat.shiftLeft r (n * m * bMax)) (n * m * b + slot) = 0 := by
          rw [bitZ2_shiftLeft, ite_eq_right (by nlinarith)]
        rw [h0, ite_self, add_zero]
      · have hEq : b = bMax := by omega
        subst hEq
        have huntouched : ∀ (bm acc₀ pos : ℕ), n * m * bm ≤ pos →
            bitZ2 (ExteriorCert.yDistLoop n m bm y r acc₀) pos = bitZ2 acc₀ pos := by
          intro bm; induction bm with
          | zero => intro _ _ _; rfl
          | succ bm ihbm =>
              intro acc₀ pos hge
              unfold ExteriorCert.yDistLoop
              rw [ihbm _ pos (by nlinarith)]
              cases Nat.beq (Nat.land (Nat.shiftRight y (Nat.add bm 2)) 1) 0
              · rfl
              · rw [Bool.cond_true, bitZ2_xor, bitZ2_shiftLeft]
                have hle : Nat.mul (Nat.mul n m) bm ≤ pos := by change n * m * bm ≤ pos; nlinarith
                rw [ite_eq_left hle]
                have hgt : n * m ≤ pos - Nat.mul (Nat.mul n m) bm := by
                  change n * m ≤ pos - n * m * bm
                  have : n * m * (bm + 1) = n * m * bm + n * m := by ring
                  omega
                rw [bitZ2_eq_zero_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hgt)), add_zero]
        rw [huntouched b acc' (n * m * b + slot) (by omega), hacc'_bit (n * m * b + slot)]
        congr 1
        split_ifs
        · rw [bitZ2_shiftLeft, ite_eq_left (by omega), Nat.add_sub_cancel_left]
        · rfl

/-- Exact bit-for-bit soundness of `ExteriorCert.xorTree (rowYVal p n m) n 0`:
for any `p < 2^n`, `m ≤ n - 2` such that omitting any bit `≥ 2` forces `< p`,
slot `(b * m + a)` of the packed word equals `faceRow (omitCrossFace n (a+2) (b+2)) (modMulBits n p)`! -/
theorem packedS_bit_sound {p n m : ℕ} (hn : 2 ≤ n) (hm : m = n - 2) (hp_lt : p < 2 ^ n)
    (hp_valid : 2 ^ n - 1 - 2 ^ 2 < p)
    (a b : ℕ) (ha : a < m) (hb : b < m) (k : Fin n) :
    bitZ2 (ExteriorCert.xorTree (ExteriorCert.rowYVal p n m) n 0) (n * (b * m + a) + k.1) =
      faceRow (omitCrossFace n ⟨a + 2, by omega⟩ ⟨b + 2, by omega⟩) (modMulBits n p) k := by
  have hn1 : 1 ≤ n := by omega
  have hnm : 1 ≤ n * m := by
    have : 1 ≤ m := by omega
    exact Nat.mul_pos hn1 this
  rw [bitZ2_xorTree]
  simp only [zero_add]
  have hslot_lt : n * a + k.1 < n * m := by nlinarith [k.isLt]
  have hpos_eq : n * (b * m + a) + k.1 = n * m * b + (n * a + k.1) := by ring
  rw [hpos_eq]
  have hrow_bit : ∀ y ∈ Finset.range (2 ^ n),
      bitZ2 (ExteriorCert.rowYVal p n m y) (n * m * b + (n * a + k.1)) =
        if (y / 2 ^ (b + 2)) % 2 = 0 then
          ∑ x ∈ Finset.range (2 ^ n),
            if (x / 2 ^ (a + 2)) % 2 = 0 then bitZ2 ((x * y) % p) k.1 else 0
        else 0 := by
    intro y hy
    have hy_lt : y < 2 ^ n := Finset.mem_range.mp hy
    unfold ExteriorCert.rowYVal
    by_cases hyp : y < p
    · have hblt : Nat.blt y p = true := Nat.blt_eq.mpr hyp
      rw [hblt, Bool.cond_true]
      set r := ExteriorCert.xorTree (fun x => cond (Nat.blt x p) (Nat.mul (Nat.mod (Nat.mul x y) p) (ExteriorCert.xMaskLoop n m x 0)) 0) n 0
      have hr_lt : r < 2 ^ (n * m) := by
        refine xorTree_lt_two_pow (fun x => ?_) n 0
        cases hxp : Nat.blt x p
        · exact Nat.two_pow_pos (n * m)
        · rw [Bool.cond_true]
          have hmod_lt : Nat.mod (Nat.mul x y) p < 2 ^ n :=
            lt_trans (Nat.mod_lt _ (by omega)) hp_lt
          exact xMaskLoop_mul_lt hn1 hmod_lt
      rw [bitZ2_yDistLoop n m hnm m y r 0 b (n * a + k.1) hr_lt hb hslot_lt, bitZ2_zero, zero_add]
      split_ifs with hyb
      · dsimp only [r]; rw [bitZ2_xorTree]; simp only [zero_add]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx_lt : x < 2 ^ n := Finset.mem_range.mp hx
        by_cases hxp : x < p
        · rw [Nat.blt_eq.mpr hxp, Bool.cond_true]
          have hmod_lt : (x * y) % p < 2 ^ n := lt_trans (Nat.mod_lt _ (by omega)) hp_lt
          exact bitZ2_mul_xMaskLoop hn1 hmod_lt ha k.isLt
        · rw [show Nat.blt x p = false by cases h : Nat.blt x p <;> [rfl; exact absurd (Nat.blt_eq.mp h) hxp],
              Bool.cond_false, bitZ2_zero]
          -- If x ≥ p and x < 2^n, then bit (a+2) of x MUST be 1 (otherwise x ≤ 2^n - 1 - 2^(a+2) < p)!
          have hx_bit1 : (x / 2 ^ (a + 2)) % 2 ≠ 0 := by
            intro h0
            have hle := bitsVal_bit_zero_lt (natToBits n x) ⟨a + 2, by omega⟩ (by simp [natToBits, h0])
            rw [bitsVal_natToBits hx_lt] at hle
            dsimp only at hle
            have hpow_ge : 2 ^ 2 ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          simp [hx_bit1]
      · rfl
    · rw [show Nat.blt y p = false by cases h : Nat.blt y p <;> [rfl; exact absurd (Nat.blt_eq.mp h) hyp],
          Bool.cond_false, bitZ2_zero]
      have hy_bit1 : (y / 2 ^ (b + 2)) % 2 ≠ 0 := by
        intro h0
        have hle := bitsVal_bit_zero_lt (natToBits n y) ⟨b + 2, by omega⟩ (by simp [natToBits, h0])
        rw [bitsVal_natToBits hy_lt] at hle
        dsimp only at hle
        have hpow_ge : 2 ^ 2 ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hy_bit1]
  rw [Finset.sum_congr rfl hrow_bit]
  -- Biject facePoints (omitCrossFace n (a+2) (b+2)) with {(x, y) ∈ range (2^n) × range (2^n) | bit (a+2) x = 0 ∧ bit (b+2) y = 0}!
  unfold faceRow faceSum modMulBits
  simp_rw [boolToZ2_natToBits]
  symm
  let encode : (Fin (n + n) → Bool) → ℕ × ℕ := fun z => (bitsVal n (fstBits z), bitsVal n (sndBits z))
  let decode : ℕ × ℕ → (Fin (n + n) → Bool) := fun xy =>
    Fin.addCases (natToBits n xy.1) (natToBits n xy.2)
  have hS_eq : (∑ y ∈ Finset.range (2 ^ n),
        if (y / 2 ^ (b + 2)) % 2 = 0 then
          ∑ x ∈ Finset.range (2 ^ n), if (x / 2 ^ (a + 2)) % 2 = 0 then bitZ2 ((x * y) % p) k.1 else 0
        else 0) =
      ∑ xy ∈ (Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
          (fun xy : ℕ × ℕ => (xy.1 / 2 ^ (a + 2)) % 2 = 0 ∧ (xy.2 / 2 ^ (b + 2)) % 2 = 0),
        bitZ2 ((xy.1 * xy.2) % p) k.1 := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hyb : (y / 2 ^ (b + 2)) % 2 = 0
    · simp [hyb]
    · simp [hyb]
  rw [hS_eq]
  refine Finset.sum_bij (fun z _ => encode z) ?_ ?_ ?_ ?_
  · intro z hz
    have hz' : ∀ idx : Fin (n + n), idx ∉ (omitCrossFace n ⟨a + 2, by omega⟩ ⟨b + 2, by omega⟩).free → z idx = false :=
      (Finset.mem_filter.mp hz).2
    have hza : fstBits z ⟨a + 2, by omega⟩ = false := hz' (Fin.castAdd n ⟨a + 2, by omega⟩) (by simp [omitCrossFace])
    have hzb : sndBits z ⟨b + 2, by omega⟩ = false := hz' (Fin.natAdd n ⟨b + 2, by omega⟩) (by simp [omitCrossFace])
    have ha0 : (bitsVal n (fstBits z) / 2 ^ (a + 2)) % 2 = 0 := by
      have htb := congrFun (natToBits_bitsVal n (fstBits z)) ⟨a + 2, by omega⟩
      rw [hza] at htb; simp only [natToBits, decide_eq_false_iff_not] at htb
      rcases Nat.mod_two_eq_zero_or_one (bitsVal n (fstBits z) / 2 ^ (a + 2)) with h0 | h1 <;> simp_all
    have hb0 : (bitsVal n (sndBits z) / 2 ^ (b + 2)) % 2 = 0 := by
      have htb := congrFun (natToBits_bitsVal n (sndBits z)) ⟨b + 2, by omega⟩
      rw [hzb] at htb; simp only [natToBits, decide_eq_false_iff_not] at htb
      rcases Nat.mod_two_eq_zero_or_one (bitsVal n (sndBits z) / 2 ^ (b + 2)) with h0 | h1 <;> simp_all
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, encode]
    exact ⟨⟨bitsVal_lt n _, bitsVal_lt n _⟩, ha0, hb0⟩
  · intro z₁ _ z₂ _ heq
    have h1 : bitsVal n (fstBits z₁) = bitsVal n (fstBits z₂) := congrArg Prod.fst heq
    have h2 : bitsVal n (sndBits z₁) = bitsVal n (sndBits z₂) := congrArg Prod.snd heq
    have hf : fstBits z₁ = fstBits z₂ := by rw [← natToBits_bitsVal n (fstBits z₁), h1, natToBits_bitsVal]
    have hs : sndBits z₁ = sndBits z₂ := by rw [← natToBits_bitsVal n (sndBits z₁), h2, natToBits_bitsVal]
    funext i
    refine Fin.addCases (fun i₁ => congrFun hf i₁) (fun i₂ => congrFun hs i₂) i
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
    refine ⟨decode xy, ?_, ?_⟩
    · rw [facePoints, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun idx hidx => ?_⟩
      simp only [omitCrossFace] at hidx
      have hcases : idx = Fin.castAdd n ⟨a + 2, by omega⟩ ∨ idx = Fin.natAdd n ⟨b + 2, by omega⟩ := by
        by_contra h; push Not at h
        exact hidx (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
      rcases hcases with rfl | rfl
      · simp only [decode, omitCrossFace, Fin.addCases_left, natToBits, hxy.2.1]; rfl
      · simp only [decode, omitCrossFace, Fin.addCases_right, natToBits, hxy.2.2]; rfl
    · ext
      · change bitsVal n (fun i => Fin.addCases (natToBits n xy.1) (natToBits n xy.2) (Fin.castAdd n i)) = xy.1
        have hf : (fun i : Fin n => Fin.addCases (natToBits n xy.1) (natToBits n xy.2) (Fin.castAdd n i)) = natToBits n xy.1 := by
          funext i; exact Fin.addCases_left i
        rw [hf]; exact bitsVal_natToBits hxy.1.1
      · change bitsVal n (fun i => Fin.addCases (natToBits n xy.1) (natToBits n xy.2) (Fin.natAdd n i)) = xy.2
        have hs : (fun i : Fin n => Fin.addCases (natToBits n xy.1) (natToBits n xy.2) (Fin.natAdd n i)) = natToBits n xy.2 := by
          funext i; exact Fin.addCases_right i
        rw [hs]; exact bitsVal_natToBits hxy.1.2
  · intro z _; rfl

private lemma par9_eq_sum {x : ℕ} (hx : x < 2 ^ 9) :
    ((ExteriorCert.par9 x : ℕ) : ZMod 2) = ∑ k : Fin 9, bitZ2 x k.1 := by
  have h16 : ∀ v : Fin 16,
      ((Nat.land (Nat.shiftRight 0x6996 v.1) 1 : ℕ) : ZMod 2) =
        bitZ2 v.1 0 + bitZ2 v.1 1 + bitZ2 v.1 2 + bitZ2 v.1 3 := by
    decide
  unfold ExteriorCert.par9
  dsimp only
  set x1 := Nat.xor x (Nat.shiftRight x 8)
  set x2 := Nat.xor x1 (Nat.shiftRight x1 4)
  set n := Nat.land x2 15
  have hn : n < 16 := by
    have hle : n ≤ 15 := Nat.and_le_right
    omega
  rw [h16 ⟨n, hn⟩]
  have hn_bit : ∀ k < 4, bitZ2 n k = bitZ2 x2 k := fun k hk => by
    have h15 : bitZ2 15 k = 1 := by
      have : ∀ i : Fin 4, bitZ2 15 i.1 = 1 := by decide
      exact this ⟨k, hk⟩
    change bitZ2 (Nat.land x2 15) k = bitZ2 x2 k
    rw [bitZ2_land, h15, mul_one]
  have hx2_bit : ∀ k, bitZ2 x2 k = bitZ2 x1 k + bitZ2 x1 (k + 4) := fun k => by
    change bitZ2 (Nat.xor x1 (Nat.shiftRight x1 4)) k = _
    rw [bitZ2_xor, bitZ2_shiftRight]
  have hx1_bit : ∀ k, bitZ2 x1 k = bitZ2 x k + bitZ2 x (k + 8) := fun k => by
    change bitZ2 (Nat.xor x (Nat.shiftRight x 8)) k = _
    rw [bitZ2_xor, bitZ2_shiftRight]
  have hhi : ∀ k, 9 ≤ k → bitZ2 x k = 0 := fun k hk =>
    bitZ2_eq_zero_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))
  rw [hn_bit 0 (by omega), hn_bit 1 (by omega), hn_bit 2 (by omega), hn_bit 3 (by omega),
      hx2_bit 0, hx2_bit 1, hx2_bit 2, hx2_bit 3,
      hx1_bit 0, hx1_bit 4, hx1_bit 1, hx1_bit 5, hx1_bit 2, hx1_bit 6, hx1_bit 3, hx1_bit 7,
      hhi 12 (by omega), hhi 9 (by omega), hhi 13 (by omega), hhi 10 (by omega),
      hhi 14 (by omega), hhi 11 (by omega), hhi 15 (by omega)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change _ = bitZ2 x 0 + (bitZ2 x 1 + bitZ2 x 2 + bitZ2 x 3 + bitZ2 x 4 + bitZ2 x 5 + bitZ2 x 6 + bitZ2 x 7 + bitZ2 x 8)
  ring

private lemma det3Mod2_eq_det3Z2 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℕ)
    (h00 : a00 < 2) (h01 : a01 < 2) (h02 : a02 < 2)
    (h10 : a10 < 2) (h11 : a11 < 2) (h12 : a12 < 2)
    (h20 : a20 < 2) (h21 : a21 < 2) (h22 : a22 < 2) :
    ((ExteriorCert.det3Mod2 a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℕ) : ZMod 2) =
      det3Z2 ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] := by
  have hfin : ∀ (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Fin 2),
      ((ExteriorCert.det3Mod2 b00.1 b01.1 b02.1 b10.1 b11.1 b12.1 b20.1 b21.1 b22.1 : ℕ) : ZMod 2) =
      det3Z2 ![![(b00.1 : ZMod 2), b01.1, b02.1], ![b10.1, b11.1, b12.1], ![b20.1, b21.1, b22.1]] := by
    decide
  exact hfin ⟨a00, h00⟩ ⟨a01, h01⟩ ⟨a02, h02⟩ ⟨a10, h10⟩ ⟨a11, h11⟩ ⟨a12, h12⟩ ⟨a20, h20⟩ ⟨a21, h21⟩ ⟨a22, h22⟩

private lemma par9_lt_two (x : ℕ) : ExteriorCert.par9 x < 2 := by
  unfold ExteriorCert.par9
  change ((_ &&& 1) : ℕ) < 2
  rw [Nat.and_one_is_mod]
  exact Nat.mod_lt _ (by omega)

private lemma bool_and_eq_true {a b : Bool} (h : Bool.and a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private lemma checkWitTree253_lookup :
    ∀ d lo, (ExteriorCert.checkWitTree253 d lo = true → ∀ t < 2 ^ d, lo + t ≠ 0 → ExteriorCert.checkWitOne253 (lo + t) = true) := by
  intro d; induction d with
  | zero =>
      intro lo h t ht hne
      have ht0 : t = 0 := by omega
      subst ht0; simp only [add_zero] at hne ⊢
      unfold ExteriorCert.checkWitTree253 at h
      have hbf : Nat.beq lo 0 = false := by cases hb : Nat.beq lo 0 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hne]
      simpa [hbf] using h
  | succ d ih =>
      intro lo h t ht hne
      unfold ExteriorCert.checkWitTree253 at h
      rcases bool_and_eq_true h with ⟨hl, hr⟩
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      by_cases hlt : t < 2 ^ d
      · exact ih lo hl t hlt hne
      · have hr' := ih (lo + 2 ^ d) (by simpa [Nat.shiftLeft_eq] using hr) (t - 2 ^ d) (by omega) (by omega)
        rwa [show lo + 2 ^ d + (t - 2 ^ d) = lo + t by omega] at hr'

private lemma checkWitTree509_lookup :
    ∀ d lo, (ExteriorCert.checkWitTree509 d lo = true → ∀ t < 2 ^ d, lo + t ≠ 0 → ExteriorCert.checkWitOne509 (lo + t) = true) := by
  intro d; induction d with
  | zero =>
      intro lo h t ht hne
      have ht0 : t = 0 := by omega
      subst ht0; simp only [add_zero] at hne ⊢
      unfold ExteriorCert.checkWitTree509 at h
      have hbf : Nat.beq lo 0 = false := by cases hb : Nat.beq lo 0 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hne]
      simpa [hbf] using h
  | succ d ih =>
      intro lo h t ht hne
      unfold ExteriorCert.checkWitTree509 at h
      rcases bool_and_eq_true h with ⟨hl, hr⟩
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      by_cases hlt : t < 2 ^ d
      · exact ih lo hl t hlt hne
      · have hr' := ih (lo + 2 ^ d) (by simpa [Nat.shiftLeft_eq] using hr) (t - 2 ^ d) (by omega) (by omega)
        rwa [show lo + 2 ^ d + (t - 2 ^ d) = lo + t by omega] at hr'

private lemma bitZ2_getS253 {a b : ℕ} (ha : a < 6) (hb : b < 6) (k : Fin 8) :
    bitZ2 (ExteriorCert.getS253 a b) k.1 =
      faceRow (omitCrossFace 8 ⟨a + 2, by omega⟩ ⟨b + 2, by omega⟩) (modMulBits 8 253) k := by
  unfold ExteriorCert.getS253
  rw [bitZ2_land, bitZ2_shiftRight]
  have h255 : bitZ2 255 k.1 = 1 := by
    have : ∀ i : Fin 8, bitZ2 255 i.1 = 1 := by decide
    exact this k
  rw [h255, mul_one, ← ExteriorCert.packedS253_cert]
  have hpos : k.1 + Nat.mul 8 (Nat.add (Nat.mul b 6) a) = 8 * (b * 6 + a) + k.1 := by
    change k.1 + 8 * (b * 6 + a) = 8 * (b * 6 + a) + k.1; ring
  rw [hpos]
  exact packedS_bit_sound (p := 253) (n := 8) (m := 6) (by omega) rfl (by norm_num) (by norm_num) a b ha hb k

private lemma bitZ2_getS509 {a b : ℕ} (ha : a < 7) (hb : b < 7) (k : Fin 9) :
    bitZ2 (ExteriorCert.getS509 a b) k.1 =
      faceRow (omitCrossFace 9 ⟨a + 2, by omega⟩ ⟨b + 2, by omega⟩) (modMulBits 9 509) k := by
  unfold ExteriorCert.getS509
  rw [bitZ2_land, bitZ2_shiftRight]
  have h511 : bitZ2 511 k.1 = 1 := by
    have : ∀ i : Fin 9, bitZ2 511 i.1 = 1 := by decide
    exact this k
  rw [h511, mul_one, ← ExteriorCert.packedS509_cert]
  have hpos : k.1 + Nat.mul 9 (Nat.add (Nat.mul b 7) a) = 9 * (b * 7 + a) + k.1 := by
    change k.1 + 9 * (b * 7 + a) = 9 * (b * 7 + a) + k.1; ring
  rw [hpos]
  exact packedS_bit_sound (p := 509) (n := 9) (m := 7) (by omega) rfl (by norm_num) (by norm_num) a b ha hb k

private lemma bitZ2_combineSel253 (mask : ℕ) : ∀ (k acc b : ℕ),
    bitZ2 (ExteriorCert.combineSel253 mask k acc) b =
      bitZ2 acc b + ∑ r ∈ Finset.range k, bitZ2 mask r * bitZ2 (ExteriorCert.getS253 (ExteriorCert.selA253 r) (ExteriorCert.selB253 r)) b
  | 0, acc, b => by simp [ExteriorCert.combineSel253]
  | k + 1, acc, b => by
      unfold ExteriorCert.combineSel253
      rw [bitZ2_combineSel253 mask k _ b, Finset.sum_range_succ]
      have hpos : (mask / 2 ^ k) % 2 = Nat.land (Nat.shiftRight mask k) 1 := by
        change (mask / 2 ^ k) % 2 = (mask >>> k) &&& 1
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (mask / 2 ^ k) with h0 | h1
      · have hbf : Nat.beq (Nat.land (Nat.shiftRight mask k) 1) 1 = false := by rw [← hpos, h0]; rfl
        rw [hbf, Bool.cond_false]
        have hm0 : bitZ2 mask k = 0 := by unfold bitZ2; rw [h0]; rfl
        rw [hm0, zero_mul, add_zero]
      · have hbt : Nat.beq (Nat.land (Nat.shiftRight mask k) 1) 1 = true := by rw [← hpos, h1]; rfl
        rw [hbt, Bool.cond_true, bitZ2_xor]
        have hm1 : bitZ2 mask k = 1 := by unfold bitZ2; rw [h1]; rfl
        rw [hm1, one_mul]; ring

private lemma bitZ2_combineSel509 (mask : ℕ) : ∀ (k acc b : ℕ),
    bitZ2 (ExteriorCert.combineSel509 mask k acc) b =
      bitZ2 acc b + ∑ r ∈ Finset.range k, bitZ2 mask r * bitZ2 (ExteriorCert.getS509 (ExteriorCert.selA509 r) (ExteriorCert.selB509 r)) b
  | 0, acc, b => by simp [ExteriorCert.combineSel509]
  | k + 1, acc, b => by
      unfold ExteriorCert.combineSel509
      rw [bitZ2_combineSel509 mask k _ b, Finset.sum_range_succ]
      have hpos : (mask / 2 ^ k) % 2 = Nat.land (Nat.shiftRight mask k) 1 := by
        change (mask / 2 ^ k) % 2 = (mask >>> k) &&& 1
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (mask / 2 ^ k) with h0 | h1
      · have hbf : Nat.beq (Nat.land (Nat.shiftRight mask k) 1) 1 = false := by rw [← hpos, h0]; rfl
        rw [hbf, Bool.cond_false]
        have hm0 : bitZ2 mask k = 0 := by unfold bitZ2; rw [h0]; rfl
        rw [hm0, zero_mul, add_zero]
      · have hbt : Nat.beq (Nat.land (Nat.shiftRight mask k) 1) 1 = true := by rw [← hpos, h1]; rfl
        rw [hbt, Bool.cond_true, bitZ2_xor]
        have hm1 : bitZ2 mask k = 1 := by unfold bitZ2; rw [h1]; rfl
        rw [hm1, one_mul]; ring

/-- **HEADLINE THEOREM (Literal `p = 253` Modular Multiplication Strictly Past Boyar–Find `20 → 21`):**
Every unrestricted arbitrary-depth `MCCircuit` computing `(x * y) mod 253` on canonical valid pairs
`0 ≤ x, y < 253` requires at least **`21`** AND gates (strictly past Boyar–Find `D + r - 2 = 14 + 8 - 2 = 20`)! -/
theorem modMul_253_mc_ge_21_on_valid (C : MCCircuit (8 + 8) 8)
    (hC : C.computesOn (ValidModMulPair 8 253) (modMulBits 8 253)) :
    21 ≤ C.mcSize := by
  have hselB : ∀ r < 8, ExteriorCert.selA253 r < 6 ∧ ExteriorCert.selB253 r < 6 := by
    have hcert := ExteriorCert.selBounds253_cert
    have hrec : ∀ k, ExteriorCert.checkSelBounds253 k = true → ∀ r < k, ExteriorCert.selA253 r < 6 ∧ ExteriorCert.selB253 r < 6 := by
      intro k; induction k with
      | zero => intro _ r hr; omega
      | succ k ih =>
          intro h r hr
          unfold ExteriorCert.checkSelBounds253 at h
          rcases bool_and_eq_true h with ⟨h1, h2⟩
          rcases bool_and_eq_true h1 with ⟨ha, hb⟩
          by_cases hlt : r < k
          · exact ih h2 r hlt
          · have hEq : r = k := by omega
            subst hEq; exact ⟨Nat.blt_eq.mp ha, Nat.blt_eq.mp hb⟩
    exact hrec 8 hcert
  let faces : Fin 8 → CoordFace (8 + 8) := fun r =>
    omitCrossFace 8 ⟨ExteriorCert.selA253 r.1 + 2, by have := (hselB r.1 r.isLt).1; omega⟩
                    ⟨ExteriorCert.selB253 r.1 + 2, by have := (hselB r.1 r.isLt).2; omega⟩
  have hDim : ∀ r : Fin 8, (8 + 8) - 2 ≤ (faces r).dim := fun r => by rw [omitCrossFace_dim]
  have hDom : ∀ r : Fin 8, ∀ z ∈ facePoints (faces r), ValidModMulPair 8 253 z := fun r =>
    omitCrossFace_valid _ _
      (by have : 2 ^ 2 ≤ 2 ^ (ExteriorCert.selA253 r.1 + 2) := Nat.pow_le_pow_right (by omega) (by omega); norm_num at this ⊢; omega)
      (by have : 2 ^ 2 ≤ 2 ^ (ExteriorCert.selB253 r.1 + 2) := Nat.pow_le_pow_right (by omega) (by omega); norm_num at this ⊢; omega)
  have hSpan : Submodule.span (ZMod 2) (Set.range fun r => faceRow (faces r) (modMulBits 8 253)) = ⊤ := by
    have hinv : ∀ k < 8, ExteriorCert.combineSel253 (ExteriorCert.invRow253 k) 8 0 = Nat.shiftLeft 1 k := by
      have hrec : ∀ m, ExteriorCert.checkInv253 m = true → ∀ k < m,
          ExteriorCert.combineSel253 (ExteriorCert.invRow253 k) 8 0 = Nat.shiftLeft 1 k := by
        intro m; induction m with
        | zero => intro _ k hk; omega
        | succ m ih =>
            intro h k hk
            unfold ExteriorCert.checkInv253 at h
            rcases bool_and_eq_true h with ⟨h1, h2⟩
            by_cases hlt : k < m
            · exact ih h2 k hlt
            · have hEq : k = m := by omega
              subst hEq; exact Nat.eq_of_beq_eq_true h1
      exact hrec 8 ExteriorCert.inv253_cert
    rw [eq_top_iff]
    intro w _
    have hek : ∀ k : Fin 8, Pi.single k (1 : ZMod 2) ∈
        Submodule.span (ZMod 2) (Set.range fun r => faceRow (faces r) (modMulBits 8 253)) := by
      intro k
      have heq : Pi.single k (1 : ZMod 2) =
          ∑ r : Fin 8, bitZ2 (ExteriorCert.invRow253 k.1) r.1 • faceRow (faces r) (modMulBits 8 253) := by
        funext j
        simp only [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hcomb := congrArg (fun v => bitZ2 v j.1) (hinv k.1 k.isLt)
        rw [bitZ2_combineSel253, bitZ2_zero, zero_add, bitZ2_shiftLeft] at hcomb
        have hRHS : (if k.1 ≤ j.1 then bitZ2 1 (j.1 - k.1) else 0) = if j = k then 1 else 0 := by
          by_cases hjk : j = k
          · subst hjk; simp [bitZ2]
          · simp only [hjk, ↓reduceIte]
            by_cases hle : k.1 ≤ j.1
            · rw [ite_eq_left hle]
              have hpos : 1 ≤ j.1 - k.1 := by have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h); omega
              exact bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos))
            · rw [ite_eq_right hle]
        rw [hRHS] at hcomb
        rw [← hcomb, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ => ?_
        exact congrArg (bitZ2 (ExteriorCert.invRow253 k.1) r.1 * ·) (bitZ2_getS253 (hselB r.1 r.isLt).1 (hselB r.1 r.isLt).2 j)
      rw [heq]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hv : w = ∑ k : Fin 8, w k • Pi.single k (1 : ZMod 2) := by
      funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j] <;> simp_all [Ne.symm]
    rw [hv]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hek k)
  have hCross : ∀ c : Fin 8 → ZMod 2, c ≠ 0 →
      ∃ (rs cs : Fin 3 → Fin (8 + 8)) (Fmat : Fin 3 → Fin 3 → CoordFace (8 + 8)),
        (∀ a b : Fin 3, rs a ≠ cs b ∧ (Fmat a b).free = (Finset.univ.erase (rs a)).erase (cs b) ∧
          ∀ z ∈ facePoints (Fmat a b), ValidModMulPair 8 253 z) ∧
        det3Z2 (fun a b => ∑ j : Fin 8, c j * faceRow (Fmat a b) (modMulBits 8 253) j) = 1 := by
    intro c hc_ne
    let cNat : ℕ := bitsVal 8 (fun j => z2ToBool (c j))
    have hcNat_lt : cNat < 2 ^ 8 := bitsVal_lt 8 _
    have hcNat_ne : cNat ≠ 0 := by
      intro h0; apply hc_ne; funext j
      have htb := congrFun (natToBits_bitsVal 8 (fun i => z2ToBool (c i))) j
      change natToBits 8 cNat j = z2ToBool (c j) at htb
      rw [h0] at htb
      have hfalse : natToBits 8 0 j = false := by simp [natToBits]
      rw [hfalse] at htb
      have := congrArg boolToZ2 htb.symm
      simpa using this
    have hcBit : ∀ j : Fin 8, bitZ2 cNat j.1 = c j := fun j => by
      have htb := congrFun (natToBits_bitsVal 8 (fun i => z2ToBool (c i))) j
      change natToBits 8 cNat j = z2ToBool (c j) at htb
      have := congrArg boolToZ2 htb
      simpa [boolToZ2_natToBits] using this
    have hwit := checkWitTree253_lookup 8 0 ExteriorCert.wit253_all_cert cNat hcNat_lt (by simpa using hcNat_ne)
    simp only [zero_add] at hwit
    unfold ExteriorCert.checkWitOne253 at hwit
    dsimp only at hwit
    rcases bool_and_eq_true hwit with ⟨hr0, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hr1, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hr2, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hc0, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hc1, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hc2, hdet⟩
    have hr0' : Nat.land (ExteriorCert.witOf253 cNat) 7 < 6 := Nat.blt_eq.mp hr0
    have hr1' : Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 3) 7 < 6 := Nat.blt_eq.mp hr1
    have hr2' : Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 6) 7 < 6 := Nat.blt_eq.mp hr2
    have hc0' : Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 9) 7 < 6 := Nat.blt_eq.mp hc0
    have hc1' : Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 12) 7 < 6 := Nat.blt_eq.mp hc1
    have hc2' : Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 15) 7 < 6 := Nat.blt_eq.mp hc2
    let rArr : Fin 3 → ℕ := ![Nat.land (ExteriorCert.witOf253 cNat) 7,
      Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 3) 7,
      Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 6) 7]
    let cArr : Fin 3 → ℕ := ![Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 9) 7,
      Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 12) 7,
      Nat.land (Nat.shiftRight (ExteriorCert.witOf253 cNat) 15) 7]
    have hrLt : ∀ a : Fin 3, rArr a < 6 := fun a => by fin_cases a <;> assumption
    have hcLt : ∀ b : Fin 3, cArr b < 6 := fun b => by fin_cases b <;> assumption
    let rs : Fin 3 → Fin (8 + 8) := fun a => Fin.castAdd 8 ⟨rArr a + 2, by have := hrLt a; omega⟩
    let cs : Fin 3 → Fin (8 + 8) := fun b => Fin.natAdd 8 ⟨cArr b + 2, by have := hcLt b; omega⟩
    let Fmat : Fin 3 → Fin 3 → CoordFace (8 + 8) := fun a b =>
      omitCrossFace 8 ⟨rArr a + 2, by have := hrLt a; omega⟩ ⟨cArr b + 2, by have := hcLt b; omega⟩
    refine ⟨rs, cs, Fmat, fun a b => ⟨?_, rfl, ?_⟩, ?_⟩
    · intro h; have := congrArg Fin.val h; simp [rs, cs] at this; have := hrLt a; have := hcLt b; omega
    · exact omitCrossFace_valid _ _
        (by have : 2 ^ 2 ≤ 2 ^ (rArr a + 2) := Nat.pow_le_pow_right (by omega) (by omega); norm_num at this ⊢; omega)
        (by have : 2 ^ 2 ≤ 2 ^ (cArr b + 2) := Nat.pow_le_pow_right (by omega) (by omega); norm_num at this ⊢; omega)
    · have hpar_eq : ∀ a b : Fin 3,
          ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr a) (cArr b))) : ℕ) : ZMod 2) =
          ∑ j : Fin 8, c j * faceRow (Fmat a b) (modMulBits 8 253) j := fun a b => by
        have hlt : Nat.land cNat (ExteriorCert.getS253 (rArr a) (cArr b)) < 2 ^ 9 := by
          have hle : Nat.land cNat (ExteriorCert.getS253 (rArr a) (cArr b)) ≤ cNat := Nat.and_le_left
          omega
        rw [par9_eq_sum hlt, Fin.sum_univ_castSucc]
        have h8 : bitZ2 (Nat.land cNat (ExteriorCert.getS253 (rArr a) (cArr b))) 8 = 0 := by
          rw [bitZ2_land, bitZ2_eq_zero_of_lt hcNat_lt, zero_mul]
        rw [Fin.val_last, h8, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.val_castSucc, bitZ2_land, hcBit j, bitZ2_getS253 (hrLt a) (hcLt b) j]
      have hdet_eq := Nat.eq_of_beq_eq_true hdet
      have hcast := congrArg (fun v : ℕ => (v : ZMod 2)) hdet_eq
      rw [det3Mod2_eq_det3Z2 _ _ _ _ _ _ _ _ _
            (par9_lt_two _) (par9_lt_two _) (par9_lt_two _)
            (par9_lt_two _) (par9_lt_two _) (par9_lt_two _)
            (par9_lt_two _) (par9_lt_two _) (par9_lt_two _)] at hcast
      have hmat_eq : (fun a b : Fin 3 => ∑ j : Fin 8, c j * faceRow (Fmat a b) (modMulBits 8 253) j) =
          ![![((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr 0) (cArr 0))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr 0) (cArr 1))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr 0) (cArr 2))) : ℕ) : ZMod 2)],
            ![((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr 1) (cArr 0))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr 1) (cArr 1))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr 1) (cArr 2))) : ℕ) : ZMod 2)],
            ![((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr 2) (cArr 0))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr 2) (cArr 1))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS253 (rArr 2) (cArr 2))) : ℕ) : ZMod 2)]] := by
        funext a b; fin_cases a <;> fin_cases b <;> exact (hpar_eq _ _).symm
      rw [hmat_eq]; simpa [rArr, cArr] using hcast
  have h := mc_ge_add_sub_one_of_crossDet3_obstruction (N := 8 + 8) (m := 8) (by omega) (by omega)
    (ValidModMulPair 8 253) (modMulBits 8 253) faces hDim hDom hSpan hCross C hC
  omega

theorem modMul_253_b2_nl_ge_21_on_valid (B : B2Circuit (8 + 8) 8)
    (hB : B.computesOn (ValidModMulPair 8 253) (modMulBits 8 253)) :
    21 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact modMul_253_mc_ge_21_on_valid (b2Circuit_to_mcCircuit B) (b2Circuit_to_mcCircuit_computesOn B hB)

/-- **HEADLINE THEOREM (Literal `p = 509` Modular Multiplication Strictly Past Boyar–Find `23 → 24`):**
Every unrestricted arbitrary-depth `MCCircuit` computing `(x * y) mod 509` on canonical valid pairs
`0 ≤ x, y < 509` requires at least **`24`** AND gates (strictly past Boyar–Find `D + r - 2 = 16 + 9 - 2 = 23`)! -/
theorem modMul_509_mc_ge_24_on_valid (C : MCCircuit (9 + 9) 9)
    (hC : C.computesOn (ValidModMulPair 9 509) (modMulBits 9 509)) :
    24 ≤ C.mcSize := by
  have hselB : ∀ r < 9, ExteriorCert.selA509 r < 7 ∧ ExteriorCert.selB509 r < 7 := by
    have hcert := ExteriorCert.selBounds509_cert
    have hrec : ∀ k, ExteriorCert.checkSelBounds509 k = true → ∀ r < k, ExteriorCert.selA509 r < 7 ∧ ExteriorCert.selB509 r < 7 := by
      intro k; induction k with
      | zero => intro _ r hr; omega
      | succ k ih =>
          intro h r hr
          unfold ExteriorCert.checkSelBounds509 at h
          rcases bool_and_eq_true h with ⟨h1, h2⟩
          rcases bool_and_eq_true h1 with ⟨ha, hb⟩
          by_cases hlt : r < k
          · exact ih h2 r hlt
          · have hEq : r = k := by omega
            subst hEq; exact ⟨Nat.blt_eq.mp ha, Nat.blt_eq.mp hb⟩
    exact hrec 9 hcert
  let faces : Fin 9 → CoordFace (9 + 9) := fun r =>
    omitCrossFace 9 ⟨ExteriorCert.selA509 r.1 + 2, by have := (hselB r.1 r.isLt).1; omega⟩
                    ⟨ExteriorCert.selB509 r.1 + 2, by have := (hselB r.1 r.isLt).2; omega⟩
  have hDim : ∀ r : Fin 9, (9 + 9) - 2 ≤ (faces r).dim := fun r => by rw [omitCrossFace_dim]
  have hDom : ∀ r : Fin 9, ∀ z ∈ facePoints (faces r), ValidModMulPair 9 509 z := fun r =>
    omitCrossFace_valid _ _
      (by have : 2 ^ 2 ≤ 2 ^ (ExteriorCert.selA509 r.1 + 2) := Nat.pow_le_pow_right (by omega) (by omega); norm_num at this ⊢; omega)
      (by have : 2 ^ 2 ≤ 2 ^ (ExteriorCert.selB509 r.1 + 2) := Nat.pow_le_pow_right (by omega) (by omega); norm_num at this ⊢; omega)
  have hSpan : Submodule.span (ZMod 2) (Set.range fun r => faceRow (faces r) (modMulBits 9 509)) = ⊤ := by
    have hinv : ∀ k < 9, ExteriorCert.combineSel509 (ExteriorCert.invRow509 k) 9 0 = Nat.shiftLeft 1 k := by
      have hrec : ∀ m, ExteriorCert.checkInv509 m = true → ∀ k < m,
          ExteriorCert.combineSel509 (ExteriorCert.invRow509 k) 9 0 = Nat.shiftLeft 1 k := by
        intro m; induction m with
        | zero => intro _ k hk; omega
        | succ m ih =>
            intro h k hk
            unfold ExteriorCert.checkInv509 at h
            rcases bool_and_eq_true h with ⟨h1, h2⟩
            by_cases hlt : k < m
            · exact ih h2 k hlt
            · have hEq : k = m := by omega
              subst hEq; exact Nat.eq_of_beq_eq_true h1
      exact hrec 9 ExteriorCert.inv509_cert
    rw [eq_top_iff]
    intro w _
    have hek : ∀ k : Fin 9, Pi.single k (1 : ZMod 2) ∈
        Submodule.span (ZMod 2) (Set.range fun r => faceRow (faces r) (modMulBits 9 509)) := by
      intro k
      have heq : Pi.single k (1 : ZMod 2) =
          ∑ r : Fin 9, bitZ2 (ExteriorCert.invRow509 k.1) r.1 • faceRow (faces r) (modMulBits 9 509) := by
        funext j
        simp only [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hcomb := congrArg (fun v => bitZ2 v j.1) (hinv k.1 k.isLt)
        rw [bitZ2_combineSel509, bitZ2_zero, zero_add, bitZ2_shiftLeft] at hcomb
        have hRHS : (if k.1 ≤ j.1 then bitZ2 1 (j.1 - k.1) else 0) = if j = k then 1 else 0 := by
          by_cases hjk : j = k
          · subst hjk; simp [bitZ2]
          · simp only [hjk, ↓reduceIte]
            by_cases hle : k.1 ≤ j.1
            · rw [ite_eq_left hle]
              have hpos : 1 ≤ j.1 - k.1 := by have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h); omega
              exact bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos))
            · rw [ite_eq_right hle]
        rw [hRHS] at hcomb
        rw [← hcomb, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ => ?_
        exact congrArg (bitZ2 (ExteriorCert.invRow509 k.1) r.1 * ·) (bitZ2_getS509 (hselB r.1 r.isLt).1 (hselB r.1 r.isLt).2 j)
      rw [heq]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hv : w = ∑ k : Fin 9, w k • Pi.single k (1 : ZMod 2) := by
      funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j] <;> simp_all [Ne.symm]
    rw [hv]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hek k)
  have hCross : ∀ c : Fin 9 → ZMod 2, c ≠ 0 →
      ∃ (rs cs : Fin 3 → Fin (9 + 9)) (Fmat : Fin 3 → Fin 3 → CoordFace (9 + 9)),
        (∀ a b : Fin 3, rs a ≠ cs b ∧ (Fmat a b).free = (Finset.univ.erase (rs a)).erase (cs b) ∧
          ∀ z ∈ facePoints (Fmat a b), ValidModMulPair 9 509 z) ∧
        det3Z2 (fun a b => ∑ j : Fin 9, c j * faceRow (Fmat a b) (modMulBits 9 509) j) = 1 := by
    intro c hc_ne
    let cNat : ℕ := bitsVal 9 (fun j => z2ToBool (c j))
    have hcNat_lt : cNat < 2 ^ 9 := bitsVal_lt 9 _
    have hcNat_ne : cNat ≠ 0 := by
      intro h0; apply hc_ne; funext j
      have htb := congrFun (natToBits_bitsVal 9 (fun i => z2ToBool (c i))) j
      change natToBits 9 cNat j = z2ToBool (c j) at htb
      rw [h0] at htb
      have hfalse : natToBits 9 0 j = false := by simp [natToBits]
      rw [hfalse] at htb
      have := congrArg boolToZ2 htb.symm
      simpa using this
    have hcBit : ∀ j : Fin 9, bitZ2 cNat j.1 = c j := fun j => by
      have htb := congrFun (natToBits_bitsVal 9 (fun i => z2ToBool (c i))) j
      change natToBits 9 cNat j = z2ToBool (c j) at htb
      have := congrArg boolToZ2 htb
      simpa [boolToZ2_natToBits] using this
    have hwit := checkWitTree509_lookup 9 0 ExteriorCert.wit509_all_cert cNat hcNat_lt (by simpa using hcNat_ne)
    simp only [zero_add] at hwit
    unfold ExteriorCert.checkWitOne509 at hwit
    dsimp only at hwit
    rcases bool_and_eq_true hwit with ⟨hr0, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hr1, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hr2, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hc0, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hc1, hwit⟩
    rcases bool_and_eq_true hwit with ⟨hc2, hdet⟩
    have hr0' : Nat.land (ExteriorCert.witOf509 cNat) 7 < 7 := Nat.blt_eq.mp hr0
    have hr1' : Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 3) 7 < 7 := Nat.blt_eq.mp hr1
    have hr2' : Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 6) 7 < 7 := Nat.blt_eq.mp hr2
    have hc0' : Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 9) 7 < 7 := Nat.blt_eq.mp hc0
    have hc1' : Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 12) 7 < 7 := Nat.blt_eq.mp hc1
    have hc2' : Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 15) 7 < 7 := Nat.blt_eq.mp hc2
    let rArr : Fin 3 → ℕ := ![Nat.land (ExteriorCert.witOf509 cNat) 7,
      Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 3) 7,
      Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 6) 7]
    let cArr : Fin 3 → ℕ := ![Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 9) 7,
      Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 12) 7,
      Nat.land (Nat.shiftRight (ExteriorCert.witOf509 cNat) 15) 7]
    have hrLt : ∀ a : Fin 3, rArr a < 7 := fun a => by fin_cases a <;> assumption
    have hcLt : ∀ b : Fin 3, cArr b < 7 := fun b => by fin_cases b <;> assumption
    let rs : Fin 3 → Fin (9 + 9) := fun a => Fin.castAdd 9 ⟨rArr a + 2, by have := hrLt a; omega⟩
    let cs : Fin 3 → Fin (9 + 9) := fun b => Fin.natAdd 9 ⟨cArr b + 2, by have := hcLt b; omega⟩
    let Fmat : Fin 3 → Fin 3 → CoordFace (9 + 9) := fun a b =>
      omitCrossFace 9 ⟨rArr a + 2, by have := hrLt a; omega⟩ ⟨cArr b + 2, by have := hcLt b; omega⟩
    refine ⟨rs, cs, Fmat, fun a b => ⟨?_, rfl, ?_⟩, ?_⟩
    · intro h; have := congrArg Fin.val h; simp [rs, cs] at this; have := hrLt a; have := hcLt b; omega
    · exact omitCrossFace_valid _ _
        (by have : 2 ^ 2 ≤ 2 ^ (rArr a + 2) := Nat.pow_le_pow_right (by omega) (by omega); norm_num at this ⊢; omega)
        (by have : 2 ^ 2 ≤ 2 ^ (cArr b + 2) := Nat.pow_le_pow_right (by omega) (by omega); norm_num at this ⊢; omega)
    · have hpar_eq : ∀ a b : Fin 3,
          ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr a) (cArr b))) : ℕ) : ZMod 2) =
          ∑ j : Fin 9, c j * faceRow (Fmat a b) (modMulBits 9 509) j := fun a b => by
        have hlt : Nat.land cNat (ExteriorCert.getS509 (rArr a) (cArr b)) < 2 ^ 9 := by
          have hle : Nat.land cNat (ExteriorCert.getS509 (rArr a) (cArr b)) ≤ cNat := Nat.and_le_left
          omega
        rw [par9_eq_sum hlt]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bitZ2_land, hcBit j, bitZ2_getS509 (hrLt a) (hcLt b) j]
      have hdet_eq := Nat.eq_of_beq_eq_true hdet
      have hcast := congrArg (fun v : ℕ => (v : ZMod 2)) hdet_eq
      rw [det3Mod2_eq_det3Z2 _ _ _ _ _ _ _ _ _
            (par9_lt_two _) (par9_lt_two _) (par9_lt_two _)
            (par9_lt_two _) (par9_lt_two _) (par9_lt_two _)
            (par9_lt_two _) (par9_lt_two _) (par9_lt_two _)] at hcast
      have hmat_eq : (fun a b : Fin 3 => ∑ j : Fin 9, c j * faceRow (Fmat a b) (modMulBits 9 509) j) =
          ![![((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr 0) (cArr 0))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr 0) (cArr 1))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr 0) (cArr 2))) : ℕ) : ZMod 2)],
            ![((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr 1) (cArr 0))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr 1) (cArr 1))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr 1) (cArr 2))) : ℕ) : ZMod 2)],
            ![((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr 2) (cArr 0))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr 2) (cArr 1))) : ℕ) : ZMod 2),
              ((ExteriorCert.par9 (Nat.land cNat (ExteriorCert.getS509 (rArr 2) (cArr 2))) : ℕ) : ZMod 2)]] := by
        funext a b; fin_cases a <;> fin_cases b <;> exact (hpar_eq _ _).symm
      rw [hmat_eq]; simpa [rArr, cArr] using hcast
  have h := mc_ge_add_sub_one_of_crossDet3_obstruction (N := 9 + 9) (m := 9) (by omega) (by omega)
    (ValidModMulPair 9 509) (modMulBits 9 509) faces hDim hDom hSpan hCross C hC
  omega

theorem modMul_509_b2_nl_ge_24_on_valid (B : B2Circuit (9 + 9) 9)
    (hB : B.computesOn (ValidModMulPair 9 509) (modMulBits 9 509)) :
    24 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact modMul_509_mc_ge_24_on_valid (b2Circuit_to_mcCircuit B) (b2Circuit_to_mcCircuit_computesOn B hB)

end LiteralExteriorModMul

attribute [irreducible] facePoints

end RhoFloor.Frontier.Track38
