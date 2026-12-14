module

public import BeyondDegUnaryEC.BiasSharingExpansion

/-!
# Unrestricted Arbitrary-Depth Multi-Output Bias-Sharing Theorem (`MCCircuit` & `B2Circuit`)

Embedded pure-Mathlib4 non-quadratic bias-sharing engine (Part 2, strictly `< 6,000` lines):
1. Exact `B2Circuit → MCCircuit` nonlinear-gate simulation (`b2Circuit_to_mcCircuit`).
2. Analytic two-expression pairing and simultaneous-flip contradiction across all 9 class pairs,
   yielding `sharing_mcCircuit_ge_d_add_m` and `sharing_b2Circuit_nl_ge_d_add_m` (`d + m`, `m ≥ 3`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536

namespace BeyondDegUnaryEC.BiasSharing

open BeyondDegUnaryEC

open scoped BigOperators Matrix Polynomial
open Polynomial Finset

section B2ToMCBridge
def mcAffConst {k : ℕ} (c : Bool) : MCAffine k := ⟨c, fun _ => false⟩
def mcAffVar {k : ℕ} (i : Fin k) : MCAffine k := ⟨false, fun j => j == i⟩
def mcAffNot {k : ℕ} (L : MCAffine k) : MCAffine k := ⟨!L.const, L.mask⟩
def mcAffAdd {k : ℕ} (L₁ L₂ : MCAffine k) : MCAffine k :=
  ⟨xor L₁.const L₂.const, fun i => xor (L₁.mask i) (L₂.mask i)⟩
def mcAffCastSucc {k : ℕ} (L : MCAffine k) : MCAffine (k + 1) :=
  ⟨L.const, Fin.snoc (α := fun _ => Bool) L.mask false⟩

private lemma mcAffConst_eval {k : ℕ} (c : Bool) (v : Fin k → Bool) :
    (mcAffConst c).eval v = c := by
  apply boolToZ2_injective
  rw [mcAffine_eval_z2]; simp [mcAffConst, boolToZ2]

private lemma mcAffVar_eval {k : ℕ} (i : Fin k) (v : Fin k → Bool) :
    (mcAffVar i).eval v = v i := by
  apply boolToZ2_injective
  rw [mcAffine_eval_z2]
  simp only [mcAffVar, boolToZ2, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : (j == i) = false := beq_false_of_ne hji
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma mcAffNot_eval' {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) :
    (mcAffNot L).eval v = !(L.eval v) := by
  apply boolToZ2_injective
  rw [boolToZ2_not, mcAffine_eval_z2, mcAffine_eval_z2]
  simp only [mcAffNot, boolToZ2_not]; ring

private lemma mcAffAdd_eval {k : ℕ} (L₁ L₂ : MCAffine k) (v : Fin k → Bool) :
    (mcAffAdd L₁ L₂).eval v = xor (L₁.eval v) (L₂.eval v) := by
  apply boolToZ2_injective
  rw [boolToZ2_xor, mcAffine_eval_z2, mcAffine_eval_z2, mcAffine_eval_z2]
  simp only [mcAffAdd, boolToZ2_xor]
  have hsum : ∑ i : Fin k, (boolToZ2 (L₁.mask i) + boolToZ2 (L₂.mask i)) * boolToZ2 (v i) =
      (∑ i : Fin k, boolToZ2 (L₁.mask i) * boolToZ2 (v i)) +
      (∑ i : Fin k, boolToZ2 (L₂.mask i) * boolToZ2 (v i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

private lemma mcAffCastSucc_eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) (b : Bool) :
    (mcAffCastSucc L).eval (Fin.snoc (α := fun _ => Bool) v b) = L.eval v := by
  apply boolToZ2_injective
  rw [mcAffine_eval_z2, mcAffine_eval_z2, Fin.sum_univ_castSucc]
  simp [mcAffCastSucc, boolToZ2]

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
      { mcSize := 0
        prog := .nil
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
        { mcSize := acc.mcSize + 1
          prog := .snoc acc.prog ⟨gL, gR⟩
          env := b2WireLastCases outAff (fun w => mcAffCastSucc (acc.env w)) }
      else
        let c0 : MCAffine (n + acc.mcSize) := mcAffConst (line.op false false)
        let termL := if line.op true false != line.op false false then aL else mcAffConst false
        let termR := if line.op false true != line.op false false then aR else mcAffConst false
        let outAff := mcAffAdd c0 (mcAffAdd termL termR)
        { mcSize := acc.mcSize
          prog := acc.prog
          env := b2WireLastCases outAff acc.env }

private lemma b2ProgramToMCAcc_spec {n : ℕ} : ∀ {g : ℕ} (P : B2Program n g),
    (b2ProgramToMCAcc P).mcSize = P.nonlinearGateCount ∧
    ∀ (x : Fin n → Bool) (w : B2Wire n g),
      ((b2ProgramToMCAcc P).env w).eval ((b2ProgramToMCAcc P).prog.evalWires x) = P.trace x w
  | 0, .empty => by
      refine ⟨by simp [b2ProgramToMCAcc, B2Program.nonlinearGateCount], fun x w => ?_⟩
      cases w with
      | input i =>
          simp only [b2ProgramToMCAcc, mcAffVar_eval, MCProgram.evalWires, B2Program.trace]; rfl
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
            { mcSize := acc.mcSize + 1
              prog := .snoc acc.prog ⟨gL, gR⟩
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
            · simp only [b2WireLastCases, Fin.lastCases_last, MCProgram.evalWires,
                B2Program.trace, B2Program.eval]
              have hL : gL.eval (acc.prog.evalWires x) =
                  xor (andTypeFlipL line.op) (prev.trace x line.left) := by
                dsimp only [gL]
                cases hfl : andTypeFlipL line.op
                · simp [acc, hev x line.left]
                · simp [mcAffNot_eval', acc, hev x line.left]
              have hR : gR.eval (acc.prog.evalWires x) =
                  xor (andTypeFlipR line.op) (prev.trace x line.right) := by
                dsimp only [gR]
                cases hfr : andTypeFlipR line.op
                · simp [acc, hev x line.right]
                · simp [mcAffNot_eval', acc, hev x line.right]
              have htop : outAff.eval
                    (Fin.snoc (α := fun _ => Bool) (acc.prog.evalWires x)
                      (gL.eval (acc.prog.evalWires x) && gR.eval (acc.prog.evalWires x))) =
                  line.op (prev.trace x line.left) (prev.trace x line.right) := by
                dsimp only [outAff, outAff0]
                rw [hL, hR, andType_b2Op_explicit line.op hAnd]
                cases hc : andTypeConst line.op
                · simp [mcAffVar_eval]
                · simp [mcAffNot_eval', mcAffVar_eval]
              rw [htop]
              cases line.left <;> cases line.right <;> rfl
            · intro u'
              simp only [b2WireLastCases, Fin.lastCases_castSucc, MCProgram.evalWires,
                B2Program.trace, B2Program.eval]
              rw [mcAffCastSucc_eval, hev x (.gate u')]; rfl
      · have hAndF : isAndTypeB2Op line.op = false := Bool.eq_false_iff.mpr hAnd
        let acc := b2ProgramToMCAcc prev
        let c0 : MCAffine (n + acc.mcSize) := mcAffConst (line.op false false)
        let termL := if line.op true false != line.op false false then acc.env line.left else mcAffConst false
        let termR := if line.op false true != line.op false false then acc.env line.right else mcAffConst false
        let outAff := mcAffAdd c0 (mcAffAdd termL termR)
        have hdef : b2ProgramToMCAcc (.gate prev line) =
            { mcSize := acc.mcSize
              prog := acc.prog
              env := b2WireLastCases outAff acc.env } := by
          simp only [b2ProgramToMCAcc, hAndF, Bool.false_eq_true, ↓reduceIte, acc, c0, termL, termR, outAff]
        rw [hdef]
        refine ⟨by simp [hnl, hAndF, acc, hcnt], fun x w => ?_⟩
        cases w with
        | input i => exact hev x (.input i)
        | gate u =>
            refine Fin.lastCases ?_ ?_ u
            · simp only [b2WireLastCases, Fin.lastCases_last, B2Program.trace, B2Program.eval,
                outAff, c0, termL, termR]
              rw [mcAffAdd_eval, mcAffAdd_eval, mcAffConst_eval]
              have hL : (if (line.op true false != line.op false false) = true then acc.env line.left
                  else mcAffConst false).eval (acc.prog.evalWires x) =
                  ((line.op true false != line.op false false) && prev.trace x line.left) := by
                cases hc : (line.op true false != line.op false false) <;>
                  simp [mcAffConst_eval, acc, hev x line.left]
              have hR : (if (line.op false true != line.op false false) = true then acc.env line.right
                  else mcAffConst false).eval (acc.prog.evalWires x) =
                  ((line.op false true != line.op false false) && prev.trace x line.right) := by
                cases hc : (line.op false true != line.op false false) <;>
                  simp [mcAffConst_eval, acc, hev x line.right]
              rw [hL, hR, ← nonAndType_b2Op_affine line.op hAndF]
              cases line.left <;> cases line.right <;> rfl
            · intro u'
              simp only [b2WireLastCases, Fin.lastCases_castSucc, B2Program.trace, B2Program.eval]
              exact hev x (.gate u')

def b2Circuit_to_mcCircuit {n m : ℕ} (C : B2Circuit n m) : MCCircuit n m :=
  let acc := b2ProgramToMCAcc C.program
  { mcSize := acc.mcSize
    prog := acc.prog
    outputs := fun j => acc.env (C.outputs j) }

theorem b2Circuit_to_mcCircuit_mcSize {n m : ℕ} (C : B2Circuit n m) :
    (b2Circuit_to_mcCircuit C).mcSize = C.nonlinearGateCount :=
  (b2ProgramToMCAcc_spec C.program).1

theorem b2Circuit_to_mcCircuit_computes {n m : ℕ} {F : (Fin n → Bool) → Fin m → Bool}
    (C : B2Circuit n m) (hC : C.computes F) :
    (b2Circuit_to_mcCircuit C).computes F := by
  intro x; funext j
  change ((b2ProgramToMCAcc C.program).env (C.outputs j)).eval
      ((b2ProgramToMCAcc C.program).prog.evalWires x) = F x j
  rw [(b2ProgramToMCAcc_spec C.program).2 x (C.outputs j)]
  exact congrFun (hC x) j


end B2ToMCBridge

/-! ## Section 5: Two-Expression Pairing, Simultaneous-Flip Contradiction, & Abstract Sharing Theorems -/

section Section5SharingTheorems

open scoped Classical

/-- Joint randomness for the coupled two-expression expansion:
two independent terminal bit-pairs `(pT₁, pT₂)` and one shared helper random vector `ω`. -/
abbrev PairRand (h : ℕ) := BitPair × BitPair × HelperRand h

lemma card_pairRand (h : ℕ) : Fintype.card (PairRand h) = 4 ^ (h + 2) := by
  simp [PairRand, pow_add]; ring

private lemma sum_pairRand {h : ℕ} (f : PairRand h → ℚ) :
    ∑ ξ : PairRand h, f ξ =
      ∑ p1 : BitPair, ∑ p2 : BitPair, ∑ ω : HelperRand h, f (p1, p2, ω) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  exact Fintype.sum_prod_type (fun q : BitPair × HelperRand h => f (p1, q))

private lemma td_q1_add_mem {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    (td : TwoTargetData V S) {w : X → ZMod 2} (hw : w ∈ V) :
    td.q₁ + w ∈ S ∧ td.q₁ + w ∉ V := by
  refine ⟨S.add_mem td.hq₁_mem (hVS hw), fun hmem => td.hq₁_notV ?_⟩
  have heq : td.q₁ = (td.q₁ + w) + w := by
    funext x; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
  rw [heq]; exact V.add_mem hmem hw

private lemma td_q2_add_mem {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    (td : TwoTargetData V S) {w : X → ZMod 2} (hw : w ∈ V ⊔ Submodule.span (ZMod 2) {td.q₁}) :
    td.q₂ + w ∈ S ∧ td.q₂ + w ∉ V := by
  have hW₂S : V ⊔ Submodule.span (ZMod 2) {td.q₁} ≤ S :=
    sup_le hVS (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr td.hq₁_mem))
  refine ⟨S.add_mem td.hq₂_mem (hW₂S hw), fun hmem => td.hq₂_notVq₁ ?_⟩
  have heq : td.q₂ = (td.q₂ + w) + w := by
    funext x; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
  rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left hmem) hw

private lemma td_q12_add_mem {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    (td : TwoTargetData V S) {w : X → ZMod 2} (hw : w ∈ V ⊔ Submodule.span (ZMod 2) {td.q₁}) :
    (td.q₁ + td.q₂) + w ∈ S ∧ (td.q₁ + td.q₂) + w ∉ V := by
  have hq1w : td.q₁ + w ∈ V ⊔ Submodule.span (ZMod 2) {td.q₁} :=
    Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl)) hw
  have heq : (td.q₁ + td.q₂) + w = td.q₂ + (td.q₁ + w) := by
    funext x; simp only [Pi.add_apply]; ring
  rw [heq]; exact td_q2_add_mem hVS td hq1w

/-- Modified sign `φ₁(t, x)` for expression 1 under helper flips `t`. -/
def phi1 {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)} (td : TwoTargetData V S)
    (t : Fin td.h → ZMod 2) (x : X) : ℚ :=
  chi (td.γ₁ x + linComb td.c₁ (gMod td.u td.v td.α td.β t) x +
    (td.αT₁ x + linComb td.uT₁ (gMod td.u td.v td.α td.β t) x) *
    (td.βT₁ x + linComb td.vT₁ (gMod td.u td.v td.α td.β t) x))

/-- Modified sign `φ₂(t, x)` for expression 2 under helper flips `t`. -/
def phi2 {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)} (td : TwoTargetData V S)
    (t : Fin td.h → ZMod 2) (x : X) : ℚ :=
  chi (td.γ₂ x + linComb td.c₂ (gMod td.u td.v td.α td.β t) x +
    (td.αT₂ x + linComb td.uT₂ (gMod td.u td.v td.α td.β t) x) *
    (td.βT₂ x + linComb td.vT₂ (gMod td.u td.v td.α td.β t) x))

lemma phi1_zero {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)} (td : TwoTargetData V S) (x : X) :
    phi1 td 0 x = chi (td.q₁ x) := by
  unfold phi1
  rw [gMod_zero_eq td.hu_tri td.hv_tri td.hg_eq, td.hq₁_eq]
  rfl

lemma phi2_zero {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)} (td : TwoTargetData V S) (x : X) :
    phi2 td 0 x = chi (td.q₂ x) := by
  unfold phi2
  rw [gMod_zero_eq td.hu_tri td.hv_tri td.hg_eq, td.hq₂_eq]
  rfl

/-- Grouped signed subtotal `f_{1, y}(x)` of expression 1 for missing mask `y`. -/
def subTotal1 {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)} (td : TwoTargetData V S)
    (y : Fin td.h → ZMod 2) (x : X) : ℚ :=
  (2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ *
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y),
      let U := usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁)
      (2 : ℚ) ^ (wt U) * pairSign ξ.1 * prodSignK td.h ξ.2 U *
        chi (td.γ₁ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x + zetaK td.h td.α td.β ξ.2 U x)

/-- Grouped signed subtotal `f_{2, y}(x)` of expression 2 for missing mask `y`. -/
def subTotal2 {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)} (td : TwoTargetData V S)
    (y : Fin td.h → ZMod 2) (x : X) : ℚ :=
  (2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ *
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y),
      let U := usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂)
      (2 : ℚ) ^ (wt U) * pairSign ξ.1 * prodSignK td.h ξ.2 U *
        chi (td.γ₂ x + ξ.1.1 * td.αT₂ x + ξ.1.2 * td.βT₂ x + zetaK td.h td.α td.β ξ.2 U x)

lemma phi1_eq_sum_subTotal1 {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)}
    (td : TwoTargetData V S) (t : Fin td.h → ZMod 2) (x : X) :
    phi1 td t x = ∑ y : Fin td.h → ZMod 2, chi (dot t (allOnes td.h + y)) * subTotal1 td y x := by
  unfold phi1 subTotal1
  rw [terminal_modified_expansion td.hu_tri td.hv_tri td.α td.β td.γ₁ td.αT₁ td.βT₁ td.c₁ td.uT₁ td.vT₁ t x]
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_fiberwise_of_maps_to (g := missMask td.u td.v td.c₁ td.uT₁ td.vT₁) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, mul_comm (chi (dot t (allOnes td.h + y))), mul_assoc,
      ← mul_assoc (2 : ℚ) (((4 : ℚ) ^ (td.h + 1))⁻¹),
      mul_assoc ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹)]
  apply congrArg ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  have hmy : missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y := (Finset.mem_filter.mp hξ).2
  have hUeq : usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁) = allOnes td.h + y := by
    rw [← hmy]; unfold missMask; ext k; simp [allOnes, ← add_assoc]
  dsimp only
  rw [hUeq]; ring

lemma phi2_eq_sum_subTotal2 {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)}
    (td : TwoTargetData V S) (t : Fin td.h → ZMod 2) (x : X) :
    phi2 td t x = ∑ y : Fin td.h → ZMod 2, chi (dot t (allOnes td.h + y)) * subTotal2 td y x := by
  unfold phi2 subTotal2
  rw [terminal_modified_expansion td.hu_tri td.hv_tri td.α td.β td.γ₂ td.αT₂ td.βT₂ td.c₂ td.uT₂ td.vT₂ t x]
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_fiberwise_of_maps_to (g := missMask td.u td.v td.c₂ td.uT₂ td.vT₂) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, mul_comm (chi (dot t (allOnes td.h + y))), mul_assoc,
      ← mul_assoc (2 : ℚ) (((4 : ℚ) ^ (td.h + 1))⁻¹),
      mul_assoc ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹)]
  apply congrArg ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  have hmy : missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y := (Finset.mem_filter.mp hξ).2
  have hUeq : usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂) = allOnes td.h + y := by
    rw [← hmy]; unfold missMask; ext k; simp [allOnes, ← add_assoc]
  dsimp only
  rw [hUeq]; ring

lemma subTotal1_eq_zero_of_prob_zero {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)}
    (td : TwoTargetData V S) {y : Fin td.h → ZMod 2}
    (hp0 : missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y = 0) (x : X) :
    subTotal1 td y x = 0 := by
  unfold missProb at hp0
  have hpos : (4 : ℚ) ^ (td.h + 1) ≠ 0 := by positivity
  have hcard0 : (Finset.univ.filter fun ξ : ExprRand td.h => missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y).card = 0 := by
    have : ((Finset.univ.filter fun ξ : ExprRand td.h => missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y).card : ℚ) = 0 :=
      (div_eq_zero_iff.mp hp0).resolve_right hpos
    exact_mod_cast this
  rw [subTotal1, Finset.card_eq_zero.mp hcard0]; simp

lemma subTotal2_eq_zero_of_prob_zero {X : Type*} {V S : Submodule (ZMod 2) (X → ZMod 2)}
    (td : TwoTargetData V S) {y : Fin td.h → ZMod 2}
    (hp0 : missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y = 0) (x : X) :
    subTotal2 td y x = 0 := by
  unfold missProb at hp0
  have hpos : (4 : ℚ) ^ (td.h + 1) ≠ 0 := by positivity
  have hcard0 : (Finset.univ.filter fun ξ : ExprRand td.h => missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y).card = 0 := by
    have : ((Finset.univ.filter fun ξ : ExprRand td.h => missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y).card : ℚ) = 0 :=
      (div_eq_zero_iff.mp hp0).resolve_right hpos
    exact_mod_cast this
  rw [subTotal2, Finset.card_eq_zero.mp hcard0]; simp

/-- Per-mask correlation bound for `subTotal1`:
`|E_x[φ₁(0, x) * subTotal1 y x]| ≤ 2^{h + 1 - m} * p₁(y) * 2^{-|y|}`. -/
lemma subTotal1_corr_le {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hbias : HasBiasBound V S m) (td : TwoTargetData V S) (y : Fin td.h → ZMod 2) :
    |(Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi1 td 0 x * subTotal1 td y x| ≤
      (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ * missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y *
        ((2 : ℚ) ^ wt y)⁻¹ := by
  have hXpos : (0 : ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_eq : ∑ x : X, phi1 td 0 x * subTotal1 td y x =
      (2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ *
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y),
          let U := usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁)
          (2 : ℚ) ^ (wt U) * pairSign ξ.1 * prodSignK td.h ξ.2 U *
            ∑ x : X, chi (td.q₁ x + (td.γ₁ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x + zetaK td.h td.α td.β ξ.2 U x)) := by
    have hpt : ∀ x : X, phi1 td 0 x * subTotal1 td y x =
        (2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ *
          ∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y),
            let U := usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁)
            (2 : ℚ) ^ (wt U) * pairSign ξ.1 * prodSignK td.h ξ.2 U *
              chi (td.q₁ x + (td.γ₁ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x + zetaK td.h td.α td.β ξ.2 U x)) := by
      intro x
      rw [phi1_zero, subTotal1, ← mul_assoc, mul_comm (chi (td.q₁ x)), mul_assoc]
      apply congrArg ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ * ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      dsimp only; rw [chi_add (td.q₁ x)]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    apply congrArg ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ * ·)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.mul_sum]
  rw [hsum_eq, abs_mul, abs_of_pos (inv_pos.mpr hXpos), abs_mul,
      abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹)]
  have htri : |∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y),
        let U := usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁)
        (2 : ℚ) ^ (wt U) * pairSign ξ.1 * prodSignK td.h ξ.2 U *
          ∑ x : X, chi (td.q₁ x + (td.γ₁ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x + zetaK td.h td.α td.β ξ.2 U x))| ≤
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y),
        (2 : ℚ) ^ (td.h - wt y) * ((Fintype.card X : ℚ) * ((2 : ℚ) ^ m)⁻¹) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ξ hξ => ?_)
    dsimp only
    rw [abs_mul, abs_mul, abs_mul, abs_pairSign, abs_prodSignK, mul_one, mul_one,
        abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ _)]
    have hmy : missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y := (Finset.mem_filter.mp hξ).2
    have hwtU : wt (usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁)) = td.h - wt y := by
      have h1 := wt_allOnes_add y
      have hUeq : usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁) = allOnes td.h + y := by
        rw [← hmy]; unfold missMask; ext k; simp [allOnes, ← add_assoc]
      rw [hUeq]; omega
    rw [hwtU]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Show the prefix offset lies in `V` (since `U` is supported on `< td.a`!)
    let w : X → ZMod 2 := fun x =>
      td.γ₁ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x +
        zetaK td.h td.α td.β ξ.2 (usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁)) x
    have hwV : w ∈ V := by
      have hm_supp : ∀ j : Fin td.h, td.a ≤ j.1 → (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁) j = 0 := by
        intro j hj; simp [td.hc₁_supp j hj, td.huT₁_supp j hj, td.hvT₁_supp j hj]
      have hzetaV : (fun x => zetaK td.h td.α td.β ξ.2
          (usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁)) x) ∈ V := by
        refine zetaK_mem_subspace V td.h ξ.2 _ fun j _ hne => ?_
        have hlt : j.1 < td.a := by
          by_contra hge
          exact hne (usedMap_supp_lt td.hu_tri td.hv_tri ξ.2 td.a td.ha_le hm_supp j (by omega))
        exact ⟨td.hα_pre j hlt, td.hβ_pre j hlt⟩
      have hweq : w = (td.γ₁ + ξ.1.1 • td.αT₁ + ξ.1.2 • td.βT₁) +
          (fun x => zetaK td.h td.α td.β ξ.2
            (usedMap td.u td.v ξ.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁)) x) := by
        funext x; simp [w]
      rw [hweq]
      exact V.add_mem (V.add_mem (V.add_mem td.hγ₁ (V.smul_mem _ td.hαT₁)) (V.smul_mem _ td.hβT₁)) hzetaV
    rcases td_q1_add_mem hVS td hwV with ⟨hS, hnotV⟩
    exact hbias (td.q₁ + w) hS hnotV
  have hpow : (2 : ℚ) ^ (td.h - wt y) = (2 : ℚ) ^ td.h * ((2 : ℚ) ^ wt y)⁻¹ := by
    have hle := wt_le y
    have hpos : (2 : ℚ) ^ wt y ≠ 0 := by positivity
    rw [eq_mul_inv_iff_mul_eq₀ hpos, ← pow_add, Nat.sub_add_cancel hle]
  calc (Fintype.card X : ℚ)⁻¹ * ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ * _)
      ≤ (Fintype.card X : ℚ)⁻¹ * ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ *
          ∑ _ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₁ td.uT₁ td.vT₁ ξ = y),
            (2 : ℚ) ^ (td.h - wt y) * ((Fintype.card X : ℚ) * ((2 : ℚ) ^ m)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ * missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y *
          ((2 : ℚ) ^ wt y)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, hpow, pow_succ (2 : ℚ) td.h]
        unfold missProb
        have hXne : (Fintype.card X : ℚ) ≠ 0 := ne_of_gt hXpos
        field_simp [hXne]

/-- Per-mask correlation bound for `subTotal2`:
`|E_x[φ₂(0, x) * subTotal2 y x]| ≤ 2^{h + 1 - m} * p₂(y) * 2^{-|y|}`. -/
lemma subTotal2_corr_le {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hbias : HasBiasBound V S m) (td : TwoTargetData V S) (y : Fin td.h → ZMod 2) :
    |(Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi2 td 0 x * subTotal2 td y x| ≤
      (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ * missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y *
        ((2 : ℚ) ^ wt y)⁻¹ := by
  have hXpos : (0 : ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_eq : ∑ x : X, phi2 td 0 x * subTotal2 td y x =
      (2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ *
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y),
          let U := usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂)
          (2 : ℚ) ^ (wt U) * pairSign ξ.1 * prodSignK td.h ξ.2 U *
            ∑ x : X, chi (td.q₂ x + (td.γ₂ x + ξ.1.1 * td.αT₂ x + ξ.1.2 * td.βT₂ x + zetaK td.h td.α td.β ξ.2 U x)) := by
    have hpt : ∀ x : X, phi2 td 0 x * subTotal2 td y x =
        (2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ *
          ∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y),
            let U := usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂)
            (2 : ℚ) ^ (wt U) * pairSign ξ.1 * prodSignK td.h ξ.2 U *
              chi (td.q₂ x + (td.γ₂ x + ξ.1.1 * td.αT₂ x + ξ.1.2 * td.βT₂ x + zetaK td.h td.α td.β ξ.2 U x)) := by
      intro x
      rw [phi2_zero, subTotal2, ← mul_assoc, mul_comm (chi (td.q₂ x)), mul_assoc]
      apply congrArg ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ * ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      dsimp only; rw [chi_add (td.q₂ x)]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    apply congrArg ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ * ·)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.mul_sum]
  rw [hsum_eq, abs_mul, abs_of_pos (inv_pos.mpr hXpos), abs_mul,
      abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹)]
  have htri : |∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y),
        let U := usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂)
        (2 : ℚ) ^ (wt U) * pairSign ξ.1 * prodSignK td.h ξ.2 U *
          ∑ x : X, chi (td.q₂ x + (td.γ₂ x + ξ.1.1 * td.αT₂ x + ξ.1.2 * td.βT₂ x + zetaK td.h td.α td.β ξ.2 U x))| ≤
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y),
        (2 : ℚ) ^ (td.h - wt y) * ((Fintype.card X : ℚ) * ((2 : ℚ) ^ m)⁻¹) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ξ hξ => ?_)
    dsimp only
    rw [abs_mul, abs_mul, abs_mul, abs_pairSign, abs_prodSignK, mul_one, mul_one,
        abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ _)]
    have hmy : missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y := (Finset.mem_filter.mp hξ).2
    have hwtU : wt (usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂)) = td.h - wt y := by
      have h1 := wt_allOnes_add y
      have hUeq : usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂) = allOnes td.h + y := by
        rw [← hmy]; unfold missMask; ext k; simp [allOnes, ← add_assoc]
      rw [hUeq]; omega
    rw [hwtU]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let W₂ := V ⊔ Submodule.span (ZMod 2) {td.q₁}
    let w : X → ZMod 2 := fun x =>
      td.γ₂ x + ξ.1.1 * td.αT₂ x + ξ.1.2 * td.βT₂ x +
        zetaK td.h td.α td.β ξ.2 (usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂)) x
    have hwW₂ : w ∈ W₂ := by
      have hzetaW₂ : (fun x => zetaK td.h td.α td.β ξ.2
          (usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂)) x) ∈ W₂ :=
        zetaK_mem_subspace W₂ td.h ξ.2 _ fun j _ _ => ⟨td.hα_all j, td.hβ_all j⟩
      have hweq : w = (td.γ₂ + ξ.1.1 • td.αT₂ + ξ.1.2 • td.βT₂) +
          (fun x => zetaK td.h td.α td.β ξ.2
            (usedMap td.u td.v ξ.2 (td.c₂ + ξ.1.1 • td.uT₂ + ξ.1.2 • td.vT₂)) x) := by
        funext x; simp [w]
      rw [hweq]
      exact W₂.add_mem (W₂.add_mem (W₂.add_mem td.hγ₂ (W₂.smul_mem _ td.hαT₂)) (W₂.smul_mem _ td.hβT₂)) hzetaW₂
    rcases td_q2_add_mem hVS td hwW₂ with ⟨hS, hnotV⟩
    exact hbias (td.q₂ + w) hS hnotV
  have hpow : (2 : ℚ) ^ (td.h - wt y) = (2 : ℚ) ^ td.h * ((2 : ℚ) ^ wt y)⁻¹ := by
    have hle := wt_le y
    have hpos : (2 : ℚ) ^ wt y ≠ 0 := by positivity
    rw [eq_mul_inv_iff_mul_eq₀ hpos, ← pow_add, Nat.sub_add_cancel hle]
  calc (Fintype.card X : ℚ)⁻¹ * ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ * _)
      ≤ (Fintype.card X : ℚ)⁻¹ * ((2 : ℚ) * ((4 : ℚ) ^ (td.h + 1))⁻¹ *
          ∑ _ξ ∈ Finset.univ.filter (fun ξ : ExprRand td.h => missMask td.u td.v td.c₂ td.uT₂ td.vT₂ ξ = y),
            (2 : ℚ) ^ (td.h - wt y) * ((Fintype.card X : ℚ) * ((2 : ℚ) ^ m)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ * missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y *
          ((2 : ℚ) ^ wt y)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, hpow, pow_succ (2 : ℚ) td.h]
        unfold missProb
        have hXne : (Fintype.card X : ℚ) ≠ 0 := ne_of_gt hXpos
        field_simp [hXne]

/-- Single-expression score inequality (1): `1 ≤ 2^{h+1-m} E[2^{-|Y₁|}]`. -/
lemma td_single_score_1 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hbias : HasBiasBound V S m) (td : TwoTargetData V S) :
    (1 : ℚ) ≤ (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ *
      ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y * ((2 : ℚ) ^ wt y)⁻¹ := by
  have hXpos : (0 : ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (1 : ℚ) = ∑ y : Fin td.h → ZMod 2,
      (Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi1 td 0 x * subTotal1 td y x := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ x : X, ∑ y : Fin td.h → ZMod 2, phi1 td 0 x * subTotal1 td y x = 1 := by
      intro x
      rw [← Finset.mul_sum]
      have hphi := phi1_eq_sum_subTotal1 td 0 x
      simp only [dot_zero_left, chi_zero, one_mul] at hphi
      rw [← hphi, phi1_zero, chi_mul_self]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ (ne_of_gt hXpos)).symm
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  calc (Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi1 td 0 x * subTotal1 td y x
      ≤ |(Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi1 td 0 x * subTotal1 td y x| := le_abs_self _
    _ ≤ _ := by
        have := subTotal1_corr_le hVS hbias td y
        linarith

/-- Single-expression score inequality (2): `1 ≤ 2^{h+1-m} E[2^{-|Y₂|}]`. -/
lemma td_single_score_2 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hbias : HasBiasBound V S m) (td : TwoTargetData V S) :
    (1 : ℚ) ≤ (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ *
      ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y * ((2 : ℚ) ^ wt y)⁻¹ := by
  have hXpos : (0 : ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (1 : ℚ) = ∑ y : Fin td.h → ZMod 2,
      (Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi2 td 0 x * subTotal2 td y x := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ x : X, ∑ y : Fin td.h → ZMod 2, phi2 td 0 x * subTotal2 td y x = 1 := by
      intro x
      rw [← Finset.mul_sum]
      have hphi := phi2_eq_sum_subTotal2 td 0 x
      simp only [dot_zero_left, chi_zero, one_mul] at hphi
      rw [← hphi, phi2_zero, chi_mul_self]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ (ne_of_gt hXpos)).symm
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  calc (Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi2 td 0 x * subTotal2 td y x
      ≤ |(Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi2 td 0 x * subTotal2 td y x| := le_abs_self _
    _ ≤ _ := by
        have := subTotal2_corr_le hVS hbias td y
        linarith

/-- Flip vectors vanishing on `U : Finset (Fin h)`. -/
def flipSet {h : ℕ} (U : Finset (Fin h)) : Finset (Fin h → ZMod 2) :=
  Finset.univ.filter fun t : Fin h → ZMod 2 => ∀ j ∈ U, t j = 0

lemma zero_mem_flipSet {h : ℕ} (U : Finset (Fin h)) : (0 : Fin h → ZMod 2) ∈ flipSet U := by
  simp [flipSet]

lemma flipSet_card_pos {h : ℕ} (U : Finset (Fin h)) : 0 < (flipSet U).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_flipSet U⟩

/-- Character orthogonality over `flipSet U`:
`∑ t ∈ flipSet U, (-1)^{t · z} = |flipSet U|` if `supp(z) ⊆ U`, else `0`! -/
lemma sum_flipSet_chi_dot {h : ℕ} (U : Finset (Fin h)) (z : Fin h → ZMod 2) :
    ∑ t ∈ flipSet U, chi (dot t z) =
      if (∀ j : Fin h, z j ≠ 0 → j ∈ U) then ((flipSet U).card : ℚ) else 0 := by
  by_cases hsub : ∀ j : Fin h, z j ≠ 0 → j ∈ U
  · rw [ite_eq_left_iff.mpr fun h => absurd hsub h]
    have hall : ∀ t ∈ flipSet U, chi (dot t z) = 1 := by
      intro t ht
      have hdot : dot t z = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases hj : z j = 0
        · simp [hj]
        · rw [(Finset.mem_filter.mp ht).2 j (hsub j hj), zero_mul]
      rw [hdot, chi_zero]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hsub]
    push Not at hsub
    rcases hsub with ⟨j₀, hzj₀, hj₀U⟩
    have hzj1 : z j₀ = 1 := (z2_eq_zero_or_one (z j₀)).resolve_left hzj₀
    have hneg : ∑ t ∈ flipSet U, chi (dot t z) = -(∑ t ∈ flipSet U, chi (dot t z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun t _ => t + unitVec j₀) ?_ ?_ ?_ ?_
      · intro t ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
        have hne : j ≠ j₀ := fun heq => hj₀U (heq ▸ hj)
        simp [(Finset.mem_filter.mp ht).2 j hj, unitVec, hne]
      · intro t₁ _ t₂ _ heq
        ext k; have hk := congrFun heq k; simp only [Pi.add_apply] at hk
        have := congrArg (fun a => a + unitVec j₀ k) hk
        simpa [add_assoc] using this
      · intro t ht
        refine ⟨t + unitVec j₀, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
          have hne : j ≠ j₀ := fun heq => hj₀U (heq ▸ hj)
          simp [(Finset.mem_filter.mp ht).2 j hj, unitVec, hne]
        · ext k; simp [add_assoc]
      · intro t _
        rw [dot_add_left, dot_unitVec_left, hzj1, chi_add, chi_one]; ring
    linarith

/-- Master Pair-Flip Upper Bound:
Averaging `φ₁(0) φ₂(0) φ₁(t) φ₂(t)` over `x ∈ X` and `t ∈ flipSet U` keeps ONLY
outcomes where `supp(Y₁ + Y₂) ⊆ U`! -/
lemma td_pair_flip_upper {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hbias : HasBiasBound V S m) (td : TwoTargetData V S) (U : Finset (Fin td.h)) :
    ((Fintype.card X : ℚ) * ((flipSet U).card : ℚ))⁻¹ *
      ∑ x : X, ∑ t ∈ flipSet U, phi1 td 0 x * phi2 td 0 x * phi1 td t x * phi2 td t x ≤
      (4 : ℚ) * ((2 : ℚ) ^ m)⁻¹ * ((4 : ℚ) ^ (td.h + 2))⁻¹ *
        ∑ ξ : PairRand td.h,
          let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
          let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
          if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0 := by
  have hXpos : (0 : ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hFpos : (0 : ℚ) < (flipSet U).card := Nat.cast_pos.mpr (flipSet_card_pos U)
  have hUsum_eq : ∀ ξ : PairRand td.h,
      usedMap td.u td.v ξ.2.2 (td.c₁ + ξ.1.1 • td.uT₁ + ξ.1.2 • td.vT₁) +
      usedMap td.u td.v ξ.2.2 (td.c₂ + ξ.2.1.1 • td.uT₂ + ξ.2.1.2 • td.vT₂) =
      missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) := by
    intro ξ; unfold missMask; ext k; simp only [allOnes, Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
  -- Expand `phi1 td t x * phi2 td t x` via `pair_modified_expansion`, sum over `t` and `x`!
  have hexp : ∑ x : X, ∑ t ∈ flipSet U, phi1 td 0 x * phi2 td 0 x * phi1 td t x * phi2 td t x =
      (4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹ * ((flipSet U).card : ℚ) *
        ∑ ξ : PairRand td.h,
          let Z := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                   missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
          if (∀ j : Fin td.h, Z j ≠ 0 → j ∈ U) then
            (2 : ℚ) ^ wt Z * pairSign ξ.1 * pairSign ξ.2.1 * prodSignK td.h ξ.2.2 Z *
              ∑ x : X, chi ((td.q₁ x + td.q₂ x) +
                (td.γ₁ x + td.γ₂ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x +
                 ξ.2.1.1 * td.αT₂ x + ξ.2.1.2 * td.βT₂ x + zetaK td.h td.α td.β ξ.2.2 Z x))
          else 0 := by
    have hinner : ∀ x : X, ∑ t ∈ flipSet U, phi1 td 0 x * phi2 td 0 x * phi1 td t x * phi2 td t x =
        (4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹ * ((flipSet U).card : ℚ) *
          ∑ ξ : PairRand td.h,
            let Z := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                     missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
            if (∀ j : Fin td.h, Z j ≠ 0 → j ∈ U) then
              (2 : ℚ) ^ wt Z * pairSign ξ.1 * pairSign ξ.2.1 * prodSignK td.h ξ.2.2 Z *
                chi ((td.q₁ x + td.q₂ x) +
                  (td.γ₁ x + td.γ₂ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x +
                   ξ.2.1.1 * td.αT₂ x + ξ.2.1.2 * td.βT₂ x + zetaK td.h td.α td.β ξ.2.2 Z x))
            else 0 := by
      intro x
      have hterm : ∀ t : Fin td.h → ZMod 2,
          phi1 td 0 x * phi2 td 0 x * phi1 td t x * phi2 td t x =
          (4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹ *
            ∑ ξ : PairRand td.h,
              let Z := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                       missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
              chi (dot t Z) * ((2 : ℚ) ^ wt Z * pairSign ξ.1 * pairSign ξ.2.1 * prodSignK td.h ξ.2.2 Z *
                chi ((td.q₁ x + td.q₂ x) +
                  (td.γ₁ x + td.γ₂ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x +
                   ξ.2.1.1 * td.αT₂ x + ξ.2.1.2 * td.βT₂ x + zetaK td.h td.α td.β ξ.2.2 Z x))) := by
        intro t
        have hpe := pair_modified_expansion td.hu_tri td.hv_tri td.α td.β
          td.γ₁ td.αT₁ td.βT₁ td.γ₂ td.αT₂ td.βT₂ td.c₁ td.uT₁ td.vT₁ td.c₂ td.uT₂ td.vT₂ t x
        change phi1 td t x * phi2 td t x = _ at hpe
        rw [mul_assoc (phi1 td 0 x * phi2 td 0 x), hpe, phi1_zero, phi2_zero]
        rw [← mul_assoc, mul_comm (chi (td.q₁ x) * chi (td.q₂ x)), mul_assoc]
        apply congrArg ((4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹ * ·)
        rw [sum_pairRand]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hUsum := hUsum_eq (p1, p2, ω)
        dsimp only at hUsum ⊢
        rw [hUsum, chi_add (td.q₁ x + td.q₂ x), chi_add (td.q₁ x) (td.q₂ x)]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm, mul_assoc ((4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹)]
      apply congrArg ((4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹ * ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [← Finset.sum_mul, sum_flipSet_chi_dot U]
      split_ifs <;> ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    split_ifs
    · rw [← Finset.mul_sum]
    · simp
  rw [hexp]
  have hcancel : ((Fintype.card X : ℚ) * ((flipSet U).card : ℚ))⁻¹ *
      ((4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹ * ((flipSet U).card : ℚ)) =
      (Fintype.card X : ℚ)⁻¹ * ((4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹) := by
    have hXne : (Fintype.card X : ℚ) ≠ 0 := ne_of_gt hXpos
    have hFne : ((flipSet U).card : ℚ) ≠ 0 := ne_of_gt hFpos
    field_simp [hXne, hFne]
  rw [← mul_assoc, hcancel, mul_assoc]
  have htri : ∑ ξ : PairRand td.h,
        (let Z := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                  missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
         if (∀ j : Fin td.h, Z j ≠ 0 → j ∈ U) then
           (2 : ℚ) ^ wt Z * pairSign ξ.1 * pairSign ξ.2.1 * prodSignK td.h ξ.2.2 Z *
             ∑ x : X, chi ((td.q₁ x + td.q₂ x) +
               (td.γ₁ x + td.γ₂ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x +
                ξ.2.1.1 * td.αT₂ x + ξ.2.1.2 * td.βT₂ x + zetaK td.h td.α td.β ξ.2.2 Z x))
         else 0) ≤
      ((Fintype.card X : ℚ) * ((2 : ℚ) ^ m)⁻¹) *
        ∑ ξ : PairRand td.h,
          let Z := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                   missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
          if (∀ j : Fin td.h, Z j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt Z else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    dsimp only
    split_ifs
    · calc _ ≤ |(2 : ℚ) ^ wt _ * pairSign ξ.1 * pairSign ξ.2.1 * prodSignK td.h ξ.2.2 _ *
              ∑ x : X, chi _| := le_abs_self _
        _ = (2 : ℚ) ^ wt _ * |∑ x : X, chi _| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pairSign, abs_pairSign, abs_prodSignK,
                mul_one, mul_one, mul_one, abs_of_pos (by positivity)]
        _ ≤ (2 : ℚ) ^ wt _ * ((Fintype.card X : ℚ) * ((2 : ℚ) ^ m)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            let W₂ := V ⊔ Submodule.span (ZMod 2) {td.q₁}
            let Z := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                     missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
            let w : X → ZMod 2 := fun x =>
              td.γ₁ x + td.γ₂ x + ξ.1.1 * td.αT₁ x + ξ.1.2 * td.βT₁ x +
              ξ.2.1.1 * td.αT₂ x + ξ.2.1.2 * td.βT₂ x + zetaK td.h td.α td.β ξ.2.2 Z x
            have hwW₂ : w ∈ W₂ := by
              have hzeta : (fun x => zetaK td.h td.α td.β ξ.2.2 Z x) ∈ W₂ :=
                zetaK_mem_subspace W₂ td.h ξ.2.2 Z fun j _ _ => ⟨td.hα_all j, td.hβ_all j⟩
              have hweq : w = (td.γ₁ + td.γ₂ + ξ.1.1 • td.αT₁ + ξ.1.2 • td.βT₁ +
                  ξ.2.1.1 • td.αT₂ + ξ.2.1.2 • td.βT₂) +
                  (fun x => zetaK td.h td.α td.β ξ.2.2 Z x) := by
                funext x; simp [w]
              rw [hweq]
              exact W₂.add_mem
                (W₂.add_mem (W₂.add_mem (W₂.add_mem (W₂.add_mem (W₂.add_mem
                  (Submodule.mem_sup_left td.hγ₁) td.hγ₂)
                  (W₂.smul_mem _ (Submodule.mem_sup_left td.hαT₁)))
                  (W₂.smul_mem _ (Submodule.mem_sup_left td.hβT₁)))
                  (W₂.smul_mem _ td.hαT₂))
                  (W₂.smul_mem _ td.hβT₂)) hzeta
            rcases td_q12_add_mem hVS td hwW₂ with ⟨hS, hnotV⟩
            exact hbias ((td.q₁ + td.q₂) + w) hS hnotV
        _ = _ := by ring
    · simp
  calc (Fintype.card X : ℚ)⁻¹ * ((4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹ * _)
      ≤ (Fintype.card X : ℚ)⁻¹ * ((4 : ℚ) * ((4 : ℚ) ^ (td.h + 2))⁻¹ *
          (((Fintype.card X : ℚ) * ((2 : ℚ) ^ m)⁻¹) * _)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity)) (by positivity)
    _ = _ := by
        have hXne : (Fintype.card X : ℚ) ≠ 0 := ne_of_gt hXpos
        field_simp [hXne]

/-- Ordinary pair inequality (setting `U = Finset.univ`):
`1 ≤ 4 * 2^{-m} * E[2^{|Y₁ + Y₂|}]`! -/
lemma td_pair_ineq {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hbias : HasBiasBound V S m) (td : TwoTargetData V S) :
    (1 : ℚ) ≤ (4 : ℚ) * ((2 : ℚ) ^ m)⁻¹ * ((4 : ℚ) ^ (td.h + 2))⁻¹ *
      ∑ ξ : PairRand td.h,
        (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) := by
  have hup := td_pair_flip_upper hVS hbias td Finset.univ
  have hflip0 : flipSet (Finset.univ : Finset (Fin td.h)) = {0} := by
    ext t; simp [flipSet, funext_iff]
  have hlhs : ((Fintype.card X : ℚ) * ((flipSet (Finset.univ : Finset (Fin td.h))).card : ℚ))⁻¹ *
      ∑ x : X, ∑ t ∈ flipSet Finset.univ, phi1 td 0 x * phi2 td 0 x * phi1 td t x * phi2 td t x = 1 := by
    rw [hflip0, Finset.card_singleton, Nat.cast_one, mul_one]
    have hinner : ∀ x : X, phi1 td 0 x * phi2 td 0 x * phi1 td 0 x * phi2 td 0 x = 1 := by
      intro x; rw [phi1_zero, phi2_zero]
      calc chi (td.q₁ x) * chi (td.q₂ x) * chi (td.q₁ x) * chi (td.q₂ x)
          = (chi (td.q₁ x) * chi (td.q₁ x)) * (chi (td.q₂ x) * chi (td.q₂ x)) := by ring
        _ = 1 := by simp
    simp only [Finset.sum_singleton, hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos))
  rw [hlhs] at hup
  simpa using hup

/-- Basic helper floor: `m - 1 ≤ td.h` for all `m ≥ 1`. -/
lemma td_helpers_ge_m_sub_1 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hbias : HasBiasBound V S m) (td : TwoTargetData V S) :
    m - 1 ≤ td.h := by
  have hs := td_single_score_1 hVS hbias td
  have hle1 : ∑ y : Fin td.h → ZMod 2,
      missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y * ((2 : ℚ) ^ wt y)⁻¹ ≤ 1 := by
    calc _ ≤ ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (missProb_nonneg _ _ _ _ _ y)
      _ = 1 := by simp [sum_missProb_eq_one]
  have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ := by
    calc (1 : ℚ) ≤ _ := hs
      _ ≤ (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = _ := mul_one _
  have hpow : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ (td.h + 1) := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at this
  have hnat : 2 ^ m ≤ 2 ^ (td.h + 1) := by exact_mod_cast hpow
  have hle : m ≤ td.h + 1 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hnat
  omega

/-- Equality-slack floor: `m ≤ td.h` for all `m ≥ 3` (removes the old `n ≤ 9` cap completely!). -/
lemma td_helpers_ge_m {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hm : 3 ≤ m) (hbias : HasBiasBound V S m) (td : TwoTargetData V S) :
    m ≤ td.h := by
  have hge := td_helpers_ge_m_sub_1 hVS hbias td
  by_contra hlt
  have heq : td.h + 1 = m := by omega
  have hs1 := td_single_score_1 hVS hbias td
  have hs2 := td_single_score_2 hVS hbias td
  have hcancel : (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ = 1 := by
    rw [heq]; exact mul_inv_cancel₀ (by positivity)
  rw [hcancel, one_mul] at hs1 hs2
  -- `∑ p(y) 2^{-wt y} ≥ 1` forces `Y = 0` everywhere!
  have hY0 : ∀ (c uT vT : Fin td.h → ZMod 2),
      (1 : ℚ) ≤ ∑ y : Fin td.h → ZMod 2, missProb td.u td.v c uT vT y * ((2 : ℚ) ^ wt y)⁻¹ →
      ∀ ξ : ExprRand td.h, missMask td.u td.v c uT vT ξ = 0 := by
    intro c uT vT hs ξ
    by_contra hne0
    set y₀ := missMask td.u td.v c uT vT ξ
    have hp0 : 0 < missProb td.u td.v c uT vT y₀ := by
      unfold missProb
      apply div_pos _ (by positivity)
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    have hwt1 : 1 ≤ wt y₀ := by by_contra hlt'; exact hne0 (wt_eq_zero_iff.mp (by omega))
    have hstrict : ∑ y : Fin td.h → ZMod 2, missProb td.u td.v c uT vT y * ((2 : ℚ) ^ wt y)⁻¹ <
        ∑ y : Fin td.h → ZMod 2, missProb td.u td.v c uT vT y * 1 := by
      refine Finset.sum_lt_sum ?_ ⟨y₀, Finset.mem_univ _, ?_⟩
      · intro y _
        exact mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
          (missProb_nonneg _ _ _ _ _ y)
      · have hinv : ((2 : ℚ) ^ wt y₀)⁻¹ < 1 := by
          have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ wt y₀ :=
            calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
              _ ≤ (2 : ℚ) ^ wt y₀ := pow_le_pow_right₀ (by norm_num) hwt1
          calc ((2 : ℚ) ^ wt y₀)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) h2
            _ < 1 := by norm_num
        exact mul_lt_mul_of_pos_left hinv hp0
    simp only [mul_one, sum_missProb_eq_one] at hstrict
    linarith
  have hY1_0 := hY0 td.c₁ td.uT₁ td.vT₁ hs1
  have hY2_0 := hY0 td.c₂ td.uT₂ td.vT₂ hs2
  have hpair := td_pair_ineq hVS hbias td
  have hsum_pair : ∑ ξ : PairRand td.h,
      (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                    missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) =
      (4 : ℚ) ^ (td.h + 2) := by
    have hall : ∀ ξ : PairRand td.h,
        (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) = 1 := by
      intro ξ; rw [hY1_0 (ξ.1, ξ.2.2), hY2_0 (ξ.2.1, ξ.2.2), add_zero, wt_zero, pow_zero]
    simp_rw [hall, Finset.sum_const, Finset.card_univ, card_pairRand, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum_pair] at hpair
  have h4pos : (4 : ℚ) ^ (td.h + 2) ≠ 0 := by positivity
  have h4le : (1 : ℚ) ≤ 4 * ((2 : ℚ) ^ m)⁻¹ := by
    have : 4 * ((2 : ℚ) ^ m)⁻¹ * ((4 : ℚ) ^ (td.h + 2))⁻¹ * (4 : ℚ) ^ (td.h + 2) =
        4 * ((2 : ℚ) ^ m)⁻¹ := by field_simp [h4pos]
    linarith
  have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ m :=
    calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
      _ ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hinv8 : ((2 : ℚ) ^ m)⁻¹ ≤ (8 : ℚ)⁻¹ := inv_anti₀ (by norm_num) h8
  linarith

/-- Pointwise flip identity for a single expression:
- Case A: all reachable masks lie in `U` ⇒ `(-1)^{t · 1} φ(t, x) = φ(0, x)` identically.
- Case B: unique long mask `L` with all other reachable masks in `U` and disjoint from `L`
  ⇒ `φ(0, x) * f_L(x) ∈ {0, 1}` and `(-1)^{t · 1} φ(t, x) = φ(0, x) * (if E x = 1 then (-1)^{t · L} else 1)`. -/
private lemma expr_flip_behavior {X : Type*} {h : ℕ}
    (phi : (Fin h → ZMod 2) → X → ℚ)
    (subT : (Fin h → ZMod 2) → X → ℚ)
    (prob : (Fin h → ZMod 2) → ℚ)
    (hprob_nn : ∀ y, 0 ≤ prob y)
    (hphi_sign : ∀ t x, phi t x = 1 ∨ phi t x = -1)
    (hphi_exp : ∀ t x, phi t x = ∑ y : Fin h → ZMod 2, chi (dot t (allOnes h + y)) * subT y x)
    (hsub0 : ∀ y x, prob y = 0 → subT y x = 0)
    (U : Finset (Fin h)) :
    ((∀ y : Fin h → ZMod 2, 0 < prob y → ∀ j : Fin h, y j ≠ 0 → j ∈ U) →
      ∀ (x : X) (t : Fin h → ZMod 2), t ∈ flipSet U →
        chi (dot t (allOnes h)) * phi t x = phi 0 x) ∧
    (∀ L : Fin h → ZMod 2, 1 ≤ wt L →
      (∀ y : Fin h → ZMod 2, 0 < prob y → y ≠ L → (∀ j, y j ≠ 0 → j ∈ U) ∧ (∀ j, y j ≠ 0 → L j = 0)) →
      ∀ x : X,
        (phi 0 x * subT L x = 0 ∨ phi 0 x * subT L x = 1) ∧
        ∀ t ∈ flipSet U,
          chi (dot t (allOnes h)) * phi t x =
            phi 0 x * (if phi 0 x * subT L x = 1 then chi (dot t L) else 1)) := by
  have hsub_of_np : ∀ y x, ¬ 0 < prob y → subT y x = 0 := fun y x hnp =>
    hsub0 y x (le_antisymm (not_lt.mp hnp) (hprob_nn y))
  constructor
  · intro hall x t ht
    rw [hphi_exp t x, hphi_exp 0 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hp : 0 < prob y
    · have hdoty : dot t y = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases hyj : y j = 0
        · simp [hyj]
        · rw [(Finset.mem_filter.mp ht).2 j (hall y hp j hyj), zero_mul]
      rw [dot_add_right, hdoty, add_zero, ← mul_assoc, chi_mul_self, one_mul, dot_zero_left, chi_zero, one_mul]
    · simp [hsub_of_np y x hp]
  · intro L hLwt hother x
    -- Pick any coordinate `k` in `supp(L)` and flip `t = unitVec k`
    have hk_ex : ∃ k : Fin h, L k ≠ 0 := by
      have hne : (Finset.univ.filter fun k : Fin h => L k ≠ 0).Nonempty := Finset.card_pos.mp hLwt
      rcases hne with ⟨k, hk⟩; exact ⟨k, (Finset.mem_filter.mp hk).2⟩
    rcases hk_ex with ⟨k, hLk⟩
    have hLk1 : L k = 1 := (z2_eq_zero_or_one (L k)).resolve_left hLk
    have hsum_flip : phi 0 x + phi (unitVec k) x = 2 * subT L x := by
      rw [hphi_exp 0 x, hphi_exp (unitVec k) x, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single L]
      · rw [dot_zero_left, chi_zero, one_mul, dot_unitVec_left, Pi.add_apply, allOnes, hLk1,
            z2_add_self, chi_zero, one_mul]; ring
      · intro y _ hyL
        by_cases hp : 0 < prob y
        · have hyk0 : y k = 0 := by
            by_contra hyk; exact hLk ((hother y hp hyL).2 k hyk)
          rw [dot_zero_left, chi_zero, one_mul, dot_unitVec_left, Pi.add_apply, allOnes, hyk0,
              add_zero, chi_one]; ring
        · simp [hsub_of_np y x hp]
      · intro habs; exact absurd (Finset.mem_univ L) habs
    have hE01 : phi 0 x * subT L x = 0 ∨ phi 0 x * subT L x = 1 := by
      have hfL : subT L x = (phi 0 x + phi (unitVec k) x) / 2 := by linarith
      rw [hfL]
      rcases hphi_sign 0 x with h0 | h0 <;> rcases hphi_sign (unitVec k) x with h1 | h1 <;>
        rw [h0, h1] <;> norm_num
    refine ⟨hE01, fun t ht => ?_⟩
    -- Express `chi (dot t 1) * phi t x` as `phi 0 x + (chi (dot t L) - 1) * subT L x`
    have hdiff : chi (dot t (allOnes h)) * phi t x - phi 0 x = (chi (dot t L) - 1) * subT L x := by
      rw [hphi_exp t x, hphi_exp 0 x, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single L]
      · rw [dot_zero_left, chi_zero, one_mul, dot_add_right, chi_add, ← mul_assoc, ← mul_assoc,
            chi_mul_self, one_mul]; ring
      · intro y _ hyL
        by_cases hp : 0 < prob y
        · have hdoty : dot t y = 0 := Finset.sum_eq_zero fun j _ => by
            by_cases hyj : y j = 0
            · simp [hyj]
            · rw [(Finset.mem_filter.mp ht).2 j ((hother y hp hyL).1 j hyj), zero_mul]
          rw [dot_add_right, hdoty, add_zero, ← mul_assoc, chi_mul_self, one_mul,
              dot_zero_left, chi_zero, one_mul, sub_self]
        · simp [hsub_of_np y x hp]
      · intro habs; exact absurd (Finset.mem_univ L) habs
    rcases hE01 with hE0 | hE1
    · have hsubL0 : subT L x = 0 := by
        rcases hphi_sign 0 x with h0 | h0 <;> rw [h0] at hE0 <;> linarith
      rw [hE0]; simp only [zero_ne_one, ↓reduceIte, mul_one]
      rw [hsubL0, mul_zero] at hdiff; linarith
    · rw [hE1]; simp only [↓reduceIte]
      have hsubL_eq : subT L x = phi 0 x := by
        rcases hphi_sign 0 x with h0 | h0 <;> rw [h0] at hE1 ⊢ <;> linarith
      rw [hsubL_eq] at hdiff; linarith

/-- Combine pointwise flip behaviors of expressions 1 and 2 into a lower bound on the
simultaneous-flip average `E_x E_{t ∈ flipSet U} [φ₁(0) φ₂(0) φ₁(t) φ₂(t)]`! -/
private lemma flip_avg_lower {X : Type*} [Fintype X] [Nonempty X] {h : ℕ}
    (phi1_fn phi2_fn : (Fin h → ZMod 2) → X → ℚ)
    (h1_sq : ∀ x, phi1_fn 0 x * phi1_fn 0 x = 1)
    (h2_sq : ∀ x, phi2_fn 0 x * phi2_fn 0 x = 1)
    (U : Finset (Fin h))
    (E₁ E₂ : X → ℚ) (L₁ L₂ : Fin h → ZMod 2)
    (hE₁_01 : ∀ x, E₁ x = 0 ∨ E₁ x = 1)
    (hE₂_01 : ∀ x, E₂ x = 0 ∨ E₂ x = 1)
    (hL₁_out : (∃ x, E₁ x = 1) → ∃ j : Fin h, L₁ j ≠ 0 ∧ j ∉ U)
    (hL₂_out : (∃ x, E₂ x = 1) → ∃ j : Fin h, L₂ j ≠ 0 ∧ j ∉ U)
    (hbeh₁ : ∀ x, ∀ t ∈ flipSet U,
      chi (dot t (allOnes h)) * phi1_fn t x = phi1_fn 0 x * (if E₁ x = 1 then chi (dot t L₁) else 1))
    (hbeh₂ : ∀ x, ∀ t ∈ flipSet U,
      chi (dot t (allOnes h)) * phi2_fn t x = phi2_fn 0 x * (if E₂ x = 1 then chi (dot t L₂) else 1)) :
    1 - (Fintype.card X : ℚ)⁻¹ * ∑ x : X, E₁ x - (Fintype.card X : ℚ)⁻¹ * ∑ x : X, E₂ x ≤
      ((Fintype.card X : ℚ) * ((flipSet U).card : ℚ))⁻¹ *
        ∑ x : X, ∑ t ∈ flipSet U, phi1_fn 0 x * phi2_fn 0 x * phi1_fn t x * phi2_fn t x := by
  have hXpos : (0 : ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hFpos : (0 : ℚ) < (flipSet U).card := Nat.cast_pos.mpr (flipSet_card_pos U)
  have hpt : ∀ x : X, ((flipSet U).card : ℚ) * (1 - E₁ x - E₂ x) ≤
      ∑ t ∈ flipSet U, phi1_fn 0 x * phi2_fn 0 x * phi1_fn t x * phi2_fn t x := by
    intro x
    have hprod : ∀ t ∈ flipSet U,
        phi1_fn 0 x * phi2_fn 0 x * phi1_fn t x * phi2_fn t x =
        (if E₁ x = 1 then chi (dot t L₁) else 1) * (if E₂ x = 1 then chi (dot t L₂) else 1) := by
      intro t ht
      have hb1 := hbeh₁ x t ht
      have hb2 := hbeh₂ x t ht
      calc phi1_fn 0 x * phi2_fn 0 x * phi1_fn t x * phi2_fn t x
          = phi1_fn 0 x * phi2_fn 0 x *
              ((chi (dot t (allOnes h)) * chi (dot t (allOnes h))) * (phi1_fn t x * phi2_fn t x)) := by
              rw [chi_mul_self, one_mul]; ring
        _ = phi1_fn 0 x * phi2_fn 0 x *
              ((chi (dot t (allOnes h)) * phi1_fn t x) * (chi (dot t (allOnes h)) * phi2_fn t x)) := by ring
        _ = (phi1_fn 0 x * phi1_fn 0 x) * (phi2_fn 0 x * phi2_fn 0 x) *
              ((if E₁ x = 1 then chi (dot t L₁) else 1) * (if E₂ x = 1 then chi (dot t L₂) else 1)) := by
              rw [hb1, hb2]; ring
        _ = _ := by rw [h1_sq x, h2_sq x]; ring
    rw [Finset.sum_congr rfl hprod]
    rcases hE₁_01 x with h1 | h1 <;> rcases hE₂_01 x with h2 | h2
    · simp only [h1, h2, zero_ne_one, ↓reduceIte, mul_one, Finset.sum_const, nsmul_eq_mul]; linarith
    · simp only [h1, h2, zero_ne_one, ↓reduceIte, one_mul]
      rw [sum_flipSet_chi_dot U L₂]
      rcases hL₂_out ⟨x, h2⟩ with ⟨j, hjL, hjU⟩
      have hnot : ¬ (∀ k : Fin h, L₂ k ≠ 0 → k ∈ U) := fun hall => hjU (hall j hjL)
      rw [ite_eq_right_iff.mpr fun hc => absurd hc hnot]; linarith
    · simp only [h1, h2, zero_ne_one, ↓reduceIte, mul_one]
      rw [sum_flipSet_chi_dot U L₁]
      rcases hL₁_out ⟨x, h1⟩ with ⟨j, hjL, hjU⟩
      have hnot : ¬ (∀ k : Fin h, L₁ k ≠ 0 → k ∈ U) := fun hall => hjU (hall j hjL)
      rw [ite_eq_right_iff.mpr fun hc => absurd hc hnot]; linarith
    · simp only [h1, h2, ↓reduceIte]
      have hchi : ∀ t ∈ flipSet U, chi (dot t L₁) * chi (dot t L₂) = chi (dot t (L₁ + L₂)) :=
        fun t _ => by rw [dot_add_right, chi_add]
      rw [Finset.sum_congr rfl hchi, sum_flipSet_chi_dot U (L₁ + L₂)]
      split_ifs <;> linarith
  have hsum : ((flipSet U).card : ℚ) * ∑ x : X, (1 - E₁ x - E₂ x) ≤
      ∑ x : X, ∑ t ∈ flipSet U, phi1_fn 0 x * phi2_fn 0 x * phi1_fn t x * phi2_fn t x := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hpt x
  have hdiv := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℚ) ≤ ((Fintype.card X : ℚ) * ((flipSet U).card : ℚ))⁻¹)
  refine le_trans ?_ hdiv
  have hXne : (Fintype.card X : ℚ) ≠ 0 := ne_of_gt hXpos
  have hFne : ((flipSet U).card : ℚ) ≠ 0 := ne_of_gt hFpos
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  apply le_of_eq
  field_simp [hXne, hFne]

/-- Marginal expectation of expression 1 over `PairRand h`. -/
private lemma pair_expect_left {h : ℕ} (u v : Fin h → (Fin h → ZMod 2))
    (c₁ uT₁ vT₁ : Fin h → ZMod 2) (f : (Fin h → ZMod 2) → ℚ) :
    ((4 : ℚ) ^ (h + 2))⁻¹ * ∑ ξ : PairRand h, f (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2)) =
      ∑ y : Fin h → ZMod 2, missProb u v c₁ uT₁ vT₁ y * f y := by
  rw [← expect_missMask u v c₁ uT₁ vT₁ f]
  have h1 : (∑ ξ : PairRand h, f (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2))) =
      ∑ a : BitPair, ∑ _b : BitPair, ∑ ω : HelperRand h, f (missMask u v c₁ uT₁ vT₁ (a, ω)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
  have h2 : (∑ ξ : ExprRand h, f (missMask u v c₁ uT₁ vT₁ ξ)) =
      ∑ a : BitPair, ∑ ω : HelperRand h, f (missMask u v c₁ uT₁ vT₁ (a, ω)) :=
    Fintype.sum_prod_type _
  rw [h1, h2]
  have hsum : (∑ a : BitPair, ∑ _b : BitPair, ∑ ω : HelperRand h, f (missMask u v c₁ uT₁ vT₁ (a, ω))) =
      4 * ∑ a : BitPair, ∑ ω : HelperRand h, f (missMask u v c₁ uT₁ vT₁ (a, ω)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, Finset.card_univ, card_bitPair, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hsum, pow_succ (4 : ℚ) (h + 1), mul_inv]
  have h4ne : (4 : ℚ) ≠ 0 := by norm_num
  field_simp [h4ne]

/-- Marginal expectation of expression 2 over `PairRand h`. -/
private lemma pair_expect_right {h : ℕ} (u v : Fin h → (Fin h → ZMod 2))
    (c₂ uT₂ vT₂ : Fin h → ZMod 2) (f : (Fin h → ZMod 2) → ℚ) :
    ((4 : ℚ) ^ (h + 2))⁻¹ * ∑ ξ : PairRand h, f (missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2)) =
      ∑ y : Fin h → ZMod 2, missProb u v c₂ uT₂ vT₂ y * f y := by
  rw [← expect_missMask u v c₂ uT₂ vT₂ f]
  have h1 : (∑ ξ : PairRand h, f (missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2))) =
      ∑ _a : BitPair, ∑ b : BitPair, ∑ ω : HelperRand h, f (missMask u v c₂ uT₂ vT₂ (b, ω)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
  have h2 : (∑ ξ : ExprRand h, f (missMask u v c₂ uT₂ vT₂ ξ)) =
      ∑ b : BitPair, ∑ ω : HelperRand h, f (missMask u v c₂ uT₂ vT₂ (b, ω)) :=
    Fintype.sum_prod_type _
  rw [h1, h2, Finset.sum_const, Finset.card_univ, card_bitPair, nsmul_eq_mul, Nat.cast_ofNat,
      pow_succ (4 : ℚ) (h + 1), mul_inv]
  have h4ne : (4 : ℚ) ≠ 0 := by norm_num
  field_simp [h4ne]

/-- Cauchy-Schwarz pair bound on `PairRand h`:
`(E[2^{|Y₁ + Y₂|}])^2 ≤ E[4^{|Y₁|}] * E[4^{|Y₂|}]`! -/
private lemma pair_cauchy_schwarz {h : ℕ} (u v : Fin h → (Fin h → ZMod 2))
    (c₁ uT₁ vT₁ c₂ uT₂ vT₂ : Fin h → ZMod 2) :
    (((4 : ℚ) ^ (h + 2))⁻¹ * ∑ ξ : PairRand h,
        (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2) + missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2))) ^ 2 ≤
      (∑ y : Fin h → ZMod 2, missProb u v c₁ uT₁ vT₁ y * (4 : ℚ) ^ wt y) *
      (∑ y : Fin h → ZMod 2, missProb u v c₂ uT₂ vT₂ y * (4 : ℚ) ^ wt y) := by
  have hle : ∑ ξ : PairRand h,
        (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2) + missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2)) ≤
      ∑ ξ : PairRand h,
        (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2)) *
        (2 : ℚ) ^ wt (missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2)) := by
    refine Finset.sum_le_sum fun ξ _ => ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (wt_add_le _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PairRand h))
    (fun ξ => (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2)))
    (fun ξ => (2 : ℚ) ^ wt (missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2)))
  have h4 : ∀ n : ℕ, ((2 : ℚ) ^ n) ^ 2 = (4 : ℚ) ^ n := fun n => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hmarg1 : ((4 : ℚ) ^ (h + 2))⁻¹ *
      ∑ ξ : PairRand h, ((2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2))) ^ 2 =
      ∑ y : Fin h → ZMod 2, missProb u v c₁ uT₁ vT₁ y * (4 : ℚ) ^ wt y := by
    simp_rw [h4]; exact pair_expect_left u v c₁ uT₁ vT₁ (fun y => (4 : ℚ) ^ wt y)
  have hmarg2 : ((4 : ℚ) ^ (h + 2))⁻¹ *
      ∑ ξ : PairRand h, ((2 : ℚ) ^ wt (missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2))) ^ 2 =
      ∑ y : Fin h → ZMod 2, missProb u v c₂ uT₂ vT₂ y * (4 : ℚ) ^ wt y := by
    simp_rw [h4]; exact pair_expect_right u v c₂ uT₂ vT₂ (fun y => (4 : ℚ) ^ wt y)
  have hnonneg : (0 : ℚ) ≤ ∑ ξ : PairRand h,
      (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2) + missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc (((4 : ℚ) ^ (h + 2))⁻¹ * ∑ ξ : PairRand h,
          (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2) + missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2))) ^ 2
      ≤ (((4 : ℚ) ^ (h + 2))⁻¹ * ∑ ξ : PairRand h,
          (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2)) *
          (2 : ℚ) ^ wt (missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2))) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℚ) ≤ ((4 : ℚ) ^ (h + 2))⁻¹)
        exact pow_le_pow_left₀ (mul_nonneg (by positivity) hnonneg) hmul 2
    _ = (((4 : ℚ) ^ (h + 2))⁻¹) ^ 2 *
          (∑ ξ : PairRand h,
            (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2)) *
            (2 : ℚ) ^ wt (missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2))) ^ 2 := mul_pow _ _ 2
    _ ≤ (((4 : ℚ) ^ (h + 2))⁻¹) ^ 2 *
          ((∑ ξ : PairRand h, ((2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2))) ^ 2) *
           (∑ ξ : PairRand h, ((2 : ℚ) ^ wt (missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2))) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (((4 : ℚ) ^ (h + 2))⁻¹ * ∑ ξ : PairRand h, ((2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2))) ^ 2) *
        (((4 : ℚ) ^ (h + 2))⁻¹ * ∑ ξ : PairRand h, ((2 : ℚ) ^ wt (missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2))) ^ 2) := by
        ring
    _ = _ := by rw [hmarg1, hmarg2]

/-- Key structural overlap lemma for two exceptional short distributions sharing helper columns `u, v`:
if any helper column `u j` or `v j` is nonzero, then `D₁` and `D₂` MUST overlap! -/
private lemma exc_short_doubletons_overlap {h : ℕ} (u v : Fin h → (Fin h → ZMod 2))
    (uT₁ vT₁ uT₂ vT₂ D₁ D₂ : Fin h → ZMod 2)
    (hD₁_wt : wt D₁ = 2) (hD₂_wt : wt D₂ = 2)
    (hs₁ : (colRank u v uT₁ vT₁ 0 = 1 ∧ LinearMap.range (colMap u v uT₁ vT₁ 0) = Submodule.span (ZMod 2) {D₁}) ∨
           (colRank u v uT₁ vT₁ 0 = 2 ∧ colRank u v uT₁ vT₁ D₁ = 1 ∧
             ∃ k : Fin h, LinearMap.range (colMap u v uT₁ vT₁ 0) = Submodule.span (ZMod 2) {D₁, unitVec k}))
    (hs₂ : (colRank u v uT₂ vT₂ 0 = 1 ∧ LinearMap.range (colMap u v uT₂ vT₂ 0) = Submodule.span (ZMod 2) {D₂}) ∨
           (colRank u v uT₂ vT₂ 0 = 2 ∧ colRank u v uT₂ vT₂ D₂ = 1 ∧
             ∃ k : Fin h, LinearMap.range (colMap u v uT₂ vT₂ 0) = Submodule.span (ZMod 2) {D₂, unitVec k}))
    (hnz : ∃ j : Fin h, u j ≠ 0 ∨ v j ≠ 0) :
    ∃ k : Fin h, D₁ k ≠ 0 ∧ D₂ k ≠ 0 := by
  by_contra hdisj
  push Not at hdisj
  -- Every helper column lies in both `range M₁` and `range M₂`
  have hhelper_mem : ∀ (uT vT : Fin h → ZMod 2) (j : Fin h),
      u j ∈ LinearMap.range (colMap u v uT vT 0) ∧ v j ∈ LinearMap.range (colMap u v uT vT 0) := by
    intro uT vT j
    rw [range_colMap_eq_span_colVec]
    exact ⟨Submodule.subset_span ⟨.inr (j, false), rfl, rfl⟩,
           Submodule.subset_span ⟨.inr (j, true), rfl, rfl⟩⟩
  -- Helper: any vector `z` of weight `≥ 2` in an exceptional range contains `supp(D)` and has `wt z ≤ 3`
  have hwt2_contains : ∀ (uT vT D : Fin h → ZMod 2), wt D = 2 →
      ((colRank u v uT vT 0 = 1 ∧ LinearMap.range (colMap u v uT vT 0) = Submodule.span (ZMod 2) {D}) ∨
       (colRank u v uT vT 0 = 2 ∧ colRank u v uT vT D = 1 ∧
         ∃ k : Fin h, LinearMap.range (colMap u v uT vT 0) = Submodule.span (ZMod 2) {D, unitVec k})) →
      ∀ z ∈ LinearMap.range (colMap u v uT vT 0), 2 ≤ wt z →
        wt z ≤ 3 ∧ ∀ i : Fin h, D i ≠ 0 → z i ≠ 0 := by
    intro uT vT D hDwt hs z hz hzw
    rcases hs with ⟨_, hsp⟩ | ⟨_, _, k, hsp⟩
    · rw [hsp, Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rcases z2_eq_zero_or_one c with rfl | rfl
      · simp [wt_zero] at hzw
      · simp only [one_smul]; exact ⟨by omega, fun i hi => hi⟩
    · rw [hsp, Submodule.mem_span_pair] at hz
      rcases hz with ⟨a, b, rfl⟩
      rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl
      · simp [wt_zero] at hzw
      · simp only [zero_smul, zero_add, one_smul] at hzw; rw [wt_unitVec] at hzw; omega
      · simp only [one_smul, zero_smul, add_zero]; exact ⟨by omega, fun i hi => hi⟩
      · simp only [one_smul] at hzw ⊢
        have hle3 : wt (D + unitVec k) ≤ 3 := le_trans (wt_add_le D (unitVec k)) (by rw [hDwt, wt_unitVec])
        have hDk0 : D k = 0 := by
          by_contra hDk
          have hDk1 : D k = 1 := (z2_eq_zero_or_one (D k)).resolve_left hDk
          have hsub : (Finset.univ.filter fun i : Fin h => (D + unitVec k) i ≠ 0) =
              (Finset.univ.filter fun i : Fin h => D i ≠ 0).erase k := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Pi.add_apply]
            by_cases hik : i = k
            · subst hik; simp [unitVec, hDk1]
            · simp [unitVec, hik]
          have hwt1 : wt (D + unitVec k) = 1 := by
            unfold wt
            have hkmem : k ∈ Finset.univ.filter (fun i : Fin h => D i ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hDk⟩
            rw [hsub, Finset.card_erase_of_mem hkmem]
            change wt D - 1 = 1; omega
          omega
        refine ⟨hle3, fun i hi => ?_⟩
        have hik : i ≠ k := fun heq => hi (heq ▸ hDk0)
        simp [unitVec, Pi.single_eq_of_ne hik, hi]
  -- Split on whether some helper column has weight `≥ 2`!
  by_cases hge2 : ∃ z : Fin h → ZMod 2, 2 ≤ wt z ∧
      z ∈ LinearMap.range (colMap u v uT₁ vT₁ 0) ∧ z ∈ LinearMap.range (colMap u v uT₂ vT₂ 0)
  · rcases hge2 with ⟨z, hzw, hz1, hz2⟩
    rcases hwt2_contains uT₁ vT₁ D₁ hD₁_wt hs₁ z hz1 hzw with ⟨hz3, hsub1⟩
    rcases hwt2_contains uT₂ vT₂ D₂ hD₂_wt hs₂ z hz2 hzw with ⟨_, hsub2⟩
    set S₁ := Finset.univ.filter fun i : Fin h => D₁ i ≠ 0
    set S₂ := Finset.univ.filter fun i : Fin h => D₂ i ≠ 0
    set Sz := Finset.univ.filter fun i : Fin h => z i ≠ 0
    have hdisjS : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      exact (Finset.mem_filter.mp hi2).2 (hdisj i (Finset.mem_filter.mp hi1).2)
    have hunion_sub : S₁ ∪ S₂ ⊆ Sz := by
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub1 i (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub2 i (Finset.mem_filter.mp h2).2⟩
    have hcard := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisjS] at hcard
    change wt D₁ + wt D₂ ≤ wt z at hcard
    omega
  · -- Subcase 2: EVERY nonzero helper column has weight 1!
    push Not at hge2
    have hcol_wt1 : ∀ j : Fin h, (u j = 0 ∨ wt (u j) = 1) ∧ (v j = 0 ∨ wt (v j) = 1) := by
      intro j
      rcases hhelper_mem uT₁ vT₁ j with ⟨hu1, hv1⟩
      rcases hhelper_mem uT₂ vT₂ j with ⟨hu2, hv2⟩
      constructor
      · by_cases h0 : u j = 0
        · left; exact h0
        · right
          have hpos : 1 ≤ wt (u j) := by by_contra hlt; exact h0 (wt_eq_zero_iff.mp (by omega))
          have hlt2 : wt (u j) < 2 := by by_contra hge; exact hge2 (u j) (by omega) hu1 hu2
          omega
      · by_cases h0 : v j = 0
        · left; exact h0
        · right
          have hpos : 1 ≤ wt (v j) := by by_contra hlt; exact h0 (wt_eq_zero_iff.mp (by omega))
          have hlt2 : wt (v j) < 2 := by by_contra hge; exact hge2 (v j) (by omega) hv1 hv2
          omega
    -- Pick a weight-1 helper column `unitVec s` in both ranges!
    have hs_ex : ∃ s : Fin h,
        unitVec s ∈ LinearMap.range (colMap u v uT₁ vT₁ 0) ∧
        unitVec s ∈ LinearMap.range (colMap u v uT₂ vT₂ 0) := by
      rcases hnz with ⟨j₀, hj₀⟩
      rcases hj₀ with hunz | hvnz
      · have hw1 : wt (u j₀) = 1 := (hcol_wt1 j₀).1.resolve_left hunz
        rcases wt_eq_one_iff.mp hw1 with ⟨s, hsu⟩
        exact ⟨s, hsu ▸ (hhelper_mem uT₁ vT₁ j₀).1, hsu ▸ (hhelper_mem uT₂ vT₂ j₀).1⟩
      · have hw1 : wt (v j₀) = 1 := (hcol_wt1 j₀).2.resolve_left hvnz
        rcases wt_eq_one_iff.mp hw1 with ⟨s, hsv⟩
        exact ⟨s, hsv ▸ (hhelper_mem uT₁ vT₁ j₀).2, hsv ▸ (hhelper_mem uT₂ vT₂ j₀).2⟩
    rcases hs_ex with ⟨s, hs1_mem, hs2_mem⟩
    -- Neither side can have rank 1 (since `span {Dᵢ}` contains no weight-1 vector!)
    have hnot_r1 : ∀ (uT vT D : Fin h → ZMod 2), wt D = 2 →
        unitVec s ∈ LinearMap.range (colMap u v uT vT 0) →
        LinearMap.range (colMap u v uT vT 0) ≠ Submodule.span (ZMod 2) {D} := by
      intro uT vT D hDwt hsm hsp
      rw [hsp, Submodule.mem_span_singleton] at hsm
      rcases hsm with ⟨c, hc⟩
      rcases z2_eq_zero_or_one c with rfl | rfl
      · have := wt_unitVec s; rw [← hc, zero_smul, wt_zero] at this; omega
      · have := wt_unitVec s; rw [← hc, one_smul, hDwt] at this; omega
    rcases hs₁ with ⟨_, hsp⟩ | ⟨hr1_2, hr1_D, k₁, hsp₁⟩
    · exact hnot_r1 uT₁ vT₁ D₁ hD₁_wt hs1_mem hsp
    rcases hs₂ with ⟨_, hsp⟩ | ⟨hr2_2, hr2_D, k₂, hsp₂⟩
    · exact hnot_r1 uT₂ vT₂ D₂ hD₂_wt hs2_mem hsp
    have hD₁_in : D₁ ∈ LinearMap.range (colMap u v uT₁ vT₁ 0) := by
      rw [hsp₁]; exact Submodule.subset_span (Set.mem_insert D₁ {unitVec k₁})
    have hD₂_in : D₂ ∈ LinearMap.range (colMap u v uT₂ vT₂ 0) := by
      rw [hsp₂]; exact Submodule.subset_span (Set.mem_insert D₂ {unitVec k₂})
    -- Symmetric killer: if `Da s = 0` on side `a`, every nonzero helper gate lies in `Da`, contradicting `colRank_b Db = 1`!
    have hkill : ∀ (uTa vTa Da uTb vTb Db : Fin h → ZMod 2),
        wt Da = 2 →
        colRank u v uTa vTa 0 = 2 → colRank u v uTa vTa Da = 1 →
        colRank u v uTb vTb 0 = 2 → colRank u v uTb vTb Db = 1 →
        unitVec s ∈ LinearMap.range (colMap u v uTa vTa 0) →
        Da ∈ LinearMap.range (colMap u v uTa vTa 0) →
        Da s = 0 →
        (∀ i : Fin h, Da i ≠ 0 → Db i = 0) → False := by
      intro uTa vTa Da uTb vTb Db hDawt hra2 hraD hrb2 hrbD hsa hDa_in hDas0 hdisj'
      -- `range Ma = span {Da, unitVec s}`
      have hspan_a : LinearMap.range (colMap u v uTa vTa 0) = Submodule.span (ZMod 2) {Da, unitVec s} := by
        have hle : Submodule.span (ZMod 2) ({Da, unitVec s} : Set (Fin h → ZMod 2)) ≤
            LinearMap.range (colMap u v uTa vTa 0) := by
          rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
        have hli : LinearIndependent (ZMod 2) (fun bl : Bool => if bl then Da else unitVec s) := by
          rw [Fintype.linearIndependent_iff]; intro f hf
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hf
          rcases z2_eq_zero_or_one (f true) with ht | ht <;> rcases z2_eq_zero_or_one (f false) with hfa | hfa
          · intro bl; cases bl <;> assumption
          · simp [ht, hfa] at hf; have := congrFun hf s; simp [unitVec] at this
          · simp [ht, hfa] at hf; simp [hf, wt_zero] at hDawt
          · simp [ht, hfa] at hf; have := congrFun hf s; simp [hDas0, unitVec] at this
        have hrg : Set.range (fun bl : Bool => if bl then Da else unitVec s) = {Da, unitVec s} := by
          ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨bl, rfl⟩; cases bl <;> simp
          · rintro (rfl | rfl)
            · exact ⟨true, rfl⟩
            · exact ⟨false, rfl⟩
        have hrk : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({Da, unitVec s} : Set (Fin h → ZMod 2))) = 2 := by
          rw [← hrg, finrank_span_eq_card hli]; simp
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrk]; exact hra2.symm)).symm
      -- Every weight-1 vector in `range Ma` equals `unitVec s`!
      have honly_s : ∀ z ∈ LinearMap.range (colMap u v uTa vTa 0), wt z = 1 → z = unitVec s := by
        intro z hz hzw1
        rw [hspan_a, Submodule.mem_span_pair] at hz
        rcases hz with ⟨a, b, rfl⟩
        rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl
        · simp [wt_zero] at hzw1
        · simp
        · simp only [one_smul, zero_smul, add_zero] at hzw1; omega
        · simp only [one_smul] at hzw1
          have hwt3 : wt (Da + unitVec s) = 3 := by
            unfold wt
            have hset : (Finset.univ.filter fun i : Fin h => (Da + unitVec s) i ≠ 0) =
                insert s (Finset.univ.filter fun i : Fin h => Da i ≠ 0) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Pi.add_apply]
              by_cases his : i = s
              · subst his; simp [hDas0, unitVec]
              · simp [unitVec, his]
            have hnot : s ∉ Finset.univ.filter fun i : Fin h => Da i ≠ 0 := by simp [hDas0]
            rw [hset, Finset.card_insert_of_notMem hnot]; change wt Da + 1 = 3; omega
          omega
      -- Every helper column lies in `{0, unitVec s}`
      have hall_s : ∀ j : Fin h, (u j = 0 ∨ u j = unitVec s) ∧ (v j = 0 ∨ v j = unitVec s) := by
        intro j
        rcases hcol_wt1 j with ⟨hu1, hv1⟩
        rcases hhelper_mem uTa vTa j with ⟨hum, hvm⟩
        exact ⟨hu1.imp id (honly_s (u j) hum), hv1.imp id (honly_s (v j) hvm)⟩
      -- Some terminal column `uTa` or `vTa` lies outside `span {unitVec s}`!
      have hterm_out : ∃ z ∈ LinearMap.range (colMap u v uTa vTa Da), z ∉ Submodule.span (ZMod 2) {unitVec s} := by
        by_contra hall_in; push Not at hall_in
        have huT_in : uTa ∈ Submodule.span (ZMod 2) {unitVec s} :=
          hall_in uTa (by rw [range_colMap_eq_span_colVec]; exact Submodule.subset_span ⟨.inl false, trivial, rfl⟩)
        have hvT_in : vTa ∈ Submodule.span (ZMod 2) {unitVec s} :=
          hall_in vTa (by rw [range_colMap_eq_span_colVec]; exact Submodule.subset_span ⟨.inl true, trivial, rfl⟩)
        have hle1 : LinearMap.range (colMap u v uTa vTa 0) ≤ Submodule.span (ZMod 2) {unitVec s} := by
          rw [range_colMap_eq_span_colVec, Submodule.span_le]
          rintro _ ⟨i, _, rfl⟩
          cases i with
          | inl bl => cases bl <;> simpa [colVec]
          | inr jb =>
              rcases jb with ⟨j, bl⟩
              cases bl
              · rcases (hall_s j).1 with h0 | h1
                · simp [colVec, h0]
                · simp only [colVec, h1]; exact Submodule.subset_span rfl
              · rcases (hall_s j).2 with h0 | h1
                · simp [colVec, h0]
                · simp only [colVec, h1]; exact Submodule.subset_span rfl
        have hrk_le := Submodule.finrank_mono hle1
        have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {unitVec s}) = 1 :=
          finrank_span_singleton (fun h0 => by have := wt_unitVec s; rw [h0, wt_zero] at this; omega)
        change colRank u v uTa vTa 0 ≤ _ at hrk_le
        omega
      rcases hterm_out with ⟨zt, hzt_in, hzt_not⟩
      -- Hence NO gate `j` with `Da j = 0` can have a nonzero helper column (else `unitVec s ∈ range (colMap_a Da)`, making `colRank_a Da ≥ 2`)!
      have hzero_outside_Da : ∀ j : Fin h, Da j = 0 → u j = 0 ∧ v j = 0 := by
        intro j hDaj0
        have hno_s : unitVec s ∉ LinearMap.range (colMap u v uTa vTa Da) := by
          intro hs_in
          have hle : Submodule.span (ZMod 2) ({zt, unitVec s} : Set (Fin h → ZMod 2)) ≤
              LinearMap.range (colMap u v uTa vTa Da) := by
            rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
          have hli : LinearIndependent (ZMod 2) (fun bl : Bool => if bl then zt else unitVec s) := by
            rw [Fintype.linearIndependent_iff]; intro f hf
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hf
            rcases z2_eq_zero_or_one (f true) with ht | ht <;> rcases z2_eq_zero_or_one (f false) with hfa | hfa
            · intro bl; cases bl <;> assumption
            · simp [ht, hfa] at hf; have := congrFun hf s; simp [unitVec] at this
            · simp [ht, hfa] at hf; exact absurd (hf ▸ Submodule.zero_mem _) hzt_not
            · simp [ht, hfa] at hf
              have heq : zt = unitVec s := by
                ext k; have hk := congrFun hf k; simp only [Pi.add_apply, Pi.zero_apply] at hk
                exact (z2_eq_iff_add_eq_zero _ _).mpr hk
              exact absurd (heq ▸ Submodule.subset_span rfl) hzt_not
          have hrg : Set.range (fun bl : Bool => if bl then zt else unitVec s) = {zt, unitVec s} := by
            ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨bl, rfl⟩; cases bl <;> simp
            · rintro (rfl | rfl)
              · exact ⟨true, rfl⟩
              · exact ⟨false, rfl⟩
          have hrk2 : 2 ≤ colRank u v uTa vTa Da := by
            have := Submodule.finrank_mono hle
            rw [← hrg, finrank_span_eq_card hli] at this; simpa [colRank] using this
          omega
        constructor
        · rcases (hall_s j).1 with h0 | h1
          · exact h0
          · exfalso; apply hno_s
            rw [range_colMap_eq_span_colVec]
            exact Submodule.subset_span ⟨.inr (j, false), hDaj0, by simpa [colVec] using h1⟩
        · rcases (hall_s j).2 with h0 | h1
          · exact h0
          · exfalso; apply hno_s
            rw [range_colMap_eq_span_colVec]
            exact Submodule.subset_span ⟨.inr (j, true), hDaj0, by simpa [colVec] using h1⟩
      -- By disjointness, every gate in `Db` has `Da j = 0`, hence `u j = v j = 0`, so `colMap_b Db = colMap_b 0`!
      have hcol_eq : colMap u v uTb vTb Db = colMap u v uTb vTb 0 := by
        apply LinearMap.ext; intro ξ; funext k
        simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hDbj : Db j = 0
        · simp [hDbj]
        · have hDaj0 : Da j = 0 := by by_contra hDa; exact hDbj (hdisj' j hDa)
          simp [(hzero_outside_Da j hDaj0).1, (hzero_outside_Da j hDaj0).2]
      have hbad : colRank u v uTb vTb Db = colRank u v uTb vTb 0 := by unfold colRank; rw [hcol_eq]
      omega
    by_cases hD1s : D₁ s = 0
    · exact hkill uT₁ vT₁ D₁ uT₂ vT₂ D₂ hD₁_wt hr1_2 hr1_D hr2_2 hr2_D hs1_mem hD₁_in hD1s hdisj
    · have hD2s : D₂ s = 0 := hdisj s hD1s
      have hdisj_sym : ∀ i : Fin h, D₂ i ≠ 0 → D₁ i = 0 := fun i h2 => by
        by_contra h1; exact h2 (hdisj i h1)
      exact hkill uT₂ vT₂ D₂ uT₁ vT₁ D₁ hD₂_wt hr2_2 hr2_D hr1_2 hr1_D hs2_mem hD₂_in hD2s hdisj_sym

/-- When all helper columns vanish (`u = v = 0`), `Y₁` and `Y₂` are independent across `PairRand h`,
so `E[2^{|Y₁ + Y₂|}] ≤ E[2^{|Y₁|}] * E[2^{|Y₂|}]`! -/
private lemma pair_expect_prod_of_zero_helpers {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hnz : ∀ j : Fin h, u j = 0 ∧ v j = 0)
    (c₁ uT₁ vT₁ c₂ uT₂ vT₂ : Fin h → ZMod 2) :
    ((4 : ℚ) ^ (h + 2))⁻¹ * ∑ ξ : PairRand h,
        (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2) +
                      missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2)) ≤
      (∑ y : Fin h → ZMod 2, missProb u v c₁ uT₁ vT₁ y * (2 : ℚ) ^ wt y) *
      (∑ y : Fin h → ZMod 2, missProb u v c₂ uT₂ vT₂ y * (2 : ℚ) ^ wt y) := by
  have hid : ∀ ω : HelperRand h, usedMap u v ω = LinearMap.id := usedMap_eq_id_of_zero hnz
  let f₁ : BitPair → Fin h → ZMod 2 := fun a => allOnes h + (c₁ + a.1 • uT₁ + a.2 • vT₁)
  let f₂ : BitPair → Fin h → ZMod 2 := fun b => allOnes h + (c₂ + b.1 • uT₂ + b.2 • vT₂)
  have hY₁_eq : ∀ a ω, missMask u v c₁ uT₁ vT₁ (a, ω) = f₁ a := fun a ω => by
    simp [missMask, hid ω, f₁]
  have hY₂_eq : ∀ b ω, missMask u v c₂ uT₂ vT₂ (b, ω) = f₂ b := fun b ω => by
    simp [missMask, hid ω, f₂]
  have hm1_1' : (4 : ℚ)⁻¹ * ∑ a : BitPair, (2 : ℚ) ^ wt (f₁ a) =
      ∑ y : Fin h → ZMod 2, missProb u v c₁ uT₁ vT₁ y * (2 : ℚ) ^ wt y := by
    rw [← expect_missMask u v c₁ uT₁ vT₁ (fun y => (2 : ℚ) ^ wt y)]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp_rw [hY₁_eq, Finset.sum_const, Finset.card_univ, card_helperRand, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    rw [pow_succ (4 : ℚ) h, mul_inv]
    have h4h : (4 : ℚ) ^ h ≠ 0 := by positivity
    field_simp [h4h]
  have hm1_2' : (4 : ℚ)⁻¹ * ∑ b : BitPair, (2 : ℚ) ^ wt (f₂ b) =
      ∑ y : Fin h → ZMod 2, missProb u v c₂ uT₂ vT₂ y * (2 : ℚ) ^ wt y := by
    rw [← expect_missMask u v c₂ uT₂ vT₂ (fun y => (2 : ℚ) ^ wt y)]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp_rw [hY₂_eq, Finset.sum_const, Finset.card_univ, card_helperRand, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    rw [pow_succ (4 : ℚ) h, mul_inv]
    have h4h : (4 : ℚ) ^ h ≠ 0 := by positivity
    field_simp [h4h]
  rw [← hm1_1', ← hm1_2']
  have hsub : ∑ ξ : PairRand h,
      (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2) +
                    missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2)) ≤
      (4 : ℚ) ^ h * ((∑ a : BitPair, (2 : ℚ) ^ wt (f₁ a)) * (∑ b : BitPair, (2 : ℚ) ^ wt (f₂ b))) := by
    have hsplit : ∑ ξ : PairRand h,
        (2 : ℚ) ^ wt (missMask u v c₁ uT₁ vT₁ (ξ.1, ξ.2.2) +
                      missMask u v c₂ uT₂ vT₂ (ξ.2.1, ξ.2.2)) ≤
        ∑ ξ : PairRand h, (2 : ℚ) ^ wt (f₁ ξ.1) * (2 : ℚ) ^ wt (f₂ ξ.2.1) := by
      refine Finset.sum_le_sum fun ξ _ => ?_
      rw [hY₁_eq, hY₂_eq, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (wt_add_le _ _)
    refine le_trans hsplit (le_of_eq ?_)
    rw [sum_pairRand]
    simp_rw [Finset.sum_const, Finset.card_univ, card_helperRand,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, ← Finset.sum_mul]
  calc _ ≤ ((4 : ℚ) ^ (h + 2))⁻¹ * ((4 : ℚ) ^ h *
        ((∑ a : BitPair, (2 : ℚ) ^ wt (f₁ a)) * (∑ b : BitPair, (2 : ℚ) ^ wt (f₂ b)))) :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = ((4 : ℚ)⁻¹ * ∑ a : BitPair, (2 : ℚ) ^ wt (f₁ a)) *
        ((4 : ℚ)⁻¹ * ∑ b : BitPair, (2 : ℚ) ^ wt (f₂ b)) := by
      rw [pow_add]; have h4h : (4 : ℚ) ^ h ≠ 0 := by positivity
      field_simp [h4h]

/-- `(long, long)` simultaneous-flip contradiction helper (`3/4 ≤ 1/2`). -/
private lemma td_long_long_contra {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hbias : HasBiasBound V S m) (td : TwoTargetData V S)
    (h2scale : (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ = 2)
    (h4scale : (4 : ℚ) * ((2 : ℚ) ^ m)⁻¹ ≤ 1 / 8)
    {L₁ L₂ : Fin td.h → ZMod 2} (hL₁wt : 3 ≤ wt L₁) (hL₂wt : 3 ≤ wt L₂)
    (hpL₁le : missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ ≤ 1 / 2)
    (hpL₂le : missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ ≤ 1 / 2)
    (hother₁ : ∀ y, 0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y → y ≠ L₁ →
      wt y ≤ 1 ∧ ∀ j, y j ≠ 0 → L₁ j = 0)
    (hother₂ : ∀ y, 0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y → y ≠ L₂ →
      wt y ≤ 1 ∧ ∀ j, y j ≠ 0 → L₂ j = 0)
    (hU₁card : (Finset.univ.filter fun j : Fin td.h =>
      ∃ y, 0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y ∧ y ≠ L₁ ∧ y j ≠ 0).card ≤ 1)
    (hU₂card : (Finset.univ.filter fun j : Fin td.h =>
      ∃ y, 0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y ∧ y ≠ L₂ ∧ y j ≠ 0).card ≤ 1) :
    False := by
  have hchi_pm : ∀ b : ZMod 2, chi b = 1 ∨ chi b = -1 := fun b => by
    rcases z2_eq_zero_or_one b with rfl | rfl <;> simp
  have hphi1_sign : ∀ t x, phi1 td t x = 1 ∨ phi1 td t x = -1 := fun t x => hchi_pm _
  have hphi2_sign : ∀ t x, phi2 td t x = 1 ∨ phi2 td t x = -1 := fun t x => hchi_pm _
  have hphi1_sq : ∀ x, phi1 td 0 x * phi1 td 0 x = 1 := fun x => by rw [phi1_zero, chi_mul_self]
  have hphi2_sq : ∀ x, phi2 td 0 x * phi2 td 0 x = 1 := fun x => by rw [phi2_zero, chi_mul_self]
  set U₁ := Finset.univ.filter fun j : Fin td.h =>
    ∃ y, 0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y ∧ y ≠ L₁ ∧ y j ≠ 0
  set U₂ := Finset.univ.filter fun j : Fin td.h =>
    ∃ y, 0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y ∧ y ≠ L₂ ∧ y j ≠ 0
  set U := U₁ ∪ U₂
  have hUcard : U.card ≤ 2 := le_trans (Finset.card_union_le U₁ U₂) (by omega)
  have hout1 : ∃ j : Fin td.h, L₁ j ≠ 0 ∧ j ∉ U := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ.filter fun j : Fin td.h => L₁ j ≠ 0) ⊆ U :=
      fun j hj => hall j (Finset.mem_filter.mp hj).2
    have := Finset.card_le_card hsub; change wt L₁ ≤ U.card at this; omega
  have hout2 : ∃ j : Fin td.h, L₂ j ≠ 0 ∧ j ∉ U := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ.filter fun j : Fin td.h => L₂ j ≠ 0) ⊆ U :=
      fun j hj => hall j (Finset.mem_filter.mp hj).2
    have := Finset.card_le_card hsub; change wt L₂ ≤ U.card at this; omega
  have hbeh₁ := (expr_flip_behavior (phi1 td) (subTotal1 td) (missProb td.u td.v td.c₁ td.uT₁ td.vT₁)
    (missProb_nonneg _ _ _ _ _) hphi1_sign (phi1_eq_sum_subTotal1 td)
    (fun y x hp => subTotal1_eq_zero_of_prob_zero td hp x) U).2 L₁ (by omega)
    (fun y hp hyL => ⟨fun j hyj => Finset.mem_union_left U₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hp, hyL, hyj⟩),
                      (hother₁ y hp hyL).2⟩)
  have hbeh₂ := (expr_flip_behavior (phi2 td) (subTotal2 td) (missProb td.u td.v td.c₂ td.uT₂ td.vT₂)
    (missProb_nonneg _ _ _ _ _) hphi2_sign (phi2_eq_sum_subTotal2 td)
    (fun y x hp => subTotal2_eq_zero_of_prob_zero td hp x) U).2 L₂ (by omega)
    (fun y hp hyL => ⟨fun j hyj => Finset.mem_union_right U₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hp, hyL, hyj⟩),
                      (hother₂ y hp hyL).2⟩)
  have hlow := flip_avg_lower (phi1 td) (phi2 td) hphi1_sq hphi2_sq U
    (fun x => phi1 td 0 x * subTotal1 td L₁ x) (fun x => phi2 td 0 x * subTotal2 td L₂ x) L₁ L₂
    (fun x => (hbeh₁ x).1) (fun x => (hbeh₂ x).1)
    (fun _ => hout1) (fun _ => hout2)
    (fun x t ht => (hbeh₁ x).2 t ht) (fun x t ht => (hbeh₂ x).2 t ht)
  have hE₁_le : (Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi1 td 0 x * subTotal1 td L₁ x ≤ 1 / 8 := by
    have hc := subTotal1_corr_le hVS hbias td L₁; rw [h2scale] at hc
    have hinv8 : ((2 : ℚ) ^ wt L₁)⁻¹ ≤ 1 / 8 := by
      have := inv_anti₀ (by norm_num : (0 : ℚ) < 8)
        (calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
          _ ≤ (2 : ℚ) ^ wt L₁ := pow_le_pow_right₀ (by norm_num) hL₁wt)
      norm_num at this ⊢; linarith
    calc _ ≤ |(Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi1 td 0 x * subTotal1 td L₁ x| := le_abs_self _
      _ ≤ 2 * missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ * ((2 : ℚ) ^ wt L₁)⁻¹ := hc
      _ ≤ 2 * (1 / 2) * (1 / 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpL₁le (by norm_num)) hinv8 (by positivity) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hE₂_le : (Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi2 td 0 x * subTotal2 td L₂ x ≤ 1 / 8 := by
    have hc := subTotal2_corr_le hVS hbias td L₂; rw [h2scale] at hc
    have hinv8 : ((2 : ℚ) ^ wt L₂)⁻¹ ≤ 1 / 8 := by
      have := inv_anti₀ (by norm_num : (0 : ℚ) < 8)
        (calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
          _ ≤ (2 : ℚ) ^ wt L₂ := pow_le_pow_right₀ (by norm_num) hL₂wt)
      norm_num at this ⊢; linarith
    calc _ ≤ |(Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi2 td 0 x * subTotal2 td L₂ x| := le_abs_self _
      _ ≤ 2 * missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ * ((2 : ℚ) ^ wt L₂)⁻¹ := hc
      _ ≤ 2 * (1 / 2) * (1 / 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpL₂le (by norm_num)) hinv8 (by positivity) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hup := td_pair_flip_upper hVS hbias td U
  have havg_le4 : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
      (let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
       let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
       if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0) ≤ 4 := by
    have hpt : ∀ ξ : PairRand td.h,
        (let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
         let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
         if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0) ≤ 4 := by
      intro ξ; dsimp only; split_ifs with hsub
      · have hwt2 : wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
            missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤ 2 :=
          le_trans (Finset.card_le_card fun j hj => hsub j (Finset.mem_filter.mp hj).2) hUcard
        calc (2 : ℚ) ^ wt _ ≤ (2 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hwt2
          _ = 4 := by norm_num
      · norm_num
    calc _ ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ _ξ : PairRand td.h, (4 : ℚ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hpt ξ) (by positivity)
      _ = 4 := by
          rw [Finset.sum_const, Finset.card_univ, card_pairRand, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
          have h4ne : (4 : ℚ) ^ (td.h + 2) ≠ 0 := by positivity
          field_simp [h4ne]
  have hnn : (0 : ℚ) ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
      (let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
       let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
       if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> positivity)
  have hup_half : ((Fintype.card X : ℚ) * ((flipSet U).card : ℚ))⁻¹ *
      ∑ x : X, ∑ t ∈ flipSet U, phi1 td 0 x * phi2 td 0 x * phi1 td t x * phi2 td t x ≤ 1 / 2 :=
    calc _ ≤ (4 * ((2 : ℚ) ^ m)⁻¹) * (((4 : ℚ) ^ (td.h + 2))⁻¹ * _) := by linarith
      _ ≤ (1 / 8 : ℚ) * 4 := mul_le_mul h4scale havg_le4 hnn (by norm_num)
      _ = 1 / 2 := by norm_num
  linarith

/-- **Main Sharing Helper Floor (`m + 1 ≤ td.h` for all `m ≥ 5`):**
Completely analytic simultaneous-flip + Cauchy-Schwarz + overlap proof with ZERO finite replay! -/
lemma td_helpers_ge_m_add_1 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {m : ℕ} (hm : 5 ≤ m) (hbias : HasBiasBound V S m) (td : TwoTargetData V S) :
    m + 1 ≤ td.h := by
  have hge := td_helpers_ge_m hVS (by omega) hbias td
  by_contra hlt
  have hheq : td.h = m := by omega
  -- Scale factors at `td.h = m`, `5 ≤ m`
  have h2m_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have h2scale : (2 : ℚ) ^ (td.h + 1) * ((2 : ℚ) ^ m)⁻¹ = 2 := by
    rw [hheq, pow_succ, mul_assoc, mul_comm (2 : ℚ), ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt h2m_pos), one_mul]
  have h4scale : (4 : ℚ) * ((2 : ℚ) ^ m)⁻¹ ≤ 1 / 8 := by
    have h32 : (32 : ℚ) ≤ (2 : ℚ) ^ m :=
      calc (32 : ℚ) = (2 : ℚ) ^ 5 := by norm_num
        _ ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hinv : ((2 : ℚ) ^ m)⁻¹ ≤ (32 : ℚ)⁻¹ := inv_anti₀ (by norm_num) h32
    linarith
  have hs1 : (1 / 2 : ℚ) ≤ ∑ y : Fin td.h → ZMod 2,
      missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y * ((2 : ℚ) ^ wt y)⁻¹ := by
    have h := td_single_score_1 hVS hbias td; rw [h2scale] at h; linarith
  have hs2 : (1 / 2 : ℚ) ≤ ∑ y : Fin td.h → ZMod 2,
      missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y * ((2 : ℚ) ^ wt y)⁻¹ := by
    have h := td_single_score_2 hVS hbias td; rw [h2scale] at h; linarith
  have hE_ge8 : (8 : ℚ) ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
      (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                    missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) := by
    have hp := td_pair_ineq hVS hbias td
    have hsum_nn : (0 : ℚ) ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
        (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have hmul : (1 : ℚ) ≤ (1 / 8 : ℚ) * (((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
        (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2))) := by
      calc (1 : ℚ) ≤ _ := hp
        _ = (4 * ((2 : ℚ) ^ m)⁻¹) * (((4 : ℚ) ^ (td.h + 2))⁻¹ * _) := by ring
        _ ≤ (1 / 8 : ℚ) * _ := mul_le_mul_of_nonneg_right h4scale hsum_nn
    linarith
  -- Helper: positive probability for any realized `missMask`
  have hprob1_pos : ∀ ξ : PairRand td.h, 0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)) := by
    intro ξ; unfold missProb
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(ξ.1, ξ.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)) (by positivity)
  have hprob2_pos : ∀ ξ : PairRand td.h, 0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ (missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) := by
    intro ξ; unfold missProb
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(ξ.2.1, ξ.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)) (by positivity)
  -- Helper: `phi1` and `phi2` take values in `{1, -1}`
  have hchi_pm : ∀ b : ZMod 2, chi b = 1 ∨ chi b = -1 := fun b => by
    rcases z2_eq_zero_or_one b with rfl | rfl <;> simp
  have hphi1_sign : ∀ t x, phi1 td t x = 1 ∨ phi1 td t x = -1 := fun t x => hchi_pm _
  have hphi2_sign : ∀ t x, phi2 td t x = 1 ∨ phi2 td t x = -1 := fun t x => hchi_pm _
  have hphi1_sq : ∀ x, phi1 td 0 x * phi1 td 0 x = 1 := fun x => by
    rw [phi1_zero, chi_mul_self]
  have hphi2_sq : ∀ x, phi2 td 0 x * phi2 td 0 x = 1 := fun x => by
    rw [phi2_zero, chi_mul_self]
  -- Helper: Cauchy-Schwarz killer when `E[4^|Y₁|] * E[4^|Y₂|] < 64`
  have hcs_kill : ∀ (B₁ B₂ : ℚ),
      (∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y * (4 : ℚ) ^ wt y) ≤ B₁ →
      (∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y * (4 : ℚ) ^ wt y) ≤ B₂ →
      0 ≤ B₁ → B₁ * B₂ < 64 → False := by
    intro B₁ B₂ hB₁ hB₂ hB1nn hlt64
    have hcs := pair_cauchy_schwarz td.u td.v td.c₁ td.uT₁ td.vT₁ td.c₂ td.uT₂ td.vT₂
    have h64 : (64 : ℚ) ≤ (((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
        (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2))) ^ 2 := by
      have : (8 : ℚ) ^ 2 ≤ _ := pow_le_pow_left₀ (by norm_num) hE_ge8 2
      norm_num at this; exact this
    have hnn2 : (0 : ℚ) ≤ ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y * (4 : ℚ) ^ wt y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (missProb_nonneg _ _ _ _ _ y) (by positivity)
    have hmul : (∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y * (4 : ℚ) ^ wt y) *
        (∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y * (4 : ℚ) ^ wt y) ≤ B₁ * B₂ :=
      mul_le_mul hB₁ hB₂ hnn2 hB1nn
    linarith
  -- Helper: weight `≤ 3` everywhere + weight `≤ 2` on `Y₁ = 0` (or `Y₂ = 0`) contradicts `E ≥ 8`
  have hwt3_kill_left :
      0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ 0 →
      (∀ ξ : PairRand td.h,
        wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
            missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤ 3) →
      (∀ ξ : PairRand td.h,
        missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) = 0 →
        wt (missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤ 2) → False := by
    intro hp0 hle3 hle2
    have hpt : ∀ ξ : PairRand td.h,
        (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤
        8 - 4 * (if missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) = 0 then (1 : ℚ) else 0) := by
      intro ξ
      by_cases h0 : missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) = 0
      · simp only [h0, ↓reduceIte, zero_add, mul_one]
        calc (2 : ℚ) ^ wt (missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2))
            ≤ (2 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) (hle2 ξ h0)
          _ = 8 - 4 := by norm_num
      · simp only [h0, ↓reduceIte, mul_zero, sub_zero]
        calc (2 : ℚ) ^ wt _ ≤ (2 : ℚ) ^ 3 := pow_le_pow_right₀ (by norm_num) (hle3 ξ)
          _ = 8 := by norm_num
    have havg : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
        (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤
        8 - 4 * missProb td.u td.v td.c₁ td.uT₁ td.vT₁ 0 := by
      have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun ξ _ => hpt ξ)
        (by positivity : (0 : ℚ) ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹)
      have hrhs : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
          (8 - 4 * (if missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) = 0 then (1 : ℚ) else 0)) =
          8 - 4 * missProb td.u td.v td.c₁ td.uT₁ td.vT₁ 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_pairRand,
            nsmul_eq_mul, ← Finset.mul_sum, mul_sub, Nat.cast_pow, Nat.cast_ofNat]
        have h4ne : (4 : ℚ) ^ (td.h + 2) ≠ 0 := by positivity
        have hc1 : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ((4 : ℚ) ^ (td.h + 2) * 8) = 8 := by field_simp [h4ne]
        have hc2 : ((4 : ℚ) ^ (td.h + 2))⁻¹ * (4 * ∑ ξ : PairRand td.h,
            (if missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) = 0 then (1 : ℚ) else 0)) =
            4 * (((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
              (if missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) = 0 then (1 : ℚ) else 0)) := by ring
        rw [hc1, hc2, pair_expect_left td.u td.v td.c₁ td.uT₁ td.vT₁ (fun y => if y = 0 then (1 : ℚ) else 0)]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro y _ hy0; simp [hy0]
        · intro h; exact absurd (Finset.mem_univ 0) h
      linarith
    linarith
  have hwt3_kill_right :
      0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ 0 →
      (∀ ξ : PairRand td.h,
        wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
            missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤ 3) →
      (∀ ξ : PairRand td.h,
        missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) = 0 →
        wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)) ≤ 2) → False := by
    intro hp0 hle3 hle2
    have hpt : ∀ ξ : PairRand td.h,
        (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤
        8 - 4 * (if missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) = 0 then (1 : ℚ) else 0) := by
      intro ξ
      by_cases h0 : missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) = 0
      · simp only [h0, ↓reduceIte, add_zero, mul_one]
        calc (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2))
            ≤ (2 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) (hle2 ξ h0)
          _ = 8 - 4 := by norm_num
      · simp only [h0, ↓reduceIte, mul_zero, sub_zero]
        calc (2 : ℚ) ^ wt _ ≤ (2 : ℚ) ^ 3 := pow_le_pow_right₀ (by norm_num) (hle3 ξ)
          _ = 8 := by norm_num
    have havg : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
        (2 : ℚ) ^ wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
                      missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤
        8 - 4 * missProb td.u td.v td.c₂ td.uT₂ td.vT₂ 0 := by
      have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun ξ _ => hpt ξ)
        (by positivity : (0 : ℚ) ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹)
      have hrhs : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
          (8 - 4 * (if missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) = 0 then (1 : ℚ) else 0)) =
          8 - 4 * missProb td.u td.v td.c₂ td.uT₂ td.vT₂ 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_pairRand,
            nsmul_eq_mul, ← Finset.mul_sum, mul_sub, Nat.cast_pow, Nat.cast_ofNat]
        have h4ne : (4 : ℚ) ^ (td.h + 2) ≠ 0 := by positivity
        have hc1 : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ((4 : ℚ) ^ (td.h + 2) * 8) = 8 := by field_simp [h4ne]
        have hc2 : ((4 : ℚ) ^ (td.h + 2))⁻¹ * (4 * ∑ ξ : PairRand td.h,
            (if missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) = 0 then (1 : ℚ) else 0)) =
            4 * (((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
              (if missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) = 0 then (1 : ℚ) else 0)) := by ring
        rw [hc1, hc2, pair_expect_right td.u td.v td.c₂ td.uT₂ td.vT₂ (fun y => if y = 0 then (1 : ℚ) else 0)]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro y _ hy0; simp [hy0]
        · intro h; exact absurd (Finset.mem_univ 0) h
      linarith
    linarith
  -- Helper: `(long 1, short 2)` killer
  have hlong1_short2 : ∀ (L₁ : Fin td.h → ZMod 2), 3 ≤ wt L₁ →
      0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ →
      0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ 0 →
      (∀ y, 0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y → y ≠ L₁ →
        wt y ≤ 1 ∧ ∀ j, y j ≠ 0 → L₁ j = 0) →
      (∀ y, 0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y → wt y ≤ 2) →
      (Finset.univ.filter fun j : Fin td.h =>
        ∃ y, 0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y ∧ y j ≠ 0).card ≤ 3 → False := by
    intro L₁ hL₁wt hL₁pos h01pos hother₁ hshort₂ hU₂card
    set U₁ := Finset.univ.filter fun j : Fin td.h =>
      ∃ y, 0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y ∧ y ≠ L₁ ∧ y j ≠ 0
    set U₂ := Finset.univ.filter fun j : Fin td.h =>
      ∃ y, 0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y ∧ y j ≠ 0
    set U := U₁ ∪ U₂
    by_cases hout : ∃ j : Fin td.h, L₁ j ≠ 0 ∧ j ∉ U
    · -- `L₁` extends outside `U`: simultaneous flips on `flipSet U` give `1 - p₁(L₁)/4 ≤ 1 - p₁(L₁)`!
      rcases hout with ⟨j₀, hj₀L, hj₀U⟩
      have hbeh₁ := (expr_flip_behavior (phi1 td) (subTotal1 td) (missProb td.u td.v td.c₁ td.uT₁ td.vT₁)
        (missProb_nonneg _ _ _ _ _) hphi1_sign (phi1_eq_sum_subTotal1 td)
        (fun y x hp => subTotal1_eq_zero_of_prob_zero td hp x) U).2 L₁ (by omega)
        (fun y hp hyL => ⟨fun j hyj => Finset.mem_union_left U₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hp, hyL, hyj⟩),
                          (hother₁ y hp hyL).2⟩)
      have hbeh₂ := (expr_flip_behavior (phi2 td) (subTotal2 td) (missProb td.u td.v td.c₂ td.uT₂ td.vT₂)
        (missProb_nonneg _ _ _ _ _) hphi2_sign (phi2_eq_sum_subTotal2 td)
        (fun y x hp => subTotal2_eq_zero_of_prob_zero td hp x) U).1
        (fun y hp j hyj => Finset.mem_union_right U₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hp, hyj⟩))
      have hlow := flip_avg_lower (phi1 td) (phi2 td) hphi1_sq hphi2_sq U
        (fun x => phi1 td 0 x * subTotal1 td L₁ x) (fun _ => 0) L₁ 0
        (fun x => (hbeh₁ x).1) (fun _ => Or.inl rfl)
        (fun _ => ⟨j₀, hj₀L, hj₀U⟩) (fun ⟨_, h⟩ => absurd h (by norm_num))
        (fun x t ht => (hbeh₁ x).2 t ht)
        (fun x t ht => by simpa using hbeh₂ x t ht)
      have hE₁_le : (Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi1 td 0 x * subTotal1 td L₁ x ≤
          missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ / 4 := by
        have hc := subTotal1_corr_le hVS hbias td L₁
        rw [h2scale] at hc
        have hinv8 : ((2 : ℚ) ^ wt L₁)⁻¹ ≤ 1 / 8 := by
          have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ wt L₁ :=
            calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
              _ ≤ (2 : ℚ) ^ wt L₁ := pow_le_pow_right₀ (by norm_num) hL₁wt
          have := inv_anti₀ (by norm_num) h8; norm_num at this ⊢; linarith
        calc _ ≤ |(Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi1 td 0 x * subTotal1 td L₁ x| := le_abs_self _
          _ ≤ 2 * missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ * ((2 : ℚ) ^ wt L₁)⁻¹ := hc
          _ ≤ 2 * missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ * (1 / 8) :=
              mul_le_mul_of_nonneg_left hinv8 (mul_nonneg (by norm_num) (missProb_nonneg _ _ _ _ _ L₁))
          _ = missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ / 4 := by ring
      have hup := td_pair_flip_upper hVS hbias td U
      have hpt_up : ∀ ξ : PairRand td.h,
          (let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
           let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
           if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0) ≤
          8 * (if missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) = L₁ then (0 : ℚ) else 1) := by
        intro ξ; dsimp only
        split_ifs with hsub hY1L
        · exfalso
          have hY2j0 : missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) j₀ = 0 := by
            by_contra hne
            exact hj₀U (Finset.mem_union_right U₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hprob2_pos ξ, hne⟩))
          have hsumj0 : (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
              missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) j₀ ≠ 0 := by
            simp [hY1L, hY2j0, hj₀L]
          exact hj₀U (hsub j₀ hsumj0)
        · rw [mul_one]
          have hw1 : wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)) ≤ 1 :=
            (hother₁ _ (hprob1_pos ξ) hY1L).1
          have hw2 : wt (missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤ 2 :=
            hshort₂ _ (hprob2_pos ξ)
          have hw3 : wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
              missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤ 3 :=
            le_trans (wt_add_le _ _) (by omega)
          calc (2 : ℚ) ^ wt _ ≤ (2 : ℚ) ^ 3 := pow_le_pow_right₀ (by norm_num) hw3
            _ = 8 := by norm_num
        · norm_num
        · norm_num
      have havg_up : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
          (let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
           let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
           if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0) ≤
          8 * (1 - missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁) := by
        have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun ξ _ => hpt_up ξ)
          (by positivity : (0 : ℚ) ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹)
        have h2 : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
            8 * (if missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) = L₁ then (0 : ℚ) else 1) =
            8 * (1 - missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((4 : ℚ) ^ (td.h + 2))⁻¹) 8, mul_assoc,
              pair_expect_left td.u td.v td.c₁ td.uT₁ td.vT₁ (fun y => if y = L₁ then (0 : ℚ) else 1)]
          have hs : ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y *
              (if y = L₁ then (0 : ℚ) else 1) = 1 - missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ := by
            have htot := sum_missProb_eq_one td.u td.v td.c₁ td.uT₁ td.vT₁
            have hadd : ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y *
                (if y = L₁ then (0 : ℚ) else 1) + missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ =
                ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y := by
              have hsing : missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ =
                  ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y *
                    (if y = L₁ then (1 : ℚ) else 0) := by
                rw [Finset.sum_eq_single L₁]
                · simp
                · intro y _ hyL; simp [hyL]
                · intro h; exact absurd (Finset.mem_univ L₁) h
              rw [hsing, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
            linarith
          rw [hs]
        linarith
      have hup_final : ((Fintype.card X : ℚ) * ((flipSet U).card : ℚ))⁻¹ *
          ∑ x : X, ∑ t ∈ flipSet U, phi1 td 0 x * phi2 td 0 x * phi1 td t x * phi2 td t x ≤
          1 - missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ := by
        have hnn : (0 : ℚ) ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
            (let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
             let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
             if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> positivity)
        calc _ ≤ (4 * ((2 : ℚ) ^ m)⁻¹) * (((4 : ℚ) ^ (td.h + 2))⁻¹ * _) := by
              have := hup; linarith
          _ ≤ (1 / 8 : ℚ) * (8 * (1 - missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁)) :=
              mul_le_mul h4scale havg_up hnn (by norm_num)
          _ = 1 - missProb td.u td.v td.c₁ td.uT₁ td.vT₁ L₁ := by ring
      simp only [Finset.sum_const_zero, mul_zero, sub_zero] at hlow
      linarith
    · -- `supp(L₁) ⊆ U = U₁ ∪ U₂`, and `supp(L₁) ∩ U₁ = ∅` ⇒ `supp(L₁) ⊆ U₂` (`|U₂| ≤ 3`), so `wt(Y₁+Y₂) ≤ 3` always!
      push Not at hout
      have hL₁_in_U₂ : ∀ j : Fin td.h, L₁ j ≠ 0 → j ∈ U₂ := by
        intro j hjL
        rcases Finset.mem_union.mp (hout j hjL) with hjU1 | hjU2
        · exfalso
          rcases (Finset.mem_filter.mp hjU1).2 with ⟨y, hp, hyL, hyj⟩
          exact hjL ((hother₁ y hp hyL).2 j hyj)
        · exact hjU2
      refine hwt3_kill_left h01pos (fun ξ => ?_) (fun ξ _ => hshort₂ _ (hprob2_pos ξ))
      by_cases hY1L : missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) = L₁
      · have hsub : (Finset.univ.filter fun j : Fin td.h =>
            (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
             missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) j ≠ 0) ⊆ U₂ := by
          intro j hj
          have hne : (L₁ + missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) j ≠ 0 := by
            rw [← hY1L]; exact (Finset.mem_filter.mp hj).2
          by_cases hLj : L₁ j ≠ 0
          · exact hL₁_in_U₂ j hLj
          · push Not at hLj
            have hY2j : missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) j ≠ 0 := by
              intro h0; exact hne (by simp [hLj, h0])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hprob2_pos ξ, hY2j⟩
        exact le_trans (Finset.card_le_card hsub) hU₂card
      · exact le_trans (wt_add_le _ _) (by
          have h1 := (hother₁ _ (hprob1_pos ξ) hY1L).1
          have h2 := hshort₂ _ (hprob2_pos ξ); omega)
  -- Symmetric helper: `(short 1, long 2)` killer
  have hshort1_long2 : ∀ (L₂ : Fin td.h → ZMod 2), 3 ≤ wt L₂ →
      0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ →
      0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ 0 →
      (∀ y, 0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y → y ≠ L₂ →
        wt y ≤ 1 ∧ ∀ j, y j ≠ 0 → L₂ j = 0) →
      (∀ y, 0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y → wt y ≤ 2) →
      (Finset.univ.filter fun j : Fin td.h =>
        ∃ y, 0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y ∧ y j ≠ 0).card ≤ 3 → False := by
    intro L₂ hL₂wt hL₂pos h02pos hother₂ hshort₁ hU₁card
    set U₁ := Finset.univ.filter fun j : Fin td.h =>
      ∃ y, 0 < missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y ∧ y j ≠ 0
    set U₂ := Finset.univ.filter fun j : Fin td.h =>
      ∃ y, 0 < missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y ∧ y ≠ L₂ ∧ y j ≠ 0
    set U := U₁ ∪ U₂
    by_cases hout : ∃ j : Fin td.h, L₂ j ≠ 0 ∧ j ∉ U
    · rcases hout with ⟨j₀, hj₀L, hj₀U⟩
      have hbeh₁ := (expr_flip_behavior (phi1 td) (subTotal1 td) (missProb td.u td.v td.c₁ td.uT₁ td.vT₁)
        (missProb_nonneg _ _ _ _ _) hphi1_sign (phi1_eq_sum_subTotal1 td)
        (fun y x hp => subTotal1_eq_zero_of_prob_zero td hp x) U).1
        (fun y hp j hyj => Finset.mem_union_left U₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hp, hyj⟩))
      have hbeh₂ := (expr_flip_behavior (phi2 td) (subTotal2 td) (missProb td.u td.v td.c₂ td.uT₂ td.vT₂)
        (missProb_nonneg _ _ _ _ _) hphi2_sign (phi2_eq_sum_subTotal2 td)
        (fun y x hp => subTotal2_eq_zero_of_prob_zero td hp x) U).2 L₂ (by omega)
        (fun y hp hyL => ⟨fun j hyj => Finset.mem_union_right U₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hp, hyL, hyj⟩),
                          (hother₂ y hp hyL).2⟩)
      have hlow := flip_avg_lower (phi1 td) (phi2 td) hphi1_sq hphi2_sq U
        (fun _ => 0) (fun x => phi2 td 0 x * subTotal2 td L₂ x) 0 L₂
        (fun _ => Or.inl rfl) (fun x => (hbeh₂ x).1)
        (fun ⟨_, h⟩ => absurd h (by norm_num)) (fun _ => ⟨j₀, hj₀L, hj₀U⟩)
        (fun x t ht => by simpa using hbeh₁ x t ht)
        (fun x t ht => (hbeh₂ x).2 t ht)
      have hE₂_le : (Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi2 td 0 x * subTotal2 td L₂ x ≤
          missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ / 4 := by
        have hc := subTotal2_corr_le hVS hbias td L₂
        rw [h2scale] at hc
        have hinv8 : ((2 : ℚ) ^ wt L₂)⁻¹ ≤ 1 / 8 := by
          have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ wt L₂ :=
            calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
              _ ≤ (2 : ℚ) ^ wt L₂ := pow_le_pow_right₀ (by norm_num) hL₂wt
          have := inv_anti₀ (by norm_num) h8; norm_num at this ⊢; linarith
        calc _ ≤ |(Fintype.card X : ℚ)⁻¹ * ∑ x : X, phi2 td 0 x * subTotal2 td L₂ x| := le_abs_self _
          _ ≤ 2 * missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ * ((2 : ℚ) ^ wt L₂)⁻¹ := hc
          _ ≤ 2 * missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ * (1 / 8) :=
              mul_le_mul_of_nonneg_left hinv8 (mul_nonneg (by norm_num) (missProb_nonneg _ _ _ _ _ L₂))
          _ = missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ / 4 := by ring
      have hup := td_pair_flip_upper hVS hbias td U
      have hpt_up : ∀ ξ : PairRand td.h,
          (let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
           let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
           if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0) ≤
          8 * (if missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) = L₂ then (0 : ℚ) else 1) := by
        intro ξ; dsimp only
        split_ifs with hsub hY2L
        · exfalso
          have hY1j0 : missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) j₀ = 0 := by
            by_contra hne
            exact hj₀U (Finset.mem_union_left U₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hprob1_pos ξ, hne⟩))
          have hsumj0 : (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
              missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) j₀ ≠ 0 := by
            simp [hY2L, hY1j0, hj₀L]
          exact hj₀U (hsub j₀ hsumj0)
        · rw [mul_one]
          have hw1 : wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)) ≤ 2 :=
            hshort₁ _ (hprob1_pos ξ)
          have hw2 : wt (missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤ 1 :=
            (hother₂ _ (hprob2_pos ξ) hY2L).1
          have hw3 : wt (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
              missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) ≤ 3 :=
            le_trans (wt_add_le _ _) (by omega)
          calc (2 : ℚ) ^ wt _ ≤ (2 : ℚ) ^ 3 := pow_le_pow_right₀ (by norm_num) hw3
            _ = 8 := by norm_num
        · norm_num
        · norm_num
      have havg_up : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
          (let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
           let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
           if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0) ≤
          8 * (1 - missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂) := by
        have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun ξ _ => hpt_up ξ)
          (by positivity : (0 : ℚ) ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹)
        have h2 : ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
            8 * (if missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) = L₂ then (0 : ℚ) else 1) =
            8 * (1 - missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((4 : ℚ) ^ (td.h + 2))⁻¹) 8, mul_assoc,
              pair_expect_right td.u td.v td.c₂ td.uT₂ td.vT₂ (fun y => if y = L₂ then (0 : ℚ) else 1)]
          have hs : ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y *
              (if y = L₂ then (0 : ℚ) else 1) = 1 - missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ := by
            have htot := sum_missProb_eq_one td.u td.v td.c₂ td.uT₂ td.vT₂
            have hadd : ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y *
                (if y = L₂ then (0 : ℚ) else 1) + missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ =
                ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y := by
              have hsing : missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ =
                  ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y *
                    (if y = L₂ then (1 : ℚ) else 0) := by
                rw [Finset.sum_eq_single L₂]
                · simp
                · intro y _ hyL; simp [hyL]
                · intro h; exact absurd (Finset.mem_univ L₂) h
              rw [hsing, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
            linarith
          rw [hs]
        linarith
      have hup_final : ((Fintype.card X : ℚ) * ((flipSet U).card : ℚ))⁻¹ *
          ∑ x : X, ∑ t ∈ flipSet U, phi1 td 0 x * phi2 td 0 x * phi1 td t x * phi2 td t x ≤
          1 - missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ := by
        have hnn : (0 : ℚ) ≤ ((4 : ℚ) ^ (td.h + 2))⁻¹ * ∑ ξ : PairRand td.h,
            (let Y₁ := missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2)
             let Y₂ := missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)
             if (∀ j : Fin td.h, (Y₁ + Y₂) j ≠ 0 → j ∈ U) then (2 : ℚ) ^ wt (Y₁ + Y₂) else 0) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> positivity)
        calc _ ≤ (4 * ((2 : ℚ) ^ m)⁻¹) * (((4 : ℚ) ^ (td.h + 2))⁻¹ * _) := by
              have := hup; linarith
          _ ≤ (1 / 8 : ℚ) * (8 * (1 - missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂)) :=
              mul_le_mul h4scale havg_up hnn (by norm_num)
          _ = 1 - missProb td.u td.v td.c₂ td.uT₂ td.vT₂ L₂ := by ring
      simp only [Finset.sum_const_zero, mul_zero, sub_zero] at hlow
      linarith
    · push Not at hout
      have hL₂_in_U₁ : ∀ j : Fin td.h, L₂ j ≠ 0 → j ∈ U₁ := by
        intro j hjL
        rcases Finset.mem_union.mp (hout j hjL) with hjU1 | hjU2
        · exact hjU1
        · exfalso
          rcases (Finset.mem_filter.mp hjU2).2 with ⟨y, hp, hyL, hyj⟩
          exact hjL ((hother₂ y hp hyL).2 j hyj)
      refine hwt3_kill_right h02pos (fun ξ => ?_) (fun ξ _ => hshort₁ _ (hprob1_pos ξ))
      by_cases hY2L : missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2) = L₂
      · have hsub : (Finset.univ.filter fun j : Fin td.h =>
            (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) +
             missMask td.u td.v td.c₂ td.uT₂ td.vT₂ (ξ.2.1, ξ.2.2)) j ≠ 0) ⊆ U₁ := by
          intro j hj
          have hne : (missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) + L₂) j ≠ 0 := by
            rw [← hY2L]; exact (Finset.mem_filter.mp hj).2
          by_cases hLj : L₂ j ≠ 0
          · exact hL₂_in_U₁ j hLj
          · push Not at hLj
            have hY1j : missMask td.u td.v td.c₁ td.uT₁ td.vT₁ (ξ.1, ξ.2.2) j ≠ 0 := by
              intro h0; exact hne (by simp [hLj, h0])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hprob1_pos ξ, hY1j⟩
        exact le_trans (Finset.card_le_card hsub) hU₁card
      · exact le_trans (wt_add_le _ _) (by
          have h1 := hshort₁ _ (hprob1_pos ξ)
          have h2 := (hother₂ _ (hprob2_pos ξ) hY2L).1; omega)
  -- Now classify BOTH expressions and dispatch all 9 combinations cleanly!
  have hc1 := single_expr_classify td.hu_tri td.hv_tri hs1
  have hc2 := single_expr_classify td.hu_tri td.hv_tri hs2
  cases hc1 with
  | long L₁ hL₁wt hL₁pos h01pos _ hpL₁le hother₁ hU₁card =>
      cases hc2 with
      | long L₂ hL₂wt _ _ _ hpL₂le hother₂ hU₂card =>
          exact td_long_long_contra hVS hbias td h2scale h4scale hL₁wt hL₂wt hpL₁le hpL₂le hother₁ hother₂ hU₁card hU₂card
      | nonExcShort hshort₂ hU₂card _ =>
          exact hlong1_short2 L₁ hL₁wt hL₁pos h01pos hother₁ hshort₂ hU₂card
      | excShort _ _ _ _ hshort₂ hU₂card _ _ _ _ =>
          exact hlong1_short2 L₁ hL₁wt hL₁pos h01pos hother₁ hshort₂ hU₂card
  | nonExcShort hshort₁ hU₁card hm2_1 =>
      cases hc2 with
      | long L₂ hL₂wt hL₂pos h02pos _ _ hother₂ _ =>
          exact hshort1_long2 L₂ hL₂wt hL₂pos h02pos hother₂ hshort₁ hU₁card
      | nonExcShort _ _ hm2_2 =>
          exact hcs_kill (53 / 8) (53 / 8) hm2_1 hm2_2 (by norm_num) (by norm_num)
      | excShort _ _ _ _ _ _ hm2_2 _ _ _ =>
          exact hcs_kill (53 / 8) (37 / 4) hm2_1 hm2_2 (by norm_num) (by norm_num)
  | excShort D₁ hD₁wt _ h01pos hshort₁ hU₁card hm2_1 hm1_1 hreach₁ hstruct₁ =>
      cases hc2 with
      | long L₂ hL₂wt hL₂pos h02pos _ _ hother₂ _ =>
          exact hshort1_long2 L₂ hL₂wt hL₂pos h02pos hother₂ hshort₁ hU₁card
      | nonExcShort _ _ hm2_2 =>
          exact hcs_kill (37 / 4) (53 / 8) hm2_1 hm2_2 (by norm_num) (by norm_num)
      | excShort D₂ hD₂wt _ _ hshort₂ _ _ hm1_2 hreach₂ hstruct₂ =>
          -- `(excShort, excShort)`: either all helper columns vanish (independent product ≤ 121/16 < 8)
          -- OR `exc_short_doubletons_overlap` forces `D₁, D₂` to overlap (`wt(Y₁+Y₂) ≤ 3`, `< 8`)!
          by_cases hnz : ∃ j : Fin td.h, td.u j ≠ 0 ∨ td.v j ≠ 0
          · rcases exc_short_doubletons_overlap td.u td.v td.uT₁ td.vT₁ td.uT₂ td.vT₂ D₁ D₂
              hD₁wt hD₂wt hstruct₁ hstruct₂ hnz with ⟨k₀, hk₁, hk₂⟩
            have hD12_wt : wt (D₁ + D₂) ≤ 2 := by
              have hk1_1 : D₁ k₀ = 1 := (z2_eq_zero_or_one (D₁ k₀)).resolve_left hk₁
              have hk2_1 : D₂ k₀ = 1 := (z2_eq_zero_or_one (D₂ k₀)).resolve_left hk₂
              have hsub : (Finset.univ.filter fun i : Fin td.h => (D₁ + D₂) i ≠ 0) ⊆
                  ((Finset.univ.filter fun i : Fin td.h => D₁ i ≠ 0).erase k₀) ∪
                  ((Finset.univ.filter fun i : Fin td.h => D₂ i ≠ 0).erase k₀) := by
                intro i hi
                have hne : (D₁ + D₂) i ≠ 0 := (Finset.mem_filter.mp hi).2
                have hik : i ≠ k₀ := by
                  intro heq; subst heq; apply hne; simp [hk1_1, hk2_1]
                by_cases h1 : D₁ i ≠ 0
                · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hik, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
                · push Not at h1
                  have h2 : D₂ i ≠ 0 := fun h0 => hne (by simp [h1, h0])
                  exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hik, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
              have hk1_mem : k₀ ∈ Finset.univ.filter (fun i : Fin td.h => D₁ i ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁⟩
              have hk2_mem : k₀ ∈ Finset.univ.filter (fun i : Fin td.h => D₂ i ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂⟩
              calc wt (D₁ + D₂) ≤ _ := Finset.card_le_card hsub
                _ ≤ ((Finset.univ.filter fun i : Fin td.h => D₁ i ≠ 0).erase k₀).card +
                    ((Finset.univ.filter fun i : Fin td.h => D₂ i ≠ 0).erase k₀).card :=
                    Finset.card_union_le _ _
                _ = (wt D₁ - 1) + (wt D₂ - 1) := by
                    rw [Finset.card_erase_of_mem hk1_mem, Finset.card_erase_of_mem hk2_mem]; rfl
                _ = 2 := by omega
            refine hwt3_kill_left h01pos (fun ξ => ?_) (fun ξ _ => hshort₂ _ (hprob2_pos ξ))
            rcases hreach₁ _ (hprob1_pos ξ) with h1 | h1 <;> rcases hreach₂ _ (hprob2_pos ξ) with h2 | h2
            · rw [h1, h2]; omega
            · rw [h1]; exact le_trans (wt_add_le _ _) (by omega)
            · rw [h2]; exact le_trans (wt_add_le _ _) (by omega)
            · exact le_trans (wt_add_le _ _) (by omega)
          · push Not at hnz
            have hprod := pair_expect_prod_of_zero_helpers hnz td.c₁ td.uT₁ td.vT₁ td.c₂ td.uT₂ td.vT₂
            have hnn2 : (0 : ℚ) ≤ ∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y * (2 : ℚ) ^ wt y :=
              Finset.sum_nonneg fun y _ => mul_nonneg (missProb_nonneg _ _ _ _ _ y) (by positivity)
            have hlt8 : (∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₁ td.uT₁ td.vT₁ y * (2 : ℚ) ^ wt y) *
                (∑ y : Fin td.h → ZMod 2, missProb td.u td.v td.c₂ td.uT₂ td.vT₂ y * (2 : ℚ) ^ wt y) ≤
                (11 / 4 : ℚ) * (11 / 4) :=
              mul_le_mul hm1_1 hm1_2 hnn2 (by norm_num)
            linarith

/-! ### 5.1 Headline Abstract Sharing Theorems (Product Programs, `MCCircuit`, `B2Circuit`) -/

/-- Baseline abstract sharing bound: `d + m - 1 ≤ G` for any `d ≥ 2`, `m ≥ 1`. -/
theorem sharing_program_ge_d_add_m_sub_1 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d m : ℕ} (hd : 2 ≤ d) (hbias : HasBiasBound V S m)
    {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    d + m - 1 ≤ G := by
  rcases helper_terminal_extract hVS hd hp hFS hFindep hS with ⟨td, htd⟩
  have hh := td_helpers_ge_m_sub_1 hVS hbias td
  omega

/-- Equality-slack abstract sharing bound: `d + m ≤ G` for ALL `d ≥ 2` and ALL `m ≥ 3`! -/
theorem sharing_program_ge_d_add_m {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (hbias : HasBiasBound V S m)
    {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    d + m ≤ G := by
  rcases helper_terminal_extract hVS hd hp hFS hFindep hS with ⟨td, htd⟩
  have hh := td_helpers_ge_m hVS hm hbias td
  omega

/-- **Main Analytic Sharing Theorem (`d + m + 1 ≤ G` for ALL `d ≥ 2` and ALL `m ≥ 5`):**
Completely unrestricted depth, zero finite replay! -/
theorem sharing_program_ge_d_add_m_add_1 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m) (hbias : HasBiasBound V S m)
    {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    d + m + 1 ≤ G := by
  rcases helper_terminal_extract hVS hd hp hFS hFindep hS with ⟨td, htd⟩
  have hh := td_helpers_ge_m_add_1 hVS hm hbias td
  omega

/-- Convenience wrapper for `MCCircuit`: `d + m ≤ C.mcSize` (`d ≥ 2, m ≥ 3`). -/
theorem sharing_mcCircuit_ge_d_add_m {N d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m ≤ C.mcSize := by
  rcases mcCircuit_to_productProgram C hC with ⟨hp, hout⟩
  have hS : affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i)) ≤
      prefixSpan (affSubspace N) (mcProgramGates C.prog) C.mcSize :=
    sup_le le_sup_left (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hout i))
  exact sharing_program_ge_d_add_m le_sup_left hd hm hbias hp
    (fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)) hFindep hS

/-- **Main `MCCircuit` Sharing Theorem (`d + m + 1 ≤ C.mcSize` for ALL `d ≥ 2, m ≥ 5`)!** -/
theorem sharing_mcCircuit_ge_d_add_m_add_1 {N d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m + 1 ≤ C.mcSize := by
  rcases mcCircuit_to_productProgram C hC with ⟨hp, hout⟩
  have hS : affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i)) ≤
      prefixSpan (affSubspace N) (mcProgramGates C.prog) C.mcSize :=
    sup_le le_sup_left (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hout i))
  exact sharing_program_ge_d_add_m_add_1 le_sup_left hd hm hbias hp
    (fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)) hFindep hS

/-- `B2Circuit` nonlinear-gate sharing theorem (`d + m ≤ C.nonlinearGateCount`, `d ≥ 2, m ≥ 3`). -/
theorem sharing_b2Circuit_nl_ge_d_add_m {N d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : B2Circuit N d) (hC : C.computes F) :
    d + m ≤ C.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize C]
  exact sharing_mcCircuit_ge_d_add_m hd hm hFindep hbias (b2Circuit_to_mcCircuit C)
    (b2Circuit_to_mcCircuit_computes C hC)

/-- **Main `B2Circuit` Nonlinear-Gate Sharing Theorem (`d + m + 1 ≤ C.nonlinearGateCount`, `d ≥ 2, m ≥ 5`)!** -/
theorem sharing_b2Circuit_nl_ge_d_add_m_add_1 {N d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : B2Circuit N d) (hC : C.computes F) :
    d + m + 1 ≤ C.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize C]
  exact sharing_mcCircuit_ge_d_add_m_add_1 hd hm hFindep hbias (b2Circuit_to_mcCircuit C)
    (b2Circuit_to_mcCircuit_computes C hC)

end Section5SharingTheorems

end BeyondDegUnaryEC.BiasSharing
