module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import ModMulMC.Defs
public import ModMulMC.SecpCert

/-!
# Unrestricted Circuit Degree Filtration (`MC ≥ D + r - 2`), Full-`B₂` Bridge, Exact Sharpness, & Shared Arithmetic Engine

Self-contained pure-Mathlib4 proofs of:
1. Full 16-gate `B2Circuit → MCCircuit` pointwise simulation preserving exact nonlinear gate count.
2. Boyar–Find / Schnorr ANF prefix-gate degree bound (`deg(gate_t) ≤ t + 2`).
3. Coordinate-face involution annihilation (`faceSum_eq_zero_of_mem_polyLe`) and promise-domain
   degree-filtration lower bounds (`MC ≥ D + r - 2`, full-span corollaries, and `B₂` transfer).
4. Exact sharpness (`MC = D + r - 2`) for all `D ≥ 2, r ≥ 1` via `sharpTarget D r`.
5. Soundness of unsigned little-endian binary modular multiplication, Euclidean floor sums
   (`fsRaw_sound`), strip partition (`strip_partition_sum`), threshold-crossing reciprocity
   (`threshold_reciprocity`), and the zero-parity top-down `D`-vector recurrence (`evalOddD_sound`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536

namespace ModMulMC

lemma MCCircuit.computes_imp_computesOn {n m : ℕ} {C : MCCircuit n m}
    {P : (Fin n → Bool) → Prop} {F : (Fin n → Bool) → Fin m → Bool}
    (h : C.computes F) : C.computesOn P F :=
  fun x _ => h x

lemma B2Circuit.computes_imp_computesOn {n m : ℕ} {C : B2Circuit n m}
    {P : (Fin n → Bool) → Prop} {F : (Fin n → Bool) → Fin m → Bool}
    (h : C.computes F) : C.computesOn P F :=
  fun x _ => h x

def MCAffine.castLen {k k' : ℕ} (h : k = k') (L : MCAffine k) : MCAffine k' :=
  ⟨L.const, fun i => L.mask (Fin.cast h.symm i)⟩

def MCGate.castLen {k k' : ℕ} (h : k = k') (G : MCGate k) : MCGate k' :=
  ⟨G.left.castLen h, G.right.castLen h⟩

namespace Proofs

open scoped BigOperators
open Finset

/-! ## Section 1: Unrestricted Boolean Circuit Models & Promise-Domain Degree Filtration (`MC ≥ D + r - 2`) -/

section Section1DegreeFiltration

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

private lemma evalWires_snoc_last {n k : ℕ} (prev : MCProgram n k) (gate : MCGate (n + k))
    (x : Fin n → Bool) (i : Fin (n + (k + 1))) (hi : i.1 = n + k) :
    (MCProgram.snoc prev gate).evalWires x i =
      (gate.left.eval (prev.evalWires x) && gate.right.eval (prev.evalWires x)) := by
  have hlast : i = Fin.last (n + k) := Fin.ext hi
  subst hlast
  simp only [MCProgram.evalWires]
  exact Fin.snoc_last _ _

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
  rw [mcAffine_eval_z2]; simp [mcAffConst]

private lemma mcAffVar_eval {k : ℕ} (i : Fin k) (v : Fin k → Bool) :
    (mcAffVar i).eval v = v i := by
  apply boolToZ2_injective
  rw [mcAffine_eval_z2]
  simp only [mcAffVar, boolToZ2_false, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : (j == i) = false := beq_false_of_ne hji
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma mcAffNot_eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) :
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
                · simp [mcAffNot_eval, acc, hev x line.left]
              have hR : gR.eval (acc.prog.evalWires x) =
                  xor (andTypeFlipR line.op) (prev.trace x line.right) := by
                dsimp only [gR]
                cases hfr : andTypeFlipR line.op
                · simp [acc, hev x line.right]
                · simp [mcAffNot_eval, acc, hev x line.right]
              have htop : outAff.eval
                    (Fin.snoc (α := fun _ => Bool) (acc.prog.evalWires x)
                      (gL.eval (acc.prog.evalWires x) && gR.eval (acc.prog.evalWires x))) =
                  line.op (prev.trace x line.left) (prev.trace x line.right) := by
                dsimp only [outAff, outAff0]
                rw [hL, hR, andType_b2Op_explicit line.op hAnd]
                cases hc : andTypeConst line.op
                · simp [mcAffVar_eval]
                · simp [mcAffNot_eval, mcAffVar_eval]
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

theorem b2Circuit_to_mcCircuit_eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) :
    (b2Circuit_to_mcCircuit C).eval x = C.eval x := by
  funext j
  change ((b2ProgramToMCAcc C.program).env (C.outputs j)).eval
      ((b2ProgramToMCAcc C.program).prog.evalWires x) = C.program.trace x (C.outputs j)
  exact (b2ProgramToMCAcc_spec C.program).2 x (C.outputs j)

theorem b2Circuit_to_mcCircuit_computesOn {n m : ℕ}
    {P : (Fin n → Bool) → Prop} {F : (Fin n → Bool) → Fin m → Bool}
    (C : B2Circuit n m) (hC : C.computesOn P F) :
    (b2Circuit_to_mcCircuit C).computesOn P F := by
  intro x hx
  rw [b2Circuit_to_mcCircuit_eval]
  exact hC x hx

theorem b2Circuit_to_mcCircuit_computes {n m : ℕ} {F : (Fin n → Bool) → Fin m → Bool}
    (C : B2Circuit n m) (hC : C.computes F) :
    (b2Circuit_to_mcCircuit C).computes F :=
  fun x => by rw [b2Circuit_to_mcCircuit_eval]; exact hC x


/-- Existential full-`B₂` simulation theorem exported in `Challenge.lean` / `Solution.lean`. -/
theorem b2_to_mc_simulation {n m : ℕ} (B : B2Circuit n m) :
    ∃ C : MCCircuit n m, C.mcSize = B.nonlinearGateCount ∧ ∀ x, C.eval x = B.eval x :=
  ⟨b2Circuit_to_mcCircuit B, b2Circuit_to_mcCircuit_mcSize B, b2Circuit_to_mcCircuit_eval B⟩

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
  have hsmul : c • (fun _ : Fin N → Bool => (1 : ZMod 2)) = (fun _ => c) := by
    funext x; simp
  rw [← hsmul]
  exact Submodule.smul_mem _ c hmem

lemma coord_mem_polyLe {N d : ℕ} (hd : 1 ≤ d) (i : Fin N) :
    (fun x : Fin N → Bool => boolToZ2 (x i)) ∈ PolyLe N d := by
  have h1 : (fun x : Fin N → Bool => boolToZ2 (x i)) = monom ({i} : Finset (Fin N)) := by
    funext x; simp [monom]
  rw [h1]
  exact monom_mem_polyLe {i} (by simpa using hd)

lemma monom_mul_monom {N : ℕ} (S₁ S₂ : Finset (Fin N)) :
    monom S₁ * monom S₂ = monom (S₁ ∪ S₂) := by
  funext x
  change (∏ i ∈ S₁, boolToZ2 (x i)) * (∏ i ∈ S₂, boolToZ2 (x i)) =
    ∏ i ∈ S₁ ∪ S₂, boolToZ2 (x i)
  have hdisj : Disjoint S₁ (S₂ \ S₁) := disjoint_sdiff
  have hunion : S₁ ∪ S₂ = S₁ ∪ (S₂ \ S₁) := by ext a; simp
  have hsplit : S₂ = (S₂ ∩ S₁) ∪ (S₂ \ S₁) := by ext a; simp
  have hdisj2 : Disjoint (S₂ ∩ S₁) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr fun a h1 h2 => by simp at h1 h2; exact h2.2 h1.2
  rw [hunion, Finset.prod_union hdisj]
  conv_lhs => rw [hsplit, Finset.prod_union hdisj2, ← mul_assoc]
  congr 1
  set I := S₂ ∩ S₁
  have hsub : I ⊆ S₁ := Finset.inter_subset_right
  have h1 : S₁ = (S₁ \ I) ∪ I := (Finset.sdiff_union_of_subset hsub).symm
  have hdisj3 : Disjoint (S₁ \ I) I := Finset.sdiff_disjoint
  conv_lhs => arg 1; rw [h1, Finset.prod_union hdisj3]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hsq : ∏ i ∈ I, boolToZ2 (x i) * boolToZ2 (x i) = ∏ i ∈ I, boolToZ2 (x i) :=
    Finset.prod_congr rfl fun i _ => z2_mul_self _
  rw [hsq, ← Finset.prod_union hdisj3, ← h1]

lemma polyLe_mul {N d₁ d₂ : ℕ} {f g : F2Fun N}
    (hf : f ∈ PolyLe N d₁) (hg : g ∈ PolyLe N d₂) :
    f * g ∈ PolyLe N (d₁ + d₂) := by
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
      (fun _ => boolToZ2 L.const) +
        ∑ i : Fin N, boolToZ2 (L.mask i) • (fun x => boolToZ2 (x i)) := by
    funext x
    rw [mcAffine_eval_z2]
    simp [Finset.sum_apply]
  rw [heq]
  refine Submodule.add_mem _ (const_mem_polyLe _) (Submodule.sum_mem _ fun i _ => ?_)
  exact Submodule.smul_mem _ _ (coord_mem_polyLe (le_refl 1) i)

/-- Substituting a degree-`≤ 2` Boolean function into the last coordinate raises ANF degree by at most `1`. -/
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
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Fin.castSucc_ne_last j, hj⟩
      · rintro ⟨hne, hi⟩
        revert hne hi
        refine Fin.lastCases ?_ ?_ i
        · intro hne _; exact absurd rfl hne
        · intro j _ hj; exact ⟨j, hj, rfl⟩
    have hcard : S'.card = (S.erase (Fin.last N)).card := by
      rw [← himg, Finset.card_image_of_injective S' (Fin.castSucc_injective N)]
    have hprod_erase : ∀ x : Fin N → Bool,
        ∏ i ∈ S.erase (Fin.last N), boolToZ2 (Fin.snoc (α := fun _ => Bool) x (q x) i) =
          monom S' x := by
      intro x
      rw [← himg, Finset.prod_image (fun a _ b _ hab => Fin.castSucc_injective N hab)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Fin.snoc_castSucc]
    by_cases hlast : Fin.last N ∈ S
    · have h1le : 1 ≤ d := by
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨Fin.last N, hlast⟩
        omega
      have hcard_le : S'.card ≤ d - 1 := by
        rw [hcard, Finset.card_erase_of_mem hlast]
        omega
      have heq : (fun x => monom S (Fin.snoc (α := fun _ => Bool) x (q x))) =
          monom S' * (fun x => boolToZ2 (q x)) := by
        funext x
        simp only [monom, Pi.mul_apply]
        rw [← Finset.mul_prod_erase S _ hlast, mul_comm, hprod_erase x, Fin.snoc_last]
        rfl
      rw [heq]
      have hmul := polyLe_mul (monom_mem_polyLe S' hcard_le) hq
      have hdeg : (d - 1) + 2 = d + 1 := by omega
      rwa [hdeg] at hmul
    · have herase : S.erase (Fin.last N) = S := Finset.erase_eq_of_notMem hlast
      have hcard_le : S'.card ≤ d + 1 := by
        rw [hcard, herase]; omega
      have heq : (fun x => monom S (Fin.snoc (α := fun _ => Bool) x (q x))) = monom S' := by
        funext x
        simp only [monom]
        rw [← herase, hprod_erase x]
        rfl
      rw [heq]
      exact monom_mem_polyLe S' hcard_le
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; exact Submodule.smul_mem _ c ha

private lemma mcAffine_castLen_eval {k k' : ℕ} (h : k = k') (L : MCAffine k)
    (v : Fin k → Bool) (v' : Fin k' → Bool) (hv : ∀ i : Fin k, v i = v' (Fin.cast h i)) :
    (L.castLen h).eval v' = L.eval v := by
  subst h
  apply boolToZ2_injective
  rw [mcAffine_eval_z2, mcAffine_eval_z2]
  simp only [MCAffine.castLen, Fin.cast_refl, id_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by rw [hv i]; rfl

/-- Peel the earliest (first) AND gate off an `MCProgram n (g + 1)`, turning its output into a fresh input. -/
def peelFirstGate {n : ℕ} : ∀ {g : ℕ}, MCProgram n (g + 1) → MCGate n × MCProgram (n + 1) g
  | 0, .snoc .nil gate => (gate.castLen (Nat.add_zero n), .nil)
  | k + 1, .snoc prev gate =>
      let res := peelFirstGate prev
      (res.1, .snoc res.2 (gate.castLen (by omega : n + (k + 1) = (n + 1) + k)))

private lemma peelFirstGate_evalWires {n : ℕ} : ∀ {g : ℕ} (P : MCProgram n (g + 1))
    (x : Fin n → Bool) (i : Fin (n + (g + 1))),
    let res := peelFirstGate P
    let x' : Fin (n + 1) → Bool := Fin.snoc (α := fun _ => Bool) x (res.1.left.eval x && res.1.right.eval x)
    P.evalWires x i = res.2.evalWires x' (Fin.cast (by omega) i)
  | 0, .snoc .nil gate, x, i => by
      have hpeel : peelFirstGate (MCProgram.snoc MCProgram.nil gate) =
          (gate.castLen (Nat.add_zero n), MCProgram.nil) := rfl
      simp only [hpeel, MCProgram.evalWires]
      have hL : (gate.castLen (Nat.add_zero n)).left.eval x =
          gate.left.eval (fun j => x (Fin.cast (Nat.add_zero n) j)) :=
        mcAffine_castLen_eval (Nat.add_zero n) gate.left _ x (fun _ => rfl)
      have hR : (gate.castLen (Nat.add_zero n)).right.eval x =
          gate.right.eval (fun j => x (Fin.cast (Nat.add_zero n) j)) :=
        mcAffine_castLen_eval (Nat.add_zero n) gate.right _ x (fun _ => rfl)
      rw [hL, hR]
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro j
        simp [Fin.snoc_castSucc]
  | k + 1, .snoc prev gate, x, i => by
      have hpeel : peelFirstGate (MCProgram.snoc prev gate) =
          ((peelFirstGate prev).1, .snoc (peelFirstGate prev).2 (gate.castLen (by omega : n + (k + 1) = (n + 1) + k))) := rfl
      simp only [hpeel]
      set res := peelFirstGate prev
      set x' : Fin (n + 1) → Bool :=
        Fin.snoc (α := fun _ => Bool) x (res.1.left.eval x && res.1.right.eval x)
      have ih : ∀ j : Fin (n + (k + 1)),
          prev.evalWires x j = res.2.evalWires x' (Fin.cast (by omega) j) :=
        fun j => peelFirstGate_evalWires prev x j
      have hL : (gate.castLen (by omega : n + (k + 1) = (n + 1) + k)).left.eval (res.2.evalWires x') =
          gate.left.eval (prev.evalWires x) :=
        mcAffine_castLen_eval (by omega) gate.left (prev.evalWires x) (res.2.evalWires x') ih
      have hR : (gate.castLen (by omega : n + (k + 1) = (n + 1) + k)).right.eval (res.2.evalWires x') =
          gate.right.eval (prev.evalWires x) :=
        mcAffine_castLen_eval (by omega) gate.right (prev.evalWires x) (res.2.evalWires x') ih
      simp only [MCProgram.evalWires]
      refine Fin.lastCases ?_ ?_ i
      · have hcast_last : Fin.cast (by omega : n + (k + 1 + 1) = (n + 1) + (k + 1))
            (Fin.last (n.add (k + 1))) = Fin.last ((n + 1).add k) := by
          ext; simp [Nat.add_eq]; omega
        rw [hcast_last, Fin.snoc_last, Fin.snoc_last, hL, hR]
      · intro j
        have hcast_cs : Fin.cast (by omega : n + (k + 1 + 1) = (n + 1) + (k + 1)) j.castSucc =
            (Fin.cast (by omega : n + (k + 1) = (n + 1) + k) j).castSucc := by
          ext; simp
        rw [hcast_cs, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ih j

/-- **Boyar–Find / Schnorr Wire Degree Bound:** Every wire of any `g`-AND `MCProgram` has ANF degree `≤ g + 1`. -/
theorem mcProgram_wire_mem_polyLe :
    ∀ (g n : ℕ) (P : MCProgram n g) (i : Fin (n + g)),
      (fun x => boolToZ2 (P.evalWires x i)) ∈ PolyLe n (g + 1)
  | 0, n, .nil, i => by
      have heq : (fun x : Fin n → Bool => boolToZ2 (MCProgram.nil.evalWires x i)) =
          (fun x => boolToZ2 (x (Fin.cast (Nat.add_zero n) i))) := rfl
      rw [heq]
      exact coord_mem_polyLe (le_refl 1) _
  | g + 1, n, P, i => by
      let res := peelFirstGate P
      let q : (Fin n → Bool) → Bool := fun x => res.1.left.eval x && res.1.right.eval x
      have hq : (fun x => boolToZ2 (q x)) ∈ PolyLe n 2 := by
        have hprod : (fun x => boolToZ2 (q x)) =
            (fun x => boolToZ2 (res.1.left.eval x)) * (fun x => boolToZ2 (res.1.right.eval x)) := by
          funext x; exact boolToZ2_and _ _
        rw [hprod]
        exact polyLe_mul (mcAffine_eval_mem_polyLe res.1.left) (mcAffine_eval_mem_polyLe res.1.right)
      have hrest : (fun x' => boolToZ2 (res.2.evalWires x' (Fin.cast (by omega) i))) ∈ PolyLe (n + 1) (g + 1) :=
        mcProgram_wire_mem_polyLe g (n + 1) res.2 (Fin.cast (by omega) i)
      have hsub := polyLe_subst_quad hrest hq
      have heq : (fun x => boolToZ2 (P.evalWires x i)) =
          (fun x => boolToZ2 (res.2.evalWires (Fin.snoc (α := fun _ => Bool) x (q x)) (Fin.cast (by omega) i))) := by
        funext x
        exact congrArg boolToZ2 (peelFirstGate_evalWires P x i)
      rw [heq]
      exact hsub

/-- **Prefix-Gate Degree Bound:** Gate `t` (`0`-indexed) of any `MCProgram` has ANF degree `≤ t + 2`. -/
theorem mcProgram_gate_mem_polyLe {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
      (fun x => boolToZ2 (P.evalWires x (Fin.natAdd n t))) ∈ PolyLe n (t.1 + 2)
  | 0, .nil, t => Fin.elim0 t
  | g + 1, .snoc prev gate, t => by
      refine Fin.lastCases ?_ ?_ t
      · have h := mcProgram_wire_mem_polyLe (g + 1) n (.snoc prev gate) (Fin.natAdd n (Fin.last g))
        simpa [Fin.val_last] using h
      · intro t'
        have hprev := mcProgram_gate_mem_polyLe prev t'
        have heq : (fun x => boolToZ2 ((MCProgram.snoc prev gate).evalWires x (Fin.natAdd n t'.castSucc))) =
            (fun x => boolToZ2 (prev.evalWires x (Fin.natAdd n t'))) := by
          funext x
          have hidx : Fin.natAdd n t'.castSucc = (Fin.natAdd n t').castSucc := by ext; simp
          simp only [MCProgram.evalWires, hidx, Fin.snoc_castSucc]
        rw [heq]
        exact hprev

/-! ### 1.4 Coordinate Faces, Involution Annihilation, & Master Promise-Domain Theorem (`MC ≥ D + r - 2`) -/
lemma faceSum_add {N : ℕ} (F : CoordFace N) (f g : F2Fun N) :
    faceSum F (f + g) = faceSum F f + faceSum F g := by
  simp only [faceSum, Pi.add_apply, Finset.sum_add_distrib]

lemma faceSum_smul {N : ℕ} (F : CoordFace N) (c : ZMod 2) (f : F2Fun N) :
    faceSum F (c • f) = c * faceSum F f := by
  simp only [faceSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma faceSum_sum {N : ℕ} {ι : Type*} (F : CoordFace N) (s : Finset ι) (f : ι → F2Fun N) :
    faceSum F (∑ i ∈ s, f i) = ∑ i ∈ s, faceSum F (f i) := by
  unfold faceSum
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

lemma faceSum_congr_on {N : ℕ} (F : CoordFace N) {P : (Fin N → Bool) → Prop} {f g : F2Fun N}
    (hF : ∀ x ∈ facePoints F, P x) (hfg : ∀ x, P x → f x = g x) :
    faceSum F f = faceSum F g :=
  Finset.sum_congr rfl fun x hx => hfg x (hF x hx)

/-- Any coordinate face `F` annihilates every monomial missing at least one free coordinate of `F`. -/
lemma faceSum_monom_eq_zero {N : ℕ} (F : CoordFace N) (S : Finset (Fin N)) (hS : S.card < F.dim) :
    faceSum F (monom S) = 0 := by
  have hnot : ¬ (F.free ⊆ S) := fun hsub =>
    Nat.not_lt_of_ge (Finset.card_le_card hsub) hS
  obtain ⟨j, hjF, hjS⟩ := Finset.not_subset.mp hnot
  unfold faceSum
  rw [← Finset.sum_filter_add_sum_filter_not (facePoints F) (fun x => x j = false)]
  have hpair : ∑ x ∈ (facePoints F).filter (fun x => x j = false), monom S x =
      ∑ x ∈ (facePoints F).filter (fun x => ¬ x j = false), monom S x := by
    refine Finset.sum_bij (fun x _ => Function.update x j true) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, facePoints, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨fun i hi => ?_, by simp⟩
      have hij : i ≠ j := fun h => hi (h ▸ hjF)
      rw [Function.update_of_ne hij]
      exact hx.1 i hi
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter] at hx₁ hx₂
      funext i
      by_cases hij : i = j
      · subst hij; rw [hx₁.2, hx₂.2]
      · have := congrFun heq i
        rwa [Function.update_of_ne hij, Function.update_of_ne hij] at this
    · intro y hy
      simp only [Finset.mem_filter, facePoints, Finset.mem_univ, true_and] at hy
      refine ⟨Function.update y j false, ?_, ?_⟩
      · simp only [Finset.mem_filter, facePoints, Finset.mem_univ, true_and]
        refine ⟨fun i hi => ?_, by simp⟩
        have hij : i ≠ j := fun h => hi (h ▸ hjF)
        rw [Function.update_of_ne hij]
        exact hy.1 i hi
      · funext i
        by_cases hij : i = j
        · subst hij
          have hyt : y i = true := by cases h : y i <;> simp_all
          simp [hyt]
        · simp [Function.update_of_ne hij]
    · intro x _
      simp only [monom]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun h => hjS (h ▸ hi)
      rw [Function.update_of_ne hij]
  rw [hpair, z2_add_self]

/-- **Face Annihilation of Low-Degree Polynomials:** Any `d`-face kills `PolyLe N (d - 1)`. -/
theorem faceSum_eq_zero_of_mem_polyLe {N d : ℕ} (F : CoordFace N) {f : F2Fun N}
    (hf : f ∈ PolyLe N d) (hd : d < F.dim) :
    faceSum F f = 0 := by
  refine Submodule.span_induction (p := fun f _ => faceSum F f = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    exact faceSum_monom_eq_zero F S (lt_of_le_of_lt hS hd)
  · simp [faceSum]
  · intro a b _ _ ha hb; rw [faceSum_add, ha, hb, add_zero]
  · intro c a _ ha; rw [faceSum_smul, ha, mul_zero]

/-- **Master Promise-Domain Degree-Filtration Lower Bound (`r ≤ C.mcSize - (D - 2)`):**
For ANY promise domain `P`, ANY family of `K` coordinate faces inside `P` of dimension `≥ D`
(`D ≥ 2`), and ANY unrestricted `MCCircuit` computing `func` on `P`, the `𝔽₂`-rank `r` of the
face-parity rows is bounded above by `C.mcSize - (D - 2)`. Whenever `r ≥ 1`, unconditionally
**`D + r - 2 ≤ C.mcSize`**. -/
theorem mc_ge_of_face_rowSpan_finrank {N m K D : ℕ} (hD : 2 ≤ D)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func)) ≤
      C.mcSize - (D - 2) := by
  set s := C.mcSize - (D - 2)
  -- Rows of the output-mask matrix restricted to gates t ≥ D - 2:
  let maskRow : Fin s → (Fin m → ZMod 2) := fun u j =>
    boolToZ2 ((C.outputs j).mask ⟨N + (D - 2 + u.1), by omega⟩)
  have hsub : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) ≤
      Submodule.span (ZMod 2) (Set.range maskRow) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    -- Express faceRow (faces a) func as ∑ u : Fin s, W a u • maskRow u:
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
        funext x
        simp only [MCCircuit.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact mcAffine_eval_z2 (C.outputs j) (C.prog.evalWires x)
      rw [hout, faceSum_add, faceSum_sum]
      have hconst0 : faceSum (faces a) (fun _ => boolToZ2 (C.outputs j).const) = 0 :=
        faceSum_eq_zero_of_mem_polyLe (faces a) (const_mem_polyLe (d := 0) _) (by have := hDim a; omega)
      rw [hconst0, zero_add]
      -- Split Fin (N + C.mcSize) into primary inputs (Fin N) and gates (Fin C.mcSize):
      rw [Fin.sum_univ_add]
      have hinp0 : ∑ i : Fin N,
          faceSum (faces a) (boolToZ2 ((C.outputs j).mask (Fin.castAdd C.mcSize i)) •
            (fun x => boolToZ2 (C.prog.evalWires x (Fin.castAdd C.mcSize i)))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [faceSum_smul]
        have hwire_in : (fun x => boolToZ2 (C.prog.evalWires x (Fin.castAdd C.mcSize i))) ∈ PolyLe N 1 := by
          have hcast : ∀ g (Q : MCProgram N g) (x : Fin N → Bool),
              Q.evalWires x (Fin.castAdd g i) = x i := by
            intro g Q
            induction Q with
            | nil => intro x; rfl
            | @snoc m prev gate ih =>
                intro x
                have hidx : Fin.castAdd (m + 1) i = (Fin.castAdd m i).castSucc := by ext; simp
                simp only [MCProgram.evalWires, hidx, Fin.snoc_castSucc, ih x]
          have heq : (fun x => boolToZ2 (C.prog.evalWires x (Fin.castAdd C.mcSize i))) =
              (fun x => boolToZ2 (x i)) := funext fun x => congrArg boolToZ2 (hcast _ C.prog x)
          rw [heq]; exact coord_mem_polyLe (le_refl 1) i
        rw [faceSum_eq_zero_of_mem_polyLe (faces a) hwire_in (by have := hDim a; omega), mul_zero]
      rw [hinp0, zero_add]
      -- Now split gates t : Fin C.mcSize into t < D - 2 (killed!) and t ≥ D - 2 (bijects with Fin s):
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
          rw [faceSum_smul]
          have hmem := mcProgram_gate_mem_polyLe C.prog t
          have hlt : t.1 + 2 < (faces a).dim := by have := hDim a; omega
          rw [faceSum_eq_zero_of_mem_polyLe (faces a) hmem hlt, mul_zero]
        rw [hlow0, add_zero]
      rw [hsplit]
      refine Finset.sum_bij (fun t ht => ⟨t.1 - (D - 2), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have hv : t₁.1 - (D - 2) = t₂.1 - (D - 2) := congrArg Fin.val heq
        ext; omega
      · intro u _
        refine ⟨⟨D - 2 + u.1, by omega⟩, by simp; omega, ?_⟩
        ext; dsimp; omega
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [faceSum_smul, mul_comm]
        have hval : N + (D - 2 + (t.1 - (D - 2))) = N + t.1 := by omega
        have hfin : (⟨N + (D - 2 + (t.1 - (D - 2))), by omega⟩ : Fin (N + C.mcSize)) =
            Fin.natAdd N t := by ext; exact hval
        rw [hfin]
    dsimp only
    rw [hrow]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func))
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range maskRow)) :=
        Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Fin s) := finrank_span_le_card (Set.range maskRow) |>.trans (by
        have hle : (Set.range maskRow).toFinset.card ≤ Fintype.card (Fin s) := by
          simpa [Set.toFinset_range] using Finset.card_image_le (f := maskRow) (s := Finset.univ)
        simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hle)
    _ = s := Fintype.card_fin s

/-- **Corollary (`MC ≥ D + r - 2`):** Whenever binary row rank `r ≥ 1` on `≥ D`-dim faces inside `P`. -/
theorem mc_ge_add_sub_two_of_face_rank {N m K D r : ℕ} (hD : 2 ≤ D) (hr1 : 1 ≤ r)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hr : r ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func)))
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + r - 2 ≤ C.mcSize := by
  have hle := le_trans hr (mc_ge_of_face_rowSpan_finrank hD P func faces hDim hDom C hC)
  omega

/-- **Full-Rank Corollary (`MC ≥ D + m - 2`):** When the face-parity rows span all of `Fin m → ZMod 2`. -/
theorem mc_ge_of_face_full_span {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + m - 2 ≤ C.mcSize := by
  refine mc_ge_add_sub_two_of_face_rank hD hm P func faces hDim hDom ?_ C hC
  rw [hSpan, finrank_top, Module.finrank_pi]
  simp

/-- **Full-`B₂` Transfer (`B₂ nonlinear ≥ D + m - 2`):** Same bound for arbitrary 16-gate `B₂` circuits. -/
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

/-! ### 1.5 Exact Sharpness of `MC ≥ D + r - 2` (`F(x, y)_j = x₀⋯x_{D-2} ∧ y_j`) -/
/-- Prefix AND-chain program computing `x_0 ∧ x_1 ∧ ... ∧ x_t` in `t` AND gates. -/
def andChainProg (N : ℕ) : ∀ (t : ℕ), (t < N) → MCProgram N t
  | 0, _ => .nil
  | k + 1, hk =>
      let prev := andChainProg N k (by omega)
      let prevWire : Fin (N + k) :=
        if hk0 : k = 0 then ⟨0, by omega⟩ else ⟨N + (k - 1), by omega⟩
      .snoc prev ⟨mcAffVar prevWire, mcAffVar ⟨k + 1, by omega⟩⟩

private lemma andChainProg_eval_prefix (N : ℕ) :
    ∀ (t : ℕ) (ht : t < N) (x : Fin N → Bool),
      (andChainProg N t ht).evalWires x (if ht0 : t = 0 then ⟨0, by omega⟩ else ⟨N + (t - 1), by omega⟩) =
        (List.finRange (t + 1)).foldl (fun acc i => acc && x ⟨i.1, by omega⟩) true
  | 0, ht, x => by
      simp [andChainProg, MCProgram.evalWires, List.finRange]
  | k + 1, ht, x => by
      have ih := andChainProg_eval_prefix N k (by omega) x
      have hlast : (⟨N + (k + 1 - 1), by omega⟩ : Fin (N + (k + 1))) = Fin.last (N.add k) := by
        ext; simp [Nat.add_eq]
      have hinput : ∀ (g : ℕ) (Q : MCProgram N g) (i : Fin N),
          Q.evalWires x (Fin.castAdd g i) = x i := by
        intro g Q i
        induction Q with
        | nil => rfl
        | @snoc m prev gate ihQ =>
            have hidx : Fin.castAdd (m + 1) i = (Fin.castAdd m i).castSucc := by ext; simp
            simp only [MCProgram.evalWires, hidx, Fin.snoc_castSucc, ihQ]
      have hright : (andChainProg N k (by omega)).evalWires x ⟨k + 1, by omega⟩ = x ⟨k + 1, ht⟩ := by
        have hfin : (⟨k + 1, by omega⟩ : Fin (N + k)) = Fin.castAdd k ⟨k + 1, ht⟩ := by ext; rfl
        rw [hfin]
        exact hinput k (andChainProg N k (by omega)) ⟨k + 1, ht⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hlast, andChainProg,
        MCProgram.evalWires, Fin.snoc_last, mcAffVar_eval, ih, hright]
      conv_rhs => rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmap : ∀ (l : List (Fin (k + 1))) (init : Bool),
          (l.map Fin.castSucc).foldl (fun acc i => acc && x ⟨i.1, by omega⟩) init =
            l.foldl (fun acc i => acc && x ⟨i.1, by omega⟩) init := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons a tl ihl => intro init; simp [ihl]
      rw [hmap]
      rfl

/-- Appends `r` AND gates multiplying wire `pWire` with each `y_j` (`j < r`). -/
def appendMulY {N baseG r : ℕ} (base : MCProgram N baseG) (pWire : Fin (N + baseG))
    (yStart : ℕ) (hy : ∀ j < r, yStart + j < N) : ∀ (k : ℕ), k ≤ r → MCProgram N (baseG + k)
  | 0, _ => base
  | k + 1, hk =>
      let prev := appendMulY base pWire yStart hy k (by omega)
      .snoc prev ⟨mcAffVar ⟨pWire.1, by have hp := pWire.isLt; change pWire.1 < N + (baseG + k); omega⟩,
        mcAffVar ⟨yStart + k, by have := hy k (by omega); change yStart + k < N + (baseG + k); omega⟩⟩

private lemma appendMulY_eval_base {N baseG r : ℕ} (base : MCProgram N baseG)
    (pWire : Fin (N + baseG)) (yStart : ℕ) (hy : ∀ j < r, yStart + j < N) :
    ∀ (k : ℕ) (hk : k ≤ r) (x : Fin N → Bool) (w : Fin (N + baseG)),
      (appendMulY base pWire yStart hy k hk).evalWires x ⟨w.1, by omega⟩ = base.evalWires x w
  | 0, _, _, _ => rfl
  | k + 1, hk, x, w => by
      have hcs : (⟨w.1, by omega⟩ : Fin (N + (baseG + (k + 1)))) =
          (⟨w.1, by omega⟩ : Fin (N + (baseG + k))).castSucc := by ext; simp
      simp only [appendMulY, MCProgram.evalWires, hcs, Fin.snoc_castSucc]
      exact appendMulY_eval_base base pWire yStart hy k (by omega) x w

private lemma appendMulY_eval_gate {N baseG r : ℕ} (base : MCProgram N baseG)
    (pWire : Fin (N + baseG)) (yStart : ℕ) (hy : ∀ j < r, yStart + j < N)
    (hInput : ∀ (x : Fin N → Bool) (i : Fin N), base.evalWires x ⟨i.1, by omega⟩ = x i) :
    ∀ (k : ℕ) (hk : k ≤ r) (x : Fin N → Bool) (j : ℕ) (hj : j < k),
      (appendMulY base pWire yStart hy k hk).evalWires x ⟨N + baseG + j, by omega⟩ =
        (base.evalWires x pWire && x ⟨yStart + j, hy j (by omega)⟩)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, x, j, hj => by
      by_cases hjk : j = k
      · subst hjk
        rw [appendMulY, evalWires_snoc_last _ _ _ _ (by dsimp; omega), mcAffVar_eval, mcAffVar_eval]
        rw [appendMulY_eval_base base pWire yStart hy j (by omega) x pWire]
        have hyb := appendMulY_eval_base base pWire yStart hy j (by omega) x
          ⟨yStart + j, by have := hy j (by omega); omega⟩
        rw [hyb, hInput x ⟨yStart + j, hy j (by omega)⟩]
      · have hlt : j < k := by omega
        have hcs : (⟨N + baseG + j, by omega⟩ : Fin (N + (baseG + (k + 1)))) =
            (⟨N + baseG + j, by omega⟩ : Fin (N + (baseG + k))).castSucc := by ext; simp
        simp only [appendMulY, MCProgram.evalWires, hcs, Fin.snoc_castSucc]
        exact appendMulY_eval_gate base pWire yStart hy hInput k (by omega) x j hlt

/-- **Exact Sharpness of `MC ≥ D + r - 2` (`sharpness_degree_filtration_exact`):**
For EVERY `D ≥ 2` and `r ≥ 1`, `sharpTarget D r` is computed by an explicit `(D + r - 2)`-AND
circuit AND every unrestricted `MCCircuit` computing `sharpTarget D r` requires `≥ D + r - 2` ANDs. -/
theorem sharpness_degree_filtration_exact (D r : ℕ) (hD : 2 ≤ D) (hr : 1 ≤ r) :
    (∃ C : MCCircuit ((D - 1) + r) r, C.mcSize = D + r - 2 ∧ C.computes (sharpTarget D r)) ∧
    (∀ C : MCCircuit ((D - 1) + r) r, C.computes (sharpTarget D r) → D + r - 2 ≤ C.mcSize) := by
  constructor
  · -- Upper bound: (D - 2) ANDs for x_0 ∧ ... ∧ x_{D-2}, plus r ANDs with y_0 .. y_{r-1}
    let N := (D - 1) + r
    let baseG := D - 2
    have hlt : baseG < N := by omega
    let base := andChainProg N baseG hlt
    let pWire : Fin (N + baseG) :=
      if h0 : baseG = 0 then ⟨0, by omega⟩ else ⟨N + (baseG - 1), by omega⟩
    let prog : MCProgram N (baseG + r) :=
      appendMulY base pWire (D - 1) (fun j hj => by omega) r (le_refl r)
    let C : MCCircuit N r :=
      { mcSize := baseG + r
        prog := prog
        outputs := fun j => mcAffVar ⟨N + baseG + j.1, by omega⟩ }
    refine ⟨C, by dsimp [C, baseG]; omega, fun z => ?_⟩
    funext j
    simp only [C, MCCircuit.eval, mcAffVar_eval, sharpTarget]
    have hInput : ∀ (x : Fin N → Bool) (i : Fin N), base.evalWires x ⟨i.1, by omega⟩ = x i := by
      intro x i
      have hcast : ∀ (g : ℕ) (Q : MCProgram N g), Q.evalWires x (Fin.castAdd g i) = x i := by
        intro g Q
        induction Q with
        | nil => rfl
        | @snoc m prev gate ih =>
            have hidx : Fin.castAdd (m + 1) i = (Fin.castAdd m i).castSucc := by ext; simp
            simp only [MCProgram.evalWires, hidx, Fin.snoc_castSucc, ih]
      have hfin : (⟨i.1, by omega⟩ : Fin (N + baseG)) = Fin.castAdd baseG i := by ext; rfl
      rw [hfin]
      exact hcast baseG base
    rw [appendMulY_eval_gate base pWire (D - 1) (fun j hj => by omega) hInput r (le_refl r) z j.1 j.isLt]
    congr 1
    · have hbase := andChainProg_eval_prefix N baseG hlt z
      have hD1 : baseG + 1 = D - 1 := by omega
      change base.evalWires z pWire = _
      rw [hbase]
      have hfold_eq : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ N) (hb : b ≤ N),
          (List.finRange a).foldl (fun acc i => acc && z ⟨i.1, by omega⟩) true =
          (List.finRange b).foldl (fun acc i => acc && z ⟨i.1, by omega⟩) true := by
        intro a b hab _ _; subst hab; rfl
      have hcast_eq : (List.finRange (D - 1)).foldl (fun acc i => acc && z (Fin.castAdd r i)) true =
          (List.finRange (D - 1)).foldl (fun acc i => acc && z ⟨i.1, by omega⟩) true := rfl
      rw [hcast_eq]
      exact hfold_eq (baseG + 1) (D - 1) hD1 (by omega) (by omega)
  · -- Lower bound: r faces of dim D whose face-parity matrix is I_r
    intro C hC
    let N := (D - 1) + r
    let faces : Fin r → CoordFace N := fun a =>
      { base := fun _ => false
        free := insert (Fin.natAdd (D - 1) a) (Finset.univ.image (Fin.castAdd r)) }
    have hDim : ∀ a : Fin r, D ≤ (faces a).dim := by
      intro a
      simp only [CoordFace.dim, faces]
      have hnot : Fin.natAdd (D - 1) a ∉ Finset.univ.image (Fin.castAdd r) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi
        have := congrArg Fin.val hi
        simp at this
        omega
      rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (Fin.castAdd_injective (D - 1) r),
          Finset.card_univ, Fintype.card_fin]
      omega
    have hRow : ∀ a : Fin r, faceRow (faces a) (sharpTarget D r) = Pi.single a (1 : ZMod 2) := by
      intro a
      funext j
      simp only [faceRow, faceSum, Pi.single_apply]
      by_cases hja : j = a
      · subst hja
        -- Unique point in facePoints (faces j) where sharpTarget is true!
        let x1 : Fin N → Bool := fun i => decide (i ∈ (faces j).free)
        have hx1_mem : x1 ∈ facePoints (faces j) := by
          simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and, x1]
          intro i hi; simp [hi, faces]
        rw [Finset.sum_eq_single x1]
        · have hfold : ∀ (l : List (Fin (D - 1))),
              l.foldl (fun acc i => acc && x1 (Fin.castAdd r i)) true = true := by
            intro l
            induction l with
            | nil => rfl
            | cons b tl ihl =>
                have hb : x1 (Fin.castAdd r b) = true := by
                  simp [x1, faces]
                simp [hb, ihl]
          have hy : x1 (Fin.natAdd (D - 1) j) = true := by simp [x1, faces]
          simp [sharpTarget, hfold, hy]
        · intro x hx hne
          by_contra hnz
          apply hne
          have htrue : sharpTarget D r x j = true := by
            cases h : sharpTarget D r x j
            · simp [h] at hnz
            · rfl
          simp only [sharpTarget, Bool.and_eq_true] at htrue
          have hall : ∀ (l : List (Fin (D - 1))) (init : Bool),
              l.foldl (fun acc i => acc && x (Fin.castAdd r i)) init = true →
                init = true ∧ ∀ i ∈ l, x (Fin.castAdd r i) = true := by
            intro l
            induction l with
            | nil => intro init h; exact ⟨h, by simp⟩
            | cons b tl ihl =>
                intro init h
                simp only [List.foldl_cons] at h
                obtain ⟨h1, h2⟩ := ihl _ h
                simp only [Bool.and_eq_true] at h1
                refine ⟨h1.1, fun i hi => ?_⟩
                rcases List.mem_cons.mp hi with rfl | hmem
                · exact h1.2
                · exact h2 i hmem
          have hx_all := (hall (List.finRange (D - 1)) true htrue.1).2
          funext i
          simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          by_cases hmem : i ∈ (faces j).free
          · simp only [x1, hmem, decide_true]
            simp only [faces, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with rfl | ⟨k, rfl⟩
            · exact htrue.2
            · exact hx_all k (List.mem_finRange k)
          · simp only [x1, hmem, decide_false]
            exact hx i hmem
        · intro h; exact absurd hx1_mem h
      · -- j ≠ a ⇒ y_j = false on facePoints (faces a) ⇒ output j is identically 0
        simp only [hja, ↓reduceIte]
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hnot : Fin.natAdd (D - 1) j ∉ (faces a).free := by
          simp only [faces, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
            not_or, not_exists]
          refine ⟨fun heq => hja (Fin.natAdd_injective _ _ heq), fun i hi => ?_⟩
          have := congrArg Fin.val hi
          simp at this; omega
        have hfalse : x (Fin.natAdd (D - 1) j) = false := hx _ hnot
        simp [sharpTarget, hfalse]
    have hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) (sharpTarget D r)) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ a : Fin r, v a • faceRow (faces a) (sharpTarget D r) := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hRow, Pi.single_apply]
        simp
      rw [hv]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact mc_ge_of_face_full_span hD hr (fun _ => True) (sharpTarget D r) faces hDim
      (fun _ _ _ => trivial) hSpan C (C.computes_imp_computesOn hC)

end Section1DegreeFiltration

/-! ## Section 2: Binary Modular Multiplication & Shared Soundness Engine (`fsRaw`, Strips, Reciprocity, `D`-Loop) -/

section Section2SharedEngine

lemma bitsToNat_lt : ∀ {n : ℕ} (v : Fin n → Bool), bitsToNat v < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | n + 1, v => by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      have ih : ∑ i : Fin n, (if v i.castSucc then 2 ^ i.1 else 0) < 2 ^ n :=
        bitsToNat_lt (fun i => v i.castSucc)
      have hlast : (if v (Fin.last n) then 2 ^ (Fin.last n).1 else 0) ≤ 2 ^ n := by
        cases v (Fin.last n) <;> simp
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega

lemma testBit_bitsToNat : ∀ {n : ℕ} (v : Fin n → Bool) (k : ℕ),
    (bitsToNat v).testBit k = if hk : k < n then v ⟨k, hk⟩ else false
  | 0, _, k => by simp [bitsToNat]
  | n + 1, v, k => by
      have hsplit : bitsToNat v =
          bitsToNat (fun i : Fin n => v i.castSucc) + if v (Fin.last n) then 2 ^ n else 0 := by
        unfold bitsToNat
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsplit]
      set lo := bitsToNat (fun i : Fin n => v i.castSucc)
      have hlo : lo < 2 ^ n := bitsToNat_lt _
      have ih := testBit_bitsToNat (fun i : Fin n => v i.castSucc) k
      cases hlast : v (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [ih]
        by_cases hk : k < n
        · have hk1 : k < n + 1 := by omega
          simp [hk, hk1]
        · by_cases hkn : k = n
          · subst hkn
            simp only [lt_self_iff_false, ↓reduceDIte, lt_add_iff_pos_right, zero_lt_one]
            exact hlast.symm
          · have hk1 : ¬ k < n + 1 := by omega
            simp [hk, hk1]
      · simp only [↓reduceIte]
        have hadd : lo + 2 ^ n = (2 ^ n) * 1 + lo := by omega
        have htb : (lo + 2 ^ n).testBit k = if k = n then true else lo.testBit k := by
          by_cases hkn : k = n
          · subst hkn
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (lo + 2 ^ k) / 2 ^ k = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo]
            simp [hdiv]
          · by_cases hlt : k < n
            · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have hdvd : 2 ^ k ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
              obtain ⟨m, hm⟩ := hdvd
              have heven : 2 ∣ m := by
                have h2 : 2 ^ (k + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
                rw [pow_succ, hm] at h2
                exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos k)).mp h2
              have hdiv : (lo + 2 ^ n) / 2 ^ k = lo / 2 ^ k + m := by
                rw [hm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
              rw [hdiv]
              obtain ⟨c, rfl⟩ := heven
              simp [hkn, Nat.add_mul_mod_self_left]
            · have hgt : n < k := by omega
              have hlt2 : lo + 2 ^ n < 2 ^ k := by
                have h2 : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                have h2' : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
                omega
              have hlo2 : lo < 2 ^ k := by omega
              simp [hkn, Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow hlo2]
        rw [htb, ih]
        by_cases hkn : k = n
        · subst hkn
          simp only [↓reduceIte, lt_add_iff_pos_right, zero_lt_one, ↓reduceDIte]
          exact hlast.symm
        · simp only [hkn, ↓reduceIte]
          by_cases hk : k < n
          · have hk1 : k < n + 1 := by omega
            simp [hk, hk1]
          · have hk1 : ¬ k < n + 1 := by omega
            simp [hk, hk1]

lemma natToBits_bitsToNat {n : ℕ} (v : Fin n → Bool) : natToBits n (bitsToNat v) = v := by
  funext i
  simp [natToBits, testBit_bitsToNat, i.isLt]

lemma bitsToNat_natToBits {n a : ℕ} (ha : a < 2 ^ n) : bitsToNat (natToBits n a) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsToNat]
  by_cases hk : k < n
  · simp [hk, natToBits]
  · simp only [hk, ↓reduceDIte]
    have hlt : a < 2 ^ k := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

/-- Concatenate two `n`-bit vectors into a `(2n)`-bit vector. -/
def pairBits {n : ℕ} (vx vy : Fin n → Bool) : Fin (n + n) → Bool :=
  Fin.append vx vy

@[simp] lemma leftHalf_pairBits {n : ℕ} (vx vy : Fin n → Bool) :
    leftHalf (pairBits vx vy) = vx := by
  funext i; simp only [leftHalf, pairBits, Fin.append_left]

@[simp] lemma rightHalf_pairBits {n : ℕ} (vx vy : Fin n → Bool) :
    rightHalf (pairBits vx vy) = vy := by
  funext j; simp only [rightHalf, pairBits, Fin.append_right]

@[simp] lemma pairBits_leftHalf_rightHalf {n : ℕ} (z : Fin (n + n) → Bool) :
    pairBits (leftHalf z) (rightHalf z) = z := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro i; simp only [pairBits, leftHalf, Fin.append_left]
  · intro j; simp only [pairBits, rightHalf, Fin.append_right]

/-! ### 2.2 Bitwise `ZMod 2` Lemmas (`bitZ2`) -/

lemma testBit_land (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

lemma testBit_lor (x y i : ℕ) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

lemma testBit_xor' (x y i : ℕ) : (Nat.xor x y).testBit i = xor (x.testBit i) (y.testBit i) :=
  Nat.testBit_xor x y i

lemma testBit_shiftLeft' (x s k : ℕ) :
    (Nat.shiftLeft x s).testBit k = (decide (s ≤ k) && x.testBit (k - s)) :=
  Nat.testBit_shiftLeft x

private lemma testBit_shiftRight' (x s k : ℕ) :
    (Nat.shiftRight x s).testBit k = x.testBit (s + k) :=
  Nat.testBit_shiftRight x

lemma shiftLeft_eq' (a s : ℕ) : Nat.shiftLeft a s = a * 2 ^ s :=
  Nat.shiftLeft_eq a s

lemma shiftRight_eq' (a s : ℕ) : Nat.shiftRight a s = a / 2 ^ s :=
  Nat.shiftRight_eq_div_pow a s

lemma land_one_is_mod (x : ℕ) : Nat.land x 1 = x % 2 :=
  Nat.and_one_is_mod x

lemma land_two_pow_sub_one_eq_mod (x n : ℕ) : Nat.land x (2 ^ n - 1) = x % 2 ^ n :=
  Nat.and_two_pow_sub_one_eq_mod x n

lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma nat_xor_assoc (a b c : ℕ) : Nat.xor (Nat.xor a b) c = Nat.xor a (Nat.xor b c) :=
  Nat.xor_assoc a b c
lemma nat_xor_self (a : ℕ) : Nat.xor a a = 0 := Nat.xor_self a
lemma nat_xor_zero (a : ℕ) : Nat.xor a 0 = a := Nat.xor_zero a

lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma nat_beq_false_mp {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; subst heq; simp [Nat.beq_refl] at h

lemma add_eq_xor_of_land_zero : ∀ {a b : ℕ}, Nat.land a b = 0 → a + b = Nat.xor a b := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      intro b hland
      by_cases hab : a = 0
      · subst hab; simp
      · have hbit0 : (a % 2 = 0 ∨ b % 2 = 0) := by
          have h0 := congrArg (fun n => n.testBit 0) hland
          rw [testBit_land, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
        have hland_div : Nat.land (a / 2) (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit (k + 1)) hland
          rw [testBit_land, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hk
          rw [testBit_land, Nat.zero_testBit]; exact hk
        have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero hab) (by omega)
        have hrec := ih (a / 2) hlt hland_div
        have hxor_div : Nat.xor a b = 2 * Nat.xor (a / 2) (b / 2) + (a % 2 + b % 2) := by
          apply Nat.eq_of_testBit_eq; intro k
          cases k with
          | zero =>
              rw [testBit_xor', Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
              rcases hbit0 with ha0 | hb0
              · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
                · simp [ha0, hb0]
                · simp [ha0, hb1]
              · rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
                · simp [hb0, ha0]
                · simp [hb0, ha1]
          | succ k' =>
              rw [testBit_xor', Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
              have hdiv2 : (2 * Nat.xor (a / 2) (b / 2) + (a % 2 + b % 2)) / 2 = Nat.xor (a / 2) (b / 2) := by
                have hlt2 : a % 2 + b % 2 < 2 := by
                  rcases hbit0 with ha0 | hb0 <;> omega
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt2, add_zero]
              rw [hdiv2, testBit_xor']
        have ha_dm := Nat.div_add_mod a 2
        have hb_dm := Nat.div_add_mod b 2
        omega

def bitZ2 (a k : ℕ) : ZMod 2 := boolToZ2 (a.testBit k)

lemma bitZ2_eq_div (a k : ℕ) : bitZ2 a k = ((a / 2 ^ k : ℕ) : ZMod 2) := by
  unfold bitZ2
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with h | h
  · simp only [h, zero_ne_one, decide_false, boolToZ2_false]
    symm; rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h
  · simp only [h, decide_true, boolToZ2_true]
    have h1 : ((a / 2 ^ k : ℕ) : ZMod 2) = (((a / 2 ^ k) % 2 : ℕ) : ZMod 2) := by
      rw [← ZMod.natCast_mod]
    rw [h1, h]; rfl

lemma natCast_z2_eq_bit0 (a : ℕ) : ((a : ℕ) : ZMod 2) = bitZ2 a 0 := by
  rw [bitZ2_eq_div]; simp

@[simp] lemma bitZ2_zero (k : ℕ) : bitZ2 0 k = 0 := by
  simp [bitZ2]

lemma bitZ2_xor (a b k : ℕ) : bitZ2 (Nat.xor a b) k = bitZ2 a k + bitZ2 b k := by
  simp only [bitZ2, testBit_xor', boolToZ2_xor]

lemma bitZ2_land (a b k : ℕ) : bitZ2 (Nat.land a b) k = bitZ2 a k * bitZ2 b k := by
  simp only [bitZ2, testBit_land, boolToZ2_and]

lemma bitZ2_lor_of_disjoint {a b k : ℕ} (h : a.testBit k = false ∨ b.testBit k = false) :
    bitZ2 (Nat.lor a b) k = bitZ2 a k + bitZ2 b k := by
  simp only [bitZ2, testBit_lor]
  rcases h with ha | hb
  · simp [ha]
  · simp [hb]

lemma bitZ2_shiftLeft (a s k : ℕ) :
    bitZ2 (Nat.shiftLeft a s) k = if s ≤ k then bitZ2 a (k - s) else 0 := by
  simp only [bitZ2, testBit_shiftLeft']
  by_cases h : s ≤ k
  · simp [h]
  · simp [h]

lemma bitZ2_shiftRight (a s k : ℕ) : bitZ2 (Nat.shiftRight a s) k = bitZ2 a (k + s) := by
  simp only [bitZ2, testBit_shiftRight', add_comm]

lemma bitZ2_two_pow_sub_one (n k : ℕ) :
    bitZ2 (2 ^ n - 1) k = if k < n then 1 else 0 := by
  simp only [bitZ2, Nat.testBit_two_pow_sub_one]
  by_cases h : k < n <;> simp [h]

lemma bitZ2_one_shiftLeft (s k : ℕ) :
    bitZ2 (Nat.shiftLeft 1 s) k = if k = s then 1 else 0 := by
  rw [shiftLeft_eq', one_mul]
  simp only [bitZ2, Nat.testBit_two_pow]
  by_cases h : s = k
  · subst h; simp
  · have h' : k ≠ s := Ne.symm h
    simp [h, h']

lemma bitZ2_eq_zero_of_lt {a k : ℕ} (h : a < 2 ^ k) : bitZ2 a k = 0 := by
  simp [bitZ2, Nat.testBit_lt_two_pow h]

lemma nat_lt_two_pow_of_testBit {a n : ℕ} (h : ∀ k, n ≤ k → a.testBit k = false) :
    a < 2 ^ n := by
  have heq : a = a % 2 ^ n := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < n
    · simp [hk]
    · simp [hk, h k (Nat.le_of_not_lt hk)]
  rw [heq]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

lemma nat_lt_two_pow_of_bitZ2 {a n : ℕ} (h : ∀ k, n ≤ k → bitZ2 a k = 0) :
    a < 2 ^ n := by
  refine nat_lt_two_pow_of_testBit fun k hk => ?_
  have hb := h k hk
  cases ht : a.testBit k
  · rfl
  · simp [bitZ2, ht] at hb

lemma nat_eq_of_bitZ2_eq {a b : ℕ} (h : ∀ k, bitZ2 a k = bitZ2 b k) : a = b :=
  Nat.eq_of_testBit_eq fun k => boolToZ2_injective (h k)

lemma bitZ2_mod_two_pow {a m k : ℕ} (hk : k < m) :
    bitZ2 (a % 2 ^ m) k = bitZ2 a k := by
  simp [bitZ2, Nat.testBit_mod_two_pow, hk]

/-! ### 2.3 Rectangular Coordinate Faces & Modular Multiplication Bijection -/

/-- Coordinate face with `x < 2^w` (`w` low bits free) and `y = baseY + submask(maskY)`. -/
def rectFace (n w baseY maskY : ℕ) : CoordFace (n + n) where
  base := pairBits (fun _ => false) (natToBits n baseY)
  free :=
    (Finset.univ.filter fun i : Fin n => i.1 < w).image (Fin.castAdd n) ∪
    (Finset.univ.filter fun j : Fin n => maskY.testBit j.1 = true).image (Fin.natAdd n)

lemma rectFace_dim {n w baseY maskY : ℕ} (hw : w ≤ n) :
    (rectFace n w baseY maskY).dim =
      w + (Finset.univ.filter fun j : Fin n => maskY.testBit j.1 = true).card := by
  unfold CoordFace.dim rectFace
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin n => i.1 < w).image (Fin.castAdd n))
      ((Finset.univ.filter fun j : Fin n => maskY.testBit j.1 = true).image (Fin.natAdd n)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    rcases hk1 with ⟨i, _, rfl⟩
    rcases hk2 with ⟨j, _, h⟩
    have := congrArg Fin.val h
    simp at this
    omega
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castAdd_injective n n),
      Finset.card_image_of_injective _ (Fin.natAdd_injective n n)]
  congr 1
  have hcard : (Finset.univ.filter fun i : Fin n => i.1 < w).card = (Finset.range w).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
  rw [hcard, Finset.card_range]

lemma add_eq_lor_of_land_zero {a b : ℕ} (h : Nat.land a b = 0) :
    a + b = Nat.lor a b := by
  have hxor : Nat.xor a b = Nat.lor a b := by
    apply Nat.eq_of_testBit_eq
    intro k
    have hk : (Nat.land a b).testBit k = false := by rw [h]; simp
    rw [testBit_land] at hk
    rw [testBit_xor', testBit_lor]
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all
  rw [← hxor]
  exact add_eq_xor_of_land_zero h

lemma rectFace_mem_iff {n w baseY maskY : ℕ} (_hw : w ≤ n)
    (hBase : baseY < 2 ^ n) (hMask : maskY < 2 ^ n) (hDisj : Nat.land baseY maskY = 0)
    (z : Fin (n + n) → Bool) :
    z ∈ facePoints (rectFace n w baseY maskY) ↔
      xVal z < 2 ^ w ∧
      ∃ y' : ℕ, y' < 2 ^ n ∧ Nat.land y' maskY = y' ∧ yVal z = baseY + y' := by
  simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and, rectFace, Finset.mem_union,
    Finset.mem_image, not_or, not_exists]
  constructor
  · intro hz
    have hx_bits : ∀ i : Fin n, ¬ i.1 < w → leftHalf z i = false := by
      intro i hi
      have h1 := hz (Fin.castAdd n i)
      have heq := h1 ⟨fun k hk => hi (by have := congrArg Fin.val hk.2; simp at this; omega),
                      fun j hj => by have := congrArg Fin.val hj.2; simp at this; omega⟩
      simpa only [leftHalf, pairBits, Fin.append_left] using heq
    have hx_lt : xVal z < 2 ^ w := by
      refine nat_lt_two_pow_of_testBit fun k hk => ?_
      rw [xVal, testBit_bitsToNat]
      by_cases hkn : k < n
      · simp only [hkn, ↓reduceDIte]
        exact hx_bits ⟨k, hkn⟩ (by dsimp; omega)
      · simp [hkn]
    have hy_bits : ∀ j : Fin n, maskY.testBit j.1 = false → rightHalf z j = baseY.testBit j.1 := by
      intro j hj
      have h1 := hz (Fin.natAdd n j)
      have heq := h1 ⟨fun k hk => by have := congrArg Fin.val hk.2; simp at this; omega,
                      fun k hk => by
                        have hv : k = j := Fin.natAdd_injective n n hk.2
                        subst hv; rw [hj] at hk; exact absurd hk.1 (by decide)⟩
      simpa only [rightHalf, pairBits, Fin.append_right, natToBits] using heq
    refine ⟨hx_lt, Nat.land (yVal z) maskY, ?_, ?_, ?_⟩
    · refine nat_lt_two_pow_of_testBit fun k hk => ?_
      rw [testBit_land, Nat.testBit_lt_two_pow (lt_of_lt_of_le hMask (Nat.pow_le_pow_right (by omega) hk))]
      simp
    · apply Nat.eq_of_testBit_eq
      intro k; simp
    · have hland0 : Nat.land baseY (Nat.land (yVal z) maskY) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        simp only [testBit_land, Nat.zero_testBit] at hd ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> simp_all
      rw [add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [testBit_lor, testBit_land]
      by_cases hkn : k < n
      · cases hm : maskY.testBit k
        · have hy := hy_bits ⟨k, hkn⟩ hm
          rw [yVal, testBit_bitsToNat]; simp [hkn, hy]
        · have hb : baseY.testBit k = false := by
            have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
            rw [testBit_land, hm] at hd
            simpa using hd
          simp [hb]
      · have hyl : yVal z < 2 ^ k := lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
        have hbl : baseY < 2 ^ k := lt_of_lt_of_le hBase (Nat.pow_le_pow_right (by omega) (by omega))
        simp [Nat.testBit_lt_two_pow hyl, Nat.testBit_lt_two_pow hbl]
  · rintro ⟨hx_lt, y', hy'_lt, hy'_sub, hy_eq⟩ k ⟨hk1, hk2⟩
    revert hk1 hk2
    refine Fin.addCases ?_ ?_ k
    · intro i hk1 _
      have hiw : ¬ i.1 < w := fun hi => hk1 i ⟨hi, rfl⟩
      have htb : (xVal z).testBit i.1 = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [xVal, testBit_bitsToNat] at htb
      simp only [i.isLt, ↓reduceDIte] at htb
      simpa only [leftHalf, pairBits, Fin.append_left] using htb
    · intro j _ hk2
      have hmj : maskY.testBit j.1 = false := by
        cases h : maskY.testBit j.1
        · rfl
        · exact absurd ⟨h, rfl⟩ (hk2 j)
      have hy'_tb : y'.testBit j.1 = false := by
        have := congrArg (fun t => t.testBit j.1) hy'_sub
        rw [testBit_land, hmj] at this
        simpa using this.symm
      have hland0 : Nat.land baseY y' = 0 := by
        apply Nat.eq_of_testBit_eq
        intro b
        have hd : (Nat.land baseY maskY).testBit b = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit b) hy'_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit b <;> cases h2 : maskY.testBit b <;> cases h3 : y'.testBit b <;> simp_all
      have hy_tb := congrArg (fun t => t.testBit j.1) hy_eq
      rw [yVal, testBit_bitsToNat, add_eq_lor_of_land_zero hland0, testBit_lor, hy'_tb] at hy_tb
      simpa only [rightHalf, pairBits, Fin.append_right, natToBits, j.isLt, ↓reduceDIte, Bool.or_false] using hy_tb

/-- Exact bijection expressing `faceRow` on any `rectFace` as an explicit double sum over `x < 2^w` and submasks `y'`. -/
theorem faceRow_rectFace_modMulBits {n w baseY maskY p : ℕ} (hw : w ≤ n)
    (hBase : baseY < 2 ^ n) (hMask : maskY < 2 ^ n) (hDisj : Nat.land baseY maskY = 0)
    (b : Fin n) :
    faceRow (rectFace n w baseY maskY) (modMulBits n p) b =
      ∑ y' ∈ (Finset.range (2 ^ n)).filter (fun y' => Nat.land y' maskY = y'),
        ∑ x ∈ Finset.range (2 ^ w), bitZ2 ((x * (baseY + y')) % p) b.1 := by
  unfold faceRow faceSum
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun z _ => (Nat.land (yVal z) maskY, xVal z)) ?_ ?_ ?_ ?_
  · intro z hz
    rw [rectFace_mem_iff hw hBase hMask hDisj] at hz
    rcases hz with ⟨hx_lt, y', hy'_lt, hy'_sub, hy_eq⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    have hland_eq : Nat.land (yVal z) maskY = y' := by
      have hland0 : Nat.land baseY y' = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy'_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
      rw [hy_eq, add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy'_sub
      simp only [testBit_land, testBit_lor] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
    rw [hland_eq]
    exact ⟨⟨hy'_lt, hy'_sub⟩, hx_lt⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [rectFace_mem_iff hw hBase hMask hDisj] at hz₁ hz₂
    rcases hz₁ with ⟨_, y₁, hy₁_lt, hy₁_sub, hy₁_eq⟩
    rcases hz₂ with ⟨_, y₂, hy₂_lt, hy₂_sub, hy₂_eq⟩
    have hx_eq : xVal z₁ = xVal z₂ := congrArg Prod.snd heq
    have hly_eq : Nat.land (yVal z₁) maskY = Nat.land (yVal z₂) maskY := congrArg Prod.fst heq
    have hy1_id : Nat.land (yVal z₁) maskY = y₁ := by
      have hland0 : Nat.land baseY y₁ = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy₁_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y₁.testBit k <;> simp_all
      rw [hy₁_eq, add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy₁_sub
      simp only [testBit_land, testBit_lor] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y₁.testBit k <;> simp_all
    have hy2_id : Nat.land (yVal z₂) maskY = y₂ := by
      have hland0 : Nat.land baseY y₂ = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy₂_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y₂.testBit k <;> simp_all
      rw [hy₂_eq, add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy₂_sub
      simp only [testBit_land, testBit_lor] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y₂.testBit k <;> simp_all
    have hy_eq : yVal z₁ = yVal z₂ := by rw [hy₁_eq, hy₂_eq, ← hy1_id, ← hy2_id, hly_eq]
    have hL : leftHalf z₁ = leftHalf z₂ := by
      rw [← natToBits_bitsToNat (leftHalf z₁), ← natToBits_bitsToNat (leftHalf z₂)]; exact congrArg (natToBits n) hx_eq
    have hR : rightHalf z₁ = rightHalf z₂ := by
      rw [← natToBits_bitsToNat (rightHalf z₁), ← natToBits_bitsToNat (rightHalf z₂)]; exact congrArg (natToBits n) hy_eq
    rw [← pairBits_leftHalf_rightHalf z₁, ← pairBits_leftHalf_rightHalf z₂, hL, hR]
  · rintro ⟨y', x⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hmem
    rcases hmem with ⟨⟨hy'_lt, hy'_sub⟩, hx_lt⟩
    have hx_n : x < 2 ^ n := lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by omega) hw)
    have hland0 : Nat.land baseY y' = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy'_sub
      simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
    have hsum_lt : baseY + y' < 2 ^ n := by
      rw [add_eq_lor_of_land_zero hland0]
      refine nat_lt_two_pow_of_testBit fun k hk => ?_
      rw [testBit_lor,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hBase (Nat.pow_le_pow_right (by omega) hk)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hy'_lt (Nat.pow_le_pow_right (by omega) hk))]
      rfl
    let z := pairBits (natToBits n x) (natToBits n (baseY + y'))
    have hxz : xVal z = x := by simp [xVal, z, bitsToNat_natToBits hx_n]
    have hyz : yVal z = baseY + y' := by simp [yVal, z, bitsToNat_natToBits hsum_lt]
    refine ⟨z, ?_, ?_⟩
    · rw [rectFace_mem_iff hw hBase hMask hDisj]
      exact ⟨by rwa [hxz], y', hy'_lt, hy'_sub, hyz⟩
    · ext
      · dsimp
        rw [hyz, add_eq_lor_of_land_zero hland0]
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy'_sub
        simp only [testBit_land] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
      · exact hxz
  · intro z hz
    rw [rectFace_mem_iff hw hBase hMask hDisj] at hz
    rcases hz with ⟨_, y', _, hy'_sub, hy_eq⟩
    have hland_eq : Nat.land (yVal z) maskY = y' := by
      have hland0 : Nat.land baseY y' = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy'_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
      rw [hy_eq, add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy'_sub
      simp only [testBit_land, testBit_lor] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
    simp only [modMulBits, natToBits, bitZ2, hland_eq, ← hy_eq]

/-! ### 2.4 Euclidean Floor Sum Reciprocity & `fsRaw` Soundness -/

def floorSum (n m a b : ℕ) : ℕ :=
  ∑ x ∈ Finset.range n, (a * x + b) / m

lemma sum_range_eq_mul_pred_div_two (n : ℕ) :
    ∑ x ∈ Finset.range n, x = n * (n - 1) / 2 := by
  have h2 : 2 * ∑ x ∈ Finset.range n, x = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
        cases k with
        | zero => simp
        | succ k' =>
            rw [Nat.add_sub_cancel]
            ring
  rw [← h2, Nat.mul_div_right _ (by omega)]

lemma floorSum_reduce (n m a b : ℕ) (hm : 0 < m) :
    floorSum n m a b = (a / m) * (n * (n - 1) / 2) + (b / m) * n + floorSum n m (a % m) (b % m) := by
  unfold floorSum
  have hterm : ∀ x : ℕ,
      (a * x + b) / m = (a / m) * x + (b / m) + ((a % m) * x + b % m) / m := by
    intro x
    have ha : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
    have hb : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
    have heq : a * x + b = ((a % m) * x + b % m) + m * ((a / m) * x + b / m) := by
      conv_lhs => rw [ha, hb]
      ring
    rw [heq, Nat.add_mul_div_left _ _ hm, add_comm]
  calc ∑ x ∈ Finset.range n, (a * x + b) / m
      = ∑ x ∈ Finset.range n, ((a / m) * x + (b / m) + ((a % m) * x + b % m) / m) :=
        Finset.sum_congr rfl fun x _ => hterm x
    _ = (∑ x ∈ Finset.range n, (a / m) * x) + (∑ _x ∈ Finset.range n, (b / m)) +
          ∑ x ∈ Finset.range n, ((a % m) * x + b % m) / m := by
        simp [Finset.sum_add_distrib]
    _ = (a / m) * (n * (n - 1) / 2) + (b / m) * n +
          ∑ x ∈ Finset.range n, ((a % m) * x + b % m) / m := by
        rw [← Finset.mul_sum, sum_range_eq_mul_pred_div_two, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm n (b / m)]

/-- Exact lattice-point reciprocity for `floorSum`: when `a < m` and `b < m`,
`floorSum n m a b = floorSum ((n * a + b) / m) a m ((n * a + b) % m)`. -/
theorem floorSum_recip {n m a b : ℕ} (ha : a < m) (hb : b < m) :
    floorSum n m a b = floorSum ((n * a + b) / m) a m ((n * a + b) % m) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hdiv : b / m = 0 := Nat.div_eq_of_lt hb
    simp [floorSum, hdiv]
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    have hm_pos : 0 < m := lt_trans ha_pos ha
    set t := n * a + b
    set N' := t / m
    set b' := t % m
    have ht : N' * m + b' = n * a + b := by
      have := Nat.div_add_mod t m
      rw [mul_comm] at this
      exact this
    -- Double count pairs (x, y) ∈ range n ×ˢ range N' with m * (y + 1) ≤ a * x + b:
    have hL : floorSum n m a b =
        ((Finset.range n ×ˢ Finset.range N').filter fun p => m * (p.2 + 1) ≤ a * p.1 + b).card := by
      unfold floorSum
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_range] at hx
      have hq_le : (a * x + b) / m ≤ N' := by
        refine Nat.div_le_div_right ?_
        have : a * x ≤ (n - 1) * a := by
          rw [mul_comm a x]; exact Nat.mul_le_mul_right a (by omega)
        have : a * x + b ≤ n * a + b := by nlinarith
        exact this
      have hset : (Finset.range N').filter (fun y => m * (y + 1) ≤ a * x + b) =
          Finset.range ((a * x + b) / m) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hle⟩
          have hdiv := Nat.div_le_div_right (c := m) hle
          rw [Nat.mul_div_right _ hm_pos] at hdiv
          omega
        · intro hy
          refine ⟨lt_of_lt_of_le hy hq_le, ?_⟩
          have h1 : y + 1 ≤ (a * x + b) / m := by omega
          calc m * (y + 1) ≤ m * ((a * x + b) / m) := Nat.mul_le_mul_left m h1
            _ ≤ a * x + b := Nat.mul_div_le _ _
      rw [← Finset.card_filter, hset, Finset.card_range]
    have hR : floorSum N' a m b' =
        ((Finset.range n ×ˢ Finset.range N').filter fun p => m * (p.2 + 1) ≤ a * p.1 + b).card := by
      unfold floorSum
      rw [Finset.card_filter, Finset.sum_product_right]
      -- Re-index y ↦ N' - 1 - y and x ↦ n - 1 - x:
      refine Finset.sum_bij (fun y _ => N' - 1 - y) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_range] at hy ⊢; omega
      · intro y₁ hy₁ y₂ hy₂ h; simp only [Finset.mem_range] at hy₁ hy₂; omega
      · intro y hy; simp only [Finset.mem_range] at hy
        exact ⟨N' - 1 - y, by simp; omega, by omega⟩
      · intro y hy
        simp only [Finset.mem_range] at hy
        have hq_le : (m * y + b') / a ≤ n := by
          have hN' : 1 ≤ N' := by omega
          have hNm : m * (N' - 1) + m = N' * m := by
            have : (N' - 1) + 1 = N' := by omega
            calc m * (N' - 1) + m = m * ((N' - 1) + 1) := by ring
              _ = m * N' := by rw [this]
              _ = N' * m := mul_comm m N'
          have hmy : m * y ≤ m * (N' - 1) := Nat.mul_le_mul_left m (by omega)
          have hlt3 : m * y + b' < n * a := by omega
          exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul ha_pos).mpr (by linarith))
        have hsum_rev : (∑ x ∈ Finset.range n, if m * (N' - 1 - y + 1) ≤ a * x + b then 1 else 0) =
            (∑ x' ∈ Finset.range n, if a * (x' + 1) ≤ m * y + b' then 1 else 0) := by
          refine Finset.sum_bij (fun x _ => n - 1 - x) ?_ ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
          · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_range] at hx₁ hx₂; omega
          · intro x' hx'; simp only [Finset.mem_range] at hx'
            exact ⟨n - 1 - x', by simp; omega, by omega⟩
          · intro x hx
            simp only [Finset.mem_range] at hx
            have hiff : m * (N' - 1 - y + 1) ≤ a * x + b ↔ a * (n - 1 - x + 1) ≤ m * y + b' := by
              have h1 : N' - 1 - y + 1 = N' - y := by omega
              have h2 : n - 1 - x + 1 = n - x := by omega
              rw [h1, h2]
              have hm1 : m * (N' - y) + m * y = N' * m := by
                have : (N' - y) + y = N' := by omega
                nlinarith
              have ha1 : a * (n - x) + a * x = n * a := by
                have : (n - x) + x = n := by omega
                nlinarith
              omega
            simp [hiff]
        rw [hsum_rev, ← Finset.card_filter]
        have hset : (Finset.range n).filter (fun x' => a * (x' + 1) ≤ m * y + b') =
            Finset.range ((m * y + b') / a) := by
          ext x'
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨_, hle⟩
            have hdiv := Nat.div_le_div_right (c := a) hle
            rw [Nat.mul_div_right _ ha_pos] at hdiv
            omega
          · intro hx'
            refine ⟨lt_of_lt_of_le hx' hq_le, ?_⟩
            have h1 : x' + 1 ≤ (m * y + b') / a := by omega
            calc a * (x' + 1) ≤ a * ((m * y + b') / a) := Nat.mul_le_mul_left a h1
              _ ≤ m * y + b' := Nat.mul_div_le _ _
        rw [hset, Finset.card_range]
    rw [hL, hR]

private lemma two_mul_mod_lt {a m : ℕ} (ha : 0 < a) (ham : a < m) : 2 * (m % a) < m := by
  by_cases h : 2 * a ≤ m
  · have := Nat.mod_lt m ha; omega
  · have hq : m / a = 1 := by
      have h1 : 1 ≤ m / a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
      have h2 : m / a < 2 := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
      omega
    have := Nat.div_add_mod m a
    rw [hq] at this
    omega

lemma two_pow_pos' (n : ℕ) : 0 < (2 : ℕ) ^ n := pow_pos (by norm_num) n

lemma shiftLeft_one_eq (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
  rw [shiftLeft_eq', one_mul]

lemma lt_two_pow_of_lt_two {a k : ℕ} (ha : a < 2) (hk : 1 ≤ k) : a < 2 ^ k :=
  lt_of_lt_of_le ha (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk)

private lemma ctzLoop_ge : ∀ (fuel a e0 : ℕ), e0 ≤ SecpCert.ctzLoop fuel a e0
  | 0, _, e0 => le_refl e0
  | f + 1, a, e0 => by
      unfold SecpCert.ctzLoop
      cases Nat.beq (Nat.land a 1) 1
      · simp only [Bool.cond_false]; exact le_trans (Nat.le_succ e0) (ctzLoop_ge f _ _)
      · simp

lemma ctzLoop_spec :
    ∀ (fuel a e0 : ℕ), 0 < a → a < 2 ^ fuel →
      let e := SecpCert.ctzLoop fuel a e0
      e0 ≤ e ∧ e - e0 < fuel ∧ 2 ^ (e - e0) ∣ a ∧ (a / 2 ^ (e - e0)) % 2 = 1
  | 0, a, _, ha, hlt => by simp at hlt; omega
  | f + 1, a, e0, ha, hlt => by
      unfold SecpCert.ctzLoop
      rw [land_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · have hbe : Nat.beq (a % 2) 1 = false := by rw [h0]; rfl
        simp only [hbe, Bool.cond_false, show Nat.shiftRight a 1 = a / 2 by rw [shiftRight_eq']; rfl]
        have ha2_lt : a / 2 < 2 ^ f := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [pow_succ] at hlt; linarith)
        obtain ⟨hge, hlt', hdvd, hodd⟩ := ctzLoop_spec f (a / 2) (e0 + 1) (by omega) ha2_lt
        set e := SecpCert.ctzLoop f (a / 2) (e0 + 1)
        have he_sub : e - e0 = (e - (e0 + 1)) + 1 := by omega
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [he_sub, pow_succ]
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨q, ?_⟩
          have ha2 : a = 2 * (a / 2) := by omega
          conv_lhs => rw [ha2, hq]
          ring
        · rw [he_sub, pow_succ, mul_comm _ 2, ← Nat.div_div_eq_div_mul]; exact hodd
      · have hbe : Nat.beq (a % 2) 1 = true := by rw [h1]; rfl
        simp only [hbe, Bool.cond_true, Nat.sub_self, pow_zero, Nat.div_one]
        exact ⟨le_refl _, by omega, one_dvd a, h1⟩

private lemma ctzLoop_exact :
    ∀ (f k a e0 : ℕ), k < f → a % 2 = 1 → SecpCert.ctzLoop f (a * 2 ^ k) e0 = e0 + k
  | 0, _, _, _, hk, _ => by omega
  | f + 1, 0, a, e0, _, ha => by
      unfold SecpCert.ctzLoop
      have hbe : Nat.beq (Nat.land (a * 2 ^ 0) 1) 1 = true := by
        rw [pow_zero, mul_one, land_one_is_mod, ha]; rfl
      simp only [hbe, Bool.cond_true, add_zero]
  | f + 1, k + 1, a, e0, hk, ha => by
      unfold SecpCert.ctzLoop
      have hev : (a * 2 ^ (k + 1)) % 2 = 0 := by
        rw [pow_succ, ← mul_assoc, Nat.mul_mod_left]
      have hbe : Nat.beq (Nat.land (a * 2 ^ (k + 1)) 1) 1 = false := by
        rw [land_one_is_mod, hev]; rfl
      have hsh : Nat.shiftRight (a * 2 ^ (k + 1)) 1 = a * 2 ^ k := by
        rw [shiftRight_eq', pow_one, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
      simp only [hbe, Bool.cond_false, hsh]
      rw [ctzLoop_exact f k a (e0 + 1) (by omega) ha]; omega

private lemma fsRaw_succ_zero (f m a b s : ℕ) :
    SecpCert.fsRaw (f + 1) 0 m a b s = s := rfl

private lemma fsRaw_succ_ne_zero {f n m a b s : ℕ} (hn : n ≠ 0) :
    SecpCert.fsRaw (f + 1) n m a b s =
      SecpCert.fsRaw f ((n * (a % m) + b % m) / m) (a % m) m ((n * (a % m) + b % m) % m)
        (Nat.xor s (Nat.xor (Nat.land ((a / m) * (n * (n - 1) / 2)) 1) (Nat.land ((b / m) * n) 1))) := by
  conv_lhs => unfold SecpCert.fsRaw
  rw [nat_beq_false hn, Bool.cond_false]
  have hsh : Nat.shiftRight (Nat.mul n (Nat.sub n 1)) 1 = n * (n - 1) / 2 := by
    rw [shiftRight_eq']; rfl
  rw [hsh]; rfl

/-- **Exact Soundness of `SecpCert.fsRaw`:** Whenever `0 < m` and `a % m < 2 ^ (fuel / 2)`
(and `2 ≤ fuel`), `SecpCert.fsRaw fuel n m a b s` equals `(s + floorSum n m a b) % 2` in `ZMod 2`. -/
theorem fsRaw_sound :
    ∀ (fuel : ℕ) (n m a b s : ℕ), 0 < m → 2 ≤ fuel → a % m < 2 ^ (fuel / 2) →
      ((SecpCert.fsRaw fuel n m a b s : ℕ) : ZMod 2) =
        ((s : ℕ) : ZMod 2) + ((floorSum n m a b : ℕ) : ZMod 2) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
      intro n m a b s hm hfuel hlt
      cases fuel with
      | zero => omega
      | succ f1 =>
          by_cases hn0 : n = 0
          · subst hn0; rw [fsRaw_succ_zero]; simp [floorSum]
          · rw [fsRaw_succ_ne_zero hn0]
            set q := a / m
            set a' := a % m
            set r := b / m
            set b' := b % m
            set s' := Nat.xor s (Nat.xor (Nat.land (q * (n * (n - 1) / 2)) 1) (Nat.land (r * n) 1))
            set t := n * a' + b'
            have hs'_z2 : ((s' : ℕ) : ZMod 2) =
                ((s : ℕ) : ZMod 2) + ((q * (n * (n - 1) / 2) + r * n : ℕ) : ZMod 2) := by
              rw [natCast_z2_eq_bit0 s']
              simp only [s', bitZ2_xor, bitZ2_land]
              have h1 : bitZ2 1 0 = 1 := by decide
              rw [h1, mul_one, mul_one,
                  ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0]
              push_cast; ring
            have hred := floorSum_reduce n m a b hm
            have hrec := floorSum_recip (n := n) (Nat.mod_lt a hm) (Nat.mod_lt b hm)
            by_cases ha'0 : a' = 0
            · -- Next n' = (n * 0 + b') / m = 0, so terminates at f1 ≥ 1!
              have ht_div : t / m = 0 := by
                have hb' : b' < m := Nat.mod_lt b hm
                have : t = b' := by simp [t, ha'0]
                rw [this]; exact Nat.div_eq_of_lt hb'
              cases f1 with
              | zero => omega
              | succ f2 =>
                  rw [ht_div, fsRaw_succ_zero, hs'_z2]
                  have hfs0 : floorSum n m a' b' = 0 := by
                    rw [hrec, show a % m = 0 from ha'0, show n * 0 + b % m = b % m by omega,
                        Nat.div_eq_of_lt (Nat.mod_lt b hm)]
                    simp [floorSum]
                  rw [hred, hfs0, add_zero]
            · have ha'_pos : 0 < a' := Nat.pos_of_ne_zero ha'0
              -- Unfold one more step if f1 ≥ 1!
              cases f1 with
              | zero => omega
              | succ f2 =>
                  set n1 := t / m
                  set b1 := t % m
                  by_cases hn1 : n1 = 0
                  · rw [hn1, fsRaw_succ_zero, hs'_z2]
                    have hfs0 : floorSum n m a' b' = 0 := by
                      rw [hrec]; change floorSum n1 a' m b1 = 0; rw [hn1]; simp [floorSum]
                    rw [hred, hfs0, add_zero]
                  · -- Unfold the step at f2 + 1:
                    rw [fsRaw_succ_ne_zero hn1]
                    set q1 := m / a'
                    set a1' := m % a'
                    set r1 := b1 / a'
                    set b1' := b1 % a'
                    set s1' := Nat.xor s' (Nat.xor (Nat.land (q1 * (n1 * (n1 - 1) / 2)) 1) (Nat.land (r1 * n1) 1))
                    set t1 := n1 * a1' + b1'
                    have hs1'_z2 : ((s1' : ℕ) : ZMod 2) =
                        ((s' : ℕ) : ZMod 2) + ((q1 * (n1 * (n1 - 1) / 2) + r1 * n1 : ℕ) : ZMod 2) := by
                      rw [natCast_z2_eq_bit0 s1']
                      simp only [s1', bitZ2_xor, bitZ2_land]
                      have h1 : bitZ2 1 0 = 1 := by decide
                      rw [h1, mul_one, mul_one,
                          ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0]
                      push_cast; ring
                    have hred1 := floorSum_reduce n1 a' m b1 ha'_pos
                    have hrec1 := floorSum_recip (n := n1) (Nat.mod_lt m ha'_pos) (Nat.mod_lt b1 ha'_pos)
                    by_cases ha1'0 : a1' = 0
                    · -- Terminates immediately at f2 (since n2 = b1' / a' = 0)!
                      have ht1_div : t1 / a' = 0 := by
                        have : t1 = b1' := by simp [t1, ha1'0]
                        rw [this]; exact Nat.div_eq_of_lt (Nat.mod_lt b1 ha'_pos)
                      have hfs1 : floorSum n1 a' a1' b1' = 0 := by
                        rw [hrec1, show m % a' = 0 from ha1'0, show n1 * 0 + b1 % a' = b1 % a' by omega,
                            Nat.div_eq_of_lt (Nat.mod_lt b1 ha'_pos)]
                        simp [floorSum]
                      have hstep : floorSum n1 a' m b1 = q1 * (n1 * (n1 - 1) / 2) + r1 * n1 := by
                        rw [hred1, hfs1, add_zero]
                      cases f2 with
                      | zero =>
                          simp only [SecpCert.fsRaw, hs1'_z2, hs'_z2]
                          rw [hred, hrec]
                          change ((s : ℕ) : ZMod 2) + _ + _ =
                            ((s : ℕ) : ZMod 2) + ((q * (n * (n - 1) / 2) + r * n + floorSum n1 a' m b1 : ℕ) : ZMod 2)
                          rw [hstep]; push_cast; ring
                      | succ f3 =>
                          rw [ht1_div, fsRaw_succ_zero, hs1'_z2, hs'_z2, hred, hrec]
                          change ((s : ℕ) : ZMod 2) + _ + _ =
                            ((s : ℕ) : ZMod 2) + ((q * (n * (n - 1) / 2) + r * n + floorSum n1 a' m b1 : ℕ) : ZMod 2)
                          rw [hstep]; push_cast; ring
                    · have ha1'_pos : 0 < a1' := Nat.pos_of_ne_zero ha1'0
                      have ha1'_lt : a1' < a' := Nat.mod_lt m ha'_pos
                      have h2half : 2 * (a' % a1') < a' := two_mul_mod_lt ha1'_pos ha1'_lt
                      have hf2_ge2 : 2 ≤ f2 := by
                        by_contra hlt2
                        have hpow : (f2 + 1 + 1) / 2 ≤ 1 := by omega
                        have h2le : 2 ^ ((f2 + 1 + 1) / 2) ≤ 2 := by
                          calc 2 ^ ((f2 + 1 + 1) / 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hpow
                            _ = 2 := by norm_num
                        omega
                      have hlt_next : a' % a1' < 2 ^ (f2 / 2) := by
                        have hpow : (f2 + 1 + 1) / 2 = f2 / 2 + 1 := by omega
                        have hpow2 : 2 ^ ((f2 + 1 + 1) / 2) = 2 * 2 ^ (f2 / 2) := by
                          rw [hpow, pow_succ]; ring
                        omega
                      have hih := ih f2 (by omega) (t1 / a') a1' a' (t1 % a') s1'
                        ha1'_pos hf2_ge2 hlt_next
                      rw [hih, hs1'_z2, hs'_z2, hred, hrec]
                      change ((s : ℕ) : ZMod 2) + _ + _ + ((floorSum (t1 / a') a1' a' (t1 % a') : ℕ) : ZMod 2) =
                        ((s : ℕ) : ZMod 2) +
                        ((q * (n * (n - 1) / 2) + r * n + floorSum n1 a' m b1 : ℕ) : ZMod 2)
                      rw [hred1, hrec1]
                      change _ = ((s : ℕ) : ZMod 2) +
                        ((q * (n * (n - 1) / 2) + r * n +
                          (q1 * (n1 * (n1 - 1) / 2) + r1 * n1 + floorSum (t1 / a') a1' a' (t1 % a')) : ℕ) : ZMod 2)
                      push_cast; ring

lemma bit0_mod_odd_sum {p w y : ℕ} (hp_odd : p % 2 = 1) (hw : 2 ≤ w) :
    (∑ x ∈ Finset.range (2 ^ w), bitZ2 ((x * y) % p) 0) =
      ((floorSum (2 ^ w) p y 0 : ℕ) : ZMod 2) := by
  have hterm : ∀ x : ℕ, bitZ2 ((x * y) % p) 0 = ((x * y : ℕ) : ZMod 2) + (((x * y) / p : ℕ) : ZMod 2) := by
    intro x
    rw [← natCast_z2_eq_bit0]
    have hdm : p * ((x * y) / p) + (x * y) % p = x * y := Nat.div_add_mod (x * y) p
    have hz : ((p : ℕ) : ZMod 2) * (((x * y) / p : ℕ) : ZMod 2) + (((x * y) % p : ℕ) : ZMod 2) =
        ((x * y : ℕ) : ZMod 2) := by
      have := congrArg (fun k : ℕ => (k : ZMod 2)) hdm
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hp1 : ((p : ℕ) : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, hp_odd]; rfl
    rw [hp1, one_mul] at hz
    have hadd := congrArg (fun u => u + (((x * y) / p : ℕ) : ZMod 2)) hz
    calc (((x * y) % p : ℕ) : ZMod 2)
        = (((x * y) / p : ℕ) : ZMod 2) + (((x * y) % p : ℕ) : ZMod 2) + (((x * y) / p : ℕ) : ZMod 2) := by
          rw [add_comm (((x * y) / p : ℕ) : ZMod 2) (((x * y) % p : ℕ) : ZMod 2), add_assoc, z2_add_self, add_zero]
      _ = ((x * y : ℕ) : ZMod 2) + (((x * y) / p : ℕ) : ZMod 2) := hadd
  calc ∑ x ∈ Finset.range (2 ^ w), bitZ2 ((x * y) % p) 0
      = ∑ x ∈ Finset.range (2 ^ w), (((x * y : ℕ) : ZMod 2) + (((x * y) / p : ℕ) : ZMod 2)) :=
        Finset.sum_congr rfl fun x _ => hterm x
    _ = (∑ x ∈ Finset.range (2 ^ w), ((x : ℕ) : ZMod 2) * ((y : ℕ) : ZMod 2)) +
          ∑ x ∈ Finset.range (2 ^ w), (((y * x + 0) / p : ℕ) : ZMod 2) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => by push_cast; rfl
        · refine Finset.sum_congr rfl fun x _ => by rw [mul_comm, add_zero]
    _ = ((floorSum (2 ^ w) p y 0 : ℕ) : ZMod 2) := by
        rw [← Finset.sum_mul]
        have hsumx : (∑ x ∈ Finset.range (2 ^ w), ((x : ℕ) : ZMod 2)) = 0 := by
          rw [← Nat.cast_sum, sum_range_eq_mul_pred_div_two]
          rw [ZMod.natCast_eq_zero_iff]
          have h2 : 2 ^ w = 4 * 2 ^ (w - 2) := by
            have : w = (w - 2) + 2 := by omega
            conv_lhs => rw [this, pow_add]
            ring
          rw [h2]
          have hdiv : 4 * 2 ^ (w - 2) * (4 * 2 ^ (w - 2) - 1) / 2 =
              2 * (2 ^ (w - 2) * (4 * 2 ^ (w - 2) - 1)) := by
            have : 4 * 2 ^ (w - 2) * (4 * 2 ^ (w - 2) - 1) =
                2 * (2 * (2 ^ (w - 2) * (4 * 2 ^ (w - 2) - 1))) := by ring
            rw [this, Nat.mul_div_right _ (by omega)]
          rw [hdiv]
          exact dvd_mul_right 2 _
        rw [hsumx, zero_mul, zero_add]
        simp [floorSum, Nat.cast_sum]

/-! ### 2.5 Strip Partition, Threshold-Crossing Reciprocity, & Zero-Parity `D`-Vector Soundness -/

/-- Exact strip partition of `x ∈ [0, L)` by constant quotient `j = (x * y) / p`. -/
theorem strip_partition_sum {p y L b : ℕ} (hp : 0 < p) (hy : 0 < y) (hL : 0 < L) :
    let J := (y * (L - 1)) / p + 1
    let lo : ℕ → ℕ := fun j => (j * p + y - 1) / y
    let hi : ℕ → ℕ := fun j => min L (lo (j + 1))
    (∑ x ∈ Finset.range L, bitZ2 ((x * y) % p) b) =
      ∑ j ∈ Finset.range J,
        ∑ i ∈ Finset.range (hi j - lo j), bitZ2 ((y * lo j - j * p) + y * i) b := by
  intro J lo hi
  have hlo_iff : ∀ j x : ℕ, j * p ≤ x * y ↔ lo j ≤ x := by
    intro j x
    dsimp only [lo]
    constructor
    · intro h
      have hxy : (x + 1) * y = x * y + y := by ring
      have h1 : j * p + y - 1 < (x + 1) * y := by omega
      have h2 := (Nat.div_lt_iff_lt_mul hy).mpr h1
      omega
    · intro h
      have h1 : lo j * y ≤ x * y := Nat.mul_le_mul_right y h
      have hdm : y * ((j * p + y - 1) / y) + (j * p + y - 1) % y = j * p + y - 1 :=
        Nat.div_add_mod _ y
      have hmod : (j * p + y - 1) % y < y := Nat.mod_lt _ hy
      dsimp only [lo] at h1
      rw [mul_comm y _] at hdm
      omega
  have hstrip_iff : ∀ j x : ℕ, x < L → ((x * y) / p = j ↔ lo j ≤ x ∧ x < hi j) := by
    intro j x hx
    dsimp only [hi]
    rw [lt_min_iff]
    constructor
    · intro hq
      have h1 : j * p ≤ x * y := by rw [← hq, mul_comm]; exact Nat.mul_div_le _ _
      have h2 : x * y < (j + 1) * p := by
        have := Nat.lt_mul_div_succ (x * y) hp
        rw [hq] at this; nlinarith
      exact ⟨(hlo_iff j x).mp h1, hx, by by_contra hge; push Not at hge; have := (hlo_iff (j + 1) x).mpr hge; omega⟩
    · rintro ⟨h1, _, h2⟩
      have hge : j * p ≤ x * y := (hlo_iff j x).mpr h1
      have hlt : x * y < (j + 1) * p := by
        by_contra hge2; push Not at hge2; have := (hlo_iff (j + 1) x).mp hge2; omega
      have hq1 : j ≤ (x * y) / p := (Nat.le_div_iff_mul_le hp).mpr hge
      have hq2 : (x * y) / p < j + 1 := (Nat.div_lt_iff_lt_mul hp).mpr hlt
      omega
  -- Partition Finset.range L by the fiber map x ↦ (x * y) / p into Finset.range J:
  have hmaps : ∀ x ∈ Finset.range L, (x * y) / p ∈ Finset.range J := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    dsimp only [J]
    have hle : x * y ≤ y * (L - 1) := by
      rw [mul_comm x y]; exact Nat.mul_le_mul_left y (by omega)
    have := Nat.div_le_div_right (c := p) hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_bij (fun x _ => x - lo j) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    have hst := (hstrip_iff j x hx.1).mp hx.2
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have h1 := (hstrip_iff j x₁ hx₁.1).mp hx₁.2
    have h2 := (hstrip_iff j x₂ hx₂.1).mp hx₂.2
    omega
  · intro i hi_mem
    simp only [Finset.mem_range] at hi_mem
    have hltL : lo j + i < L := by
      have : lo j + i < hi j := by omega
      dsimp only [hi] at this
      exact lt_of_lt_of_le this (min_le_left _ _)
    refine ⟨lo j + i, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hltL, (hstrip_iff j (lo j + i) hltL).mpr ⟨by omega, by omega⟩⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    have hst := (hstrip_iff j x hx.1).mp hx.2
    have hge : j * p ≤ lo j * y := (hlo_iff j (lo j)).mpr (le_refl _)
    have hdm : p * ((x * y) / p) + (x * y) % p = x * y := Nat.div_add_mod (x * y) p
    rw [hx.2] at hdm
    have heq : (x * y) % p = (y * lo j - j * p) + y * (x - lo j) := by
      have hxlo : lo j + (x - lo j) = x := by omega
      have hmul : y * lo j + y * (x - lo j) = x * y := by
        rw [← mul_add, hxlo, mul_comm]
      rw [mul_comm (lo j) y] at hge
      rw [mul_comm p j] at hdm
      omega
    rw [heq]

/-- **Unified Threshold-Crossing Reciprocity:** For ANY strip `(N, y, v)` (`0 ≤ v < y`) and ANY
upper bound `M` with `(N > 0 → v + y * (N - 1) ≤ M)` and `M < v + y * N`, setting `Z := M / 2^b`:
`∑_{i < N} bitZ2 (v + y * i) b = (N : ZMod 2) * (Z : ZMod 2) + ∑_{t=1}^Z ((t * 2^b + y - 1 - v) / y : ZMod 2)`. -/
theorem threshold_reciprocity {N y v M b : ℕ} (hy : 0 < y) (hv : v < y)
    (hUp : 0 < N → v + y * (N - 1) ≤ M) (hNext : M < v + y * N) :
    (∑ i ∈ Finset.range N, bitZ2 (v + y * i) b) =
      ((N : ℕ) : ZMod 2) * ((M / 2 ^ b : ℕ) : ZMod 2) +
        ∑ t ∈ Finset.Icc 1 (M / 2 ^ b), (((t * 2 ^ b + y - 1 - v) / y : ℕ) : ZMod 2) := by
  set h := 2 ^ b
  have hh : 0 < h := Nat.two_pow_pos b
  set Z := M / h
  -- Prove the exact ℕ identity: ∑_{i < N} (v + y*i)/h + ∑_{t=1}^Z (t*h + y - 1 - v)/y = N * Z
  have hnat : (∑ i ∈ Finset.range N, (v + y * i) / h) +
      (∑ t ∈ Finset.Icc 1 Z, (t * h + y - 1 - v) / y) = N * Z := by
    -- Double count pairs (i, t) ∈ range N ×ˢ Icc 1 Z with t * h ≤ v + y * i:
    have hL : ∑ i ∈ Finset.range N, (v + y * i) / h =
        ((Finset.range N ×ˢ Finset.Icc 1 Z).filter fun p => p.2 * h ≤ v + y * p.1).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have hNpos : 0 < N := by omega
      have hleM : v + y * i ≤ M := by
        have : y * i ≤ y * (N - 1) := Nat.mul_le_mul_left y (by omega)
        have := hUp hNpos; omega
      have hq_le : (v + y * i) / h ≤ Z := Nat.div_le_div_right hleM
      have hset : (Finset.Icc 1 Z).filter (fun t => t * h ≤ v + y * i) =
          Finset.Icc 1 ((v + y * i) / h) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, _⟩, hle⟩
          exact ⟨h1, (Nat.le_div_iff_mul_le hh).mpr hle⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, le_trans h2 hq_le⟩, (Nat.le_div_iff_mul_le hh).mp h2⟩
      rw [← Finset.card_filter, hset, Nat.card_Icc]
      rfl
    have hR : ((Finset.range N ×ˢ Finset.Icc 1 Z).filter fun p => p.2 * h ≤ v + y * p.1).card +
        (∑ t ∈ Finset.Icc 1 Z, (t * h + y - 1 - v) / y) = N * Z := by
      rw [Finset.card_filter, Finset.sum_product_right, ← Finset.sum_add_distrib]
      have hterm : ∀ t ∈ Finset.Icc 1 Z,
          (∑ i ∈ Finset.range N, if t * h ≤ v + y * i then 1 else 0) +
            (t * h + y - 1 - v) / y = N := by
        intro t ht
        simp only [Finset.mem_Icc] at ht
        have hth_le : t * h ≤ M := by
          calc t * h ≤ Z * h := Nat.mul_le_mul_right h ht.2
            _ ≤ M := Nat.div_mul_le_self M h
        have hth_lt : t * h < v + y * N := lt_of_le_of_lt hth_le hNext
        set imin := (t * h + y - 1 - v) / y
        have himin_le : imin ≤ N := by
          dsimp only [imin]
          have hNy : (N + 1) * y = y * N + y := by ring
          have h1 : t * h + y - 1 - v < (N + 1) * y := by omega
          have h2 := (Nat.div_lt_iff_lt_mul hy).mpr h1
          omega
        have hiff : ∀ i : ℕ, t * h ≤ v + y * i ↔ imin ≤ i := by
          intro i
          dsimp only [imin]
          constructor
          · intro hle
            have hiy : (i + 1) * y = y * i + y := by ring
            have h1 : t * h + y - 1 - v < (i + 1) * y := by omega
            have h2 := (Nat.div_lt_iff_lt_mul hy).mpr h1
            omega
          · intro hge
            have hdm := Nat.div_add_mod (t * h + y - 1 - v) y
            have hmod := Nat.mod_lt (t * h + y - 1 - v) hy
            have hmul : ((t * h + y - 1 - v) / y) * y ≤ i * y := Nat.mul_le_mul_right y hge
            have hth1 : 1 ≤ t * h := Nat.mul_pos (by omega) hh
            rw [mul_comm ((t * h + y - 1 - v) / y) y, mul_comm i y] at hmul
            omega
        rw [← Finset.card_filter]
        have hset : (Finset.range N).filter (fun i => t * h ≤ v + y * i) = Finset.Ico imin N := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hiff]; tauto
        rw [hset, Nat.card_Ico]; omega
      calc ∑ t ∈ Finset.Icc 1 Z,
              ((∑ i ∈ Finset.range N, if t * h ≤ v + y * i then 1 else 0) + (t * h + y - 1 - v) / y)
          = ∑ _t ∈ Finset.Icc 1 Z, N := Finset.sum_congr rfl hterm
        _ = N * Z := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1
    omega
  -- Cast hnat to ZMod 2!
  have hz := congrArg (fun k : ℕ => (k : ZMod 2)) hnat
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hz
  have hLHS : (∑ i ∈ Finset.range N, bitZ2 (v + y * i) b) =
      ∑ i ∈ Finset.range N, (((v + y * i) / h : ℕ) : ZMod 2) :=
    Finset.sum_congr rfl fun i _ => bitZ2_eq_div (v + y * i) b
  rw [hLHS]
  have hadd := congrArg (fun u => u + ∑ t ∈ Finset.Icc 1 Z, (((t * h + y - 1 - v) / y : ℕ) : ZMod 2)) hz
  rw [add_assoc, z2_add_self, add_zero] at hadd
  exact hadd

/-- Exact quotient + strict-inequality split for `0 ≤ v < y`. -/
lemma quot_split {y v m : ℕ} (hy : 0 < y) (hv : v < y) :
    (m + y - 1 - v) / y = m / y + if v < m % y then 1 else 0 := by
  have hdm : y * (m / y) + m % y = m := Nat.div_add_mod m y
  have hmod : m % y < y := Nat.mod_lt m hy
  have hre : m + y - 1 - v = y * (m / y) + (m % y + y - 1 - v) := by omega
  rw [hre, Nat.mul_add_div hy]
  congr 1
  by_cases hlt : v < m % y
  · simp only [hlt, ↓reduceIte]
    have h1 : m % y + y - 1 - v = y + (m % y - 1 - v) := by omega
    rw [h1, Nat.add_div_left _ hy]
    have hlt2 : m % y - 1 - v < y := by omega
    simp [Nat.div_eq_of_lt hlt2]
  · simp only [hlt, ↓reduceIte]
    exact Nat.div_eq_of_lt (by omega)

/-- When `y` is odd and `b ≥ 1`, `((t * 2^b + y - 1 - v) / y : ZMod 2)` depends ONLY on `(t * 2^b) % y`. -/
lemma quot_split_odd_mod2 {y v t b : ℕ} (hy_odd : y % 2 = 1) (hv : v < y) (hb : 1 ≤ b) :
    (((t * 2 ^ b + y - 1 - v) / y : ℕ) : ZMod 2) =
      (((t * 2 ^ b) % y : ℕ) : ZMod 2) + if v < (t * 2 ^ b) % y then 1 else 0 := by
  have hy : 0 < y := by omega
  rw [quot_split hy hv]
  have hdm : y * ((t * 2 ^ b) / y) + (t * 2 ^ b) % y = t * 2 ^ b := Nat.div_add_mod _ y
  have heven : ((t * 2 ^ b : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    have h2 : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_right h2 t
  have hy1 : ((y : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hy_odd]; rfl
  have hz := congrArg (fun k : ℕ => (k : ZMod 2)) hdm
  simp only [Nat.cast_add, Nat.cast_mul, hy1, one_mul, heven] at hz
  have hq : (((t * 2 ^ b) / y : ℕ) : ZMod 2) = (((t * 2 ^ b) % y : ℕ) : ZMod 2) := by
    have h := congrArg (fun u => u + (((t * 2 ^ b) % y : ℕ) : ZMod 2)) hz
    rw [add_assoc, z2_add_self, add_zero, zero_add] at h
    exact h
  push_cast
  rw [hq]

/-! ### 2.6 Soundness of `rotMod`, `buildA`, `prefXor10`, `suffXorLoop`, `oddMaskRev`, & `evalOddD` -/

lemma rotMod_lt {y X s : ℕ} (_hy : 0 < y) (hX : X < 2 ^ y) (hs : s < y) :
    SecpCert.rotMod y (2 ^ y - 1) X s < 2 ^ y := by
  refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
  unfold SecpCert.rotMod
  rw [bitZ2_xor, bitZ2_land, bitZ2_two_pow_sub_one, bitZ2_shiftRight, bitZ2_shiftLeft, bitZ2_shiftLeft]
  have hnotlt : ¬ k < y := Nat.not_lt_of_ge hk
  simp only [hnotlt, ↓reduceIte, mul_zero, zero_add]
  have hsle : s ≤ k + y := by omega
  simp only [hsle, ↓reduceIte]
  exact bitZ2_eq_zero_of_lt (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))

lemma bitZ2_rotMod {y X s k : ℕ} (hX : X < 2 ^ y) (hs : s < y) (hk : k < y) :
    bitZ2 (SecpCert.rotMod y (2 ^ y - 1) X s) k = bitZ2 X ((k + y - s) % y) := by
  unfold SecpCert.rotMod
  rw [bitZ2_xor, bitZ2_land, bitZ2_two_pow_sub_one, bitZ2_shiftRight, bitZ2_shiftLeft, bitZ2_shiftLeft]
  simp only [hk, ↓reduceIte, mul_one]
  have hsle2 : s ≤ k + y := by omega
  simp only [hsle2, ↓reduceIte]
  by_cases hsk : s ≤ k
  · simp only [hsk, ↓reduceIte]
    have hhi : bitZ2 X (k + y - s) = 0 :=
      bitZ2_eq_zero_of_lt (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))
    have hmod : (k + y - s) % y = k - s := by
      have : k + y - s = (k - s) + y := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hhi, add_zero, hmod]
  · simp only [hsk, ↓reduceIte, zero_add]
    have hmod : (k + y - s) % y = k + y - s := Nat.mod_eq_of_lt (by omega)
    rw [hmod]

lemma buildA_spec :
    ∀ (fuel y c k : ℕ), 0 < y → c < y → k < 2 ^ fuel →
      SecpCert.buildA fuel y (2 ^ y - 1) c k < 2 ^ y ∧
      ∀ v < y, bitZ2 (SecpCert.buildA fuel y (2 ^ y - 1) c k) v =
        ∑ j ∈ Finset.range k, if (j * c) % y = v then (1 : ZMod 2) else 0
  | 0, y, _, k, _, _, hk => by
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact ⟨Nat.two_pow_pos y, fun v _ => by simp [SecpCert.buildA]⟩
  | fuel + 1, y, c, k, hy, hc, hk => by
      unfold SecpCert.buildA
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨Nat.two_pow_pos y, fun v _ => by simp⟩
      · have hbeq : Nat.beq k 0 = false := nat_beq_false hk0
        simp only [hbeq, Bool.cond_false]
        set half := Nat.shiftRight k 1
        have hhalf_eq : half = k / 2 := by dsimp only [half]; rw [shiftRight_eq']; rfl
        have hhalf_lt : half < 2 ^ fuel := by
          rw [hhalf_eq]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [pow_succ] at hk; linarith)
        obtain ⟨hA0_lt, hA0_bit⟩ := buildA_spec fuel y c half hy hc hhalf_lt
        set A0 := SecpCert.buildA fuel y (2 ^ y - 1) c half
        set sh := Nat.mod (Nat.mul half c) y
        have hsh_lt : sh < y := Nat.mod_lt _ hy
        have hrot_lt : SecpCert.rotMod y (2 ^ y - 1) A0 sh < 2 ^ y := rotMod_lt hy hA0_lt hsh_lt
        set A1 := Nat.xor A0 (SecpCert.rotMod y (2 ^ y - 1) A0 sh)
        have hA1_lt : A1 < 2 ^ y := by
          refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
          rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hA0_lt (Nat.pow_le_pow_right (by omega) hb)),
              bitZ2_eq_zero_of_lt (lt_of_lt_of_le hrot_lt (Nat.pow_le_pow_right (by omega) hb)), add_zero]
        have hA1_bit : ∀ v < y, bitZ2 A1 v =
            ∑ j ∈ Finset.range (2 * half), if (j * c) % y = v then (1 : ZMod 2) else 0 := by
          intro v hv
          rw [bitZ2_xor, hA0_bit v hv, bitZ2_rotMod hA0_lt hsh_lt hv,
              hA0_bit _ (Nat.mod_lt _ hy)]
          have hsplit : Finset.range (2 * half) =
              Finset.range half ∪ Finset.Ico half (2 * half) := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range half) (Finset.Ico half (2 * half)) := by
            rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
          rw [hsplit, Finset.sum_union hdisj]
          congr 1
          refine Finset.sum_bij (fun j _ => j + half) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
            exact ⟨j - half, by omega, by omega⟩
          · intro j _
            have hiff : (j * c) % y = (v + y - sh) % y ↔ ((j + half) * c) % y = v := by
              have hadd : (j + half) * c = j * c + half * c := by ring
              rw [hadd]
              constructor
              · intro heq
                have h1 : (j * c + half * c) % y = ((j * c) % y + sh) % y := by
                  dsimp only [sh]; rw [nat_mod_eq, nat_mul_eq, Nat.add_mod]
                rw [h1, heq]
                have h2 : ((v + y - sh) % y + sh) % y = ((v + y - sh) + sh) % y := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                rw [h2, show v + y - sh + sh = v + y by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
              · intro heq
                have h1 : ((j * c) % y + sh) % y = v := by
                  rw [← heq]; dsimp only [sh]; rw [nat_mod_eq, nat_mul_eq, ← Nat.add_mod]
                set r1 := (j * c) % y
                have hr1 : r1 < y := Nat.mod_lt _ hy
                by_cases hle : r1 + sh < y
                · rw [Nat.mod_eq_of_lt hle] at h1
                  have : v + y - sh = r1 + y := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr1]
                · have hsub : (r1 + sh) % y = r1 + sh - y := by
                    have hrew : r1 + sh = (r1 + sh - y) + y := by omega
                    conv_lhs => rw [hrew]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hsub] at h1
                  have : v + y - sh = r1 := by omega
                  rw [this, Nat.mod_eq_of_lt hr1]
            simp [hiff]
        have hland1 : Nat.land k 1 = k % 2 := land_one_is_mod k
        by_cases hodd : k % 2 = 1
        · have hbe : Nat.beq (Nat.land k 1) 1 = true := by rw [hland1, hodd]; rfl
          simp only [hbe, Bool.cond_true]
          have h2h : 2 * half = k - 1 := by rw [hhalf_eq]; omega
          have hpos_last : Nat.mod (Nat.mul (Nat.sub k 1) c) y < y := Nat.mod_lt _ hy
          refine ⟨?_, fun v hv => ?_⟩
          · refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
            rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hA1_lt (Nat.pow_le_pow_right (by omega) hb)),
                bitZ2_one_shiftLeft, nat_mod_eq, nat_mul_eq, nat_sub_eq]
            rw [nat_mod_eq, nat_mul_eq, nat_sub_eq] at hpos_last
            have hne : b ≠ ((k - 1) * c) % y := by omega
            simp [hne]
          · rw [bitZ2_xor, hA1_bit v hv, bitZ2_one_shiftLeft, h2h, nat_mod_eq, nat_mul_eq, nat_sub_eq]
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_rhs => rw [hk_eq, Finset.sum_range_succ]
            congr 1
            by_cases hEq : ((k - 1) * c) % y = v
            · simp [hEq]
            · have hne : v ≠ ((k - 1) * c) % y := Ne.symm hEq
              simp [hEq, hne]
        · have hev : k % 2 = 0 := by omega
          have hbe : Nat.beq (Nat.land k 1) 1 = false := by rw [hland1, hev]; rfl
          simp only [hbe, Bool.cond_false]
          have h2h : 2 * half = k := by rw [hhalf_eq]; omega
          exact ⟨hA1_lt, fun v hv => by rw [hA1_bit v hv, h2h]⟩

lemma prefXorLoop_spec {y : ℕ} (hy : 0 < y) :
    ∀ (steps : ℕ) (sh p : ℕ), p < 2 ^ y →
      SecpCert.prefXorLoop (2 ^ y - 1) steps sh p < 2 ^ y ∧
      ∀ v < y, bitZ2 (SecpCert.prefXorLoop (2 ^ y - 1) steps sh p) v =
        ∑ d ∈ Finset.range (2 ^ steps), if d * sh ≤ v then bitZ2 p (v - d * sh) else 0
  | 0, _, p, hp => ⟨hp, fun v _ => by simp [SecpCert.prefXorLoop]⟩
  | steps + 1, sh, p, hp => by
      unfold SecpCert.prefXorLoop
      set p' := Nat.land (Nat.xor p (Nat.shiftLeft p sh)) (2 ^ y - 1)
      have hp'_lt : p' < 2 ^ y := by
        refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
        rw [bitZ2_land, bitZ2_two_pow_sub_one]
        have : ¬ b < y := Nat.not_lt_of_ge hb
        simp [this]
      obtain ⟨hlt, hbit⟩ := prefXorLoop_spec hy steps (Nat.shiftLeft sh 1) p' hp'_lt
      refine ⟨hlt, fun v hv => ?_⟩
      rw [hbit v hv]
      have hsh2 : Nat.shiftLeft sh 1 = 2 * sh := by rw [shiftLeft_eq']; ring
      rw [hsh2]
      have hsplit : ∑ d ∈ Finset.range (2 ^ (steps + 1)),
            (if d * sh ≤ v then bitZ2 p (v - d * sh) else 0) =
          (∑ d ∈ Finset.range (2 ^ steps), if (2 * d) * sh ≤ v then bitZ2 p (v - (2 * d) * sh) else 0) +
          (∑ d ∈ Finset.range (2 ^ steps), if (2 * d + 1) * sh ≤ v then bitZ2 p (v - (2 * d + 1) * sh) else 0) := by
        have hpow : 2 ^ (steps + 1) = 2 * 2 ^ steps := by rw [pow_succ]; ring
        rw [hpow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * 2 ^ steps)) (fun d => d % 2 = 0)]
        congr 1
        · refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
          · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
          · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_filter] at hd₁ hd₂; omega
          · intro d hd; simp only [Finset.mem_range] at hd
            exact ⟨2 * d, by simp; omega, by omega⟩
          · intro d hd; simp only [Finset.mem_filter] at hd
            have : 2 * (d / 2) = d := by omega
            rw [this]
        · refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
          · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
          · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_filter] at hd₁ hd₂; omega
          · intro d hd; simp only [Finset.mem_range] at hd
            exact ⟨2 * d + 1, by simp; omega, by omega⟩
          · intro d hd; simp only [Finset.mem_filter] at hd
            have : 2 * (d / 2) + 1 = d := by omega
            rw [this]
      rw [hsplit, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hmul : d * (2 * sh) = (2 * d) * sh := by ring
      rw [hmul]
      by_cases h1 : (2 * d) * sh ≤ v
      · have hlt_v : v - (2 * d) * sh < y := by omega
        simp only [h1, ↓reduceIte, p', bitZ2_land, bitZ2_two_pow_sub_one, hlt_v, mul_one,
          bitZ2_xor, bitZ2_shiftLeft]
        by_cases h2 : sh ≤ v - (2 * d) * sh
        · have h2' : (2 * d + 1) * sh ≤ v := by
            have : (2 * d + 1) * sh = (2 * d) * sh + sh := by ring
            omega
          have hsub : v - (2 * d) * sh - sh = v - (2 * d + 1) * sh := by
            have : (2 * d + 1) * sh = (2 * d) * sh + sh := by ring
            omega
          simp [h2, h2', hsub]
        · have h2' : ¬ (2 * d + 1) * sh ≤ v := by
            have : (2 * d + 1) * sh = (2 * d) * sh + sh := by ring
            omega
          simp [h2, h2']
      · have h2' : ¬ (2 * d + 1) * sh ≤ v := by
          have : (2 * d + 1) * sh = (2 * d) * sh + sh := by ring
          omega
        simp [h1, h2']

lemma prefXor10_spec {y A : ℕ} (hy : 0 < y) (hy10 : y ≤ 1024) :
    SecpCert.prefXor10 (2 ^ y - 1) A < 2 ^ y ∧
    ∀ v < y, bitZ2 (SecpCert.prefXor10 (2 ^ y - 1) A) v = ∑ w ∈ Finset.range v, bitZ2 A w := by
  unfold SecpCert.prefXor10
  set p0 := Nat.land (Nat.shiftLeft A 1) (2 ^ y - 1)
  have hp0_lt : p0 < 2 ^ y := by
    refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
    rw [bitZ2_land, bitZ2_two_pow_sub_one]
    have : ¬ b < y := Nat.not_lt_of_ge hb
    simp [this]
  obtain ⟨hlt, hbit⟩ := prefXorLoop_spec hy 10 1 p0 hp0_lt
  refine ⟨hlt, fun v hv => ?_⟩
  rw [hbit v hv]
  have h1024 : 2 ^ 10 = 1024 := by norm_num
  rw [h1024]
  have hsum : (∑ d ∈ Finset.range 1024, if d * 1 ≤ v then bitZ2 p0 (v - d * 1) else 0) =
      ∑ d ∈ Finset.range v, bitZ2 A (v - 1 - d) := by
    have hfilt : (∑ d ∈ Finset.range 1024, if d * 1 ≤ v then bitZ2 p0 (v - d * 1) else 0) =
        ∑ d ∈ Finset.range (v + 1), bitZ2 p0 (v - d) := by
      rw [← Finset.sum_filter]
      have hset : (Finset.range 1024).filter (fun d => d * 1 ≤ v) = Finset.range (v + 1) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_range, mul_one]; omega
      rw [hset]
      refine Finset.sum_congr rfl fun d _ => by simp
    rw [hfilt, Finset.sum_range_succ]
    have hlast : bitZ2 p0 (v - v) = 0 := by
      rw [Nat.sub_self]; dsimp only [p0]; rw [bitZ2_land, bitZ2_shiftLeft]; simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_range] at hd
    have hltv : v - d < y := by omega
    have h1le : 1 ≤ v - d := by omega
    dsimp only [p0]
    rw [bitZ2_land, bitZ2_two_pow_sub_one, bitZ2_shiftLeft]
    simp [hltv, h1le, Nat.sub_sub, add_comm]
  rw [hsum]
  refine Finset.sum_bij (fun d _ => v - 1 - d) ?_ ?_ ?_ ?_
  · intro d hd; simp only [Finset.mem_range] at hd ⊢; omega
  · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_range] at hd₁ hd₂; omega
  · intro w hw; simp only [Finset.mem_range] at hw
    exact ⟨v - 1 - w, by simp; omega, by omega⟩
  · intro _ _; rfl

lemma suffXorLoop_spec :
    ∀ (steps : ℕ) (sh p : ℕ) (v : ℕ),
      bitZ2 (SecpCert.suffXorLoop steps sh p) v =
        ∑ d ∈ Finset.range (2 ^ steps), bitZ2 p (v + d * sh)
  | 0, _, p, v => by simp [SecpCert.suffXorLoop]
  | steps + 1, sh, p, v => by
      unfold SecpCert.suffXorLoop
      rw [suffXorLoop_spec steps (Nat.shiftLeft sh 1) (Nat.xor p (Nat.shiftRight p sh)) v]
      have hsh2 : Nat.shiftLeft sh 1 = 2 * sh := by rw [shiftLeft_eq']; ring
      rw [hsh2]
      have hpow : 2 ^ (steps + 1) = 2 * 2 ^ steps := by rw [pow_succ]; ring
      rw [hpow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * 2 ^ steps)) (fun d => d % 2 = 0)]
      have hE : (∑ d ∈ (Finset.range (2 * 2 ^ steps)).filter (fun d => d % 2 = 0), bitZ2 p (v + d * sh)) =
          ∑ d ∈ Finset.range (2 ^ steps), bitZ2 p (v + d * (2 * sh)) := by
        refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
        · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_filter] at hd₁ hd₂; omega
        · intro d hd; simp only [Finset.mem_range] at hd
          exact ⟨2 * d, by simp; omega, by omega⟩
        · intro d hd; simp only [Finset.mem_filter] at hd
          have : d * sh = (d / 2) * (2 * sh) := by
            have hd2 : d = 2 * (d / 2) := by omega
            conv_lhs => rw [hd2]
            ring
          rw [this]
      have hO : (∑ d ∈ (Finset.range (2 * 2 ^ steps)).filter (fun d => ¬ d % 2 = 0), bitZ2 p (v + d * sh)) =
          ∑ d ∈ Finset.range (2 ^ steps), bitZ2 p (v + d * (2 * sh) + sh) := by
        refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
        · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_filter] at hd₁ hd₂; omega
        · intro d hd; simp only [Finset.mem_range] at hd
          exact ⟨2 * d + 1, by simp; omega, by omega⟩
        · intro d hd; simp only [Finset.mem_filter] at hd
          have : d * sh = (d / 2) * (2 * sh) + sh := by
            have hd1 : d = 2 * (d / 2) + 1 := by omega
            conv_lhs => rw [hd1]
            ring
          rw [this, add_assoc]
      rw [hE, hO, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [bitZ2_xor, bitZ2_shiftRight]

lemma suffXorNo0_buildA_spec {steps fuel y p k : ℕ} (hy : 0 < y) (hyS : y ≤ 2 ^ steps)
    (hk : k < 2 ^ fuel) :
    let mask := 2 ^ y - 1
    let Arev := SecpCert.buildA fuel y mask (p % y) k
    let raw := SecpCert.suffXorLoop steps 1 (Nat.shiftRight Arev 1)
    let P0 := cond (Nat.beq (Nat.land Arev 1) 1) (Nat.xor raw mask) raw
    let Pc := Nat.land P0 (Nat.xor mask 1)
    Pc < 2 ^ y ∧ bitZ2 Pc 0 = 0 ∧
    ∀ r < y, bitZ2 Pc ((y - r) % y) =
      ∑ j ∈ Finset.range k, if (j * ((y - p % y) % y)) % y < r then (1 : ZMod 2) else 0 := by
  intro mask Arev raw P0 Pc
  obtain ⟨hA_lt, hA_bit⟩ := buildA_spec fuel y (p % y) k hy (Nat.mod_lt p hy) hk
  have hPc_lt : Pc < 2 ^ y := by
    refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
    rw [bitZ2_land, bitZ2_xor, bitZ2_two_pow_sub_one]
    have hnot : ¬ b < y := Nat.not_lt_of_ge hb
    have h1 : bitZ2 1 b = 0 := by
      have : 1 < 2 ^ b := by
        have : 1 ≤ b := by omega
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) this
      exact bitZ2_eq_zero_of_lt this
    simp [hnot, h1]
  have hPc_0 : bitZ2 Pc 0 = 0 := by
    rw [bitZ2_land, bitZ2_xor, bitZ2_two_pow_sub_one]
    have h1 : bitZ2 1 0 = 1 := by decide
    simp [hy, h1]
  refine ⟨hPc_lt, hPc_0, fun r hr => ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp [Nat.mod_self, hPc_0]
  · have hv_eq : (y - r) % y = y - r := Nat.mod_eq_of_lt (by omega)
    set v := y - r
    have hv_pos : 0 < v := by omega
    have hv_lt : v < y := by omega
    rw [hv_eq]
    have hmask_v : bitZ2 (Nat.xor mask 1) v = 1 := by
      rw [bitZ2_xor, bitZ2_two_pow_sub_one]
      have h1 : bitZ2 1 v = 0 := by
        have : 1 < 2 ^ v := by
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv_pos
        exact bitZ2_eq_zero_of_lt this
      simp [hv_lt, h1]
    have hbit_P0 : bitZ2 P0 v = bitZ2 raw v + bitZ2 Arev 0 := by
      dsimp only [P0]
      have hland1 : Nat.land Arev 1 = Arev % 2 := land_one_is_mod Arev
      rcases Nat.mod_two_eq_zero_or_one Arev with h0 | h1
      · have hb : Nat.beq (Nat.land Arev 1) 1 = false := by rw [hland1, h0]; rfl
        have ha0 : bitZ2 Arev 0 = 0 := by
          rw [bitZ2_eq_div]; simp [ZMod.natCast_eq_zero_iff, Nat.dvd_of_mod_eq_zero h0]
        simp only [hb, Bool.cond_false, ha0, add_zero]
      · have hb : Nat.beq (Nat.land Arev 1) 1 = true := by rw [hland1, h1]; rfl
        have ha0 : bitZ2 Arev 0 = 1 := by
          rw [bitZ2_eq_div, pow_zero, Nat.div_one, ← ZMod.natCast_mod, h1]; rfl
        simp only [hb, Bool.cond_true, bitZ2_xor, mask, bitZ2_two_pow_sub_one, hv_lt, ↓reduceIte, ha0]
    rw [bitZ2_land, hmask_v, mul_one, hbit_P0]
    have hraw : bitZ2 raw v = ∑ w ∈ Finset.Ioo v y, bitZ2 Arev w := by
      dsimp only [raw]
      rw [suffXorLoop_spec]
      have hsum : (∑ d ∈ Finset.range (2 ^ steps), bitZ2 (Nat.shiftRight Arev 1) (v + d * 1)) =
          ∑ d ∈ Finset.range (y - 1 - v), bitZ2 Arev (v + 1 + d) := by
        have hsub : y - 1 - v ≤ 2 ^ steps := by omega
        have hsplit : Finset.range (2 ^ steps) =
            Finset.range (y - 1 - v) ∪ Finset.Ico (y - 1 - v) (2 ^ steps) := by
          ext d; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (y - 1 - v)) (Finset.Ico (y - 1 - v) (2 ^ steps)) := by
          rw [Finset.disjoint_left]; intro d h1 h2; simp at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : ∑ d ∈ Finset.Ico (y - 1 - v) (2 ^ steps),
            bitZ2 (Nat.shiftRight Arev 1) (v + d * 1) = 0 := by
          refine Finset.sum_eq_zero fun d hd => ?_
          simp only [Finset.mem_Ico] at hd
          rw [bitZ2_shiftRight]
          exact bitZ2_eq_zero_of_lt (lt_of_lt_of_le hA_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun d _ => by rw [bitZ2_shiftRight]; congr 1; omega
      rw [hsum]
      refine Finset.sum_bij (fun d _ => v + 1 + d) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_range, Finset.mem_Ioo] at hd ⊢; omega
      · intro d₁ _ d₂ _ h; omega
      · intro w hw; simp only [Finset.mem_Ioo, Finset.mem_range] at hw ⊢
        exact ⟨w - v - 1, by omega, by omega⟩
      · intro _ _; rfl
    rw [hraw, hA_bit 0 hy]
    have hsum_A : ∑ w ∈ Finset.Ioo v y, bitZ2 Arev w =
        ∑ j ∈ Finset.range k, ∑ w ∈ Finset.Ioo v y,
          if (j * (p % y)) % y = w then (1 : ZMod 2) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => by
        simp only [Finset.mem_Ioo] at hw
        exact hA_bit w hw.2
    rw [hsum_A, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    set wj := (j * (p % y)) % y
    set vj := (j * ((y - p % y) % y)) % y
    have hwj_lt : wj < y := Nat.mod_lt _ hy
    have hvj_lt : vj < y := Nat.mod_lt _ hy
    have hsum_mod : (vj + wj) % y = 0 := by
      dsimp only [vj, wj]
      rw [← Nat.add_mod, ← mul_add]
      have hc : (y - p % y) % y + p % y = y ∨ (y - p % y) % y + p % y = 0 := by
        by_cases h0 : p % y = 0
        · right; simp [h0]
        · left
          have hmod_lt : p % y < y := Nat.mod_lt p hy
          have hlt : y - p % y < y := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
      rcases hc with hc | hc <;> simp [hc]
    have hIoo_val : (∑ w ∈ Finset.Ioo v y, if wj = w then (1 : ZMod 2) else 0) =
        if v < wj then 1 else 0 := by
      by_cases hlt : v < wj
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single wj]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_Ioo.mpr ⟨hlt, hwj_lt⟩) hnot
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun w hw => ?_
        simp only [Finset.mem_Ioo] at hw
        have hne : wj ≠ w := by omega
        simp [hne]
    rw [hIoo_val]
    by_cases hvj0 : vj = 0
    · have hwj0 : wj = 0 := by
        rw [hvj0, zero_add, Nat.mod_eq_of_lt hwj_lt] at hsum_mod; exact hsum_mod
      have hnot : ¬ v < 0 := Nat.not_lt_zero v
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      simp [hvj0, hwj0, hnot, hrpos]
    · have hwj_eq : wj = y - vj := by
        have hle : vj + wj < 2 * y := by omega
        have hpos : 0 < vj + wj := by omega
        have hdvd : y ∣ vj + wj := Nat.dvd_of_mod_eq_zero hsum_mod
        obtain ⟨m, hm⟩ := hdvd
        have hm1 : m = 1 := by
          have : 0 < m := by nlinarith
          have : m < 2 := by nlinarith
          omega
        rw [hm1, mul_one] at hm
        omega
      have hwj_ne0 : wj ≠ 0 := by omega
      have hiff : v < wj ↔ vj < r := by omega
      simp [hwj_ne0, hiff]

lemma oddMaskRev_spec {u : ℕ} (hu_odd : u % 2 = 1) (hu3 : 3 ≤ u) :
    SecpCert.oddMaskRev u < 2 ^ u ∧
    bitZ2 (SecpCert.oddMaskRev u) 0 = 0 ∧
    ∀ r < u, bitZ2 (SecpCert.oddMaskRev u) ((u - r) % u) = ((r : ℕ) : ZMod 2) := by
  -- Write u = 2 * m + 3 and prove by induction on m!
  have hform : ∀ m : ℕ,
      let u := 2 * m + 3
      SecpCert.oddMaskRev u < 2 ^ u ∧
      ∀ k : ℕ, bitZ2 (SecpCert.oddMaskRev u) k = if 0 < k ∧ k < u ∧ k % 2 = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero =>
        have hval : SecpCert.oddMaskRev 3 = 4 := by decide
        refine ⟨by rw [hval]; norm_num, fun k => ?_⟩
        rw [hval]
        match k with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | k' + 3 =>
            have hlt : 4 < 2 ^ (k' + 3) := by
              calc 4 < 2 ^ 3 := by norm_num
                _ ≤ 2 ^ (k' + 3) := Nat.pow_le_pow_right (by omega) (by omega)
            simp [bitZ2_eq_zero_of_lt hlt]
    | succ m ih =>
        obtain ⟨ih_lt, ih_bit⟩ := ih
        have hstep : SecpCert.oddMaskRev (2 * (m + 1) + 3) =
            SecpCert.oddMaskRev (2 * m + 3) + 2 ^ (2 * m + 4) := by
          unfold SecpCert.oddMaskRev
          simp only [shiftLeft_eq', one_mul]
          have hpow1 : 2 ^ (2 * (m + 1) + 3) = 4 * 2 ^ (2 * m + 3) := by
            have : 2 * (m + 1) + 3 = (2 * m + 3) + 2 := by omega
            rw [this, pow_add]; ring
          have hdvd : 3 ∣ (2 ^ (2 * m + 3) - 2) := by
            have hmod : 2 ^ (2 * m + 3) % 3 = 2 := by
              clear ih_lt ih_bit hpow1
              induction m with
              | zero => norm_num
              | succ k ihk =>
                  have : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by omega
                  rw [this, pow_add, Nat.mul_mod, ihk]; norm_num
            omega
          obtain ⟨q, hq⟩ := hdvd
          have hpow_ge : 2 ≤ 2 ^ (2 * m + 3) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (2 * m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ (2 * (m + 1) + 3) - 2 = 3 * (q + 2 ^ (2 * m + 3)) := by
            rw [hpow1]
            have : 4 * 2 ^ (2 * m + 3) - 2 = (2 ^ (2 * m + 3) - 2) + 3 * 2 ^ (2 * m + 3) := by omega
            rw [this, hq]; ring
          rw [nat_sub_eq, nat_sub_eq, nat_div_eq, nat_div_eq, hq, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
          have : 2 ^ (2 * m + 4) = 2 ^ (2 * m + 3) * 2 := by rw [pow_succ]
          rw [this]; ring
        have hlt_new : SecpCert.oddMaskRev (2 * (m + 1) + 3) < 2 ^ (2 * (m + 1) + 3) := by
          rw [hstep]
          have h1 : 2 ^ (2 * m + 3) ≤ 2 ^ (2 * m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ (2 * (m + 1) + 3) = 2 ^ (2 * m + 4) + 2 ^ (2 * m + 4) := by
            have : 2 * (m + 1) + 3 = (2 * m + 4) + 1 := by omega
            rw [this, pow_succ]; ring
          omega
        refine ⟨hlt_new, fun k => ?_⟩
        rw [hstep]
        have hdisj : Nat.land (SecpCert.oddMaskRev (2 * m + 3)) (2 ^ (2 * m + 4)) = 0 := by
          apply Nat.eq_of_testBit_eq; intro b
          rw [testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hb : 2 * m + 4 = b
          · subst hb
            have hlt : SecpCert.oddMaskRev (2 * m + 3) < 2 ^ (2 * m + 4) :=
              lt_of_lt_of_le ih_lt (Nat.pow_le_pow_right (by omega) (by omega))
            simp [Nat.testBit_lt_two_pow hlt]
          · simp [hb]
        rw [add_eq_lor_of_land_zero hdisj]
        have hlor : bitZ2 (Nat.lor (SecpCert.oddMaskRev (2 * m + 3)) (2 ^ (2 * m + 4))) k =
            bitZ2 (SecpCert.oddMaskRev (2 * m + 3)) k + bitZ2 (2 ^ (2 * m + 4)) k := by
          refine bitZ2_lor_of_disjoint ?_
          by_cases hk : 2 * m + 4 = k
          · left; subst hk
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ih_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          · right; rw [Nat.testBit_two_pow]; simp [hk]
        rw [hlor, ih_bit k]
        have hpow_tb : bitZ2 (2 ^ (2 * m + 4)) k = if k = 2 * m + 4 then 1 else 0 := by
          have := bitZ2_one_shiftLeft (2 * m + 4) k
          rw [shiftLeft_eq', one_mul] at this
          exact this
        rw [hpow_tb]
        by_cases hk : k = 2 * m + 4
        · subst hk; simp; omega
        · simp only [hk, ↓reduceIte, add_zero]
          have hiff : (0 < k ∧ k < 2 * m + 3 ∧ k % 2 = 0) ↔ (0 < k ∧ k < 2 * (m + 1) + 3 ∧ k % 2 = 0) := by omega
          simp [hiff]
  obtain ⟨hlt, hbit⟩ := hform ((u - 3) / 2)
  have hu_eq : 2 * ((u - 3) / 2) + 3 = u := by omega
  rw [hu_eq] at hlt hbit
  refine ⟨hlt, by rw [hbit 0]; simp, fun r hr => ?_⟩
  rw [hbit ((u - r) % u)]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hmod : (u - r) % u = u - r := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hpos : 0 < u - r := by omega
    have hlt' : u - r < u := by omega
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · have hne : ¬ (u - r) % 2 = 0 := by omega
      simp only [hpos, hlt', hne, and_false, ↓reduceIte]
      symm; rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
    · have hev : (u - r) % 2 = 0 := by omega
      simp only [hpos, hlt', hev, and_self, ↓reduceIte]
      rw [← ZMod.natCast_mod, h1]; rfl

/-- Core invariant of the zero-parity top-down `D`-vector recurrence (`SecpCert.evalOddDLoop`). -/
theorem evalOddDLoop_spec {u Z Dinit lenOdd : ℕ} (hu_odd : u % 2 = 1) (hu3 : 3 ≤ u)
    (hD_lt : Dinit < 2 ^ u) (hD_0 : bitZ2 Dinit 0 = 0) (hLen : lenOdd ≤ 1) :
    let mask := 2 ^ u - 1
    let inv2 := (u + 1) / 2
    ∀ (i hm D zPrev ans : ℕ),
      hm = 2 ^ i % u →
      D < 2 ^ u →
      (∀ k < u, bitZ2 D k = ∑ t ∈ Finset.range (zPrev + 1), bitZ2 Dinit ((k + u - (t * 2 ^ (i + 1)) % u) % u)) →
      zPrev = Z / 2 ^ (i + 1) →
      (∀ b, b ≤ i → bitZ2 ans b = 0) →
      ∀ b, (b ≤ i →
        bitZ2 (SecpCert.evalOddDLoop u mask inv2 Z Dinit lenOdd i hm D zPrev ans) b =
          if b = 0 then 0
          else ((lenOdd : ℕ) : ZMod 2) * ((Z / 2 ^ b : ℕ) : ZMod 2) +
            ∑ t ∈ Finset.Icc 1 (Z / 2 ^ b), bitZ2 Dinit ((u - (t * 2 ^ b) % u) % u)) ∧
        (i < b → bitZ2 (SecpCert.evalOddDLoop u mask inv2 Z Dinit lenOdd i hm D zPrev ans) b = bitZ2 ans b) := by
  intro mask inv2 i
  have hu : 0 < u := by omega
  have hinv2 : (2 * inv2) % u = 1 := by
    have : 2 * inv2 = u + 1 := by dsimp [inv2]; omega
    rw [this, show u + 1 = 1 + u by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  induction i with
  | zero =>
      intro hm D zPrev ans _ _ _ _ hans0 b
      unfold SecpCert.evalOddDLoop
      refine ⟨fun hb => ?_, fun _ => rfl⟩
      have hb0 : b = 0 := by omega
      subst hb0
      simp [hans0 0 (le_refl 0)]
  | succ i ih =>
      intro hm D zPrev ans hhm hD_cur hD_spec hzPrev hans0
      unfold SecpCert.evalOddDLoop
      set iPos := Nat.add i 1
      have hiPos : iPos = i + 1 := rfl
      have hhm_lt : hm < u := by rw [hhm]; exact Nat.mod_lt _ hu
      have hhm_next : Nat.mod (Nat.mul hm inv2) u = 2 ^ i % u := by
        have h1 : (hm * inv2) % u = (2 ^ (i + 1) * inv2) % u := by
          rw [hhm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h2 : 2 ^ (i + 1) * inv2 = 2 ^ i * (2 * inv2) := by rw [pow_succ]; ring
        change (hm * inv2) % u = 2 ^ i % u
        rw [h1, h2, Nat.mul_mod, hinv2, mul_one, Nat.mod_mod]
      have hd_eq : Nat.land (Nat.shiftRight Z iPos) 1 = (Z / 2 ^ (i + 1)) % 2 := by
        rw [land_one_is_mod, shiftRight_eq']
      have hZ_split : Z / 2 ^ (i + 1) = 2 * zPrev + (Z / 2 ^ (i + 1)) % 2 := by
        have hdiv : Z / 2 ^ (i + 2) = (Z / 2 ^ (i + 1)) / 2 := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
        rw [hzPrev, show i + 1 + 1 = i + 2 by omega, hdiv]
        have := Nat.div_add_mod (Z / 2 ^ (i + 1)) 2
        omega
      -- Helper: bit k of D ^^^ rotMod D hm equals sum over t = 0 .. 2*zPrev + 1!
      have hstep_full : ∀ k < u,
          bitZ2 (Nat.xor D (SecpCert.rotMod u mask D hm)) k =
            ∑ t ∈ Finset.range (2 * zPrev + 2), bitZ2 Dinit ((k + u - (t * 2 ^ (i + 1)) % u) % u) := by
        intro k hk
        rw [bitZ2_xor, hD_spec k hk, bitZ2_rotMod hD_cur hhm_lt hk, hD_spec _ (Nat.mod_lt _ hu)]
        have h2 : 2 * zPrev + 2 = 2 * (zPrev + 1) := by ring
        rw [h2, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * (zPrev + 1))) (fun t => t % 2 = 0)]
        congr 1
        · refine Finset.sum_bij (fun t _ => 2 * t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
          · intro t₁ _ t₂ _ h; omega
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
            exact ⟨t / 2, by omega, by omega⟩
          · intro t _
            have hmul : t * 2 ^ (i + 1 + 1) = (2 * t) * 2 ^ (i + 1) := by rw [pow_succ]; ring
            rw [hmul]
        · refine Finset.sum_bij (fun t _ => 2 * t + 1) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
          · intro t₁ _ t₂ _ h; omega
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
            exact ⟨t / 2, by omega, by omega⟩
          · intro t _
            congr 1
            have hmul : (2 * t + 1) * 2 ^ (i + 1) = t * 2 ^ (i + 1 + 1) + 2 ^ (i + 1) := by
              rw [pow_succ]; ring
            rw [hmul]
            set A := (t * 2 ^ (i + 1 + 1)) % u
            set B := 2 ^ (i + 1) % u
            have hA : A < u := Nat.mod_lt _ hu
            have hB : B < u := Nat.mod_lt _ hu
            have hAB : (t * 2 ^ (i + 1 + 1) + 2 ^ (i + 1)) % u = (A + B) % u := Nat.add_mod _ _ u
            rw [hAB, hhm]
            -- Prove ((k + u - B) % u + u - A) % u = (k + u - (A + B) % u) % u!
            have hmod_sub : ∀ x y' : ℕ, x < u → y' < u →
                ((k + u - x) % u + u - y') % u = (k + u - (x + y') % u) % u := by
              intro x y' hx hy'
              by_cases hkx : x ≤ k
              · have h1 : (k + u - x) % u = k - x := by
                  rw [show k + u - x = (k - x) + u by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1]
                by_cases hxy : x + y' < u
                · rw [Nat.mod_eq_of_lt hxy]
                  by_cases hkxy : x + y' ≤ k
                  · rw [show k - x + u - y' = (k - (x + y')) + u by omega,
                        show k + u - (x + y') = (k - (x + y')) + u by omega]
                  · rw [show k - x + u - y' = k + u - (x + y') by omega]
                · have hxy_mod : (x + y') % u = x + y' - u := by
                    have hrew : x + y' = (x + y' - u) + u := by omega
                    conv_lhs => rw [hrew]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hxy_mod]
                  have hlt_ku : k - x + u - y' < u := by omega
                  have hsame : k - x + u - y' = k + u - (x + y' - u) - u := by omega
                  rw [show k + u - (x + y' - u) = (k - x + u - y') + u by omega, Nat.add_mod_right]
              · have h1 : (k + u - x) % u = k + u - x := Nat.mod_eq_of_lt (by omega)
                rw [h1]
                by_cases hxy : x + y' < u
                · rw [Nat.mod_eq_of_lt hxy]
                  rw [show k + u - x + u - y' = (k + u - (x + y')) + u by omega, Nat.add_mod_right]
                · have hxy_mod : (x + y') % u = x + y' - u := by
                    have hrew : x + y' = (x + y' - u) + u := by omega
                    conv_lhs => rw [hrew]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hxy_mod]
                  by_cases hle2 : x + y' - u ≤ k
                  · rw [show k + u - x + u - y' = (k - (x + y' - u)) + u by omega,
                        show k + u - (x + y' - u) = (k - (x + y' - u)) + u by omega]
                  · rw [show k + u - x + u - y' = k + u - (x + y' - u) by omega]
            rw [add_comm A B]
            exact hmod_sub B A hB hA
      have hrot_lt : SecpCert.rotMod u mask D hm < 2 ^ u := rotMod_lt hu hD_cur hhm_lt
      -- Split on d = (Z / 2^(i+1)) % 2!
      rcases Nat.mod_two_eq_zero_or_one (Z / 2 ^ (i + 1)) with hd0 | hd1
      · have hbd : Nat.beq (Nat.land (Nat.shiftRight Z iPos) 1) 1 = false := by rw [hd_eq, hd0]; rfl
        simp only [hbd, Bool.cond_false]
        have hZ_even : Z / 2 ^ (i + 1) = 2 * zPrev := by omega
        by_cases hz0 : zPrev = 0
        · have hbz : Nat.beq zPrev 0 = true := by rw [hz0]; rfl
          simp only [hbz, Bool.cond_true]
          have hZ0 : Z / 2 ^ (i + 1) = 0 := by omega
          have hih := ih (Nat.mod (Nat.mul hm inv2) u) Dinit 0 ans hhm_next hD_lt
            (fun k hk => by simp [Nat.mod_eq_of_lt hk]) hZ0.symm (fun b hb => hans0 b (by omega))
          intro b
          constructor
          · intro hb
            by_cases hbi : b ≤ i
            · exact (hih b).1 hbi
            · have hbe : b = i + 1 := by omega
              subst hbe
              rw [(hih (i + 1)).2 (by omega), hans0 (i + 1) (le_refl _), hZ0]
              simp
          · intro hb; exact (hih b).2 (by omega)
        · have hbz : Nat.beq zPrev 0 = false := nat_beq_false hz0
          simp only [hbz, Bool.cond_false]
          set ex := Nat.mod (Nat.mul (Nat.add (Nat.shiftLeft zPrev 1) 1) hm) u
          have hex_lt : ex < u := Nat.mod_lt _ hu
          have hex_eq : ex = ((2 * zPrev + 1) * 2 ^ (i + 1)) % u := by
            dsimp only [ex]
            rw [nat_mod_eq, nat_mul_eq, nat_add_eq, shiftLeft_eq', pow_one, mul_comm zPrev 2,
                hhm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          set Dnew := Nat.xor (Nat.xor D (SecpCert.rotMod u mask D hm)) (SecpCert.rotMod u mask Dinit ex)
          have hDnew_lt : Dnew < 2 ^ u := by
            refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
            rw [bitZ2_xor, bitZ2_xor,
                bitZ2_eq_zero_of_lt (lt_of_lt_of_le hD_cur (Nat.pow_le_pow_right (by omega) hk)),
                bitZ2_eq_zero_of_lt (lt_of_lt_of_le hrot_lt (Nat.pow_le_pow_right (by omega) hk)),
                bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotMod_lt hu hD_lt hex_lt) (Nat.pow_le_pow_right (by omega) hk))]
            simp
          have hDnew_spec : ∀ k < u, bitZ2 Dnew k =
              ∑ t ∈ Finset.range (2 * zPrev + 1), bitZ2 Dinit ((k + u - (t * 2 ^ (i + 1)) % u) % u) := by
            intro k hk
            rw [bitZ2_xor, hstep_full k hk, bitZ2_rotMod hD_lt hex_lt hk, hex_eq,
                show 2 * zPrev + 2 = (2 * zPrev + 1) + 1 by omega, Finset.sum_range_succ,
                add_assoc, z2_add_self, add_zero]
          set zNew := Nat.shiftLeft zPrev 1
          have hzNew : zNew = Z / 2 ^ (i + 1) := by dsimp only [zNew]; rw [shiftLeft_eq', hZ_even]; ring
          set bitI := Nat.land Dnew 1
          set ans' := Nat.lor ans (Nat.shiftLeft bitI iPos)
          have hbitI_lt2 : bitI < 2 := by
            dsimp only [bitI]; rw [land_one_is_mod]; exact Nat.mod_lt _ (by omega)
          have hans'_bit : ∀ b, bitZ2 ans' b = if b = i + 1 then bitZ2 Dnew 0 else bitZ2 ans b := by
            intro b
            have hdisj : ans.testBit b = false ∨ (Nat.shiftLeft bitI iPos).testBit b = false := by
              by_cases hbi : b = i + 1
              · left
                have := hans0 b (by omega)
                cases h : ans.testBit b
                · rfl
                · simp [bitZ2, h] at this
              · right
                rw [testBit_shiftLeft']
                by_cases hge : iPos ≤ b
                · simp only [hge, decide_true, Bool.true_and]
                  have hlt_pow : bitI < 2 ^ (b - iPos) :=
                    calc bitI < 2 ^ 1 := hbitI_lt2
                      _ ≤ 2 ^ (b - iPos) := Nat.pow_le_pow_right (by norm_num) (by omega)
                  exact Nat.testBit_lt_two_pow hlt_pow
                · simp [hge]
            rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft]
            by_cases hbi : b = i + 1
            · subst hbi
              simp only [hiPos, le_refl, ↓reduceIte, Nat.sub_self, hans0 (i + 1) (le_refl _), zero_add]
              rw [bitZ2_land]
              have h1 : bitZ2 1 0 = 1 := by decide
              rw [h1, mul_one]
            · simp only [hbi, ↓reduceIte]
              by_cases hge : iPos ≤ b
              · simp only [hge, ↓reduceIte]
                have hlt : bitI < 2 ^ (b - iPos) :=
                  calc bitI < 2 ^ 1 := hbitI_lt2
                    _ ≤ 2 ^ (b - iPos) := Nat.pow_le_pow_right (by norm_num) (by omega)
                rw [bitZ2_eq_zero_of_lt hlt, add_zero]
              · simp [hge]
          have hz2 : zNew = 2 * zPrev := by
            dsimp only [zNew]; rw [shiftLeft_eq', pow_one, mul_comm]
          have hih := ih (Nat.mod (Nat.mul hm inv2) u) Dnew zNew ans' hhm_next hDnew_lt
            (by rw [hz2]; exact hDnew_spec) hzNew
            (fun b hb => by
              rw [hans'_bit b]
              have hne : b ≠ i + 1 := by omega
              simp only [hne, ↓reduceIte]
              exact hans0 b (by omega))
          intro b
          constructor
          · intro hb
            by_cases hbi : b ≤ i
            · exact (hih b).1 hbi
            · have hbe : b = i + 1 := by omega
              subst hbe
              rw [(hih (i + 1)).2 (by omega), hans'_bit (i + 1)]
              simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hDnew_spec 0 hu]
              have hZ_cast : ((Z / 2 ^ (i + 1) : ℕ) : ZMod 2) = 0 := by
                rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hd0
              rw [hZ_cast, mul_zero, zero_add, hZ_even]
              have hsplit0 : Finset.range (2 * zPrev + 1) = insert 0 (Finset.Icc 1 (2 * zPrev)) := by
                ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              rw [hsplit0, Finset.sum_insert (by simp)]
              simp only [zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, hD_0, zero_add, zero_add]
          · intro hb
            rw [(hih b).2 (by omega), hans'_bit b]
            have hne : b ≠ i + 1 := by omega
            simp [hne]
      · have hbd : Nat.beq (Nat.land (Nat.shiftRight Z iPos) 1) 1 = true := by rw [hd_eq, hd1]; rfl
        simp only [hbd, Bool.cond_true]
        have hZ_odd : Z / 2 ^ (i + 1) = 2 * zPrev + 1 := by omega
        set Dnew := Nat.xor D (SecpCert.rotMod u mask D hm)
        have hDnew_lt : Dnew < 2 ^ u := by
          refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
          rw [bitZ2_xor,
              bitZ2_eq_zero_of_lt (lt_of_lt_of_le hD_cur (Nat.pow_le_pow_right (by omega) hk)),
              bitZ2_eq_zero_of_lt (lt_of_lt_of_le hrot_lt (Nat.pow_le_pow_right (by omega) hk)), add_zero]
        set zNew := Nat.lor (Nat.shiftLeft zPrev 1) 1
        have hzNew : zNew = 2 * zPrev + 1 := by
          have hdisj : Nat.land (Nat.shiftLeft zPrev 1) 1 = 0 := by
            rw [land_one_is_mod, shiftLeft_eq']; omega
          dsimp only [zNew]
          rw [← add_eq_lor_of_land_zero hdisj, shiftLeft_eq']; ring
        have hzNew_eq : zNew = Z / 2 ^ (i + 1) := by rw [hzNew, hZ_odd]
        set bitI := Nat.xor (Nat.land Dnew 1) lenOdd
        have hbitI_lt2 : bitI < 2 := by
          change bitI < 2 ^ 1
          refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
          rw [bitZ2_xor, bitZ2_land]
          have h1 : bitZ2 1 k = 0 := bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk))
          have h2 : bitZ2 lenOdd k = 0 := bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by omega : lenOdd < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk))
          simp [h1, h2]
        set ans' := Nat.lor ans (Nat.shiftLeft bitI iPos)
        have hans'_bit : ∀ b, bitZ2 ans' b =
            if b = i + 1 then bitZ2 Dnew 0 + ((lenOdd : ℕ) : ZMod 2) else bitZ2 ans b := by
          intro b
          have hdisj : ans.testBit b = false ∨ (Nat.shiftLeft bitI iPos).testBit b = false := by
            by_cases hbi : b = i + 1
            · left
              have := hans0 b (by omega)
              cases h : ans.testBit b
              · rfl
              · simp [bitZ2, h] at this
            · right
              rw [testBit_shiftLeft']
              by_cases hge : iPos ≤ b
              · simp only [hge, decide_true, Bool.true_and]
                have hlt_pow : bitI < 2 ^ (b - iPos) :=
                  calc bitI < 2 ^ 1 := hbitI_lt2
                    _ ≤ 2 ^ (b - iPos) := Nat.pow_le_pow_right (by norm_num) (by omega)
                exact Nat.testBit_lt_two_pow hlt_pow
              · simp [hge]
          rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft]
          by_cases hbi : b = i + 1
          · subst hbi
            simp only [hiPos, le_refl, ↓reduceIte, Nat.sub_self, hans0 (i + 1) (le_refl _), zero_add]
            rw [bitZ2_xor, bitZ2_land, ← natCast_z2_eq_bit0 lenOdd]
            have h1 : bitZ2 1 0 = 1 := by decide
            rw [h1, mul_one]
          · simp only [hbi, ↓reduceIte]
            by_cases hge : iPos ≤ b
            · simp only [hge, ↓reduceIte]
              have hlt : bitI < 2 ^ (b - iPos) :=
                calc bitI < 2 ^ 1 := hbitI_lt2
                  _ ≤ 2 ^ (b - iPos) := Nat.pow_le_pow_right (by norm_num) (by omega)
              rw [bitZ2_eq_zero_of_lt hlt, add_zero]
            · simp [hge]
        have hih := ih (Nat.mod (Nat.mul hm inv2) u) Dnew zNew ans' hhm_next hDnew_lt
          (by simpa [hzNew] using hstep_full) hzNew_eq
          (fun b hb => by
            rw [hans'_bit b]
            have hne : b ≠ i + 1 := by omega
            simp only [hne, ↓reduceIte]
            exact hans0 b (by omega))
        intro b
        constructor
        · intro hb
          by_cases hbi : b ≤ i
          · exact (hih b).1 hbi
          · have hbe : b = i + 1 := by omega
            subst hbe
            rw [(hih (i + 1)).2 (by omega), hans'_bit (i + 1)]
            simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hstep_full 0 hu]
            have hZ_cast : ((Z / 2 ^ (i + 1) : ℕ) : ZMod 2) = 1 := by
              rw [← ZMod.natCast_mod, hd1]; rfl
            rw [hZ_cast, mul_one, hZ_odd, add_comm]
            congr 1
            have hsplit0 : Finset.range (2 * zPrev + 2) = insert 0 (Finset.Icc 1 (2 * zPrev + 1)) := by
              ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsplit0, Finset.sum_insert (by simp)]
            simp only [zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, hD_0, zero_add]
        · intro hb
          rw [(hih b).2 (by omega), hans'_bit b]
          have hne : b ≠ i + 1 := by omega
          simp [hne]

/-- **Exact Soundness of `SecpCert.evalOddD`:** For ANY odd `u ≥ 1`, `nBits ≥ 1`, `Z < 2^nBits`,
`Dinit < 2^u` with `bitZ2 Dinit 0 = 0`, `lenOdd ≤ 1`, and ANY bit `1 ≤ b < nBits`:
`bitZ2 (evalOddD u Z Dinit nBits lenOdd) b = lenOdd * (Z / 2^b) + ∑_{t=1}^{Z/2^b} Dinit[(u - (t * 2^b) % u) % u]`. -/
theorem evalOddD_sound {u Z Dinit nBits lenOdd : ℕ} (hu_odd : u % 2 = 1) (hn : 1 ≤ nBits)
    (hZ : Z < 2 ^ nBits) (hD_lt : Dinit < 2 ^ u) (hD_0 : bitZ2 Dinit 0 = 0) (hLen : lenOdd ≤ 1) :
    (bitZ2 (SecpCert.evalOddD u Z Dinit nBits lenOdd) 0 = 0) ∧
    (∀ b, nBits ≤ b → bitZ2 (SecpCert.evalOddD u Z Dinit nBits lenOdd) b = 0) ∧
    (∀ b, 1 ≤ b → b < nBits →
      bitZ2 (SecpCert.evalOddD u Z Dinit nBits lenOdd) b =
        ((lenOdd : ℕ) : ZMod 2) * ((Z / 2 ^ b : ℕ) : ZMod 2) +
          ∑ t ∈ Finset.Icc 1 (Z / 2 ^ b), bitZ2 Dinit ((u - (t * 2 ^ b) % u) % u)) := by
  unfold SecpCert.evalOddD
  by_cases hu1 : u = 1
  · subst hu1
    simp only [Nat.beq_refl, Bool.cond_true]
    have hD0_sum : ∀ b, ∑ t ∈ Finset.Icc 1 (Z / 2 ^ b), bitZ2 Dinit ((1 - (t * 2 ^ b) % 1) % 1) = 0 := by
      intro b; refine Finset.sum_eq_zero fun t _ => by simp only [Nat.mod_one, Nat.sub_zero, hD_0]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hLen with rfl | rfl
    · simp only [nat_beq_false (by omega : 0 ≠ 1), Bool.cond_false]
      exact ⟨by simp, fun _ _ => by simp, fun b _ _ => by simp [hD0_sum]⟩
    · simp only [Nat.beq_refl, Bool.cond_true]
      have hmask : Nat.sub (Nat.shiftLeft 1 nBits) 1 = 2 ^ nBits - 1 := by rw [shiftLeft_eq', one_mul]; rfl
      rw [hmask]
      refine ⟨?_, fun b hb => ?_, fun b hb1 hbn => ?_⟩
      · rw [bitZ2_land, bitZ2_xor, bitZ2_two_pow_sub_one]
        have h1 : bitZ2 1 0 = 1 := by decide
        have h0 : 0 < nBits := by omega
        simp [h0, h1]
      · rw [bitZ2_land, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hZ (Nat.pow_le_pow_right (by omega) hb)), zero_mul]
      · rw [bitZ2_land, bitZ2_xor, bitZ2_two_pow_sub_one]
        have h1 : bitZ2 1 b = 0 := bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hb1))
        simp only [hbn, ↓reduceIte, h1, add_zero, mul_one, hD0_sum, Nat.cast_one, one_mul]
        exact bitZ2_eq_div Z b
  · have hu3 : 3 ≤ u := by omega
    have hbu : Nat.beq u 1 = false := nat_beq_false hu1
    simp only [hbu, Bool.cond_false]
    have hmask : Nat.sub (Nat.shiftLeft 1 u) 1 = 2 ^ u - 1 := by rw [shiftLeft_eq', one_mul]; rfl
    have hinv : Nat.shiftRight (Nat.add u 1) 1 = (u + 1) / 2 := by rw [shiftRight_eq']; rfl
    have hhm0 : Nat.mod (Nat.shiftLeft 1 (Nat.sub nBits 1)) u = 2 ^ (nBits - 1) % u := by
      rw [shiftLeft_eq', one_mul]; rfl
    have hz0 : (0 : ℕ) = Z / 2 ^ (nBits - 1 + 1) := by
      rw [show nBits - 1 + 1 = nBits by omega, Nat.div_eq_of_lt hZ]
    have hspec := evalOddDLoop_spec hu_odd hu3 hD_lt hD_0 hLen (nBits - 1)
      (Nat.mod (Nat.shiftLeft 1 (Nat.sub nBits 1)) u) Dinit 0 0 hhm0 hD_lt
      (fun k hk => by simp [Nat.mod_eq_of_lt hk]) hz0 (fun _ _ => by simp)
    rw [hmask, hinv]
    refine ⟨?_, fun b hb => ?_, fun b hb1 hbn => ?_⟩
    · have h0 := (hspec 0).1 (Nat.zero_le _)
      simpa using h0
    · have hhi := (hspec b).2 (by omega)
      simpa using hhi
    · have hmid := (hspec b).1 (by omega)
      have hb0 : b ≠ 0 := by omega
      simpa [hb0] using hmid

end Section2SharedEngine

end Proofs

end ModMulMC
