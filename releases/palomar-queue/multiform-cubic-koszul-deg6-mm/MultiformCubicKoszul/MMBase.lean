module

public import MultiformCubicKoszul.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

/-!
# Linear-Algebra Infrastructure & Pointwise-Sharp Polarized `MM_n` Extraction

Self-contained pure-Mathlib4 foundation extracted for `MultiformCubicKoszul`:
1. `𝔽₂` arithmetic, Boolean circuit wire identities, discrete derivatives, and degree-quotient
   filtration helpers.
2. Arbitrary-field Rank-Nullity split (`polarized_rank_nullity_split`), pointwise-sharp
   rectangular compression (`rect_row_filtration_sharp`), and pointwise-sharp square polarized
   extraction `c = n - ⌊√h⌋` (`polarized_sharp_square_extraction`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ### Row-Major Matrix Flattening & Matrix-Pair Packing -/

/-- Row-major flattening index equivalence `Fin p × Fin q ≃ Fin (p * q)`. -/
def matRectIdxEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) := finProdFinEquiv

/-- Row-major flat index `(i, j) ↦ i * q + j`. -/
def matRectIdx {p q : ℕ} (i : Fin p) (j : Fin q) : Fin (p * q) := matRectIdxEquiv p q (i, j)

/-- Row-major flat index for square `n × n` matrices. -/
def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) := matRectIdx i j

/-- Linear equivalence flattening `Matrix (Fin p) (Fin q) K` to `Fin (p * q) → K` over any field `K`. -/
def matRectFlattenEquivK (K : Type*) [Field K] (p q : ℕ) :
    Matrix (Fin p) (Fin q) K ≃ₗ[K] (Fin (p * q) → K) where
  toFun A idx := let ij := (matRectIdxEquiv p q).symm idx; A ij.1 ij.2
  invFun v i j := v (matRectIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; simp [matRectIdx]
  right_inv v := by funext idx; simp [matRectIdx]

/-- Linear equivalence packing a rectangular matrix pair `(A, B)` over `𝔽₂` into a bit vector. -/
def packMatRectPair (p k q : ℕ) :
    (Matrix (Fin p) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin q) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (p * k + k * q) → ZMod 2) where
  toFun AB idx :=
    if h : idx.1 < p * k then
      matRectFlattenEquivK (ZMod 2) p k AB.1 ⟨idx.1, h⟩
    else
      matRectFlattenEquivK (ZMod 2) k q AB.2 ⟨idx.1 - p * k, by omega⟩
  invFun z :=
    ((matRectFlattenEquivK (ZMod 2) p k).symm (fun i => z (Fin.castAdd (k * q) i)),
     (matRectFlattenEquivK (ZMod 2) k q).symm (fun j => z (Fin.natAdd (p * k) j)))
  map_add' _ _ := by funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  map_smul' _ _ := by funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  left_inv AB := by
    apply Prod.ext
    · ext i j
      have hlt : (Fin.castAdd (k * q) (matRectIdx i j)).1 < p * k := (matRectIdx i j).isLt
      change (if h : (Fin.castAdd (k * q) (matRectIdx i j)).1 < p * k then
        matRectFlattenEquivK (ZMod 2) p k AB.1 ⟨(Fin.castAdd (k * q) (matRectIdx i j)).1, h⟩
        else _) = AB.1 i j
      simp only [hlt, ↓reduceDIte]
      change AB.1 ((matRectIdxEquiv p k).symm (matRectIdxEquiv p k (i, j))).1
          ((matRectIdxEquiv p k).symm (matRectIdxEquiv p k (i, j))).2 = AB.1 i j
      simp
    · ext i j
      have hge : ¬ (p * k + (matRectIdx i j).1 < p * k) := by omega
      change (if h : (Fin.natAdd (p * k) (matRectIdx i j)).1 < p * k then _ else
        matRectFlattenEquivK (ZMod 2) k q AB.2
          ⟨(Fin.natAdd (p * k) (matRectIdx i j)).1 - p * k, by omega⟩) = AB.2 i j
      simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      change AB.2 ((matRectIdxEquiv k q).symm (matRectIdxEquiv k q (i, j))).1
          ((matRectIdxEquiv k q).symm (matRectIdxEquiv k q (i, j))).2 = AB.2 i j
      simp
  right_inv z := by
    funext idx
    by_cases h : idx.1 < p * k
    · simp only [h, ↓reduceDIte]
      have h1 := congrFun ((matRectFlattenEquivK (ZMod 2) p k).apply_symm_apply
        (fun i => z (Fin.castAdd (k * q) i))) ⟨idx.1, h⟩
      rw [h1]; exact congrArg z (Fin.ext rfl)
    · simp only [h, ↓reduceDIte]
      have h1 := congrFun ((matRectFlattenEquivK (ZMod 2) k q).apply_symm_apply
        (fun j => z (Fin.natAdd (p * k) j))) ⟨idx.1 - p * k, by omega⟩
      rw [h1]; exact congrArg z (Fin.ext (by simp; omega))

/-- Linear equivalence packing a square `n × n` matrix pair `(A, B)` over `𝔽₂`. -/
def packMatPair (n : ℕ) :
    (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (n * n + n * n) → ZMod 2) :=
  packMatRectPair n n n


/-! ## Section 1: Unified Linear Algebra, Boolean Circuits, Degree Filtration, & `MM` Tensor Rank -/

section CoreInfra

/-- Sign character `(-1)^x ∈ {+1, -1} ⊂ ℤ` on `𝔽₂ = ZMod 2`. -/
def z2Sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

/-- Integer Walsh sum `∑ x, (-1)^{f x}` of a Boolean function `f : E → ZMod 2`. -/
def walshZ2 {E : Type*} [Fintype E] (f : E → ZMod 2) : ℤ :=
  ∑ x : E, z2Sign (f x)

/-- Global cubic-or-higher wire span dimension modulo degree `≤ 2`. -/
noncomputable abbrev cubicSpanDim {N m : ℕ} (P : MCProgram N m) : ℕ := degQuotDim P 2

lemma matRectIdx_val {p q : ℕ} (i : Fin p) (j : Fin q) : (matRectIdx i j).1 = i.1 * q + j.1 := by
  simp [matRectIdx, matRectIdxEquiv, finProdFinEquiv]; ring

lemma matRectFlattenEquivK_apply {K : Type*} [Field K] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) K) (i : Fin p) (j : Fin q) :
    matRectFlattenEquivK K p q A (matRectIdx i j) = A i j := by
  change A ((matRectIdxEquiv p q).symm (matRectIdxEquiv p q (i, j))).1
      ((matRectIdxEquiv p q).symm (matRectIdxEquiv p q (i, j))).2 = A i j
  simp

lemma matRectFlattenEquivK_symm_apply {K : Type*} [Field K] {p q : ℕ}
    (v : Fin (p * q) → K) (i : Fin p) (j : Fin q) :
    (matRectFlattenEquivK K p q).symm v i j = v (matRectIdx i j) := rfl

lemma finrank_matrix_fin (K : Type*) [Field K] (p q : ℕ) :
    finrank K (Matrix (Fin p) (Fin q) K) = p * q := by
  rw [(matRectFlattenEquivK K p q).finrank_eq, Module.finrank_fin_fun]

/-- Coordinate linear equivalence `E ≃ₗ[K] (Fin m → K)` whenever `finrank K E = m`. -/
noncomputable def finEquivOfFinrankEq {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {m : ℕ} (hm : finrank K E = m) :
    E ≃ₗ[K] (Fin m → K) :=
  let b := Module.finBasis K E
  let e : Fin (finrank K E) ≃ Fin m := finCongr hm
  { toFun := fun x i => b.equivFun x (e.symm i)
    invFun := fun f => b.equivFun.symm (fun j => f (e j))
    map_add' := fun x y => by funext i; simp [map_add]
    map_smul' := fun c x => by funext i; simp [map_smul]
    left_inv := fun x => by
      dsimp only
      have h : (fun j => b.equivFun x (e.symm (e j))) = b.equivFun x := by funext j; simp
      rw [h, b.equivFun.symm_apply_apply]
    right_inv := fun f => by
      funext i
      have h := congrFun (b.equivFun.apply_symm_apply (fun j => f (e j))) (e.symm i)
      simpa using h }

lemma mmRectTensorRank_le_of_decomp {K : Type*} [Field K] {p k q R : ℕ}
    (d : MMRectBilinearDecomp K p k q R) : mmRectTensorRank K p k q ≤ R := by
  classical exact Nat.find_min' _ ⟨d⟩

/-! ### 1.1 `𝔽₂` Arithmetic, Walsh Signs, & Multiplicative-Complexity Circuit Model -/


lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl
lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by fin_cases x <;> fin_cases y <;> rfl
lemma boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by fin_cases z <;> rfl
lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by cases b <;> rfl
lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> rfl
lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> rfl

lemma z2Sign_zero : z2Sign 0 = 1 := rfl
lemma z2Sign_one : z2Sign 1 = -1 := rfl
lemma z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  fin_cases a <;> fin_cases b <;> rfl
lemma z2Sign_sq (a : ZMod 2) : z2Sign a * z2Sign a = 1 := by
  fin_cases a <;> rfl

lemma sum_z2Sign_linear_eq_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (L : E →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) :
    ∑ x : E, z2Sign (L x) = 0 := by
  have hex : ∃ v : E, L v = 1 := by
    by_contra h; push Not at h
    apply hL; ext x
    rcases zmod2_eq_zero_or_one (L x) with hx | hx
    · exact hx
    · exact absurd hx (h x)
  obtain ⟨v, hv⟩ := hex
  have hshift : ∑ x : E, z2Sign (L x) = -(∑ x : E, z2Sign (L x)) := by
    calc ∑ x : E, z2Sign (L x)
        = ∑ x : E, z2Sign (L (x + v)) :=
            (Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)).symm
      _ = ∑ x : E, (-1 : ℤ) * z2Sign (L x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_add, hv, z2Sign_add, z2Sign_one]; ring
      _ = -(∑ x : E, z2Sign (L x)) := by rw [← Finset.mul_sum]; ring
  omega

lemma foldl_xor_eq_sum {k : ℕ} (g : Fin k → Bool) :
    ∀ (l : List (Fin k)) (init : Bool),
      boolToZ2 (l.foldl (fun acc r => xor acc (g r)) init) =
        boolToZ2 init + (l.map fun r => boolToZ2 (g r)).sum := by
  intro l; induction l with
  | nil => intro init; simp
  | cons a t ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

lemma boolToZ2_f2MM_packMatPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    boolToZ2 (f2MM n (fun k => z2ToBool (packMatPair n (A, B) k)) (matIdx i j)) = (A * B) i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold f2MM f2MMRect
  simp only [hn, ↓reduceDIte]
  have hval : (matIdx i j).1 = i.1 * n + j.1 := matRectIdx_val i j
  have hdiv : (matIdx i j).1 / n = i.1 := by
    rw [hval, mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (matIdx i j).1 % n = j.1 := by
    rw [hval, mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [foldl_xor_eq_sum]
  have hf0 : boolToZ2 false = 0 := rfl
  rw [hf0, zero_add, ← Fin.sum_univ_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [boolToZ2_and, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
  congr 1
  · have hidx : (⟨(matIdx i j).1 / n * n + r.1, by
        rw [hdiv]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i.1 * n))
          (Nat.succ_mul i.1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt))⟩ : Fin (n * n)) =
        matRectIdx i r := Fin.ext (by simp [hdiv, matRectIdx_val])
    have hlt : (Fin.castAdd (n * n) (matRectIdx i r)).1 < n * n := (matRectIdx i r).isLt
    change packMatPair n (A, B) (Fin.castAdd (n * n) _) = A i r
    rw [hidx]
    change (if h : (Fin.castAdd (n * n) (matRectIdx i r)).1 < n * n then
      matRectFlattenEquivK (ZMod 2) n n A ⟨(Fin.castAdd (n * n) (matRectIdx i r)).1, h⟩ else _) = A i r
    simp only [hlt, ↓reduceDIte]
    exact matRectFlattenEquivK_apply A i r
  · have hidx : (⟨r.1 * n + (matIdx i j).1 % n, by
        rw [hmod]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (r.1 * n))
          (Nat.succ_mul r.1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt r.isLt))⟩ : Fin (n * n)) =
        matRectIdx r j := Fin.ext (by simp [hmod, matRectIdx_val])
    have hge : ¬ (n * n + (matRectIdx r j).1 < n * n) := by omega
    change packMatPair n (A, B) (Fin.natAdd (n * n) _) = B r j
    rw [hidx]
    change (if h : (Fin.natAdd (n * n) (matRectIdx r j)).1 < n * n then _ else
      matRectFlattenEquivK (ZMod 2) n n B ⟨(Fin.natAdd (n * n) (matRectIdx r j)).1 - n * n, by omega⟩) = B r j
    simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    exact matRectFlattenEquivK_apply B r j

lemma mcProgram_allWires_castSucc {N : ℕ} :
    ∀ {g : ℕ} (P : MCProgram N g) (line : MCGate N g) (x : Fin N → Bool) (i : Fin (N + g)),
      (MCProgram.gate P line).allWires x i.castSucc = P.allWires x i := by
  intro g P line x i
  simp [MCProgram.allWires]

lemma mcProgram_wireZ2_castSucc {N g : ℕ} (P : MCProgram N g) (line : MCGate N g)
    (i : Fin (N + g)) (x : Fin N → ZMod 2) :
    (MCProgram.gate P line).wireZ2 i.castSucc x = P.wireZ2 i x := by
  simp [MCProgram.wireZ2, MCProgram.allWires]

lemma mcProgram_wireZ2_last {N g : ℕ} (P : MCProgram N g) (line : MCGate N g)
    (x : Fin N → ZMod 2) :
    (MCProgram.gate P line).wireZ2 (Fin.last (N + g)) x =
      (boolToZ2 line.lhs.const + ∑ j : Fin (N + g), boolToZ2 (line.lhs.mask j) * P.wireZ2 j x) *
      (boolToZ2 line.rhs.const + ∑ j : Fin (N + g), boolToZ2 (line.rhs.mask j) * P.wireZ2 j x) := by
  unfold MCProgram.wireZ2
  change boolToZ2 (Fin.snoc (α := fun _ => Bool)
    (P.allWires (fun j => z2ToBool (x j)))
    (line.lhs.eval (P.allWires (fun j => z2ToBool (x j))) &&
      line.rhs.eval (P.allWires (fun j => z2ToBool (x j))))
    (Fin.last (N + g))) = _
  rw [Fin.snoc_last, boolToZ2_and]
  simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2]

lemma mcProgram_input_wire_eq {N : ℕ} :
    ∀ {m : ℕ} (P : MCProgram N m) (i : Fin N) (x : Fin N → ZMod 2),
      P.wireZ2 ⟨i.1, by omega⟩ x = x i
  | 0, .empty, i, x => by simp [MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool]
  | m' + 1, .gate prev line, i, x => by
      have hcast : (⟨i.1, by omega⟩ : Fin (N + (m' + 1))) = (⟨i.1, by omega⟩ : Fin (N + m')).castSucc :=
        Fin.ext rfl
      rw [hcast, mcProgram_wireZ2_castSucc]
      exact mcProgram_input_wire_eq prev i x

lemma mcProgram_gate_wire_eq_mul {N : ℕ} :
    ∀ {m : ℕ} (P : MCProgram N m) (g : ℕ) (hg : g < m),
      ∃ (L₁ L₂ : MCAffine (N + g)),
        ∀ x : Fin N → ZMod 2,
          P.wireZ2 ⟨N + g, by omega⟩ x =
            (boolToZ2 L₁.const +
              ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
            (boolToZ2 L₂.const +
              ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
  | 0, .empty, _, hg => absurd hg (Nat.not_lt_zero _)
  | m' + 1, .gate prev line, g, hg => by
      by_cases hgm : g = m'
      · subst hgm
        refine ⟨line.lhs, line.rhs, fun x => ?_⟩
        have hlast : (⟨N + g, by omega⟩ : Fin (N + (g + 1))) = Fin.last (N + g) := Fin.ext (by simp)
        rw [hlast, mcProgram_wireZ2_last]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨j.1, by omega⟩ : Fin (N + (g + 1))) = j.castSucc := Fin.ext rfl
          rw [hj, mcProgram_wireZ2_castSucc]
        · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨j.1, by omega⟩ : Fin (N + (g + 1))) = j.castSucc := Fin.ext rfl
          rw [hj, mcProgram_wireZ2_castSucc]
      · obtain ⟨L₁, L₂, hprev⟩ := mcProgram_gate_wire_eq_mul prev g (by omega)
        refine ⟨L₁, L₂, fun x => ?_⟩
        have h1 : (⟨N + g, by omega⟩ : Fin (N + (m' + 1))) = (⟨N + g, by omega⟩ : Fin (N + m')).castSucc :=
          Fin.ext rfl
        rw [h1, mcProgram_wireZ2_castSucc, hprev x]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨j.1, by omega⟩ : Fin (N + (m' + 1))) = (⟨j.1, by omega⟩ : Fin (N + m')).castSucc :=
            Fin.ext rfl
          rw [hj, mcProgram_wireZ2_castSucc]
        · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨j.1, by omega⟩ : Fin (N + (m' + 1))) = (⟨j.1, by omega⟩ : Fin (N + m')).castSucc :=
            Fin.ext rfl
          rw [hj, mcProgram_wireZ2_castSucc]

/-! ### 1.2 Discrete Boolean Derivatives, Algebraic Degree `IsDegLe`, Polar Form, & Quotient Dimension -/

def coordLin {N : ℕ} (i : Fin N) : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma polarForm_add_fn {E : Type*} [AddCommGroup E] (f g : E → ZMod 2) (x y : E) :
    polarForm (f + g) x y = polarForm f x y + polarForm g x y := by
  simp only [polarForm, Pi.add_apply]; ring

lemma polarForm_smul_fn {E : Type*} [AddCommGroup E] (c : ZMod 2) (f : E → ZMod 2) (x y : E) :
    polarForm (fun z => c * f z) x y = c * polarForm f x y := by
  simp only [polarForm]; ring

lemma polarForm_const {E : Type*} [AddCommGroup E] (c : ZMod 2) (x y : E) :
    polarForm (fun _ : E => c) x y = 0 := by
  simp only [polarForm]
  calc c + c + c + c = (c + c) + (c + c) := by ring
    _ = 0 := by simp [zmod2_add_self]

lemma polarForm_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (x y : E) : polarForm L x y = 0 := by
  simp only [polarForm, map_add, map_zero, add_zero]
  calc L x + L y + L x + L y = (L x + L x) + (L y + L y) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_sum_fn {E ι : Type*} [AddCommGroup E] (s : Finset ι)
    (F : ι → E → ZMod 2) (x y : E) :
    polarForm (fun z => ∑ i ∈ s, F i z) x y = ∑ i ∈ s, polarForm (F i) x y := by
  simp only [polarForm, Finset.sum_add_distrib]

lemma polarForm_symm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) :
    polarForm f x y = polarForm f y x := by
  simp only [polarForm, add_comm x y]; ring

lemma polarForm_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (x : E) : polarForm f x x = 0 := by
  have hxx : x + x = 0 := by
    have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, zero_smul, one_smul] at h; exact h.symm
  simp only [polarForm, hxx]
  calc f 0 + f x + f x + f 0 = (f 0 + f 0) + (f x + f x) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_zero_left {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (y : E) :
    polarForm f 0 y = 0 := by
  simp only [polarForm, zero_add]
  calc f y + f 0 + f y + f 0 = (f y + f y) + (f 0 + f 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_zero_right {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x : E) :
    polarForm f x 0 = 0 := by rw [polarForm_symm]; exact polarForm_zero_left f x

lemma f2Deriv_const {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) :
    f2Deriv a (fun _ => c) = 0 := by funext x; exact zmod2_add_self c

lemma f2Deriv_add {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) :
    f2Deriv a (f + g) = f2Deriv a f + f2Deriv a g := by funext x; simp [f2Deriv]; ring

lemma f2Deriv_smul {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) (f : E → ZMod 2) :
    f2Deriv a (fun x => c * f x) = fun x => c * f2Deriv a f x := by funext x; simp [f2Deriv, mul_add]

lemma f2Deriv_comm {E : Type*} [AddCommGroup E] (a b : E) (f : E → ZMod 2) :
    f2Deriv a (f2Deriv b f) = f2Deriv b (f2Deriv a f) := by
  funext x
  simp only [f2Deriv, add_assoc, add_comm a b]
  ring

lemma f2Deriv_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (a : E) (f : E → ZMod 2) : f2Deriv a (f2Deriv a f) = 0 := by
  have haa : a + a = 0 := by
    have h := add_smul (1 : ZMod 2) (1 : ZMod 2) a
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, zero_smul, one_smul] at h; exact h.symm
  funext x
  simp only [f2Deriv, add_assoc, haa, add_zero, Pi.zero_apply]
  calc f x + (f (x + a) + (f (x + a) + f x)) = (f x + f x) + (f (x + a) + f (x + a)) := by ring
    _ = 0 := by simp [zmod2_add_self]

lemma f2Deriv_two_eq {E : Type*} [AddCommGroup E] (a b : E) (f : E → ZMod 2) (x : E) :
    f2Deriv a (f2Deriv b f) x = f (x + a + b) + f (x + a) + f (x + b) + f x := by
  simp only [f2Deriv, add_assoc]

lemma f2Deriv_mul {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) (x : E) :
    f2Deriv a (fun z => f z * g z) x =
      f2Deriv a f x * g (x + a) + f x * f2Deriv a g x := by
  simp only [f2Deriv]
  calc f (x + a) * g (x + a) + f x * g x
      = f (x + a) * g (x + a) + (f x * g (x + a) + f x * g (x + a)) + f x * g x := by
          rw [zmod2_add_self, add_zero]
    _ = (f (x + a) + f x) * g (x + a) + f x * (g (x + a) + g x) := by ring

lemma f2DerivIter_add {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (f g : E → ZMod 2),
      f2DerivIter dirs (f + g) = f2DerivIter dirs f + f2DerivIter dirs g
  | 0, _, _, _ => rfl
  | _ + 1, dirs, f, g => by simp [f2DerivIter, f2DerivIter_add, f2Deriv_add]

lemma f2DerivIter_smul {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (c : ZMod 2) (f : E → ZMod 2),
      f2DerivIter dirs (fun x => c * f x) = fun x => c * f2DerivIter dirs f x
  | 0, _, _, _ => rfl
  | _ + 1, dirs, c, f => by simp [f2DerivIter, f2DerivIter_smul, f2Deriv_smul]

lemma f2DerivIter_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] (Φ : E →ₗ[ZMod 2] E') (c : E') :
    ∀ {k : ℕ} (dirs : Fin k → E) (f : E' → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => f (Φ z + c)) x = f2DerivIter (fun i => Φ (dirs i)) f (Φ x + c)
  | 0, _, _, _ => rfl
  | _ + 1, dirs, f, x => by
      simp only [f2DerivIter, f2Deriv]
      rw [f2DerivIter_comp_affine Φ c, f2DerivIter_comp_affine Φ c, map_add]
      have h : Φ x + Φ (dirs 0) + c = (Φ x + c) + Φ (dirs 0) := by abel
      rw [h]

lemma f2DerivIter_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] (Φ : E →ₗ[ZMod 2] E') :
    ∀ {k : ℕ} (dirs : Fin k → E) (f : E' → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => f (Φ z)) x = f2DerivIter (fun i => Φ (dirs i)) f (Φ x) := by
  intro k dirs f x
  simpa using f2DerivIter_comp_affine Φ 0 dirs f x

lemma isDegLe_const {E : Type*} [AddCommGroup E] (d : ℕ) (c : ZMod 2) :
    IsDegLe d (fun _ : E => c) := by
  induction d with
  | zero => intro dirs x; simp [f2DerivIter, f2Deriv, zmod2_add_self]
  | succ d ih =>
      intro dirs x
      have h0 : f2DerivIter (fun i : Fin (d + 1) => dirs i.succ) (fun _ : E => c) = 0 :=
        funext fun y => ih (fun i => dirs i.succ) y
      change f2Deriv (dirs 0) (f2DerivIter (fun i : Fin (d + 1) => dirs i.succ) (fun _ : E => c)) x = 0
      rw [h0]; simp [f2Deriv]

lemma isDegLe_add {E : Type*} [AddCommGroup E] {d : ℕ} {f g : E → ZMod 2}
    (hf : IsDegLe d f) (hg : IsDegLe d g) : IsDegLe d (f + g) := fun dirs x => by
  rw [f2DerivIter_add, Pi.add_apply, hf dirs x, hg dirs x, add_zero]

lemma isDegLe_smul {E : Type*} [AddCommGroup E] {d : ℕ} (c : ZMod 2) {f : E → ZMod 2}
    (hf : IsDegLe d f) : IsDegLe d (fun x => c * f x) := fun dirs x => by
  rw [f2DerivIter_smul]; dsimp only; rw [hf dirs x, mul_zero]

lemma isDegLe_sum {E ι : Type*} [AddCommGroup E] {d : ℕ} (s : Finset ι)
    (F : ι → E → ZMod 2) (hF : ∀ i ∈ s, IsDegLe d (F i)) :
    IsDegLe d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegLe_const d (0 : ZMod 2)
  | @insert a t ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a t, F i x) = F a + (fun x => ∑ i ∈ t, F i x) := by
        funext x; simp [Finset.sum_insert ha]
      rw [hfun]
      exact isDegLe_add (hF a (Finset.mem_insert_self a t))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma isDegLe_mono {E : Type*} [AddCommGroup E] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {f : E → ZMod 2} (hf : IsDegLe d₁ f) : IsDegLe d₂ f := by
  induction hd with
  | refl => exact hf
  | @step m _ ih =>
      intro dirs x
      have h0 : f2DerivIter (fun i : Fin (m + 1) => dirs i.succ) f = 0 :=
        funext fun y => ih (fun i => dirs i.succ) y
      change f2Deriv (dirs 0) (f2DerivIter (fun i : Fin (m + 1) => dirs i.succ) f) x = 0
      rw [h0]; simp [f2Deriv]

lemma isDegLe_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E →ₗ[ZMod 2] E') (c : E') {f : E' → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun z => f (Φ z + c)) := fun dirs x => by
  rw [f2DerivIter_comp_affine]; exact hf _ _

lemma isDegLe_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E →ₗ[ZMod 2] E') {f : E' → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun z => f (Φ z)) := fun dirs x => by
  rw [f2DerivIter_comp_linear]; exact hf _ _

lemma isDegLe_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (d : ℕ) (hd : 1 ≤ d) (L : E →ₗ[ZMod 2] ZMod 2) : IsDegLe d L := by
  refine isDegLe_mono hd ?_
  intro dirs x
  change f2Deriv (dirs 0) (f2Deriv (dirs 1) L) x = 0
  have h1 : f2Deriv (dirs 1) L = fun _ => L (dirs 1) := by
    funext y; simp only [f2Deriv, map_add]
    calc L y + L (dirs 1) + L y = (L y + L y) + L (dirs 1) := by ring
      _ = L (dirs 1) := by rw [zmod2_add_self, zero_add]
  rw [h1, f2Deriv_const]; rfl

lemma isDegLe_deriv {E : Type*} [AddCommGroup E] {d : ℕ} {f : E → ZMod 2}
    (hf : IsDegLe (d + 1) f) (a : E) : IsDegLe d (f2Deriv a f) := by
  intro dirs x
  have hcomm : ∀ {k : ℕ} (ds : Fin k → E) (g : E → ZMod 2),
      f2DerivIter ds (f2Deriv a g) = f2Deriv a (f2DerivIter ds g) := by
    intro k ds g
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [f2DerivIter]
        rw [ih, f2Deriv_comm]
  rw [hcomm]
  let dirs' : Fin (d + 2) → E := Fin.cons a dirs
  have h := hf dirs' x
  simpa [f2DerivIter, dirs'] using h

lemma isDegLe_iff_deriv {E : Type*} [AddCommGroup E] {d : ℕ} {f : E → ZMod 2} :
    IsDegLe (d + 1) f ↔ ∀ a : E, IsDegLe d (f2Deriv a f) := by
  constructor
  · exact fun hf a => isDegLe_deriv hf a
  · intro h dirs x
    change f2Deriv (dirs 0) (f2DerivIter (fun i => dirs i.succ) f) x = 0
    have hcomm : ∀ {k : ℕ} (ds : Fin k → E) (a : E) (g : E → ZMod 2),
        f2Deriv a (f2DerivIter ds g) = f2DerivIter ds (f2Deriv a g) := by
      intro k ds a g
      induction k with
      | zero => rfl
      | succ k ih =>
          simp only [f2DerivIter]
          rw [f2Deriv_comm, ih]
    rw [hcomm]
    exact h (dirs 0) (fun i => dirs i.succ) x

lemma isDegLe_mul {E : Type*} [AddCommGroup E] :
    ∀ {d₁ d₂ : ℕ} {f g : E → ZMod 2},
      IsDegLe d₁ f → IsDegLe d₂ g → IsDegLe (d₁ + d₂) (fun x => f x * g x) := by
  intro d₁ d₂
  induction hsum : d₁ + d₂ using Nat.strong_induction_on generalizing d₁ d₂ with
  | ind s ih =>
      intro f g hf hg
      rcases d₁ with _ | d₁'
      · -- d₁ = 0: f is constant!
        have hfc : ∀ x, f x = f 0 := fun x => by
          have h0 := hf ![x] 0
          change f (0 + x) + f 0 = 0 at h0
          rw [zero_add] at h0
          calc f x = (f x + f 0) + f 0 := by
                calc f x = f x + (f 0 + f 0) := by rw [zmod2_add_self, add_zero]
                  _ = _ := by ring
            _ = f 0 := by rw [h0, zero_add]
        have heq : (fun x => f x * g x) = fun x => f 0 * g x := funext fun x => by rw [hfc x]
        rw [heq, ← hsum, zero_add]
        exact isDegLe_smul (f 0) hg
      · rcases d₂ with _ | d₂'
        · have hgc : ∀ x, g x = g 0 := fun x => by
            have h0 := hg ![x] 0
            change g (0 + x) + g 0 = 0 at h0
            rw [zero_add] at h0
            calc g x = (g x + g 0) + g 0 := by
                  calc g x = g x + (g 0 + g 0) := by rw [zmod2_add_self, add_zero]
                    _ = _ := by ring
              _ = g 0 := by rw [h0, zero_add]
          have heq : (fun x => f x * g x) = fun x => g 0 * f x :=
            funext fun x => by rw [hgc x, mul_comm]
          rw [heq, ← hsum, add_zero]
          exact isDegLe_smul (g 0) hf
        · have hrew : s = (d₁' + d₂' + 1) + 1 := by omega
          rw [hrew, isDegLe_iff_deriv]
          intro a
          have hfun : f2Deriv a (fun x => f x * g x) =
              (fun x => f2Deriv a f x * g (x + a)) + (fun x => f x * f2Deriv a g x) :=
            funext fun x => f2Deriv_mul a f g x
          rw [hfun]
          have hshift : IsDegLe (d₂' + 1) (fun x => g (x + a)) := fun dirs x => by
            have hsh : ∀ {k : ℕ} (ds : Fin k → E) (h : E → ZMod 2) (z : E),
                f2DerivIter ds (fun y => h (y + a)) z = f2DerivIter ds h (z + a) := by
              intro k ds h z
              induction k generalizing z with
              | zero => rfl
              | succ k ihk =>
                  simp only [f2DerivIter, f2Deriv, ihk]
                  have he : z + ds 0 + a = z + a + ds 0 := by abel
                  rw [he]
            rw [hsh]; exact hg dirs (x + a)
          have h1 : IsDegLe (d₁' + (d₂' + 1)) (fun x => f2Deriv a f x * g (x + a)) :=
            ih (d₁' + (d₂' + 1)) (by omega) rfl (isDegLe_deriv hf a) hshift
          have h2 : IsDegLe ((d₁' + 1) + d₂') (fun x => f x * f2Deriv a g x) :=
            ih ((d₁' + 1) + d₂') (by omega) rfl hf (isDegLe_deriv hg a)
          exact isDegLe_add (isDegLe_mono (by omega) h1) (isDegLe_mono (by omega) h2)

lemma polarForm_eq_zero_iff_affine {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) :
    (∀ x y, polarForm f x y = 0) ↔ ∃ (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x, f x = L x + c := by
  constructor
  · intro h0
    let L : E →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => f x + f 0
        map_add' := fun x y => by
          have h := h0 x y
          unfold polarForm at h
          calc f (x + y) + f 0
              = (f (x + y) + f x + f y + f 0) + (f x + f 0) + (f y + f 0) := by
                  calc f (x + y) + f 0
                      = f (x + y) + f 0 + (f x + f x) + (f y + f y) + (f 0 + f 0) := by
                          rw [zmod2_add_self, zmod2_add_self, zmod2_add_self, add_zero, add_zero, add_zero]
                    _ = _ := by ring
            _ = (f x + f 0) + (f y + f 0) := by rw [h, zero_add]
        map_smul' := fun c x => by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp [zmod2_add_self]
          · simp }
    refine ⟨L, f 0, fun x => ?_⟩
    change f x = (f x + f 0) + f 0
    rw [add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨L, c, hLc⟩ x y
    simp only [polarForm, hLc, map_add, map_zero, zero_add]
    calc L x + L y + c + (L x + c) + (L y + c) + c
        = (L x + L x) + (L y + L y) + (c + c) + (c + c) := by ring
      _ = 0 := by simp [zmod2_add_self]

lemma isDegLe_one_iff_affine {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) :
    IsDegLe 1 f ↔ ∃ (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x, f x = L x + c := by
  rw [← polarForm_eq_zero_iff_affine]
  constructor
  · intro hf x y
    have h := hf ![x, y] 0
    change f2Deriv x (f2Deriv y f) 0 = 0 at h
    rw [f2Deriv_two_eq, zero_add, zero_add] at h
    exact h
  · intro hpf dirs x
    change f2Deriv (dirs 0) (f2Deriv (dirs 1) f) x = 0
    rw [f2Deriv_two_eq]
    have h1 := hpf (x + dirs 0) (dirs 1)
    have h2 := hpf x (dirs 1)
    unfold polarForm at h1 h2
    calc f (x + dirs 0 + dirs 1) + f (x + dirs 0) + f (x + dirs 1) + f x
        = (f (x + dirs 0 + dirs 1) + f (x + dirs 0) + f (dirs 1) + f 0) +
          (f (x + dirs 1) + f x + f (dirs 1) + f 0) := by
            calc f (x + dirs 0 + dirs 1) + f (x + dirs 0) + f (x + dirs 1) + f x
                = f (x + dirs 0 + dirs 1) + f (x + dirs 0) + f (x + dirs 1) + f x +
                  (f (dirs 1) + f (dirs 1)) + (f 0 + f 0) := by
                    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
              _ = _ := by ring
      _ = 0 := by rw [h1, h2, add_zero]

lemma degQuotDimOn_top {N m : ℕ} (P : MCProgram N m) (d : ℕ) :
    degQuotDimOn P d ⊤ = degQuotDim P d := rfl

/-- Restriction map on degree quotients when `V₁ ≤ V`: proves both monotonicity and strict drop
for ANY linear combination of wires that drops to `IsDegLe d` on `V₁`! -/
lemma degQuotDimOn_le_of_le {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V) :
    degQuotDimOn P d V₁ ≤ degQuotDimOn P d V := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1))
  let S_V₁ := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i x.1))
  let res : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun f x => f (Submodule.inclusion hle x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_le : degLeSubmodule V d ≤ (degLeSubmodule V₁ d).comap res := fun f hf =>
    isDegLe_comp_linear (Submodule.inclusion hle) hf
  let qmap : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule V₁ d) res hres_le
  have hmap_eq : S_V.map qmap = S_V₁ := by
    dsimp only [S_V, S_V₁]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  change Module.finrank (ZMod 2) S_V₁ ≤ Module.finrank (ZMod 2) S_V
  rw [← hmap_eq]
  let φ : S_V →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) := qmap.comp S_V.subtype
  have hrg : LinearMap.range φ = S_V.map qmap := by
    ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg] at hrn
  omega

/-- **Generalized Strict Quotient-Dimension Drop:**
If ANY function `f : V → 𝔽₂` lies in `span{wireZ2 i|_V}` (modulo `deg ≤ d`), fails `IsDegLe d` on `V`,
and satisfies `IsDegLe d` on `V₁ ≤ V`, then `degQuotDimOn P d V₁ + 1 ≤ degQuotDimOn P d V`! -/
lemma degQuotDimOn_strict_drop_span {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V)
    (f : V → ZMod 2)
    (hmem : Submodule.Quotient.mk (p := degLeSubmodule V d) f ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)))
    (hnot : ¬ IsDegLe d f)
    (hyes : IsDegLe d (fun x : V₁ => f (Submodule.inclusion hle x))) :
    degQuotDimOn P d V₁ + 1 ≤ degQuotDimOn P d V := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1))
  let S_V₁ := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i x.1))
  let res : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun g x => g (Submodule.inclusion hle x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_le : degLeSubmodule V d ≤ (degLeSubmodule V₁ d).comap res := fun g hg =>
    isDegLe_comp_linear (Submodule.inclusion hle) hg
  let qmap : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule V₁ d) res hres_le
  have hmap_eq : S_V.map qmap = S_V₁ := by
    dsimp only [S_V, S_V₁]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  let φ : S_V →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) := qmap.comp S_V.subtype
  have hrg : LinearMap.range φ = S_V₁ := by
    rw [← hmap_eq]; ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  let qf : S_V := ⟨Submodule.Quotient.mk (p := degLeSubmodule V d) f, hmem⟩
  have hqf_ne : qf ≠ 0 := by
    intro h0
    have hval : Submodule.Quotient.mk (p := degLeSubmodule V d) f = 0 := congrArg Subtype.val h0
    rw [Submodule.Quotient.mk_eq_zero] at hval
    exact hnot hval
  have hqf_ker : qf ∈ LinearMap.ker φ := by
    change qmap (Submodule.Quotient.mk (p := degLeSubmodule V d) f) = 0
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hyes
  have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    have hne_bot : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; rw [hbot] at hqf_ker; exact hqf_ne hqf_ker
    have h0 : Module.finrank (ZMod 2) (LinearMap.ker φ) ≠ 0 := fun hz =>
      hne_bot (Submodule.finrank_eq_zero.mp hz)
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg] at hrn
  change Module.finrank (ZMod 2) S_V₁ + 1 ≤ Module.finrank (ZMod 2) S_V
  omega

end CoreInfra

/-! ## Section 2: Sharp Square Polarized Extraction (`c = n - ⌊√h⌋`), Universal Separable-Rank Bridge, & Coupled / General-Projection Advances -/

section SharpExtractionAndCoupled

/-- Dual-Free Rank-Nullity Split over EVERY field `K`. -/
theorem polarized_rank_nullity_split {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    ∃ (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K))
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K),
      finrank K V_A + finrank K V_B = finrank K V ∧
      (∀ A ∈ V_A, (A, (0 : Matrix (Fin n) (Fin n) K)) ∈ V) ∧
      (∀ B ∈ V_B, (Λ B, B) ∈ V) := by
  let φ₂ : V →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp V.subtype
  let V_B : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.range φ₂
  let V_A : Submodule K (Matrix (Fin n) (Fin n) K) :=
    V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
  let eKer : V_A ≃ₗ[K] LinearMap.ker φ₂ :=
    { toFun := fun A => ⟨⟨(A.1, 0), A.2⟩, rfl⟩
      invFun := fun x => ⟨x.1.1.1, by
        change (x.1.1.1, (0 : Matrix (Fin n) (Fin n) K)) ∈ V
        have h0 : x.1.1.2 = 0 := x.2
        have hx : (x.1.1.1, x.1.1.2) ∈ V := x.1.2
        rwa [h0] at hx⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero _).symm))
      map_smul' := fun c _ => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero c).symm))
      left_inv := fun _ => rfl
      right_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · exact x.2.symm }
  have hsum : finrank K V_A + finrank K V_B = finrank K V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ₂
    rw [← eKer.finrank_eq] at hrn
    change finrank K V_B + finrank K V_A = finrank K V at hrn
    omega
  have hφ₂_surj : Function.Surjective φ₂.rangeRestrict := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  obtain ⟨secB, hsecB⟩ := LinearMap.exists_rightInverse_of_surjective φ₂.rangeRestrict
    (LinearMap.range_eq_top.mpr hφ₂_surj)
  let Λsub : V_B →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.fst K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp
      (V.subtype.comp secB)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl V_B
  let Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    Λsub.comp (Submodule.projectionOnto V_B C hC)
  refine ⟨V_A, V_B, Λ, hsum, fun A hA => hA, fun B hB => ?_⟩
  have hproj : Submodule.projectionOnto V_B C hC B = ⟨B, hB⟩ :=
    Submodule.projectionOnto_apply_left hC ⟨B, hB⟩
  have hΛB : Λ B = (secB ⟨B, hB⟩).1.1 := by
    change Λsub (Submodule.projectionOnto V_B C hC B) = (secB ⟨B, hB⟩).1.1
    rw [hproj]; rfl
  have hsec_snd : (secB ⟨B, hB⟩).1.2 = B := by
    have h := LinearMap.congr_fun hsecB ⟨B, hB⟩
    exact congrArg Subtype.val h
  have hmem : ((secB ⟨B, hB⟩).1.1, (secB ⟨B, hB⟩).1.2) ∈ V := (secB ⟨B, hB⟩).2
  rwa [← hΛB, hsec_snd] at hmem

/-- Row-filtration submodules `F r = {A ∈ W | ∀ i < r, A i = 0}` for `W ≤ Mat_{n × d}(K)`. -/
def rowFiltSub {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) (r : ℕ) :
    Submodule K (Matrix (Fin n) (Fin d) K) where
  carrier := { A | A ∈ W ∧ ∀ i : Fin n, i.1 < r → A i = 0 }
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' h1 h2 := ⟨W.add_mem h1.1 h2.1, fun i hi => by
    funext j; simp [Matrix.add_apply, h1.2 i hi, h2.2 i hi]⟩
  smul_mem' c _ h := ⟨W.smul_mem c h.1, fun i hi => by
    funext j; simp [Matrix.smul_apply, h.2 i hi]⟩

def rowFiltRowMap {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) (i : Fin n) :
    rowFiltSub W i.1 →ₗ[K] (Fin d → K) where
  toFun A := A.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowFiltPivotSpace {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) (i : Fin n) :
    Submodule K (Fin d → K) :=
  LinearMap.range (rowFiltRowMap W i)

def rowFiltEvalT {K : Type*} [Field K] {n d k : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (T : Matrix (Fin d) (Fin k) K) (i : Fin n) :
    rowFiltPivotSpace W i →ₗ[K] (Fin k → K) where
  toFun v r := dotProduct v.1 (fun j => T j r)
  map_add' _ _ := by funext r; exact add_dotProduct _ _ _
  map_smul' c v := by
    funext r
    change dotProduct (c • v.1) (fun j => T j r) = c * dotProduct v.1 (fun j => T j r)
    rw [smul_dotProduct, smul_eq_mul]

lemma sum_finrank_rowFiltPivotSpace {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) :
    ∑ i : Fin n, finrank K (rowFiltPivotSpace W i) = finrank K W := by
  have hF_step : ∀ r : ℕ, (hr : r < n) →
      finrank K (rowFiltPivotSpace W ⟨r, hr⟩) + finrank K (rowFiltSub W (r + 1)) =
        finrank K (rowFiltSub W r) := by
    intro r hr
    let i : Fin n := ⟨r, hr⟩
    let eKer : LinearMap.ker (rowFiltRowMap W i) ≃ₗ[K] rowFiltSub W (r + 1) :=
      { toFun := fun A => ⟨A.1.1, A.1.2.1, fun j hj => by
          by_cases hlt : j.1 < r
          · exact A.1.2.2 j hlt
          · have hji : j = i := Fin.ext (by change j.1 = r; omega)
            subst hji; exact A.2⟩
        invFun := fun A => ⟨⟨A.1, A.2.1, fun j hj => A.2.2 j (Nat.lt_succ_of_lt hj)⟩,
          A.2.2 i (show i.1 < r + 1 by change r < r + 1; omega)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker (rowFiltRowMap W i)
    rwa [eKer.finrank_eq] at hrn
  have hF0 : finrank K (rowFiltSub W 0) = finrank K W := by
    have heq : rowFiltSub W 0 = W := by
      ext A; change (A ∈ W ∧ ∀ i : Fin n, i.1 < 0 → A i = 0) ↔ A ∈ W
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ hi => by omega⟩⟩
    rw [heq]
  have hFn : finrank K (rowFiltSub W n) = 0 := by
    have heq : rowFiltSub W n = ⊥ := by
      ext A; change (A ∈ W ∧ ∀ i : Fin n, i.1 < n → A i = 0) ↔ A = 0
      constructor
      · intro h; ext i j; exact congrFun (h.2 i i.isLt) j
      · intro h; subst h; exact ⟨W.zero_mem, fun _ _ => rfl⟩
    rw [heq, finrank_bot]
  have htel : ∀ r : ℕ, r ≤ n →
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), finrank K (rowFiltPivotSpace W i)) +
        finrank K (rowFiltSub W r) = finrank K W := by
    intro r; induction r with
    | zero => intro _; simp [hF0]
    | succ r ih =>
        intro hr
        have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < r + 1) =
            insert ⟨r, by omega⟩ (Finset.univ.filter (fun i : Fin n => i.1 < r)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases hlt : i.1 < r
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext (by change i.1 = r; omega))
          · rintro (rfl | hlt)
            · change r < r + 1; omega
            · omega
        have hnot : (⟨r, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.1 < r) := by simp
        rw [hfilt, Finset.sum_insert hnot]
        have h1 := ih (by omega)
        have h2 := hF_step r (by omega)
        omega
  have h := htel n (le_refl n)
  have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by ext i; simp
  rw [hall, hFn, add_zero] at h; exact h

lemma row_filtration_backsub_of_good_T {K : Type*} [Field K] {n d k p : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (T : Matrix (Fin d) (Fin k) K)
    (goodSet : Finset (Fin n))
    (hgood : ∀ i ∈ goodSet, Function.Surjective (rowFiltEvalT W T i))
    (hcard : p ≤ goodSet.card) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧ (∀ X, P * Φ X * T = X) := by
  classical
  let emb : Fin goodSet.card ↪o Fin n := goodSet.orderEmbOfFin rfl
  let idx : Fin p → Fin n := fun a => emb ⟨a.1, lt_of_lt_of_le a.isLt hcard⟩
  have hidx_mono : ∀ {a₁ a₂ : Fin p}, a₁.1 < a₂.1 → (idx a₁).1 < (idx a₂).1 := fun h =>
    emb.strictMono (by exact h)
  have hidx_good : ∀ a : Fin p, Function.Surjective (rowFiltEvalT W T (idx a)) := fun a =>
    hgood (idx a) (goodSet.orderEmbOfFin_mem rfl ⟨a.1, lt_of_lt_of_le a.isLt hcard⟩)
  let Pmat : Matrix (Fin p) (Fin n) K := Matrix.of fun a j => if j = idx a then 1 else 0
  let ψ : ∀ a : Fin p, rowFiltSub W (idx a).1 →ₗ[K] (Fin k → K) := fun a =>
    { toFun := fun A r => dotProduct (A.1 (idx a)) (fun j => T j r)
      map_add' := fun _ _ => by funext r; exact add_dotProduct _ _ _
      map_smul' := fun c A => by
        funext r
        change dotProduct (c • A.1 (idx a)) (fun j => T j r) =
          c * dotProduct (A.1 (idx a)) (fun j => T j r)
        rw [smul_dotProduct, smul_eq_mul] }
  have hψ_surj : ∀ a : Fin p, Function.Surjective (ψ a) := by
    intro a y; obtain ⟨⟨v, hv⟩, hvy⟩ := hidx_good a y; rcases hv with ⟨A, rfl⟩; exact ⟨A, hvy⟩
  have hex_sec : ∀ a : Fin p, ∃ sec : (Fin k → K) →ₗ[K] rowFiltSub W (idx a).1,
      ∀ y, ψ a (sec y) = y := fun a => by
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective (ψ a)
      (LinearMap.range_eq_top.mpr (hψ_surj a))
    exact ⟨sec, fun y => LinearMap.congr_fun hsec y⟩
  choose sec hsec using hex_sec
  have hex_build : ∀ (r : ℕ), r ≤ p →
      ∃ build : Matrix (Fin p) (Fin k) K →ₗ[K] W,
        ∀ (X : Matrix (Fin p) (Fin k) K) (a : Fin p), a.1 < r → ∀ j : Fin k,
          dotProduct ((build X).1 (idx a)) (fun c => T c j) = X a j := by
    intro r; induction r with
    | zero => exact fun _ => ⟨0, fun _ _ ha => by omega⟩
    | succ r ih =>
        intro hr
        obtain ⟨prev, hprev⟩ := ih (by omega)
        let a_cur : Fin p := ⟨r, by omega⟩
        let resid : Matrix (Fin p) (Fin k) K →ₗ[K] (Fin k → K) :=
          { toFun := fun X j => X a_cur j - dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j)
            map_add' := fun X₁ X₂ => by
              funext j
              have hrow : (prev (X₁ + X₂)).1 (idx a_cur) =
                  (prev X₁).1 (idx a_cur) + (prev X₂).1 (idx a_cur) := by rw [map_add]; rfl
              change (X₁ a_cur j + X₂ a_cur j) -
                  dotProduct ((prev (X₁ + X₂)).1 (idx a_cur)) (fun c => T c j) =
                (X₁ a_cur j - dotProduct ((prev X₁).1 (idx a_cur)) (fun c => T c j)) +
                (X₂ a_cur j - dotProduct ((prev X₂).1 (idx a_cur)) (fun c => T c j))
              rw [hrow, add_dotProduct]; ring
            map_smul' := fun s X => by
              funext j
              have hrow : (prev (s • X)).1 (idx a_cur) = s • (prev X).1 (idx a_cur) := by
                rw [map_smul]; rfl
              change s * X a_cur j - dotProduct ((prev (s • X)).1 (idx a_cur)) (fun c => T c j) =
                s * (X a_cur j - dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j))
              rw [hrow, smul_dotProduct, smul_eq_mul]; ring }
        let liftF : rowFiltSub W (idx a_cur).1 →ₗ[K] W :=
          { toFun := fun A => ⟨A.1, A.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        refine ⟨prev + liftF.comp ((sec a_cur).comp resid), fun X a ha j => ?_⟩
        set stepA : rowFiltSub W (idx a_cur).1 := sec a_cur (resid X)
        have hrow_add : ((prev + liftF.comp ((sec a_cur).comp resid)) X).1 (idx a) =
            (prev X).1 (idx a) + stepA.1 (idx a) := rfl
        rw [hrow_add, add_dotProduct]
        by_cases hlt : a.1 < r
        · have hzero : stepA.1 (idx a) = 0 := stepA.2.2 (idx a) (hidx_mono hlt)
          rw [hzero, zero_dotProduct, add_zero]; exact hprev X a hlt j
        · have ha_eq : a = a_cur := Fin.ext (by change a.1 = r; omega)
          subst ha_eq
          have hhit : dotProduct (stepA.1 (idx a_cur)) (fun c => T c j) = resid X j :=
            congrFun (hsec a_cur (resid X)) j
          rw [hhit]
          change dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j) +
            (X a_cur j - dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j)) = X a_cur j
          ring
  obtain ⟨buildP, hbuildP⟩ := hex_build p (le_refl p)
  let Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K := W.subtype.comp buildP
  refine ⟨Pmat, Φ, fun X => (buildP X).2, fun X => ?_⟩
  ext a j; rw [Matrix.mul_apply]
  have hPA : ∀ c : Fin d, (Pmat * Φ X) a c = (Φ X) (idx a) c := fun c => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (idx a)]
    · simp [Pmat]
    · intro r _ hne; simp [Pmat, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hPA]; exact hbuildP X a a.isLt j

lemma nat_add_one_le_two_pow : ∀ r : ℕ, r + 1 ≤ 2 ^ r
  | 0 => by simp
  | r + 1 => by
      have ih := nat_add_one_le_two_pow r
      have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      omega

lemma finfield_line_proj_weight_ineq {Q k s m : ℕ}
    (hQ : 2 ≤ Q) (hkm : k ≤ m) (hks : k ≤ s) (hsm : s ≤ m + 1) :
    (m - k + 2) * (Q ^ s - 1) ≤ (s + 1 - k) * (Q ^ (m + 1) - 1) := by
  let r : ℕ := m + 1 - s
  let a : ℕ := s + 1 - k
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have hmk : m - k + 2 = r + a := by dsimp only [r, a]; omega
  have hsr : s + r = m + 1 := by dsimp only [r]; omega
  have hQ_pos : 1 ≤ Q := by omega
  have hQr_ge : r + 1 ≤ Q ^ r :=
    le_trans (nat_add_one_le_two_pow r) (Nat.pow_le_pow_left hQ r)
  have hra_le : r + a ≤ a * Q ^ r := by
    have h1 : r ≤ a * r := Nat.le_mul_of_pos_left r ha_pos
    have h2 : r + a ≤ a * (r + 1) := by rw [mul_add, mul_one]; omega
    exact le_trans h2 (Nat.mul_le_mul_left a hQr_ge)
  have hQr_sub : Q ^ r * (Q ^ s - 1) ≤ Q ^ (m + 1) - 1 := by
    have hQs_pos : 1 ≤ Q ^ s := Nat.one_le_pow s Q hQ_pos
    have hprod : Q ^ r * (Q ^ s - 1) + Q ^ r = Q ^ (m + 1) := by
      calc Q ^ r * (Q ^ s - 1) + Q ^ r
          = Q ^ r * ((Q ^ s - 1) + 1) := by rw [mul_add, mul_one]
        _ = Q ^ r * Q ^ s := by rw [Nat.sub_add_cancel hQs_pos]
        _ = Q ^ (r + s) := (pow_add Q r s).symm
        _ = Q ^ (m + 1) := by rw [add_comm, hsr]
    omega
  rw [hmk]
  calc (r + a) * (Q ^ s - 1)
      ≤ (a * Q ^ r) * (Q ^ s - 1) := Nat.mul_le_mul_right _ hra_le
    _ = a * (Q ^ r * (Q ^ s - 1)) := by ring
    _ ≤ a * (Q ^ (m + 1) - 1) := Nat.mul_le_mul_left a hQr_sub

lemma exists_notMem_finset_proper_submodules {K E ι : Type*} [Field K] [Infinite K]
    [AddCommGroup E] [Module K E]
    (J : Finset ι) (S : ι → Submodule K E) (hproper : ∀ i ∈ J, S i ≠ ⊤) :
    ∃ v : E, ∀ i ∈ J, v ∉ S i := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi => absurd hi (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
      obtain ⟨u, hu⟩ := ih fun i hi => hproper i (Finset.mem_insert_of_mem hi)
      by_cases hua : u ∉ S a
      · exact ⟨u, fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact hua
          · exact hu i his⟩
      · push Not at hua
        have hex_w : ∃ w : E, w ∉ S a := by
          by_contra hall; push Not at hall
          exact hproper a (Finset.mem_insert_self a s) (Submodule.eq_top_iff'.mpr hall)
        obtain ⟨w, hw⟩ := hex_w
        have huniq : ∀ i ∈ s, ∀ t₁ t₂ : K, u + t₁ • w ∈ S i → u + t₂ • w ∈ S i → t₁ = t₂ := by
          intro i hi t₁ t₂ h1 h2
          by_contra hne
          have hsub : (t₁ - t₂) • w ∈ S i := by
            have hd := (S i).sub_mem h1 h2
            have heq : (u + t₁ • w) - (u + t₂ • w) = (t₁ - t₂) • w := by rw [sub_smul]; abel
            rwa [heq] at hd
          have hw_in : w ∈ S i := by
            have hne0 : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
            have hsm := (S i).smul_mem (t₁ - t₂)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hsm
          have hu_in : u ∈ S i := by
            have hd := (S i).sub_mem h1 ((S i).smul_mem t₁ hw_in)
            simpa using hd
          exact hu i hi hu_in
        let bad : Finset K := insert (0 : K) (s.image fun i =>
          if h : ∃ t : K, u + t • w ∈ S i then Classical.choose h else 0)
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
        refine ⟨u + t • w, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · intro hmem
          have ht0 : t ≠ 0 := fun h0 => ht (Finset.mem_insert.mpr (Or.inl h0))
          have htw : t • w ∈ S i := by
            have hd := (S i).sub_mem hmem hua; simpa using hd
          have hw_in : w ∈ S i := by
            have hsm := (S i).smul_mem t⁻¹ htw
            rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at hsm
          exact hw hw_in
        · intro hmem
          have hex_t : ∃ t' : K, u + t' • w ∈ S i := ⟨t, hmem⟩
          let t₀ : K := Classical.choose hex_t
          have ht₀ : u + t₀ • w ∈ S i := Classical.choose_spec hex_t
          have heq : t = t₀ := huniq i his t t₀ hmem ht₀
          apply ht
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, his, ?_⟩)
          simp only [hex_t, ↓reduceDIte]; exact heq.symm

lemma exists_linMap_dim_pred_weight_step {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {n k m : ℕ}
    (hkm : k ≤ m) (hE : finrank K E = m + 1)
    (S : Fin n → Submodule K E) :
    ∃ π : E →ₗ[K] (Fin m → K),
      (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) ≤
        (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map π) + 1 - k)) := by
  classical
  have hproj_of_ne : ∀ (v : E), v ≠ 0 →
      ∃ π : E →ₗ[K] (Fin m → K),
        ∀ i : Fin n,
          (finrank K ((S i).map π) + 1 - k) +
            (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) =
            finrank K (S i) + 1 - k := by
    intro v hv
    let Lv : Submodule K E := Submodule.span K {v}
    have hLv_dim : finrank K Lv = 1 := finrank_span_singleton hv
    have hQ_dim : finrank K (E ⧸ Lv) = m := by
      have hq := Submodule.finrank_quotient_add_finrank Lv; omega
    let eQ : (E ⧸ Lv) ≃ₗ[K] (Fin m → K) := finEquivOfFinrankEq hQ_dim
    let π : E →ₗ[K] (Fin m → K) := eQ.toLinearMap.comp Lv.mkQ
    refine ⟨π, fun i => ?_⟩
    have hmap_dim : finrank K ((S i).map π) = finrank K ((S i).map Lv.mkQ) := by
      dsimp only [π]; rw [Submodule.map_comp]; exact eQ.finrank_map_eq ((S i).map Lv.mkQ)
    let φ : S i →ₗ[K] (E ⧸ Lv) := Lv.mkQ.comp (S i).subtype
    have hrg : LinearMap.range φ = (S i).map Lv.mkQ := by
      ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
    let eKer : LinearMap.ker φ ≃ₗ[K] ↥(S i ⊓ Lv) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, (Submodule.Quotient.mk_eq_zero Lv).mp x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, (Submodule.Quotient.mk_eq_zero Lv).mpr x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrg, eKer.finrank_eq] at hrn
    by_cases hvS : v ∈ S i
    · have hinf : S i ⊓ Lv = Lv :=
        inf_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS))
      have hdim_sub : finrank K ((S i).map π) + 1 = finrank K (S i) := by
        rw [hmap_dim]; rw [hinf, hLv_dim] at hrn; exact hrn
      by_cases hks : k ≤ finrank K (S i)
      · simp only [hvS, hks, and_self, ↓reduceIte]; omega
      · simp only [hvS, hks, and_false, ↓reduceIte]; omega
    · have hinf : S i ⊓ Lv = ⊥ := by
        rw [eq_bot_iff]; rintro x ⟨hxS, hxLv⟩
        change x ∈ Submodule.span K {v} at hxLv
        rw [Submodule.mem_span_singleton] at hxLv; rcases hxLv with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · have hv_in : v ∈ S i := by
            have hsm := (S i).smul_mem c⁻¹ hxS
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
          exact absurd hv_in hvS
      have hdim_eq : finrank K ((S i).map π) = finrank K (S i) := by
        rw [hmap_dim]; rw [hinf, finrank_bot, add_zero] at hrn; exact hrn
      simp only [hvS, false_and, ↓reduceIte, hdim_eq, add_zero]
  by_cases hfin : Finite K
  · have : Fintype K := Fintype.ofFinite K
    let eE : E ≃ₗ[K] (Fin (m + 1) → K) := finEquivOfFinrankEq hE
    have : Fintype E := Fintype.ofEquiv (Fin (m + 1) → K) eE.symm.toEquiv
    let Q : ℕ := Fintype.card K
    have hQ_ge2 : 2 ≤ Q := Fintype.one_lt_card
    have hcardE : Fintype.card E = Q ^ (m + 1) := by
      simpa [Q, hE] using Module.card_eq_pow_finrank (K := K) (V := E)
    let Ω : Finset E := Finset.univ.filter (· ≠ 0)
    have hΩ_card : Ω.card = Q ^ (m + 1) - 1 := by
      have h0 : (0 : E) ∈ (Finset.univ : Finset E) := Finset.mem_univ 0
      have hfilt : Ω = Finset.univ.erase 0 := by ext v; simp [Ω]
      rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, hcardE]
    have hΩ_pos : 0 < Ω.card := by
      rw [hΩ_card]
      have hpow : 2 ≤ Q ^ (m + 1) :=
        le_trans hQ_ge2 (by simpa using Nat.pow_le_pow_right (by omega : 0 < Q) (by omega : 1 ≤ m + 1))
      omega
    let πOf : ∀ v : E, E →ₗ[K] (Fin m → K) := fun v =>
      if hv : v ≠ 0 then Classical.choose (hproj_of_ne v hv) else 0
    have hπOf : ∀ v ∈ Ω, ∀ i : Fin n,
        (finrank K ((S i).map (πOf v)) + 1 - k) +
          (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) =
          finrank K (S i) + 1 - k := by
      intro v hv i
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
      have hπ_eq : πOf v = Classical.choose (hproj_of_ne v hv0) := by dsimp only [πOf]; split_ifs; rfl
      rw [hπ_eq]; exact Classical.choose_spec (hproj_of_ne v hv0) i
    have hrow_avg : ∀ i : Fin n,
        (m - k + 1) * (finrank K (S i) + 1 - k) * Ω.card ≤
          (m - k + 2) * ∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k) := by
      intro i
      by_cases hks : k ≤ finrank K (S i)
      · have hsm : finrank K (S i) ≤ m + 1 := by have h1 := Submodule.finrank_le (S i); omega
        have hdrop_card : (Ω.filter fun v => v ∈ S i).card = Q ^ finrank K (S i) - 1 := by
          have hfilt : Ω.filter (fun v => v ∈ S i) =
              (Finset.univ.filter fun v : E => v ∈ S i).erase 0 := by ext v; simp [Ω, and_comm]
          have h0 : (0 : E) ∈ Finset.univ.filter (fun v : E => v ∈ S i) := by simp
          rw [hfilt, Finset.card_erase_of_mem h0, ← Fintype.card_subtype]
          simpa [Q] using congrArg (· - 1) (Module.card_eq_pow_finrank (K := K) (V := S i))
        have hsum_id :
            (∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k)) + (Q ^ finrank K (S i) - 1) =
              (finrank K (S i) + 1 - k) * Ω.card := by
          rw [← hdrop_card]
          have h1 : (Ω.filter fun v => v ∈ S i).card =
              ∑ v ∈ Ω, (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) := by
            rw [Finset.card_filter]; refine Finset.sum_congr rfl fun v _ => by simp [hks]
          rw [h1, ← Finset.sum_add_distrib]
          calc ∑ v ∈ Ω, ((finrank K ((S i).map (πOf v)) + 1 - k) +
                (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0))
              = ∑ _v ∈ Ω, (finrank K (S i) + 1 - k) := Finset.sum_congr rfl fun v hv => hπOf v hv i
            _ = (finrank K (S i) + 1 - k) * Ω.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hineq := finfield_line_proj_weight_ineq hQ_ge2 hkm hks hsm
        rw [← hΩ_card] at hineq
        have hmul := congrArg (fun x => (m - k + 2) * x) hsum_id
        rw [mul_add] at hmul
        have hsplit : (m - k + 2) * ((finrank K (S i) + 1 - k) * Ω.card) =
            (m - k + 1) * (finrank K (S i) + 1 - k) * Ω.card +
              (finrank K (S i) + 1 - k) * Ω.card := by ring
        omega
      · have hw0 : finrank K (S i) + 1 - k = 0 := by omega
        rw [hw0, mul_zero, zero_mul]; exact Nat.zero_le _
    have htot_avg :
        (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) * Ω.card ≤
          ∑ v ∈ Ω, (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k)) := by
      calc (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) * Ω.card
          = ∑ i : Fin n, (m - k + 1) * (finrank K (S i) + 1 - k) * Ω.card := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ i : Fin n, (m - k + 2) * ∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k) :=
              Finset.sum_le_sum fun i _ => hrow_avg i
        _ = (m - k + 2) * ∑ i : Fin n, ∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k) := by
              rw [← Finset.mul_sum]
        _ = (m - k + 2) * ∑ v ∈ Ω, ∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k) := by
              rw [Finset.sum_comm]
        _ = ∑ v ∈ Ω, (m - k + 2) * ∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k) := by
              rw [Finset.mul_sum]
    have hex_v : ∃ v ∈ Ω,
        (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) ≤
          (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k)) := by
      by_contra hall; push Not at hall
      have hsum_lt :
          ∑ v ∈ Ω, (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k)) <
            ∑ _v ∈ Ω, (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hΩ_pos) hall
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_lt; omega
    obtain ⟨v, _, hv⟩ := hex_v; exact ⟨πOf v, hv⟩
  · have : Infinite K := not_finite_iff_infinite.mp hfin
    let J : Finset (Option (Fin n)) :=
      insert none ((Finset.univ.filter fun i : Fin n => S i ≠ ⊤).image some)
    let Sext : Option (Fin n) → Submodule K E
      | none => ⊥
      | some i => S i
    have hproper : ∀ o ∈ J, Sext o ≠ ⊤ := by
      intro o ho; rcases Finset.mem_insert.mp ho with rfl | himg
      · intro htop
        have h0 : finrank K E = 0 := by rw [← finrank_top (R := K) (M := E), ← htop, finrank_bot]
        omega
      · rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    obtain ⟨v, hv_not⟩ := exists_notMem_finset_proper_submodules J Sext hproper
    have hv0 : v ≠ 0 := fun h0 => hv_not none (Finset.mem_insert_self none _) (by simp [Sext, h0])
    obtain ⟨π, hπ⟩ := hproj_of_ne v hv0
    refine ⟨π, ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases htop : S i = ⊤
    · have hdimS : finrank K (S i) = m + 1 := by rw [htop, finrank_top, hE]
      have hhi := hπ i
      have hv_in : v ∈ S i := by rw [htop]; trivial
      have hcond : v ∈ S i ∧ k ≤ finrank K (S i) := ⟨hv_in, by omega⟩
      have hite : (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => absurd hcond h
      rw [hite, hdimS] at hhi; rw [hdimS]
      have hLHS : m + 1 + 1 - k = m - k + 2 := by omega
      have hRHS : finrank K ((S i).map π) + 1 - k = m - k + 1 := by omega
      rw [hLHS, hRHS, mul_comm]
    · have hv_out : v ∉ S i :=
        hv_not (some i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htop⟩, rfl⟩))
      have hhi := hπ i
      simp only [hv_out, false_and, ↓reduceIte, add_zero] at hhi
      rw [hhi]; exact Nat.mul_le_mul_right _ (by omega)

lemma exists_linMap_to_fin_k_weight {K : Type*} [Field K] {n k : ℕ} :
    ∀ (r : ℕ) (S : Fin n → Submodule K (Fin (k + r) → K)),
      ∃ π : (Fin (k + r) → K) →ₗ[K] (Fin k → K),
        ∑ i : Fin n, (finrank K (S i) + 1 - k) ≤
          (r + 1) * ∑ i : Fin n, (finrank K ((S i).map π) + 1 - k) := by
  intro r; induction r with
  | zero =>
      intro S; refine ⟨LinearMap.id, ?_⟩
      rw [zero_add, one_mul]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [Submodule.map_id]; rfl)
  | succ r ih =>
      intro S
      have hE' : finrank K (Fin (k + (r + 1)) → K) = (k + r) + 1 := by
        rw [Module.finrank_fin_fun]; omega
      obtain ⟨π₁, hπ₁⟩ := exists_linMap_dim_pred_weight_step (by omega : k ≤ k + r) hE' S
      obtain ⟨π₂, hπ₂⟩ := ih (fun i => (S i).map π₁)
      refine ⟨π₂.comp π₁, ?_⟩
      have hπ₂' : ∑ i : Fin n, (finrank K ((S i).map π₁) + 1 - k) ≤
          (r + 1) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k) := by
        have hsum_eq :
            ∑ i : Fin n, (finrank K (((S i).map π₁).map π₂) + 1 - k) =
            ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k) :=
          Finset.sum_congr rfl fun i _ => by rw [Submodule.map_comp]
        rwa [hsum_eq] at hπ₂
      have hstep : (r + 1) * ∑ i : Fin n, (finrank K (S i) + 1 - k) ≤
          (r + 1) * ((r + 2) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k)) := by
        have h1 : k + r - k + 1 = r + 1 := by omega
        have h2 : k + r - k + 2 = r + 2 := by omega
        rw [h1, h2] at hπ₁
        calc (r + 1) * ∑ i : Fin n, (finrank K (S i) + 1 - k)
            ≤ (r + 2) * ∑ i : Fin n, (finrank K ((S i).map π₁) + 1 - k) := hπ₁
          _ ≤ (r + 2) * ((r + 1) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k)) :=
                Nat.mul_le_mul_left (r + 2) hπ₂'
          _ = (r + 1) * ((r + 2) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k)) := by ring
      exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos r)

/-- Exact Pointwise-Sharp Rectangular Extraction over EVERY field `K`. -/
theorem rect_row_filtration_sharp {K : Type*} [Field K] {n d k p : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ d) (hp_le : p ≤ n)
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (hcodim : n * d - finrank K W < (n - p + 1) * (d - k + 1)) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (T : Matrix (Fin d) (Fin k) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧ (∀ X, P * Φ X * T = X) := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨0, 0, 0, fun _ => W.zero_mem, fun X => by ext i j; exact Fin.elim0 i⟩
  · have hp_pos : 1 ≤ p := by omega
    have hdk : k + (d - k) = d := Nat.add_sub_cancel' hk_le
    let eCast : (Fin d → K) ≃ₗ[K] (Fin (k + (d - k)) → K) :=
      finEquivOfFinrankEq (by rw [Module.finrank_fin_fun]; exact hdk.symm)
    obtain ⟨π₀, hπ₀⟩ :=
      exists_linMap_to_fin_k_weight (d - k) (fun i => (rowFiltPivotSpace W i).map eCast.toLinearMap)
    let π : (Fin d → K) →ₗ[K] (Fin k → K) := π₀.comp eCast.toLinearMap
    have hπ : ∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k) ≤
        (d - k + 1) * ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map π) + 1 - k) := by
      have hLHS : ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map eCast.toLinearMap) + 1 - k) =
          ∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k) :=
        Finset.sum_congr rfl fun i _ => by rw [eCast.finrank_map_eq]
      have hRHS :
          ∑ i : Fin n, (finrank K (((rowFiltPivotSpace W i).map eCast.toLinearMap).map π₀) + 1 - k) =
          ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map π) + 1 - k) :=
        Finset.sum_congr rfl fun i _ => by rw [← Submodule.map_comp]
      rwa [hLHS, hRHS] at hπ₀
    let T : Matrix (Fin d) (Fin k) K := Matrix.of fun j r => π (Pi.single j 1) r
    have hπ_eq : ∀ (v : Fin d → K) (r : Fin k), π v r = dotProduct v (fun j => T j r) := by
      intro v r
      have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : K) := by
        ext j'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      simp [Finset.sum_apply, map_smul, dotProduct, T]
    have hrange_eq : ∀ i : Fin n,
        LinearMap.range (rowFiltEvalT W T i) = (rowFiltPivotSpace W i).map π := by
      intro i; ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨⟨v, hv⟩, rfl⟩; exact ⟨v, hv, funext fun r => hπ_eq v r⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, funext fun r => (hπ_eq v r).symm⟩
    let goodSet : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n => Function.Surjective (rowFiltEvalT W T i)
    have hsum_good :
        ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map π) + 1 - k) = goodSet.card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => ?_
      have hle_k : finrank K ((rowFiltPivotSpace W i).map π) ≤ k := by
        have h1 := Submodule.finrank_le ((rowFiltPivotSpace W i).map π)
        rwa [Module.finrank_fin_fun] at h1
      by_cases hsurj : Function.Surjective (rowFiltEvalT W T i)
      · have htop : (rowFiltPivotSpace W i).map π = ⊤ := by
          rw [← hrange_eq i]; exact LinearMap.range_eq_top.mpr hsurj
        have hdim_k : finrank K ((rowFiltPivotSpace W i).map π) = k := by
          rw [htop, finrank_top, Module.finrank_fin_fun]
        simp only [hsurj, ↓reduceIte, hdim_k]; omega
      · have hlt_k : finrank K ((rowFiltPivotSpace W i).map π) < k := by
          by_contra hge
          have heq_k : finrank K ((rowFiltPivotSpace W i).map π) = k := by omega
          have htop : (rowFiltPivotSpace W i).map π = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq_k)
          rw [← hrange_eq i, LinearMap.range_eq_top] at htop; exact hsurj htop
        simp only [hsurj, ↓reduceIte]; omega
    rw [hsum_good] at hπ
    have hW_bound : finrank K W ≤ (d - k + 1) * goodSet.card + n * (k - 1) := by
      have h1 : finrank K W ≤
          (∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k)) + n * (k - 1) := by
        rw [← sum_finrank_rowFiltPivotSpace W]
        calc ∑ i : Fin n, finrank K (rowFiltPivotSpace W i)
            ≤ ∑ i : Fin n, ((finrank K (rowFiltPivotSpace W i) + 1 - k) + (k - 1)) :=
              Finset.sum_le_sum fun i _ => by omega
          _ = (∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k)) + n * (k - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
      omega
    have hW_le : finrank K W ≤ n * d := by
      have h1 := Submodule.finrank_le W; rwa [finrank_matrix_fin] at h1
    have hnd_id : (n - p + 1) * (d - k + 1) + (p - 1) * (d - k + 1) + n * (k - 1) = n * d := by
      have hn_split : (n - p + 1) + (p - 1) = n := by omega
      have hd_split : (d - k + 1) + (k - 1) = d := by omega
      calc (n - p + 1) * (d - k + 1) + (p - 1) * (d - k + 1) + n * (k - 1)
          = ((n - p + 1) + (p - 1)) * (d - k + 1) + n * (k - 1) := by rw [← add_mul]
        _ = n * (d - k + 1) + n * (k - 1) := by rw [hn_split]
        _ = n * ((d - k + 1) + (k - 1)) := by rw [← mul_add]
        _ = n * d := by rw [hd_split]
    have hlt_mul : (d - k + 1) * (p - 1) < (d - k + 1) * goodSet.card := by
      have h1 : (p - 1) * (d - k + 1) < (d - k + 1) * goodSet.card := by omega
      rwa [mul_comm] at h1
    have hcard_ge : p ≤ goodSet.card := by
      have hlt : p - 1 < goodSet.card := Nat.lt_of_mul_lt_mul_left hlt_mul; omega
    obtain ⟨P, Φ, hΦW, hPΦT⟩ := row_filtration_backsub_of_good_T W T goodSet
      (fun i hi => (Finset.mem_filter.mp hi).2) hcard_ge
    exact ⟨P, T, Φ, hΦW, hPΦT⟩

/-- Exact Pointwise-Sharp Square Polarized Extraction `c = n - Nat.sqrt h` over EVERY field `K`. -/
theorem polarized_sharp_square_extraction {K : Type*} [Field K] {n h : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - finrank K V ≤ h) :
    let c := n - Nat.sqrt h
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  intro c
  by_cases hc0 : c = 0
  · refine ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem, fun X Y => ?_⟩
    ext i j; exact Fin.elim0 (hc0 ▸ i)
  · have hc_pos : 1 ≤ c := by omega
    have hsqrt_lt : Nat.sqrt h < n := by omega
    let D : ℕ := Nat.sqrt h + 1
    have hD_pos : 0 < D := Nat.succ_pos _
    have hh_lt_DD : h < D * D := Nat.lt_succ_sqrt h
    have hnc1 : n - c + 1 = D := by dsimp only [c, D]; omega
    obtain ⟨V_A, V_B, Λ, hsum_dim, hVA_mem, hVB_mem⟩ := polarized_rank_nullity_split V
    have hVA_le : finrank K V_A ≤ n * n := by have h1 := Submodule.finrank_le V_A; rwa [finrank_matrix_fin] at h1
    have hVB_le : finrank K V_B ≤ n * n := by have h1 := Submodule.finrank_le V_B; rwa [finrank_matrix_fin] at h1
    set h_A : ℕ := n * n - finrank K V_A
    set h_B : ℕ := n * n - finrank K V_B
    have hh_sum : h_A + h_B ≤ h := by omega
    let a : ℕ := h_A / D
    let w : ℕ := n - a
    have ha_lt_D : a < D := Nat.div_lt_of_lt_mul (lt_of_le_of_lt (by omega : h_A ≤ h) hh_lt_DD)
    have hc_le_w : c ≤ w := by dsimp only [c, w]; omega
    have hw_pos : 1 ≤ w := le_trans hc_pos hc_le_w
    have hw_le_n : w ≤ n := Nat.sub_le n a
    have hc_le_n : c ≤ n := le_trans hc_le_w hw_le_n
    have hstage1 : n * n - finrank K V_A < (n - c + 1) * (n - w + 1) := by
      have hnw1 : n - w + 1 = a + 1 := by dsimp only [w]; omega
      rw [hnc1, hnw1]; exact Nat.lt_mul_div_succ h_A hD_pos
    obtain ⟨P, T, Φ_A, hΦA_in, hPΦAT⟩ := rect_row_filtration_sharp hw_pos hw_le_n hc_le_n V_A hstage1
    let mulT : Matrix (Fin w) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun C => T * C
        map_add' := fun C₁ C₂ => Matrix.mul_add T C₁ C₂
        map_smul' := fun s C => Matrix.mul_smul T s C }
    have hmulT_inj : Function.Injective mulT := by
      rw [injective_iff_map_eq_zero]; intro C hTC; change T * C = 0 at hTC
      ext r j
      let i₀ : Fin c := ⟨0, hc_pos⟩
      let Z : Matrix (Fin c) (Fin w) K := Matrix.single i₀ r (1 : K)
      have hZC0 : Z * C = 0 := by
        calc Z * C = (P * Φ_A Z * T) * C := by rw [hPΦAT Z]
          _ = P * Φ_A Z * (T * C) := by simp [Matrix.mul_assoc]
          _ = 0 := by rw [hTC, Matrix.mul_zero]
      have hent : (Z * C) i₀ j = C r j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [Z, Matrix.single]
        · intro r' _ hne; simp [Z, Matrix.single, hne.symm]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      rw [← hent, hZC0]; rfl
    let W_C : Submodule K (Matrix (Fin w) (Fin n) K) := V_B.comap mulT
    have hWC_dim : w * n ≤ finrank K W_C + h_B := by
      let fWC : W_C →ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
        { toFun := fun C => ⟨mulT C.1, C.2, C.1, rfl⟩
          map_add' := fun _ _ => Subtype.ext (map_add mulT _ _)
          map_smul' := fun s _ => Subtype.ext (map_smul mulT s _) }
      let eWC : W_C ≃ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
        LinearEquiv.ofBijective fWC
          ⟨fun C₁ C₂ h => Subtype.ext (hmulT_inj (congrArg Subtype.val h)),
           fun ⟨M, hMVB, C, hCM⟩ => ⟨⟨C, by change mulT C ∈ V_B; rwa [hCM]⟩, Subtype.ext hCM⟩⟩
      have hrange_dim : finrank K (LinearMap.range mulT) = w * n := by
        rw [LinearMap.finrank_range_of_inj hmulT_inj, finrank_matrix_fin]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_B (LinearMap.range mulT)
      have hsup_le : finrank K ↥(V_B ⊔ LinearMap.range mulT) ≤ n * n := by
        have h1 := Submodule.finrank_le (V_B ⊔ LinearMap.range mulT); rwa [finrank_matrix_fin] at h1
      rw [hrange_dim, ← eWC.finrank_eq] at hsup; omega
    let transpEquiv : Matrix (Fin w) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin w) K :=
      { toFun := fun C => Cᵀ, invFun := fun M => Mᵀ
        map_add' := fun _ _ => Matrix.transpose_add _ _
        map_smul' := fun _ _ => Matrix.transpose_smul _ _
        left_inv := fun _ => Matrix.transpose_transpose _
        right_inv := fun _ => Matrix.transpose_transpose _ }
    let W_CT : Submodule K (Matrix (Fin n) (Fin w) K) := W_C.map transpEquiv.toLinearMap
    have hWCT_dim : finrank K W_CT = finrank K W_C := transpEquiv.finrank_map_eq W_C
    have hstage2 : n * w - finrank K W_CT < (n - c + 1) * (w - c + 1) := by
      have hwc1 : w - c + 1 = D - a := by dsimp only [c, w, D]; omega
      have hDa_le : D * a ≤ h_A := Nat.mul_div_le h_A D
      have hDD_split : D * a + D * (D - a) = D * D := by
        rw [← mul_add, Nat.add_sub_cancel' (le_of_lt ha_lt_D)]
      have hhB_lt : h_B < D * (D - a) := by omega
      have hcodim_WCT : n * w - finrank K W_CT ≤ h_B := by rw [hWCT_dim, mul_comm n w]; omega
      rw [hnc1, hwc1]; exact lt_of_le_of_lt hcodim_WCT hhB_lt
    obtain ⟨QT, MLT, Ψ_CT, hΨCT_in, hQTΨMLT⟩ := rect_row_filtration_sharp hc_pos hc_le_w hc_le_n W_CT hstage2
    let Q : Matrix (Fin n) (Fin c) K := QTᵀ
    let M_left : Matrix (Fin c) (Fin w) K := MLTᵀ
    let Ψ_C : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin w) (Fin n) K :=
      { toFun := fun Y => (Ψ_CT Yᵀ)ᵀ
        map_add' := fun Y₁ Y₂ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
        map_smul' := fun s Y => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
    have hΨC_in_WC : ∀ Y, Ψ_C Y ∈ W_C := fun Y => by
      rcases hΨCT_in Yᵀ with ⟨C, hC, hCT⟩
      have heq : Ψ_C Y = C := by change (Ψ_CT Yᵀ)ᵀ = C; rw [← hCT]; exact Matrix.transpose_transpose C
      rwa [heq]
    have hMΨQ : ∀ Y, M_left * Ψ_C Y * Q = Y := fun Y => by
      calc M_left * Ψ_C Y * Q = MLTᵀ * (Ψ_CT Yᵀ)ᵀ * QTᵀ := rfl
        _ = (QT * (Ψ_CT Yᵀ * MLT))ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (QT * Ψ_CT Yᵀ * MLT)ᵀ := by rw [Matrix.mul_assoc]
        _ = (Yᵀ)ᵀ := by rw [hQTΨMLT Yᵀ]
        _ = Y := Matrix.transpose_transpose Y
    let ΦA' : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun X => Φ_A (X * M_left)
        map_add' := fun X₁ X₂ => by rw [Matrix.add_mul, map_add]
        map_smul' := fun s X => by rw [Matrix.smul_mul, map_smul]; rfl }
    let ΦB' : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun Y => T * Ψ_C Y
        map_add' := fun Y₁ Y₂ => by rw [map_add, Matrix.mul_add]
        map_smul' := fun s Y => by rw [map_smul, Matrix.mul_smul]; rfl }
    refine ⟨ΦA', ΦB', Λ, P, Q, fun X Y => ?_, fun X Y => ?_⟩
    · have hA : (ΦA' X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V :=
        hVA_mem (ΦA' X) (hΦA_in (X * M_left))
      have hB : (Λ (ΦB' Y), ΦB' Y) ∈ V := hVB_mem (ΦB' Y) (hΨC_in_WC Y)
      simpa only [Prod.mk_add_mk, zero_add] using V.add_mem hA hB
    · calc P * (ΦA' X * ΦB' Y) * Q
          = P * (Φ_A (X * M_left) * (T * Ψ_C Y)) * Q := rfl
        _ = (P * Φ_A (X * M_left) * T) * (Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
        _ = (X * M_left) * (Ψ_C Y * Q) := by rw [hPΦAT (X * M_left)]
        _ = X * (M_left * Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
        _ = X * Y := by rw [hMΨQ Y]

lemma sub_sqrt_ge_half_gap {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den) (hfrac : den * h ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h := by
  set δ : ℕ := den - num
  set s : ℕ := (δ * n) / (2 * den)
  have hnum_add_δ : num + δ = den := Nat.add_sub_cancel' (le_of_lt hnd)
  have hs_mul : 2 * den * s ≤ δ * n := Nat.mul_div_le (δ * n) (2 * den)
  have hs_le_n : s ≤ n := by
    have h1 : 2 * den * s ≤ 2 * den * n :=
      le_trans hs_mul (Nat.mul_le_mul_right n (by omega))
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hlin : (den + num) * n ≤ 2 * den * (n - s) := by
    have hmul_sub : 2 * den * (n - s) + 2 * den * s = 2 * den * n := by
      rw [← mul_add, Nat.sub_add_cancel hs_le_n]
    have hdn : (den + num) * n + δ * n = 2 * den * n := by
      calc (den + num) * n + δ * n = (den + (num + δ)) * n := by ring
        _ = (den + den) * n := by rw [hnum_add_δ]
        _ = 2 * den * n := by ring
    omega
  have hsq : (2 * den) * (2 * den) * h ≤ (2 * den) * (2 * den) * ((n - s) * (n - s)) := by
    have h1 : (2 * den) * (2 * den) * h ≤ 4 * den * num * (n * n) := by
      calc (2 * den) * (2 * den) * h = 4 * den * (den * h) := by ring
        _ ≤ 4 * den * (num * (n * n)) := Nat.mul_le_mul_left (4 * den) hfrac
        _ = 4 * den * num * (n * n) := by ring
    have h2 : 4 * den * num ≤ (den + num) * (den + num) := by
      have hsq_diff : (den + num) * (den + num) = 4 * den * num + δ * δ := by
        calc (den + num) * (den + num) = (num + δ + num) * (num + δ + num) := by rw [← hnum_add_δ]
          _ = 4 * (num + δ) * num + δ * δ := by ring
          _ = 4 * den * num + δ * δ := by rw [hnum_add_δ]
      omega
    have h3 : 4 * den * num * (n * n) ≤ ((den + num) * n) * ((den + num) * n) := by
      calc 4 * den * num * (n * n) ≤ ((den + num) * (den + num)) * (n * n) := Nat.mul_le_mul_right _ h2
        _ = ((den + num) * n) * ((den + num) * n) := by ring
    have h4 : ((den + num) * n) * ((den + num) * n) ≤ (2 * den * (n - s)) * (2 * den * (n - s)) :=
      Nat.mul_le_mul hlin hlin
    calc (2 * den) * (2 * den) * h ≤ ((den + num) * n) * ((den + num) * n) := le_trans h1 h3
      _ ≤ (2 * den * (n - s)) * (2 * den * (n - s)) := h4
      _ = (2 * den) * (2 * den) * ((n - s) * (n - s)) := by ring
  have hh_le_sq : h ≤ (n - s) * (n - s) := Nat.le_of_mul_le_mul_left hsq (by positivity)
  have hsqrt_le : Nat.sqrt h ≤ n - s :=
    calc Nat.sqrt h ≤ Nat.sqrt ((n - s) * (n - s)) := Nat.sqrt_le_sqrt hh_le_sq
      _ = n - s := Nat.sqrt_eq (n - s)
  omega



/-- **`[INFRA — UNIVERSAL ARBITRARY-DEGREE SEPARABLE-RANK BI-POLAR BRIDGE]`:**
If an `MCCircuit C` computes `f2MM n`, and on a subspace `V ≤ 𝔽₂^{2n²}` of codimension `≤ h`
every wire's `polarForm` (NO `IsDegLe 2` requirement!) lies in the span of `R` separable products
`G r p₁ * H r p₂`, then unconditionally **`f2MMTensorRank (n - Nat.sqrt h) ≤ R`**! -/
theorem separable_polarForm_span_tensor_rank_le {n h R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (G H : Fin R → V → ZMod 2)
    (hspan : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin R → ZMod 2,
      ∀ x y : V, polarForm (fun z : V => C.program.wireZ2 w z.1) x y =
        ∑ r : Fin R, coeff r * (G r x * H r y)) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ R := by
  classical
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    V.comap (packMatPair n).toLinearMap
  have hVmat_dim : finrank (ZMod 2) Vmat = finrank (ZMod 2) V := by
    have heq : Vmat.map (packMatPair n).toLinearMap = V := by
      ext z; simp only [Submodule.mem_map, Vmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Vmat ≤ h := by rw [hVmat_dim]; exact hcodim
  obtain ⟨ΦA, ΦB, Λ, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Vmat hcodim_mat
  let c : ℕ := n - Nat.sqrt h
  have hA_in : ∀ X : Matrix (Fin c) (Fin c) (ZMod 2), packMatPair n (ΦA X, 0) ∈ V := fun X => by
    have h : (ΦA X, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ Vmat := by simpa [map_zero] using hMem X 0
    exact h
  have hB_in : ∀ Y : Matrix (Fin c) (Fin c) (ZMod 2), packMatPair n (Λ (ΦB Y), ΦB Y) ∈ V := fun Y => by
    have h : (Λ (ΦB Y), ΦB Y) ∈ Vmat := by simpa [map_zero] using hMem 0 Y
    exact h
  -- Express each output entry `(A * B) i j` as affine combination of wires -> polarForm in `span(G_r * H_r)`
  choose coeff hcoeff using hspan
  let outCoeff : Fin n → Fin n → Fin R → ZMod 2 := fun i j r =>
    ∑ w : Fin (n * n + n * n + C.mcSize),
      boolToZ2 ((C.outputs (matIdx i j)).mask w) * coeff w r
  have hout_pf : ∀ (i j : Fin n) (x y : V),
      polarForm (fun z : V => ((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2 |> fun M => M i j) x y =
        ∑ r : Fin R, outCoeff i j r * (G r x * H r y) := by
    intro i j x y
    have hfun : (fun z : V => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
        fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w z.1 := by
      funext z
      have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm z.1).1 ((packMatPair n).symm z.1).2 i j
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [← h1]
      have h2 := congrFun (hcomp (fun k => z2ToBool (z.1 k))) (matIdx i j)
      rw [← h2]
      change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (z.1 k)))) = _
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
    rw [hfun]
    have hsplit : (fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w z.1) =
        (fun _ : V => boolToZ2 (C.outputs (matIdx i j)).const) +
        (fun z : V => ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w z.1) := rfl
    rw [hsplit, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    calc ∑ w : Fin (n * n + n * n + C.mcSize),
            polarForm (fun z : V => boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w z.1) x y
        = ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * ∑ r : Fin R, coeff w r * (G r x * H r y) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [polarForm_smul_fn, hcoeff w x y]
      _ = ∑ r : Fin R, (∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * coeff w r) * (G r x * H r y) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
  -- Assemble the `MMRectBilinearDecomp (ZMod 2) c c c R` directly from `G`, `H`, and `P * W * Q`!
  let p₁ : Matrix (Fin c) (Fin c) (ZMod 2) → V := fun X => ⟨packMatPair n (ΦA X, 0), hA_in X⟩
  let p₂ : Matrix (Fin c) (Fin c) (ZMod 2) → V := fun Y => ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (p₁ (Matrix.single a b 1))
      V := fun r c' d => H r (p₂ (Matrix.single c' d 1))
      W := fun r i j => ∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        -- On `p₁ X` and `p₂ Y`, the polar form of `(A * B) s t` is literally `(ΦA X * ΦB Y) s t`!
        have hpf_entry : ∀ s t : Fin n,
            polarForm (fun z : V => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) s t)
              (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) s t := by
          intro s t
          have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) := by
            change packMatPair n (ΦA X, 0) + packMatPair n (Λ (ΦB Y), ΦB Y) = _
            rw [← map_add]; simp
          have h0 : ((0 : V).1) = packMatPair n (0, 0) := by
            change (0 : Fin (n * n + n * n) → ZMod 2) = packMatPair n (0, 0); exact (map_zero _).symm
          dsimp only [polarForm]
          rw [hadd, h0]
          change (((packMatPair n).symm (packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y))).1 *
              ((packMatPair n).symm (packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y))).2) s t +
            (((packMatPair n).symm (packMatPair n (ΦA X, 0))).1 *
              ((packMatPair n).symm (packMatPair n (ΦA X, 0))).2) s t +
            (((packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y))).1 *
              ((packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y))).2) s t +
            (((packMatPair n).symm (packMatPair n (0, 0))).1 *
              ((packMatPair n).symm (packMatPair n (0, 0))).2) s t = (ΦA X * ΦB Y) s t
          simp only [LinearEquiv.symm_apply_apply, Matrix.add_mul, Matrix.mul_zero,
            Matrix.add_apply, Matrix.zero_apply, add_zero]
          calc (ΦA X * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t
              = (ΦA X * ΦB Y) s t + ((Λ (ΦB Y) * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t) := by ring
            _ = (ΦA X * ΦB Y) s t := by rw [zmod2_add_self, add_zero]
        have hLHS : ∑ r : Fin R, G r (p₁ X) * H r (p₂ Y) *
              (∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r (p₁ X) * H r (p₂ Y) *
                (∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j)
              = ∑ s : Fin n, ∑ t : Fin n, P i s *
                  (∑ r : Fin R, outCoeff s t r * (G r (p₁ X) * H r (p₂ Y))) * Q t j := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  refine Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ s : Fin n, ∑ t : Fin n, P i s * (ΦA X * ΦB Y) s t * Q t j := by
                  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
                  rw [← hout_pf s t (p₁ X) (p₂ Y), hpf_entry s t]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
        rw [hLHS, hEx X Y, Matrix.mul_apply]
        by_cases hcond : i = a ∧ b = c' ∧ d = j
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [X, Y, Matrix.single]
          · intro r _ hrb; simp [X, Y, Matrix.single, hrb.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [X, Y, Matrix.single, Matrix.of_apply]
          by_cases h1 : a = i ∧ b = r
          · by_cases h2 : c' = r ∧ d = j
            · exact absurd ⟨h1.1.symm, h1.2.trans h2.1.symm, h2.2⟩ hcond
            · simp [h2]
          · simp [h1] }


end SharpExtractionAndCoupled

end MultiformCubicKoszul.Proofs
