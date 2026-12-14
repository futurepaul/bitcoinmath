module

public import MMBeyondHalfRM3.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

/-!
# Sharp Polarized Extraction, Bi-Polar Separable-Rank Bridge, Coupled Advances, & Cubic Erasure Wall

Sections 1–3 of the standalone `MMBeyondHalfRM3` formalization:
1. Unified linear algebra, Boolean circuit wire identities, discrete derivatives, and degree-quotient
   filtration helpers.
2. Arbitrary-field Rank-Nullity split (`polarized_rank_nullity_split`), exact pointwise-sharp
   rectangular and square polarized extraction (`rect_row_filtration_sharp`,
   `polarized_sharp_square_extraction`), universal arbitrary-degree bi-polar tensor-rank bridge
   (`separable_polarForm_span_tensor_rank_le`), and coupled / general-projection advances
   (`general_proj_beats_sandwich_wall_by_sqrt_n`, `coupled_diagonal_extract_half_n`,
   `coupled_transpose_extract_half_n`, `coupled_graph_annihilation_iff_zero`).
3. Exact universal linear-coefficient `c_{3→2} = 2` cubic affine-erasure walls
   (`deg3_single_gate_resists_one_affine_cut`, `deg3_disjoint_copies_resist_lt_2t_affine_cuts`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MMBeyondHalfRM3.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 1: Unified Linear Algebra, Boolean Circuits, Degree Filtration, & `MM` Tensor Rank -/

section CoreInfra

/-- Row-major flattening index equivalence `Fin p × Fin q ≃ Fin (p * q)`. -/
def matRectIdxEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) := finProdFinEquiv
def matRectIdx {p q : ℕ} (i : Fin p) (j : Fin q) : Fin (p * q) := matRectIdxEquiv p q (i, j)
def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) := matRectIdx i j

lemma matRectIdx_val {p q : ℕ} (i : Fin p) (j : Fin q) : (matRectIdx i j).1 = i.1 * q + j.1 := by
  simp [matRectIdx, matRectIdxEquiv, finProdFinEquiv]; ring

/-- Linear equivalence flattening `Matrix (Fin p) (Fin q) K` to `Fin (p * q) → K` over any field `K`. -/
def matRectFlattenEquivK (K : Type*) [Field K] (p q : ℕ) :
    Matrix (Fin p) (Fin q) K ≃ₗ[K] (Fin (p * q) → K) where
  toFun A idx := let ij := (matRectIdxEquiv p q).symm idx; A ij.1 ij.2
  invFun v i j := v (matRectIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; simp [matRectIdx]
  right_inv v := by funext idx; simp [matRectIdx]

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

def z2Sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1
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
    · ext i j; dsimp only
      rw [matRectFlattenEquivK_symm_apply]
      have hlt : (Fin.castAdd (k * q) (matRectIdx i j)).1 < p * k := (matRectIdx i j).isLt
      simp only [hlt, ↓reduceDIte]
      exact matRectFlattenEquivK_apply AB.1 i j
    · ext i j; dsimp only
      rw [matRectFlattenEquivK_symm_apply]
      have hge : ¬ (p * k + (matRectIdx i j).1 < p * k) := by omega
      simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      exact matRectFlattenEquivK_apply AB.2 i j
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

def packMatPair (n : ℕ) :
    (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (n * n + n * n) → ZMod 2) :=
  packMatRectPair n n n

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

/-- Quotient dimension of the wire span of `P` restricted to `V`, modulo degree `≤ d`. -/
noncomputable def degQuotDimOn {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)))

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

/-! ### 2.1 `[ADVANCES]` General Linear Projection Beyond Track 19's Sandwich Wall & Coupled Codim-`n²` Extraction -/

/-- **`[ADVANCE — GENERAL LINEAR PROJECTION BEATS TRACK 19'S SANDWICH WALL BY √n]`:**
Over **EVERY field `K`** and EVERY `n ≥ 1`, on Track 19's exact `D = n - 1` block obstruction
`V_{n-1} = {(A, B) | ∀ i, j < n - 1, A i j = 0}` (`codim = (n - 1)²`), where Track 19 proved
sandwich extraction `P (ΦA X * ΦB Y) Q = X Y` caps at `c = 1`, explicit general linear output
projection `π : Mat_n(K) →ₗ[K] Mat_c(K)` extracts exact **`MM_{⌊√n⌋}`**! -/
theorem general_proj_beats_sandwich_wall_by_sqrt_n (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    let c := Nat.sqrt n
    let V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | ∀ i j : Fin n, i.1 < n - 1 → j.1 < n - 1 → p.1 i j = 0 }
        zero_mem' := fun _ _ _ _ => rfl
        add_mem' := fun hp hq i j hi hj => by
          show (_ : K) + _ = 0; rw [hp i j hi hj, hq i j hi hj, add_zero]
        smul_mem' := fun s _ hp i j hi hj => by
          show s * (_ : K) = 0; rw [hp i j hi hj, mul_zero] }
    (n * n + n * n) - finrank K V = (n - 1) * (n - 1) ∧
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (π : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin c) (Fin c) K),
      (∀ X Y, (ΦA X, ΦB Y) ∈ V) ∧
      (∀ X Y, π (ΦA X * ΦB Y) = X * Y) := by
  intro c V
  have hcc_le : c * c ≤ n := Nat.sqrt_le n
  -- Codimension = (n - 1)^2
  let D : ℕ := n - 1
  have hD_le : D ≤ n := Nat.sub_le n 1
  let res : (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₗ[K] Matrix (Fin D) (Fin D) K :=
    { toFun := fun p a b => p.1 ⟨a.1, lt_of_lt_of_le a.isLt hD_le⟩ ⟨b.1, lt_of_lt_of_le b.isLt hD_le⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker res = V := by
    ext p; constructor
    · intro hp i j hi hj
      have h := congrArg (fun M : Matrix (Fin D) (Fin D) K => M ⟨i.1, hi⟩ ⟨j.1, hj⟩) hp
      exact h
    · intro hp; ext a b; exact hp ⟨a.1, lt_of_lt_of_le a.isLt hD_le⟩ ⟨b.1, lt_of_lt_of_le b.isLt hD_le⟩ a.isLt b.isLt
  have hsurj : Function.Surjective res := fun M => by
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
      if hi : i.1 < D then if hj : j.1 < D then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
    refine ⟨(A, 0), ?_⟩; ext a b
    change A ⟨a.1, lt_of_lt_of_le a.isLt hD_le⟩ ⟨b.1, lt_of_lt_of_le b.isLt hD_le⟩ = M a b
    simp [A, a.isLt, b.isLt]
  have hcodim : (n * n + n * n) - finrank K V = D * D := by
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_matrix_fin, hker,
      Module.finrank_prod, finrank_matrix_fin] at hrn
    omega
  refine ⟨hcodim, ?_⟩
  -- Embed `vec(X)` into last row `n - 1` of `A`, and `I_c ⊗ Y` into top-left `c^2 × c^2` of `B`!
  let lastRow : Fin n := ⟨n - 1, by omega⟩
  let ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Matrix.of fun i j =>
        if i = lastRow then
          if hj : j.1 < c * c then
            let ab := (matRectIdxEquiv c c).symm ⟨j.1, hj⟩
            X ab.1 ab.2
          else 0
        else 0
      map_add' := fun X₁ X₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s X => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => Matrix.of fun r s =>
        if hr : r.1 < c * c then
          if hs : s.1 < c * c then
            let ir := (matRectIdxEquiv c c).symm ⟨r.1, hr⟩
            let js := (matRectIdxEquiv c c).symm ⟨s.1, hs⟩
            if ir.1 = js.1 then Y ir.2 js.2 else 0
          else 0
        else 0
      map_add' := fun Y₁ Y₂ => by ext r s; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun t Y => by ext r s; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let π : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin c) (Fin c) K :=
    { toFun := fun M => Matrix.of fun i j => M lastRow ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨ΦA, ΦB, π, fun X Y i j hi _ => ?_, fun X Y => ?_⟩
  · have hne : i ≠ lastRow := fun h => by have := congrArg Fin.val h; simp [lastRow] at this; omega
    dsimp only [ΦA, LinearMap.coe_mk, AddHom.coe_mk]; simp [hne]
  · ext i j
    change (ΦA X * ΦB Y) lastRow ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ = (X * Y) i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let emb : Fin c → Fin n := fun k => ⟨(matRectIdx i k).1, lt_of_lt_of_le (matRectIdx i k).isLt hcc_le⟩
    have hemb_inj : Function.Injective emb := by
      intro k₁ k₂ h
      have h1 : matRectIdx i k₁ = matRectIdx i k₂ := Fin.ext (by
        have hv := congrArg Fin.val h; exact hv)
      exact congrArg Prod.snd ((matRectIdxEquiv c c).injective h1)
    have hsum_sub :
        ∑ r : Fin n, ΦA X lastRow r * ΦB Y r ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ =
        ∑ r ∈ Finset.univ.image emb,
          ΦA X lastRow r * ΦB Y r ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not => ?_
      by_cases hlt : r.1 < c * c
      · let ab := (matRectIdxEquiv c c).symm ⟨r.1, hlt⟩
        have hjs : (matRectIdxEquiv c c).symm ⟨(matRectIdx i j).1, (matRectIdx i j).isLt⟩ = (i, j) := by
          have : (⟨(matRectIdx i j).1, (matRectIdx i j).isLt⟩ : Fin (c * c)) = matRectIdx i j := Fin.ext rfl
          rw [this]; exact (matRectIdxEquiv c c).symm_apply_apply (i, j)
        by_cases hab1 : ab.1 = i
        · exfalso; apply hr_not
          refine Finset.mem_image.mpr ⟨ab.2, Finset.mem_univ _, ?_⟩
          apply Fin.ext; change (matRectIdx i ab.2).1 = r.1
          rw [← hab1]
          have h1 : matRectIdx ab.1 ab.2 = ⟨r.1, hlt⟩ := (matRectIdxEquiv c c).apply_symm_apply ⟨r.1, hlt⟩
          exact congrArg Fin.val h1
        · have hB0 : ΦB Y r ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ = 0 := by
            dsimp only [ΦB, LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Matrix.of_apply, hlt, ↓reduceDIte, (matRectIdx i j).isLt, hjs]
            change (if ab.1 = i then Y ab.2 j else 0) = 0
            simp [hab1]
          rw [hB0, mul_zero]
      · have hA0 : ΦA X lastRow r = 0 := by
          dsimp only [ΦA, LinearMap.coe_mk, AddHom.coe_mk]; simp [hlt]
        rw [hA0, zero_mul]
    rw [hsum_sub, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hA_val : ΦA X lastRow (emb k) = X i k := by
      have hk_lt : (emb k).1 < c * c := (matRectIdx i k).isLt
      change (if lastRow = lastRow then
        if hj : (emb k).1 < c * c then
          X ((matRectIdxEquiv c c).symm ⟨(emb k).1, hj⟩).1 ((matRectIdxEquiv c c).symm ⟨(emb k).1, hj⟩).2
        else 0 else 0) = X i k
      simp only [↓reduceIte, hk_lt, ↓reduceDIte]
      have heq : (⟨(emb k).1, hk_lt⟩ : Fin (c * c)) = matRectIdxEquiv c c (i, k) := Fin.ext rfl
      rw [heq, (matRectIdxEquiv c c).symm_apply_apply]
    have hB_val : ΦB Y (emb k) ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ = Y k j := by
      have hk_lt : (emb k).1 < c * c := (matRectIdx i k).isLt
      have hj_lt : (matRectIdx i j).1 < c * c := (matRectIdx i j).isLt
      change (if hr : (emb k).1 < c * c then
        if hs : (matRectIdx i j).1 < c * c then
          if ((matRectIdxEquiv c c).symm ⟨(emb k).1, hr⟩).1 =
              ((matRectIdxEquiv c c).symm ⟨(matRectIdx i j).1, hs⟩).1 then
            Y ((matRectIdxEquiv c c).symm ⟨(emb k).1, hr⟩).2
              ((matRectIdxEquiv c c).symm ⟨(matRectIdx i j).1, hs⟩).2
          else 0 else 0 else 0) = Y k j
      simp only [hk_lt, hj_lt, ↓reduceDIte]
      have heq1 : (⟨(emb k).1, hk_lt⟩ : Fin (c * c)) = matRectIdxEquiv c c (i, k) := Fin.ext rfl
      have heq2 : (⟨(matRectIdx i j).1, hj_lt⟩ : Fin (c * c)) = matRectIdxEquiv c c (i, j) := Fin.ext rfl
      rw [heq1, heq2, (matRectIdxEquiv c c).symm_apply_apply, (matRectIdxEquiv c c).symm_apply_apply]
      simp
    rw [hA_val, hB_val]

/-- **`[ADVANCE — COUPLED DIAGONAL EXTRACTION AT CODIM n²]`:**
On the codimension-`n²` diagonal subspace `W_diag = {(A, A)} ≤ Mat_{2m}(K)²` (which contains
NO nonzero polarized rectangle `V_A × V_B`), coupled linear extraction `A₁(X) * B₂(Y) + A₂(Y) * B₁(X)`
extracts exact **`MM_m` (`c = n / 2`)** over EVERY field `K`! -/
theorem coupled_diagonal_extract_half_n (K : Type*) [Field K] (m : ℕ) :
    let n := m + m
    let W : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | p.1 = p.2 }
        zero_mem' := rfl
        add_mem' := fun h1 h2 => congrArg₂ (· + ·) h1 h2
        smul_mem' := fun s _ h => congrArg (s • ·) h }
    (n * n + n * n) - finrank K W = n * n ∧
    ∃ (A₁ A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K),
      (∀ X, (A₁ X, A₁ X) ∈ W) ∧ (∀ Y, (A₂ Y, A₂ Y) ∈ W) ∧
      (∀ X Y, P * (A₁ X * A₂ Y + A₂ Y * A₁ X) * Q = X * Y) := by
  intro n W
  let eW : W ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun p => p.1.1, invFun := fun A => ⟨(A, A), rfl⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨A, B⟩, h⟩ => by cases h; rfl
      right_inv := fun _ => rfl }
  have hcodim : (n * n + n * n) - finrank K W = n * n := by
    rw [eW.finrank_eq, finrank_matrix_fin]; omega
  let A₁ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Matrix.of fun i j =>
        if hi : i.1 < m then if hj : m ≤ j.1 then X ⟨i.1, hi⟩ ⟨j.1 - m, by omega⟩ else 0 else 0
      map_add' := fun X₁ X₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s X => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => Matrix.of fun i j =>
        if hi : m ≤ i.1 then if hj : j.1 < m then Y ⟨i.1 - m, by omega⟩ ⟨j.1, hj⟩ else 0 else 0
      map_add' := fun Y₁ Y₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s Y => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let P : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => if j.1 = i.1 then 1 else 0
  let Q : Matrix (Fin n) (Fin m) K := Matrix.of fun i j => if i.1 = j.1 then 1 else 0
  refine ⟨hcodim, A₁, A₂, P, Q, fun _ => rfl, fun _ => rfl, fun X Y => ?_⟩
  ext i j
  have hP : ∀ M : Matrix (Fin n) (Fin n) K, (P * M * Q) i j = M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
    intro M
    have hPM : ∀ t : Fin n, (P * M) i t = M ⟨i.1, by omega⟩ t := fun t => by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1, by omega⟩]
      · simp [P]
      · intro r _ hne; have hval : r.1 ≠ i.1 := fun h => hne (Fin.ext h); simp [P, hval]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, by omega⟩]
    · rw [hPM]; simp [Q]
    · intro t _ hne; have hval : t.1 ≠ j.1 := fun h => hne (Fin.ext h); simp [Q, hval]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hP, Matrix.add_apply]
  have h21 : (A₂ Y * A₁ X) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ => ?_
    have hhi : ¬ (m ≤ i.1) := by omega
    dsimp only [A₂, LinearMap.coe_mk, AddHom.coe_mk]; simp [hhi]
  have h12 : (A₁ X * A₂ Y) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = (X * Y) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let emb : Fin m → Fin n := fun k => ⟨m + k.1, by omega⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
    have hsub :
        ∑ r : Fin n, A₁ X ⟨i.1, by omega⟩ r * A₂ Y r ⟨j.1, by omega⟩ =
        ∑ r ∈ Finset.univ.image emb, A₁ X ⟨i.1, by omega⟩ r * A₂ Y r ⟨j.1, by omega⟩ := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      by_cases hge : m ≤ r.1
      · exfalso; apply hr; exact Finset.mem_image.mpr ⟨⟨r.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
      · dsimp only [A₁, LinearMap.coe_mk, AddHom.coe_mk]; simp [hge]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmk : m ≤ (emb k).1 := by dsimp [emb]; omega
    have hsubk : (⟨(emb k).1 - m, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [emb]; omega)
    dsimp only [A₁, A₂, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.of_apply, i.isLt, j.isLt, hmk, ↓reduceDIte, hsubk]
  rw [h12, h21, add_zero]

/-- **`[ADVANCE — COUPLED TRANSPOSE EXTRACTION AT CODIM n²]`:**
On the codimension-`n²` transpose subspace `W_trans = {(A, Aᵀ)} ≤ Mat_{2m}(K)²`, coupled linear
extraction `A₁(X) * A₂(Y)ᵀ + A₂(Y) * A₁(X)ᵀ` extracts exact **`MM_m` (`c = n / 2`)** over EVERY field `K`! -/
theorem coupled_transpose_extract_half_n (K : Type*) [Field K] (m : ℕ) :
    let n := m + m
    let W : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | p.2 = p.1ᵀ }
        zero_mem' := Matrix.transpose_zero.symm
        add_mem' := fun h1 h2 => by
          change _ + _ = (_ + _)ᵀ; rw [Matrix.transpose_add, ← h1, ← h2]
        smul_mem' := fun s _ h => by
          change s • _ = (s • _)ᵀ; rw [Matrix.transpose_smul, ← h] }
    (n * n + n * n) - finrank K W = n * n ∧
    ∃ (A₁ A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K),
      (∀ X, (A₁ X, (A₁ X)ᵀ) ∈ W) ∧ (∀ Y, (A₂ Y, (A₂ Y)ᵀ) ∈ W) ∧
      (∀ X Y, P * (A₁ X * (A₂ Y)ᵀ + A₂ Y * (A₁ X)ᵀ) * Q = X * Y) := by
  intro n W
  let eW : W ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun p => p.1.1, invFun := fun A => ⟨(A, Aᵀ), rfl⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨A, B⟩, h⟩ => by
        apply Subtype.ext; apply Prod.ext; rfl; exact h.symm
      right_inv := fun _ => rfl }
  have hcodim : (n * n + n * n) - finrank K W = n * n := by
    rw [eW.finrank_eq, finrank_matrix_fin]; omega
  -- `A₁ X = [[0, X], [0, 0]]`, `A₂ Y = [[0, 0], [0, Yᵀ]]` -> `A₁ * A₂ᵀ = [[0, X*Y], [0, 0]]`, `A₂ * A₁ᵀ = [[0, 0], [(X*Y)ᵀ, 0]]`!
  let A₁ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Matrix.of fun i j =>
        if hi : i.1 < m then if hj : m ≤ j.1 then X ⟨i.1, hi⟩ ⟨j.1 - m, by omega⟩ else 0 else 0
      map_add' := fun X₁ X₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s X => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => Matrix.of fun i j =>
        if hi : m ≤ i.1 then if hj : m ≤ j.1 then Y ⟨j.1 - m, by omega⟩ ⟨i.1 - m, by omega⟩ else 0 else 0
      map_add' := fun Y₁ Y₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s Y => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let P : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => if j.1 = i.1 then 1 else 0
  let Q : Matrix (Fin n) (Fin m) K := Matrix.of fun i j => if i.1 = m + j.1 then 1 else 0
  refine ⟨hcodim, A₁, A₂, P, Q, fun _ => rfl, fun _ => rfl, fun X Y => ?_⟩
  ext i j
  have hP : ∀ M : Matrix (Fin n) (Fin n) K, (P * M * Q) i j = M ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ := by
    intro M
    have hPM : ∀ t : Fin n, (P * M) i t = M ⟨i.1, by omega⟩ t := fun t => by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1, by omega⟩]
      · simp [P]
      · intro r _ hne; have hval : r.1 ≠ i.1 := fun h => hne (Fin.ext h); simp [P, hval]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m + j.1, by omega⟩]
    · rw [hPM]; simp [Q]
    · intro t _ hne; have hval : t.1 ≠ m + j.1 := fun h => hne (Fin.ext h); simp [Q, hval]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hP, Matrix.add_apply]
  have h21 : (A₂ Y * (A₁ X)ᵀ) ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ => ?_
    have hhi : ¬ (m ≤ i.1) := by omega
    dsimp only [A₂, LinearMap.coe_mk, AddHom.coe_mk]; simp [hhi]
  have h12 : (A₁ X * (A₂ Y)ᵀ) ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ = (X * Y) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let emb : Fin m → Fin n := fun k => ⟨m + k.1, by omega⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
    have hsub :
        ∑ r : Fin n, A₁ X ⟨i.1, by omega⟩ r * (A₂ Y)ᵀ r ⟨m + j.1, by omega⟩ =
        ∑ r ∈ Finset.univ.image emb, A₁ X ⟨i.1, by omega⟩ r * (A₂ Y)ᵀ r ⟨m + j.1, by omega⟩ := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      by_cases hge : m ≤ r.1
      · exfalso; apply hr; exact Finset.mem_image.mpr ⟨⟨r.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
      · dsimp only [A₁, LinearMap.coe_mk, AddHom.coe_mk]; simp [hge]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmk : m ≤ (emb k).1 := by dsimp [emb]; omega
    have hmj : m ≤ m + j.1 := by omega
    have hsubk : (⟨(emb k).1 - m, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [emb]; omega)
    have hsubj : (⟨m + j.1 - m, by omega⟩ : Fin m) = j := Fin.ext (by change m + j.1 - m = j.1; omega)
    dsimp only [A₁, A₂, Matrix.transpose_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.of_apply, i.isLt, hmk, hmj, ↓reduceDIte, hsubk, hsubj]
  rw [h12, h21, add_zero]

/-- **`[ADVANCE — EXACT COUPLED GRAPH ANNIHILATION CHARACTERIZATION OVER EVERY FIELD K]`:**
For EVERY field `K`, EVERY `n ≥ 2`, and EVERY linear map `Φ : Mat_n(K) →ₗ[K] Mat_n(K)`:
the coupled cross-product `A₁ * Φ(A₂) + A₂ * Φ(A₁)` vanishes identically on `Mat_n(K)` if and only
if `Φ = 0`! -/
theorem coupled_graph_annihilation_iff_zero {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (Φ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) :
    (∀ A B : Matrix (Fin n) (Fin n) K, A * Φ B + B * Φ A = 0) ↔ Φ = 0 := by
  constructor
  · intro hall
    -- Let `M := Φ 1`. Setting `A = 1` gives `Φ B = - (B * M)`.
    have hΦ_eq : ∀ B : Matrix (Fin n) (Fin n) K, Φ B = -(B * Φ 1) := fun B => by
      have h := hall 1 B
      rw [Matrix.one_mul] at h
      exact eq_neg_of_add_eq_zero_left h
    -- Wait: setting `A = B = 1` gives `2 * Φ 1 = 0`, and for general `A, B`, `A * B * Φ 1 + B * A * Φ 1 = 0`!
    -- Even better (char-free!): for any `i ≠ j`, take `A = E_{i, i}`, `B = E_{i, j}`:
    -- `A * B = E_{i, j}` while `B * A = 0`! So `E_{i, j} * Φ 1 = 0` for all `i ≠ j` -> `Φ 1 = 0`!
    have hM0 : Φ 1 = 0 := by
      ext r c
      -- Pick `i ≠ r` (possible since `n ≥ 2`!)
      have hex : ∃ i : Fin n, i ≠ r := by
        by_cases hr0 : r.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp [hr0] at this⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      obtain ⟨i, hir⟩ := hex
      let A : Matrix (Fin n) (Fin n) K := Matrix.single i i 1
      let B : Matrix (Fin n) (Fin n) K := Matrix.single i r 1
      have hAB : A * B = Matrix.single i r 1 := by
        ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp only [A, B, Matrix.single, Matrix.of_apply]
          by_cases h1 : i = a <;> by_cases h2 : r = b <;> simp [h1, h2]
        · intro k _ hki; simp [A, Matrix.single, hki.symm]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      have hBA : B * A = 0 := by
        ext a b; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
        simp only [A, B, Matrix.single, Matrix.of_apply]
        by_cases h1 : i = a ∧ r = k
        · have hne : i ≠ k := h1.2 ▸ hir
          simp [hne]
        · simp [h1]
      have h0 := hall A B
      rw [hΦ_eq B, hΦ_eq A, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hAB, hBA, Matrix.zero_mul, neg_zero, add_zero, neg_eq_zero] at h0
      have hent := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i c) h0
      rw [Matrix.mul_apply, Finset.sum_eq_single r] at hent
      · simpa [Matrix.single] using hent
      · intro k _ hkr; simp [Matrix.single, hkr.symm]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    ext B i j
    rw [hΦ_eq B, hM0, Matrix.mul_zero, neg_zero]; rfl
  · rintro rfl A B; simp

end SharpExtractionAndCoupled

/-! ## Section 3: `[FLAGSHIP WALLS]` Exact Sharp `c_{3→2} = 2` Affine-Erasure Wall -/

section SharpCubicErasureWall

lemma deg3WallFn_expand (y : Fin 6 → ZMod 2) :
    deg3WallFn y =
      y 0 * y 1 * y 3 + y 0 * y 1 * y 5 + y 0 * y 1 * y 4 +
      y 0 * y 2 * y 3 + y 1 * y 2 * y 5 + y 2 * y 4 := by
  unfold deg3WallFn deg3WallLeft deg3WallRight
  have h0 : y 0 * y 0 = y 0 := zmod2_mul_self _
  have h1 : y 1 * y 1 = y 1 := zmod2_mul_self _
  calc (y 0 * y 1 + y 2) * (y 0 * y 3 + y 1 * y 5 + y 4)
      = (y 0 * y 0) * y 1 * y 3 + y 0 * (y 1 * y 1) * y 5 + y 0 * y 1 * y 4 +
        y 0 * y 2 * y 3 + y 1 * y 2 * y 5 + y 2 * y 4 := by ring
    _ = y 0 * y 1 * y 3 + y 0 * y 1 * y 5 + y 0 * y 1 * y 4 +
        y 0 * y 2 * y 3 + y 1 * y 2 * y 5 + y 2 * y 4 := by rw [h0, h1]

lemma deg3Wall_degrees :
    IsDegLe 2 deg3WallLeft ∧ IsDegLe 2 deg3WallRight ∧ IsDegLe 3 deg3WallFn := by
  have hlin : ∀ i : Fin 6, IsDegLe 1 (fun y : Fin 6 → ZMod 2 => y i) := fun i =>
    isDegLe_linear 1 le_rfl (coordLin i)
  have hmul2 : ∀ i j : Fin 6, IsDegLe 2 (fun y : Fin 6 → ZMod 2 => y i * y j) := fun i j =>
    isDegLe_mul (hlin i) (hlin j)
  have hmul3 : ∀ i j k : Fin 6, IsDegLe 3 (fun y : Fin 6 → ZMod 2 => y i * y j * y k) := fun i j k =>
    isDegLe_mul (hmul2 i j) (hlin k)
  refine ⟨?_, ?_, ?_⟩
  · exact isDegLe_add (hmul2 0 1) (isDegLe_mono (by omega) (hlin 2))
  · exact isDegLe_add (isDegLe_add (hmul2 0 3) (hmul2 1 5)) (isDegLe_mono (by omega) (hlin 4))
  · have heq : deg3WallFn = fun y =>
        y 0 * y 1 * y 3 + y 0 * y 1 * y 5 + y 0 * y 1 * y 4 +
        y 0 * y 2 * y 3 + y 1 * y 2 * y 5 + y 2 * y 4 := funext deg3WallFn_expand
    rw [heq]
    exact isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add
      (hmul3 0 1 3) (hmul3 0 1 5)) (hmul3 0 1 4)) (hmul3 0 2 3)) (hmul3 1 2 5))
      (isDegLe_mono (by omega) (hmul2 2 4))

/-- Explicit 3-linear permanent for a monomial `y i * y j * y k` over `𝔽₂`. -/
def perm3 (i j k : Fin 6) (a b c : Fin 6 → ZMod 2) : ZMod 2 :=
  a i * b j * c k + a i * b k * c j + a j * b i * c k +
  a j * b k * c i + a k * b i * c j + a k * b j * c i

lemma f2Deriv_three_mon3 (i j k : Fin 6) (a b c x : Fin 6 → ZMod 2) :
    f2Deriv a (f2Deriv b (f2Deriv c (fun y : Fin 6 → ZMod 2 => y i * y j * y k))) x =
      perm3 i j k a b c := by
  have h1 : ∀ y : Fin 6 → ZMod 2,
      f2Deriv c (fun z : Fin 6 → ZMod 2 => z i * z j * z k) y =
        (c i * y j * y k + y i * c j * y k + y i * y j * c k) +
        (c i * c j * y k + c i * y j * c k + y i * c j * c k + c i * c j * c k) := fun y => by
    simp only [f2Deriv, Pi.add_apply]
    calc (y i + c i) * (y j + c j) * (y k + c k) + y i * y j * y k
        = (y i * y j * y k + y i * y j * y k) +
          ((c i * y j * y k + y i * c j * y k + y i * y j * c k) +
           (c i * c j * y k + c i * y j * c k + y i * c j * c k + c i * c j * c k)) := by ring
      _ = _ := by rw [zmod2_add_self, zero_add]
  have h2 : ∀ y : Fin 6 → ZMod 2,
      f2Deriv b (f2Deriv c (fun z : Fin 6 → ZMod 2 => z i * z j * z k)) y =
        (c i * b j * y k + c i * y j * b k + b i * c j * y k + y i * c j * b k +
         b i * y j * c k + y i * b j * c k) +
        (c i * b j * b k + b i * c j * b k + b i * b j * c k +
         c i * c j * b k + c i * b j * c k + b i * c j * c k) := fun y => by
    change f2Deriv c (fun z => z i * z j * z k) (y + b) + f2Deriv c (fun z => z i * z j * z k) y = _
    rw [h1 (y + b), h1 y]
    simp only [Pi.add_apply]
    set S := c i * y j * y k + y i * c j * y k + y i * y j * c k +
      c i * c j * y k + c i * y j * c k + y i * c j * c k + c i * c j * c k
    calc (c i * (y j + b j) * (y k + b k) + (y i + b i) * c j * (y k + b k) +
            (y i + b i) * (y j + b j) * c k) +
          (c i * c j * (y k + b k) + c i * (y j + b j) * c k + (y i + b i) * c j * c k + c i * c j * c k) +
          ((c i * y j * y k + y i * c j * y k + y i * y j * c k) +
           (c i * c j * y k + c i * y j * c k + y i * c j * c k + c i * c j * c k))
        = (S + S) +
          ((c i * b j * y k + c i * y j * b k + b i * c j * y k + y i * c j * b k +
            b i * y j * c k + y i * b j * c k) +
           (c i * b j * b k + b i * c j * b k + b i * b j * c k +
            c i * c j * b k + c i * b j * c k + b i * c j * c k)) := by dsimp only [S]; ring
      _ = _ := by rw [zmod2_add_self, zero_add]
  change f2Deriv b (f2Deriv c (fun z => z i * z j * z k)) (x + a) +
      f2Deriv b (f2Deriv c (fun z => z i * z j * z k)) x = perm3 i j k a b c
  rw [h2 (x + a), h2 x]
  simp only [Pi.add_apply, perm3]
  set T := c i * b j * x k + c i * x j * b k + b i * c j * x k + x i * c j * b k +
    b i * x j * c k + x i * b j * c k + c i * b j * b k + b i * c j * b k +
    b i * b j * c k + c i * c j * b k + c i * b j * c k + b i * c j * c k
  calc (c i * b j * (x k + a k) + c i * (x j + a j) * b k + b i * c j * (x k + a k) +
          (x i + a i) * c j * b k + b i * (x j + a j) * c k + (x i + a i) * b j * c k) +
        (c i * b j * b k + b i * c j * b k + b i * b j * c k +
         c i * c j * b k + c i * b j * c k + b i * c j * c k) +
        ((c i * b j * x k + c i * x j * b k + b i * c j * x k + x i * c j * b k +
          b i * x j * c k + x i * b j * c k) +
         (c i * b j * b k + b i * c j * b k + b i * b j * c k +
          c i * c j * b k + c i * b j * c k + b i * c j * c k))
      = (T + T) + (a i * b j * c k + a i * b k * c j + a j * b i * c k +
          a j * b k * c i + a k * b i * c j + a k * b j * c i) := by dsimp only [T]; ring
    _ = _ := by rw [zmod2_add_self, zero_add]

lemma f2Deriv_three_deg3WallFn (a b c x : Fin 6 → ZMod 2) :
    f2Deriv a (f2Deriv b (f2Deriv c deg3WallFn)) x =
      perm3 0 1 3 a b c + perm3 0 1 5 a b c + perm3 0 1 4 a b c +
      perm3 0 2 3 a b c + perm3 1 2 5 a b c := by
  have heq : deg3WallFn =
      ((((((fun y : Fin 6 → ZMod 2 => y 0 * y 1 * y 3) +
            fun y => y 0 * y 1 * y 5) +
            fun y => y 0 * y 1 * y 4) +
            fun y => y 0 * y 2 * y 3) +
            fun y => y 1 * y 2 * y 5) +
            fun y => y 2 * y 4) := funext deg3WallFn_expand
  have h24 : f2Deriv a (f2Deriv b (f2Deriv c (fun y : Fin 6 → ZMod 2 => y 2 * y 4))) x = 0 := by
    have hdeg : IsDegLe 2 (fun y : Fin 6 → ZMod 2 => y 2 * y 4) :=
      isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 2)) (isDegLe_linear 1 le_rfl (coordLin 4))
    exact hdeg ![a, b, c] x
  rw [heq]
  simp only [f2Deriv_add, Pi.add_apply, f2Deriv_three_mon3, h24, add_zero]

/-- **`[FLAGSHIP WALL — EXACT SINGLE-GATE c_{3→2} = 2 AFFINE-ERASURE WALL]`:**
The 6-variable cubic product `deg3WallFn(y) = (y₀ y₁ + y₂)(y₀ y₃ + y₁ y₅ + y₄)` has:
1. `IsDegLe 2 deg3WallLeft`, `IsDegLe 2 deg3WallRight`, `IsDegLe 3 deg3WallFn`;
2. Drops to `IsDegLe 2` in `2` cuts (`y₀ = y₂ = 0`);
3. **Resists EVERY codimension-`≤ 1` affine subspace `x₀ + V` (`5 ≤ finrank V`)** for dropping to `IsDegLe 2`! -/
theorem deg3_single_gate_resists_one_affine_cut :
    (IsDegLe 2 deg3WallLeft ∧ IsDegLe 2 deg3WallRight ∧ IsDegLe 3 deg3WallFn) ∧
    (∃ V₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2),
      6 - finrank (ZMod 2) V₂ ≤ 2 ∧
      IsDegLe 2 (fun y : V₂ => deg3WallFn y.1)) ∧
    (∀ (V : Submodule (ZMod 2) (Fin 6 → ZMod 2)) (x₀ : Fin 6 → ZMod 2),
      6 - finrank (ZMod 2) V ≤ 1 →
      ¬ IsDegLe 2 (fun y : V => deg3WallFn (y.1 + x₀))) := by
  refine ⟨deg3Wall_degrees, ?_, ?_⟩
  · -- Upper bound: 2 cuts `y 0 = 0` and `y 2 = 0` make `deg3WallLeft = 0`, hence `deg3WallFn = 0`!
    let V₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
      LinearMap.ker (coordLin (0 : Fin 6)) ⊓ LinearMap.ker (coordLin (2 : Fin 6))
    refine ⟨V₂, ?_, ?_⟩
    · let π₂ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
        { toFun := fun y i => if i = 0 then y 0 else y 2
          map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
          map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
      have hker : LinearMap.ker π₂ = V₂ := by
        ext y; simp only [LinearMap.mem_ker, V₂, Submodule.mem_inf, coordLin, LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · intro h; exact ⟨by simpa [π₂] using congrFun h 0, by simpa [π₂] using congrFun h 1⟩
        · rintro ⟨h0, h2⟩; funext i; fin_cases i <;> simp [π₂, h0, h2]
      have hrn := LinearMap.finrank_range_add_finrank_ker π₂
      have hrg : finrank (ZMod 2) (LinearMap.range π₂) ≤ 2 := by
        have h := Submodule.finrank_le (LinearMap.range π₂); simpa [Module.finrank_fin_fun] using h
      rw [hker, Module.finrank_fin_fun] at hrn; omega
    · have h0 : (fun y : V₂ => deg3WallFn y.1) = fun _ => 0 := by
        funext y
        have hy0 : y.1 0 = 0 := y.2.1
        have hy2 : y.1 2 = 0 := y.2.2
        simp [deg3WallFn, deg3WallLeft, hy0, hy2]
      rw [h0]; exact isDegLe_const 2 0
  · -- Lower bound: EVERY codim ≤ 1 subspace `V` contains `a, b, c ∈ V` with 3rd derivative `= 1`!
    intro V x₀ hcodim hdeg2
    -- Any `V ≤ 𝔽₂^6` with `6 - finrank V ≤ 1` contains `ker L` for some `L : (Fin 6 → ZMod 2) →ₗ ZMod 2`!
    have hexL : ∃ L : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2, LinearMap.ker L ≤ V := by
      by_cases htop : V = ⊤
      · exact ⟨0, by rw [htop]; exact le_top⟩
      · have hdimV : finrank (ZMod 2) V = 5 := by
          have hlt : finrank (ZMod 2) V < 6 := by
            by_contra hge
            have hle : finrank (ZMod 2) V ≤ 6 := by
              have h := Submodule.finrank_le V; rwa [Module.finrank_fin_fun] at h
            exact htop (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
          omega
        have hq : finrank (ZMod 2) ((Fin 6 → ZMod 2) ⧸ V) = 1 := by
          have h := Submodule.finrank_quotient_add_finrank V
          rw [Module.finrank_fin_fun] at h; omega
        let eQ : ((Fin 6 → ZMod 2) ⧸ V) ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) := finEquivOfFinrankEq hq
        let L : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin (0 : Fin 1)).comp (eQ.toLinearMap.comp V.mkQ)
        refine ⟨L, fun y hy => ?_⟩
        have hL0 : L y = 0 := hy
        have heq0 : eQ (V.mkQ y) = 0 := by funext i; fin_cases i; exact hL0
        have hmk0 : V.mkQ y = 0 := eQ.injective (by simpa using heq0)
        exact (Submodule.Quotient.mk_eq_zero V).mp hmk0
    obtain ⟨L, hker_le⟩ := hexL
    -- Sufficient: find `a, b, c ∈ ker L` with `f2Deriv a (f2Deriv b (f2Deriv c deg3WallFn)) x₀ = 1`!
    suffices hex : ∃ a b c : Fin 6 → ZMod 2, L a = 0 ∧ L b = 0 ∧ L c = 0 ∧
        perm3 0 1 3 a b c + perm3 0 1 5 a b c + perm3 0 1 4 a b c +
        perm3 0 2 3 a b c + perm3 1 2 5 a b c = 1 by
      obtain ⟨a, b, c, ha, hb, hc, hval⟩ := hex
      have h0 := hdeg2 ![⟨a, hker_le ha⟩, ⟨b, hker_le hb⟩, ⟨c, hker_le hc⟩] 0
      have hcomp := f2DerivIter_comp_affine V.subtype x₀
        (![⟨a, hker_le ha⟩, ⟨b, hker_le hb⟩, ⟨c, hker_le hc⟩] : Fin 3 → V) deg3WallFn 0
      change f2DerivIter (![⟨a, hker_le ha⟩, ⟨b, hker_le hb⟩, ⟨c, hker_le hc⟩] : Fin 3 → V)
        (fun z : V => deg3WallFn (V.subtype z + x₀)) 0 = 0 at h0
      rw [hcomp] at h0
      change f2Deriv a (f2Deriv b (f2Deriv c deg3WallFn)) (0 + x₀) = 0 at h0
      rw [zero_add, f2Deriv_three_deg3WallFn, hval] at h0
      exact absurd h0 (by decide)
    -- Pure algebraic witness construction in terms of `c_i := L (Pi.single i 1)`!
    let e : Fin 6 → (Fin 6 → ZMod 2) := fun i => Pi.single i 1
    let w : Fin 6 → ZMod 2 := fun i => L (e i)
    -- Helper: evaluate `T₁(a, b, c)` cleanly on `e i` and sums of `e i`
    rcases zmod2_eq_zero_or_one (w 4) with hw4 | hw4
    · -- Case 1: `w 4 = 0`, so `e 4 ∈ ker L`!
      rcases zmod2_eq_zero_or_one (w 0) with hw0 | hw0 <;>
      rcases zmod2_eq_zero_or_one (w 1) with hw1 | hw1
      · -- (w 0, w 1) = (0, 0): take `e 0, e 1, e 4`!
        refine ⟨e 0, e 1, e 4, hw0, hw1, hw4, ?_⟩; decide
      · -- (w 0, w 1) = (0, 1):
        rcases zmod2_eq_zero_or_one (w 2) with hw2 | hw2
        · rcases zmod2_eq_zero_or_one (w 3) with hw3 | hw3
          · -- `w 0 = w 2 = w 3 = 0`: take `e 0, e 2, e 3`!
            refine ⟨e 0, e 2, e 3, hw0, hw2, hw3, ?_⟩; decide
          · -- `w 3 = 1`: take `e 0, e 1 + e 3, e 4`!
            refine ⟨e 0, e 1 + e 3, e 4, hw0, by rw [map_add]; change w 1 + w 3 = 0; rw [hw1, hw3]; rfl, hw4, ?_⟩
            decide
        · -- `w 2 = 1`: take `e 0, e 1 + e 2, e 4`!
          refine ⟨e 0, e 1 + e 2, e 4, hw0, by rw [map_add]; change w 1 + w 2 = 0; rw [hw1, hw2]; rfl, hw4, ?_⟩
          decide
      · -- (w 0, w 1) = (1, 0):
        rcases zmod2_eq_zero_or_one (w 2) with hw2 | hw2
        · rcases zmod2_eq_zero_or_one (w 5) with hw5 | hw5
          · -- `w 1 = w 2 = w 5 = 0`: take `e 1, e 2, e 5`!
            refine ⟨e 1, e 2, e 5, hw1, hw2, hw5, ?_⟩; decide
          · -- `w 5 = 1`: take `e 0 + e 5, e 1, e 4`!
            refine ⟨e 0 + e 5, e 1, e 4, by rw [map_add]; change w 0 + w 5 = 0; rw [hw0, hw5]; rfl, hw1, hw4, ?_⟩
            decide
        · -- `w 2 = 1`: take `e 0 + e 2, e 1, e 4`!
          refine ⟨e 0 + e 2, e 1, e 4, by rw [map_add]; change w 0 + w 2 = 0; rw [hw0, hw2]; rfl, hw1, hw4, ?_⟩
          decide
      · -- (w 0, w 1) = (1, 1): `e 0 + e 1 ∈ ker L`!
        have h01 : L (e 0 + e 1) = 0 := by rw [map_add]; change w 0 + w 1 = 0; rw [hw0, hw1]; rfl
        rcases zmod2_eq_zero_or_one (w 2) with hw2 | hw2
        · rcases zmod2_eq_zero_or_one (w 3) with hw3 | hw3
          · -- `w 2 = w 3 = 0`: take `e 0 + e 1, e 2, e 3`!
            refine ⟨e 0 + e 1, e 2, e 3, h01, hw2, hw3, ?_⟩; decide
          · -- `w 3 = 1`: take `e 0 + e 3, e 0 + e 1, e 4`!
            refine ⟨e 0 + e 3, e 0 + e 1, e 4, by rw [map_add]; change w 0 + w 3 = 0; rw [hw0, hw3]; rfl, h01, hw4, ?_⟩
            decide
        · -- `w 2 = 1`: take `e 0 + e 2, e 0 + e 1, e 4`!
          refine ⟨e 0 + e 2, e 0 + e 1, e 4, by rw [map_add]; change w 0 + w 2 = 0; rw [hw0, hw2]; rfl, h01, hw4, ?_⟩
          decide
    · -- Case 2: `w 4 = 1`! Take `v_0 = e 0 + w 0 • e 4`, `v_2 = e 2 + w 2 • e 4`, `v_3 = e 3 + w 3 • e 4`!
      -- All three have coordinate `1` equal to `0`, so ONLY `perm3 0 2 3` survives = `1`!
      let v0 : Fin 6 → ZMod 2 := e 0 + w 0 • e 4
      let v2 : Fin 6 → ZMod 2 := e 2 + w 2 • e 4
      let v3 : Fin 6 → ZMod 2 := e 3 + w 3 • e 4
      have hLv : ∀ i : Fin 6, L (e i + w i • e 4) = 0 := fun i => by
        rw [map_add, map_smul]; change w i + w i * w 4 = 0; rw [hw4, mul_one, zmod2_add_self]
      refine ⟨v0, v2, v3, hLv 0, hLv 2, hLv 3, ?_⟩
      have hv0 : v0 0 = 1 ∧ v0 1 = 0 ∧ v0 2 = 0 ∧ v0 3 = 0 := by
        simp [v0, e]
      have hv2 : v2 0 = 0 ∧ v2 1 = 0 ∧ v2 2 = 1 ∧ v2 3 = 0 := by
        simp [v2, e]
      have hv3 : v3 0 = 0 ∧ v3 1 = 0 ∧ v3 2 = 0 ∧ v3 3 = 1 := by
        simp [v3, e]
      simp [perm3, hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2,
        hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2,
        hv3.1, hv3.2.1, hv3.2.2.1, hv3.2.2.2]

/-- **`[FLAGSHIP WALL — UNIVERSAL LINEAR COEFFICIENT 2t FOR SIMULTANEOUS CUBIC AFFINE ERASURE]`:**
For EVERY `t : ℕ`, the `t` disjoint copies `z ↦ deg3WallFn (blockProj6 t b z)` (`b : Fin t`)
on `𝔽₂^{6t}` resist **EVERY** affine subspace `x₀ + V` of codimension **`< 2 * t`** for
simultaneously dropping all `t` functions to `IsDegLe 2`!
This proves optimality of the universal linear coefficient `2 * t` for simultaneous degree-3
to degree-2 affine erasure in general ambient dimension (`6 t` variables; inside the `2 n²`-variable
`MM_n` domain, `6 t ≤ 2 n²` accommodates `t ≤ n² / 3`, not `n² / 2`). Constructing an `MCProgram`
with `cubicSpanDim = t` from these `t` disjoint copies is an elementary separate step not
formalized in this theorem. -/
theorem deg3_disjoint_copies_resist_lt_2t_affine_cuts (t : ℕ)
    (V : Submodule (ZMod 2) (Fin (6 * t) → ZMod 2))
    (x₀ : Fin (6 * t) → ZMod 2)
    (hcodim : 6 * t - finrank (ZMod 2) V < 2 * t) :
    ∃ b : Fin t, ¬ IsDegLe 2 (fun y : V => deg3WallFn (blockProj6 t b (y.1 + x₀))) := by
  classical
  -- Map `V` into `∏ b : Fin t, R b` where `R b := V.map (blockProj6 t b)`!
  let R : Fin t → Submodule (ZMod 2) (Fin 6 → ZMod 2) := fun b => V.map (blockProj6 t b)
  let pack : V →ₗ[ZMod 2] (∀ b : Fin t, R b) :=
    { toFun := fun y b => ⟨blockProj6 t b y.1, y.1, y.2, rfl⟩
      map_add' := fun _ _ => by funext b; exact Subtype.ext (map_add (blockProj6 t b) _ _)
      map_smul' := fun s _ => by funext b; exact Subtype.ext (map_smul (blockProj6 t b) s _) }
  have hpack_inj : Function.Injective pack := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply Subtype.ext; funext idx
    let b : Fin t := ⟨idx.1 / 6, Nat.div_lt_of_lt_mul (by omega)⟩
    let j : Fin 6 := ⟨idx.1 % 6, Nat.mod_lt _ (by omega)⟩
    have hbj : blockProj6 t b y.1 j = 0 := by
      have hb0 := congrArg Subtype.val (congrFun hy b)
      exact congrFun hb0 j
    have hidx : (⟨6 * b.1 + j.1, by
        have hb : b.1 + 1 ≤ t := b.isLt; have hj : j.1 < 6 := j.isLt
        have : 6 * (b.1 + 1) ≤ 6 * t := Nat.mul_le_mul_left 6 hb; omega⟩ : Fin (6 * t)) = idx := by
      apply Fin.ext; dsimp [b, j]; exact Nat.div_add_mod idx.1 6
    have hy0 : y.1 idx = 0 := by simpa only [blockProj6, LinearMap.coe_mk, AddHom.coe_mk, hidx] using hbj
    exact hy0
  have hdimV_le : finrank (ZMod 2) V ≤ ∑ b : Fin t, finrank (ZMod 2) (R b) := by
    calc finrank (ZMod 2) V
        = finrank (ZMod 2) (LinearMap.range pack) := (LinearMap.finrank_range_of_inj hpack_inj).symm
      _ ≤ finrank (ZMod 2) (∀ b : Fin t, R b) := Submodule.finrank_le _
      _ = ∑ b : Fin t, finrank (ZMod 2) (R b) := Module.finrank_pi_fintype (ZMod 2)
  have hR_le : ∀ b : Fin t, finrank (ZMod 2) (R b) ≤ 6 := fun b => by
    have h := Submodule.finrank_le (R b); rwa [Module.finrank_fin_fun] at h
  have hsum_codim : ∑ b : Fin t, (6 - finrank (ZMod 2) (R b)) < 2 * t := by
    have hadd : (∑ b : Fin t, (6 - finrank (ZMod 2) (R b))) + (∑ b : Fin t, finrank (ZMod 2) (R b)) = 6 * t := by
      rw [← Finset.sum_add_distrib]
      calc ∑ b : Fin t, ((6 - finrank (ZMod 2) (R b)) + finrank (ZMod 2) (R b))
          = ∑ _b : Fin t, 6 := Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (hR_le b)
        _ = 6 * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  -- By pigeonhole, some block `b₀` has `6 - finrank (R b₀) ≤ 1`!
  have hex_b : ∃ b : Fin t, 6 - finrank (ZMod 2) (R b) ≤ 1 := by
    by_contra hall; push Not at hall
    have hge : 2 * t ≤ ∑ b : Fin t, (6 - finrank (ZMod 2) (R b)) := by
      calc 2 * t = ∑ _b : Fin t, 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ b : Fin t, (6 - finrank (ZMod 2) (R b)) := Finset.sum_le_sum fun b _ => hall b
    omega
  obtain ⟨b₀, hb₀⟩ := hex_b
  refine ⟨b₀, fun hdeg2 => ?_⟩
  -- Pull back along a linear right inverse `sec : R b₀ →ₗ V` of `blockProj6 t b₀|_V`!
  let projV : V →ₗ[ZMod 2] R b₀ :=
    { toFun := fun y => ⟨blockProj6 t b₀ y.1, y.1, y.2, rfl⟩
      map_add' := fun _ _ => Subtype.ext (map_add (blockProj6 t b₀) _ _)
      map_smul' := fun s _ => Subtype.ext (map_smul (blockProj6 t b₀) s _) }
  have hsurj : Function.Surjective projV := by
    rintro ⟨w, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective projV (LinearMap.range_eq_top.mpr hsurj)
  have hdeg_R : IsDegLe 2 (fun u : R b₀ => deg3WallFn (u.1 + blockProj6 t b₀ x₀)) := by
    have heq : (fun u : R b₀ => deg3WallFn (u.1 + blockProj6 t b₀ x₀)) =
        fun u : R b₀ => (fun y : V => deg3WallFn (blockProj6 t b₀ (y.1 + x₀))) (sec u) := by
      funext u
      have hu : blockProj6 t b₀ (sec u).1 = u.1 := congrArg Subtype.val (LinearMap.congr_fun hsec u)
      dsimp only
      rw [map_add (blockProj6 t b₀), hu]
    rw [heq]
    exact isDegLe_comp_linear sec (f := fun y : V => deg3WallFn (blockProj6 t b₀ (y.1 + x₀))) hdeg2
  exact deg3_single_gate_resists_one_affine_cut.2.2 (R b₀) (blockProj6 t b₀ x₀) hb₀ hdeg_R

end SharpCubicErasureWall


end MMBeyondHalfRM3.Proofs
