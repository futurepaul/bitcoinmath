module

public import Mathlib

/-! The order with basis `1, ω`, where `ω² = ω - (D+1)/4`. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open NumberField NumberField.InfinitePlace NumberField.Units QuadraticAlgebra

/-- Positive absolute value of an odd fundamental negative discriminant below −4. -/
structure Fundamental (D : ℕ) : Prop where
  large : 4 < D
  squarefree : Squarefree D
  residue : D % 4 = 3

def coeff (D : ℕ) : ℤ := -((D / 4 : ℕ) : ℤ) - 1

abbrev Order (D : ℕ) := QuadraticAlgebra ℤ (coeff D) 1
abbrev K (D : ℕ) := QuadraticAlgebra ℚ (coeff D) ((1 : ℤ) : ℚ)

instance nonsquare (D : ℕ) :
    Fact (¬ IsSquare (QuadraticAlgebra.discr (coeff D : ℚ) ((1 : ℤ) : ℚ))) := by
  constructor
  intro h
  have := h.nonneg
  rw [discr_intCast] at this
  have hneg : QuadraticAlgebra.discr (coeff D) 1 < 0 := by
    simp [QuadraticAlgebra.discr_def, coeff]
    omega
  exact (not_lt.mpr this) (by exact_mod_cast hneg)

instance numberField (D : ℕ) : NumberField (K D) :=
  NumberField.of_module_finite ℚ _

variable {D : ℕ} (h : Fundamental D)

theorem order_discr (hm : D % 4 = 3) : QuadraticAlgebra.discr (coeff D) 1 = -(D : ℤ) := by
  simp [QuadraticAlgebra.discr_def, coeff]
  omega

include h

theorem fundamental_discr : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (coeff D) 1) := by
  rw [order_discr h.residue, Int.isFundamentalDiscr_iff_squarefree]
  refine Or.inl ⟨by have := h.residue; omega, ?_⟩
  intro x hx
  apply (Int.squarefree_natCast.mpr h.squarefree)
  simpa using dvd_neg.mpr hx

/-- Identification of the full integer ring. -/
def orderEquiv (h : Fundamental D) : Order D ≃ₐ[ℤ] 𝓞 (K D) :=
  QuadraticAlgebra.Int.algEquivIntegralClosure (fundamental_discr h)

theorem root_sq : ∃ x : K D, x ^ 2 = -(D : K D) := by
  refine ⟨ω - star ω, ?_⟩
  rw [← QuadraticAlgebra.algebraMap_discr, QuadraticAlgebra.discr_intCast,
    order_discr h.residue]
  simp

theorem real_places : nrRealPlaces (K D) = 0 := by
  apply nrRealPlaces_eq_zero_iff.mpr
  constructor
  intro v
  apply not_isReal_iff_isComplex.mp
  intro hv
  obtain ⟨x, hx⟩ := root_sq h
  have e := congrArg (embedding_of_isReal hv) hx
  simp only [map_pow, map_neg, map_natCast] at e
  have : (0 : ℝ) < D := by exact_mod_cast (show 0 < D from lt_trans (by decide) h.large)
  linarith [sq_nonneg (embedding_of_isReal hv x)]

theorem complex_places : nrComplexPlaces (K D) = 1 := by
  have e := card_add_two_mul_card_eq_rank (K D)
  rw [real_places h, QuadraticAlgebra.finrank_eq_two] at e
  omega

omit h in
private theorem reg_single (F : Type) [Field F] [NumberField F]
    (hcard : Fintype.card (InfinitePlace F) = 1) : regulator F = 1 := by
  classical
  let v : InfinitePlace F := Classical.arbitrary _
  have empty : IsEmpty {w // w ≠ v} :=
    ⟨fun w ↦ w.2 ((Fintype.card_le_one_iff_subsingleton.mp hcard.le).elim _ _)⟩
  have hr : NumberField.Units.rank F = 0 := by simp [NumberField.Units.rank, hcard]
  let e : {w // w ≠ v} ≃ Fin (NumberField.Units.rank F) :=
    Fintype.equivFinOfCardEq (by rw [hr, Fintype.card_eq_zero_iff]; exact empty)
  rw [regulator_eq_det F v e]
  simp only [Matrix.det_isEmpty, abs_one]

theorem regulator_one : regulator (K D) = 1 := by
  apply reg_single
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, real_places h, complex_places h]

theorem order_unit (x : Order D) (hx : IsUnit x) : x = 1 ∨ x = -1 := by
  have hn := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hx
  have hb : x.norm ≤ 1 := by rcases Int.isUnit_iff.mp hn with e | e <;> omega
  have eq := four_mul_norm_eq x
  rw [order_discr h.residue] at eq
  have hi : x.im = 0 := by
    by_contra hi
    have hD := h.large
    have hi' : 1 ≤ x.im ^ 2 := by nlinarith [Int.one_le_abs hi, sq_abs x.im]
    nlinarith [sq_nonneg x.trace, mul_le_mul_of_nonneg_left hi' (Int.natCast_nonneg D)]
  rw [QuadraticAlgebra.norm_def, hi] at hn
  simp only [mul_zero, add_zero, sub_zero] at hn
  rcases Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left hn) with he | he
  · left; ext <;> simp [he, hi]
  · right; ext <;> simp [he, hi]

theorem torsion_two : torsionOrder (K D) = 2 := by
  classical
  let := Fintype.ofFinite (torsion (K D))
  rw [torsionOrder, Nat.card_eq_fintype_card]
  refine Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  let e := (orderEquiv h).symm
  have he := order_unit h _ (x.val.isUnit.map e)
  rw [← Units.val_inj, ← Units.val_inj]
  change (x.val.val = 1 ∨ x.val.val = -1)
  exact he.imp (fun hx ↦ e.injective (hx.trans (map_one e).symm))
    (fun hx ↦ e.injective (hx.trans (by simp)))

theorem field_discr : NumberField.discr (K D) = -(D : ℤ) := by
  let b := basis (coeff D) (1 : ℤ)
  rw [← NumberField.discr_eq_discr (K D) (b.map (orderEquiv h).toLinearEquiv)]
  exact (Algebra.discr_eq_discr_of_algEquiv b (orderEquiv h)).symm.trans
    (Algebra.discr_quadraticAlgebra.trans (order_discr h.residue))

theorem residue_formula :
    dedekindZeta_residue (K D) = Real.pi * (classNumber (K D) : ℝ) / Real.sqrt D := by
  rw [dedekindZeta_residue_def, real_places h, complex_places h, regulator_one h,
    torsion_two h, field_discr h]
  simp
  ring

end RhoFloor.Frontier.Track78
