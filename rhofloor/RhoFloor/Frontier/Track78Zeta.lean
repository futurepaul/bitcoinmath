module

public import RhoFloor.Frontier.Track78Estimate
public import RhoFloor.Frontier.Track78Mellin

/-! From the norm-counting discrepancy to a bound on the entire continuation. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open NumberField Ideal Asymptotics Filter Finset
open scoped Topology nonZeroDivisors ComplexOrder

variable {D : ℕ}

def coeffs (D n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 (K D)) // absNorm I = n}

theorem coeffs_sum (D n : ℕ) :
    ∑ k ∈ Icc 1 n, coeffs D k = (Nat.card {I : NI D // absNorm I.val ≤ n} : ℝ) := by
  unfold coeffs
  rw [← Nat.cast_sum]
  congr 1
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 (K D)) // absNorm I = 0} by simp,
    sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem coeffs_bigO (D : ℕ) :
    (fun n ↦ ∑ k ∈ Icc 1 n, coeffs D k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
  apply isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := dedekindZeta_residue (K D))
  simpa only [coeffs_sum, Real.rpow_one, Function.comp_def, Nat.cast_le,
    RCLike.ofReal_real_eq_id, id_eq, dedekindZeta_residue_def] using!
    (NumberField.Ideal.tendsto_norm_le_div_atTop₀ (K D)).comp tendsto_natCast_atTop_atTop

theorem sum_classes (D : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ k ∈ Icc 1 ⌊s⌋₊, coeffs D k = ∑ C : Cl D, (classCount C s : ℝ) := by
  classical
  rw [coeffs_sum]
  simp_rw [Nat.le_floor_iff hs]
  have : Fintype {I : NI D // absNorm I.val ≤ s} := by
    simp_rw [← Nat.le_floor_iff hs]
    exact @Fintype.ofFinite _ (Ring.HasFiniteQuotients.finite_absNorm_le₀ ⌊s⌋₊)
  let e := fun C : Cl D ↦ Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : NI D ↦ absNorm I.val ≤ s) (fun I ↦ ClassGroup.mk0 I = C)
  simp_rw [classCount, ← Nat.card_congr (e _), Nat.card_eq_fintype_card, Fintype.subtype_card]
  rw [Fintype.card, card_eq_sum_card_fiberwise (f := fun I ↦ ClassGroup.mk0 I.val)
    (t := univ) (fun _ _ ↦ mem_univ _), Nat.cast_sum]

def errorCoeff (D : ℕ) := 9 * dedekindZeta_residue (K D) * D * Real.sqrt D

theorem norm_remainder (h : Fundamental D) (s : ℝ) (hs : 1 ≤ s) :
    ‖remainder (coeffs D) (dedekindZeta_residue (K D)) s‖ ≤ errorCoeff D * Real.sqrt s := by
  have hc : dedekindZeta_residue (K D) = classNumber (K D) * mainCoeff D := by
    rw [residue_formula h, mainCoeff]; ring
  have he := Finset.abs_sum_le_sum_abs (fun C : Cl D ↦ (classCount C s : ℝ) - mainCoeff D*s)
    univ
  have hl := he.trans (Finset.sum_le_sum fun C _ ↦ class_discrepancy h C hs)
  rw [sum_sub_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at hl
  rw [remainder, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sum_classes D (zero_le_one.trans hs),
    errorCoeff, hc, mul_assoc (classNumber (K D) : ℝ)]
  exact hl.trans_eq (by unfold classNumber Cl; ring)

theorem zeta_series (D : ℕ) (s : ℂ) :
    dedekindZeta (K D) s = LSeries (fun n ↦ (coeffs D n : ℂ)) s := by
  simp [dedekindZeta, coeffs]

theorem zeta_ge_one (D : ℕ) {x : ℝ} (hx : 1 < x) : 1 ≤ ‖dedekindZeta (K D) x‖ := by
  have hpos (n : ℕ) : 0 ≤ coeffs D n := Nat.cast_nonneg _
  have hs : LSeriesSummable (fun n ↦ (coeffs D n : ℂ)) (x : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (coeffs_bigO D) hpos zero_le_one hx
  have ho : coeffs D 1 = 1 := by
    simp [coeffs, Ideal.absNorm_eq_one_iff]
  rw [zeta_series]
  apply le_trans _ (Complex.re_le_norm _)
  rw [LSeries, Complex.re_tsum hs]
  have hnn (n : ℕ) : 0 ≤ (LSeries.term (fun n ↦ (coeffs D n : ℂ)) x n).re :=
    (LSeries.term_nonneg (a := fun n ↦ (coeffs D n : ℂ)) (n := n)
      (by simp [Complex.le_def, hpos n]) x).1
  simpa [LSeries.term_def, ho] using
    (Complex.hasSum_re hs.hasSum).summable.le_tsum 1 (fun n _ ↦ hnn n)

theorem continuation_eq (h : Fundamental D) (Z : ℂ → ℂ) (hd : Differentiable ℂ Z)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta (K D) s)
    {s : ℂ} (hs : 1/2 < s.re) :
    Z s = regular (coeffs D) (dedekindZeta_residue (K D)) s := by
  let U : Set ℂ := {z | 1/2 < z.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear (1/2)
  have ha : DifferentiableOn ℂ (regular (coeffs D) (dedekindZeta_residue (K D))) U := by
    intro t ht
    have ht' := transform_analytic (norm_remainder h) (s := t) ht
    unfold regular
    exact (differentiableAt_id.mul ((differentiableAt_const _).add
      ((differentiableAt_id.sub_const _).mul ht'))).differentiableWithinAt
  have h₂ : (2 : ℂ) ∈ U := by simp [U]; norm_num
  refine (hd.differentiableOn.analyticOnNhd hu).eqOn_of_preconnected_of_eventuallyEq
    (ha.analyticOnNhd hu) hc.isPreconnected h₂ ?_ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)] with t ht
  rw [he _ ht, zeta_series, regular_eq (coeffs_bigO D) (fun _ ↦ Nat.cast_nonneg _)
    (norm_remainder h) ht]

end RhoFloor.Frontier.Track78
