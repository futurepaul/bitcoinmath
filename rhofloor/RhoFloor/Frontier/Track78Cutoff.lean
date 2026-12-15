module

public import RhoFloor.Frontier.Track78Bound
public import RhoFloor.Frontier.Track78Taylor

/-! An ERH bound with explicit dependence on the Taylor cutoff. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open NumberField Metric
open RhoFloor.BitcoinPQShrincsVsP521Floor

variable {D : ℕ} (h : Fundamental D)

include h in
private theorem circle_bound (Z : ℂ → ℂ) (hd : Differentiable ℂ Z)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta (K D) s)
    (hc1 : dedekindZeta_residue (K D) ≤ 1)
    (z : ℂ) (hz : z ∈ sphere 0 (149/100)) :
    ‖Z (2-z)‖ ≤ Real.exp (height D + 2) := by
  have hn := mem_sphere_zero_iff_norm.mp hz
  have hre : 51/100 ≤ (2-z).re := by
    norm_num
    linarith [Complex.re_le_norm z]
  have hc := dedekindZeta_residue_pos (K D)
  have hd1 : 1 ≤ D := by have := h.large; omega
  have hh : (1 : ℝ) ≤ D := by exact_mod_cast hd1
  have hs : ‖2-z‖ ≤ 4 := by
    apply (norm_sub_le _ _).trans
    norm_num
    linarith
  have hs' : ‖2-z-1‖ ≤ 3 := by
    rw [show (2:ℂ)-z-1 = 1-z by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith
  have hb : ‖transform (coeffs D) (dedekindZeta_residue (K D)) (2-z)‖ ≤
      errorCoeff D * 100 := by
    refine (transform_bound (norm_remainder h) (s := 2-z) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith), mul_assoc]
    exact le_mul_of_one_le_right (by unfold errorCoeff; positivity) (by linarith)
  rw [continuation_eq h _ hd he (by linarith : 1/2 < (2-z).re), regular,
    norm_mul, Real.exp_add]
  refine (mul_le_mul hs (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hD : 1 ≤ (D : ℝ) * Real.sqrt D := one_le_mul_of_one_le_of_one_le hh (sqrt_ge h)
  have e : 6 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  calc
    _ ≤ 4 * (1 + 3 * (errorCoeff D * 100)) := by gcongr
    _ ≤ 2000 * D * Real.sqrt D * 6 := by
      unfold errorCoeff
      linarith [mul_le_mul_of_nonneg_right hc1 (zero_le_one.trans hD)]
    _ ≤ _ := by gcongr; exact height_bound hd1

include h in
theorem residue_cutoff (erh : ExtendedRiemannHypothesis.Statement) (k : ℕ) :
    -(harmonic k:ℝ) - tailCost (height D + 2) k ≤ Real.log (dedekindZeta_residue (K D)) := by
  by_cases hc : dedekindZeta_residue (K D) ≤ 1
  swap
  · have hh : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by have := h.large; omega)
    have hp : 0 ≤ height D + 2 := by unfold height; linarith [Real.log_nonneg hh]
    have hn : (0:ℝ) ≤ harmonic k := by simp [harmonic]; positivity
    have ht : 0 ≤ tailCost (height D + 2) k := by unfold tailCost; positivity
    linarith [Real.log_nonneg (le_of_not_ge hc)]
  obtain ⟨Z,hd,he,hz⟩ := erh (K D)
  let F : ℂ → ℂ := fun z ↦ Z (2-z)
  have hF : Differentiable ℂ F := by unfold F; fun_prop
  have h0 : ∀ z ∈ ball (0:ℂ) (3/2), F z ≠ 0 := by
    intro z hmem hzero
    have hu : 1/2 < (2-z).re := by
      norm_num
      linarith [Complex.re_le_norm z, mem_ball_zero_iff.mp hmem]
    exact hu.ne' (hz (2-z) (by linarith) hzero)
  obtain ⟨g,hg,hl,hex⟩ := disc_log (by norm_num : (0:ℝ) < 3/2) hF.differentiableOn h0
  have hb : 0 ≤ (g 0).re := by
    rw [hl 0 (mem_ball_self (by norm_num))]
    apply Real.log_nonneg
    unfold F
    rw [sub_zero, he _ (by norm_num), show (2:ℂ)-1 = 1 by norm_num, one_mul]
    simpa using zeta_ge_one D (show (1:ℝ) < 2 by norm_num)
  have hu : ∀ z ∈ sphere 0 (149/100), (g z).re ≤ height D + 2 := by
    intro z hmem
    have hz' : z ∈ ball (0:ℂ) (3/2) :=
      closedBall_subset_ball (by norm_num) (sphere_subset_closedBall hmem)
    rw [hl z hz', Real.log_le_iff_le_exp (norm_pos_iff.mpr (h0 z hz'))]
    exact circle_bound h Z hd he hc z hmem
  have hs : U ⊆ ball (0:ℂ) (3/2) := ball_subset_ball (by norm_num)
  have he' (z : ℂ) (hm : z ∈ U) : Complex.exp (g z) = (1-z)*dedekindZeta (K D) (2-z) := by
    rw [hex z (hs hm)]
    unfold F
    rw [he _ (by norm_num; linarith [Complex.re_le_norm z, mem_ball_zero_iff.mp hm]),
      show (2:ℂ)-z-1 = 1-z by ring]
  have ht := taylor_lower g hg hb _ hu (initial_bound D g (hg.mono hs) he') k
  rw [hl 1 (by simp; norm_num)] at ht
  simpa only [F, show (2:ℂ)-1 = 1 by norm_num, value_at_one _ _ hd he, Complex.norm_real,
    Real.norm_of_nonneg (dedekindZeta_residue_pos (K D)).le] using ht

theorem p521_log_bound (erh : ExtendedRiemannHypothesis.Statement) :
    -4 < Real.log (dedekindZeta_residue K521) := by
  apply lt_of_lt_of_le _ (residue_cutoff p521_fundamental erh 27)
  have ha : (harmonic 27:ℝ) < 39/10 := by norm_num [harmonic, Finset.sum_range_succ]
  have ht : tailCost (height p521_cm_disc + 2) 27 < 1/10 := by
    unfold tailCost
    apply lt_of_le_of_lt (b := 2 * (560 + 2) * (100/149:ℝ)^(27+1) / (1-100/149))
    · gcongr
      exact p521_size.2.le
    · norm_num
  linarith

theorem p521_class_gt_254 (erh : ExtendedRiemannHypothesis.Statement) :
    2^254 < classNumber K521 := by
  have he : Real.exp 4 < 55 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4)
      (by norm_num)
  have hp : 0 < Real.sqrt p521_cm_disc := by linarith [sqrt_ge p521_fundamental]
  have hl := p521_log_bound erh
  rw [Real.lt_log_iff_exp_lt (dedekindZeta_residue_pos K521), Real.exp_neg,
    residue_formula p521_fundamental, lt_div_iff₀ hp, inv_mul_lt_iff₀ (Real.exp_pos _)] at hl
  have hs : 174 * (2:ℝ)^254 < Real.sqrt p521_cm_disc := by
    apply Real.lt_sqrt_of_sq_lt
    exact_mod_cast (show (174 * (2:ℕ)^254)^2 < p521_cm_disc by decide +kernel)
  have hpi : Real.exp 4 * Real.pi < 174 := by
    nlinarith [Real.pi_lt_d2, Real.exp_pos 4, Real.pi_pos]
  have hh : (2:ℝ)^254 < (classNumber K521 : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hpi.le (Nat.cast_nonneg (α := ℝ) (classNumber K521))]
  exact_mod_cast hh

end RhoFloor.Frontier.Track78
