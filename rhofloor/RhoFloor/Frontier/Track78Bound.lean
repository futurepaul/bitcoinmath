module

public import RhoFloor.Frontier.Track78Harnack
public import RhoFloor.Frontier.Track78Zeta
public import RhoFloor.Frontier.Track78P521

/-! A conditional lower bound with no other analytic inputs. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open NumberField Metric
open RhoFloor.BitcoinPQShrincsVsP521Floor

variable {D : ℕ} (h : Fundamental D)

private theorem disc_re {z : ℂ} (hz : z ∈ ball 0 (49/100)) :
    51/100 < (1 + z).re := by
  rw [Complex.add_re, Complex.one_re]
  linarith [Complex.abs_re_le_norm z, neg_le_abs z.re, mem_ball_zero_iff.mp hz]

include h in
private theorem disk_bound (Z : ℂ → ℂ) (hd : Differentiable ℂ Z)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta (K D) s)
    (z : ℂ) (hz : z ∈ ball 0 (49/100)) :
    ‖Z (1+z)‖ ≤ ‖Z 1‖ * Real.exp (height D) := by
  have hre := disc_re hz
  have hc := dedekindZeta_residue_pos (K D)
  have hd1 : 1 ≤ D := by have := h.large; omega
  have hh : (1 : ℝ) ≤ D := by exact_mod_cast hd1
  have hn := mem_ball_zero_iff.mp hz
  have hs : ‖1+z‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one]
    linarith
  have hb : ‖transform (coeffs D) (dedekindZeta_residue (K D)) (1 + z)‖ ≤
      errorCoeff D * 100 := by
    refine (transform_bound (norm_remainder h) (s := 1+z) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith), mul_assoc]
    exact le_mul_of_one_le_right (by unfold errorCoeff; positivity) (by linarith)
  rw [value_at_one _ _ hd he, Complex.norm_real, Real.norm_of_nonneg hc.le,
    continuation_eq h _ hd he (by linarith : 1/2 < (1+z).re), regular,
    add_sub_cancel_left, norm_mul]
  refine (mul_le_mul hs (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hD : 1 ≤ (D : ℝ) * Real.sqrt D := one_le_mul_of_one_le_of_one_le hh (sqrt_ge h)
  calc
    _ ≤ 2 * (dedekindZeta_residue (K D) + 1 * (errorCoeff D * 100)) := by
      gcongr
      linarith
    _ ≤ dedekindZeta_residue (K D) * (2000 * D * Real.sqrt D) := by
      unfold errorCoeff
      linarith [mul_le_mul_of_nonneg_left hD hc.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (height_bound hd1) hc.le

include h in
theorem residue_lower (erh : ExtendedRiemannHypothesis.Statement) :
    1 < (9/2) * Real.exp 1 * height D * dedekindZeta_residue (K D) := by
  obtain ⟨Z,hd,he,hz⟩ := erh (K D)
  let F : ℂ → ℂ := fun z ↦ Z (1+z)
  have hF : Differentiable ℂ F := by unfold F; fun_prop
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by have := h.large; omega)
  have hm : 8 ≤ height D := by unfold height; linarith [Real.log_nonneg hD]
  have hn : ∀ z ∈ ball 0 (49/100), F z ≠ 0 := by
    intro z hmem h0
    have hu := disc_re hmem
    have := hz (1+z) (by linarith) h0
    linarith
  have hu : ∀ z ∈ ball 0 (49/100), ‖F z‖ ≤ ‖F 0‖ * Real.exp (height D) := by
    simpa only [F, add_zero] using disk_bound h Z hd he
  have hl (t : ℝ) (ht : 0 < t) : t ≤ ‖F t‖ := by
    have heq : 1+(t : ℂ) = ((1+t : ℝ) : ℂ) := by push_cast; rfl
    unfold F
    rw [he _ (by simp [ht]), add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.le, heq]
    exact le_mul_of_one_le_right ht.le (zeta_ge_one D (by linarith))
  have hb := sample_lower hm hF.differentiableOn hn hu hl
  simpa only [F, add_zero, value_at_one _ _ hd he, Complex.norm_real, Real.norm_of_nonneg
    (dedekindZeta_residue_pos (K D)).le] using hb

include h in
theorem class_lower (erh : ExtendedRiemannHypothesis.Statement) :
    Real.sqrt D / (39 * height D) < (classNumber (K D) : ℝ) := by
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by have := h.large; omega)
  have hm : 0 < height D := by unfold height; linarith [Real.log_nonneg hd]
  have hs : 0 < Real.sqrt D := by linarith [sqrt_ge h]
  have hnum : 9/2 * Real.exp 1 * Real.pi ≤ 39 := by
    nlinarith [Real.exp_one_lt_d9, Real.pi_lt_d2, Real.exp_pos 1, Real.pi_pos]
  have hl := residue_lower h erh
  rw [residue_formula h, ← mul_div_assoc, lt_div_iff₀ hs, one_mul] at hl
  rw [div_lt_iff₀ (by positivity)]
  exact hl.trans_le (by
    linarith [mul_le_mul_of_nonneg_right hnum
      (show 0 ≤ height D * classNumber (K D) by positivity)])

private theorem bit_size {n : ℕ} (hsmall : n < 2^523)
    (hlarge : (22000 * (2 : ℕ)^247)^2 < n) :
    22000 * (2 : ℝ)^247 < Real.sqrt n ∧ height n < 560 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    exact_mod_cast hlarge
  · have hp : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hlarge
    have hl := Real.log_lt_log hp (show (n : ℝ) < 2^523 by exact_mod_cast hsmall)
    rw [Real.log_pow] at hl
    unfold height
    norm_num at hl
    linarith [Real.log_two_lt_d9]

theorem p521_size :
    22000 * (2 : ℝ)^247 < Real.sqrt p521_cm_disc ∧ height p521_cm_disc < 560 :=
  bit_size (by decide +kernel) (by decide +kernel)

theorem p521_class_gt_247 (erh : ExtendedRiemannHypothesis.Statement) :
    2^247 < classNumber K521 := by
  have hl := class_lower p521_fundamental erh
  have hm : 0 < height p521_cm_disc := by
    have : (1 : ℝ) ≤ p521_cm_disc := by
      exact_mod_cast (show 1 ≤ p521_cm_disc by decide +kernel)
    unfold height
    linarith [Real.log_nonneg this]
  have hb : (2 : ℝ)^247 < (classNumber K521 : ℝ) := by
    apply lt_trans _ hl
    rw [lt_div_iff₀ (by positivity)]
    apply lt_trans _ p521_size.1
    have he := mul_lt_mul_of_pos_left p521_size.2 (by positivity : (0 : ℝ) < 2^247)
    linarith
  exact_mod_cast hb

end RhoFloor.Frontier.Track78
