module
public import RhoFloor.Frontier.Track109Oracle
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Filter Topology

theorem polynomial_window (C : ℝ) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, C*(300*j : ℝ)^k ≤ 2^j := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul
    (C*300^k)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with j hj
  rw [mul_pow,← mul_assoc,← div_le_one (by positivity : (0:ℝ) < 2^j),mul_div_assoc]
  exact hj.le

-- At n = 300j write Q = 2^j. The displayed ratios are relative to
-- epsilon = Q^(-12), even allowing the query budget to grow up to Q.
theorem deletion_ratio {Q s : ℝ} (large : 2 ≤ Q) (size : s ≤ Q) :
    (1/((1/Q^25)^2*Q^100) + 2*s*(1/Q^25)) / (1/Q^12) ≤ 3/Q^12 := by
  have h : 0 < Q := by linarith
  have z : 1 ≤ Q^26 := one_le_pow₀ (by linarith)
  have e : 1/((1/Q^25)^2*Q^100) = 1/Q^50 := by field_simp
  rw [e]
  calc
    _ ≤ (1/Q^50 + 2*Q*(1/Q^25)) / (1/Q^12) := by gcongr
    _ = (1/Q^26+2)/Q^12 := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) z]

theorem deletion_vanishes (s : ℕ → ℝ) (nonneg : ∀ j, 0 ≤ s j)
    (bound : ∀ᶠ j in atTop, s j ≤ (2:ℝ)^j) :
    Tendsto (fun j : ℕ =>
      let Q := (2:ℝ)^j
      (1/((1/Q^25)^2*Q^100) + 2*s j*(1/Q^25)) / (1/Q^12)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)^12)
    (by norm_num)).const_mul 3
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards with j
    dsimp
    have := nonneg j
    positivity
  filter_upwards [bound,eventually_ge_atTop 1] with j hj one
  have large := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) one
  rw [pow_one] at large
  simpa only [one_mul,one_div,inv_pow,← pow_mul,mul_comm 12 j,div_eq_mul_inv] using deletion_ratio large hj

theorem poison_bill {Q s groups p : ℝ} (large : 2 ≤ Q) (size : s ≤ Q)
    (ns : 0 ≤ s) (count : groups ≤ Q) (ng : 0 ≤ groups)
    (rate : p ≤ Q^100/Q^300) :
    1/((1/Q^25)^2*Q^100) + groups*(s*p + s*Q^100/(Q^300-Q^100)) ≤ 2*(1/Q^12) := by
  have h : 0 < Q := by linarith
  have a : Q^300-Q^100 ≥ Q^300/2 := by
    have u : 2 ≤ Q^200 := large.trans (by simpa using pow_le_pow_right₀ (show 1 ≤ Q by linarith) (show 1 ≤ 200 by decide))
    rw [show Q^300 = Q^100*Q^200 by ring]
    nlinarith [show 0 < Q^100 by positivity]
  have e : 1/((1/Q^25)^2*Q^100) = 1/Q^50 := by field_simp
  have u : s*p ≤ Q*(Q^100/Q^300) :=
    (mul_le_mul_of_nonneg_left rate ns).trans (mul_le_mul_of_nonneg_right size (by positivity))
  have v : s*Q^100/(Q^300-Q^100) ≤ Q*Q^100/(Q^300/2) := by gcongr
  rw [e]
  apply le_trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add u v) ng).trans
    (mul_le_mul_of_nonneg_right count (by positivity))))
  rw [show Q*(Q*(Q^100/Q^300)+Q*Q^100/(Q^300/2)) = 3/Q^198 by field_simp; ring]
  have l : 1/Q^50 ≤ 1/Q^12 := by gcongr <;> linarith
  have t : 3/Q^198 ≤ 1/Q^12 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,show Q^198 = Q^186*Q^12 by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (by norm_num : (3:ℝ) ≤ 2^186) (pow_le_pow_left₀ (by norm_num) large _)
  linarith

theorem multirow_scale {Q s l : ℝ} (large : 2 ≤ Q) (budget : s ≤ Q) (nl : 0 ≤ l)
    (floor : Q^300*(1/Q^12) ≤ 1000*s*(l+1)) :
    Q^275/1000 - 1 ≤ (1/Q^12)*l := by
  have h : 0 < Q := by linarith
  have f := floor.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left budget
    (by norm_num : (0:ℝ) ≤ 1000)) (by linarith))
  have k : Q^287 ≤ 1000*(l+1) := by
    apply le_of_mul_le_mul_left _ h
    calc
      _ = Q^300 * (1/Q^12) := by field_simp
      _ ≤ _ := f.trans_eq (by ring)
  have w := one_le_pow₀ (n := 12) (show 1 ≤ Q by linarith)
  field_simp
  nlinarith [show Q^275*Q^12 = Q^287 by ring]

end RhoFloor.Track109
