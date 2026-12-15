module

public import RhoFloor.Frontier.Track78Cutoff

/-! Choosing the cutoff proportional to log log D gives the Littlewood scale.
The floor on the logarithm keeps the estimate valid down to D = 7. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open Real NumberField
open RhoFloor.BitcoinPQShrincsVsP521Floor

private theorem exp_upper {x b : ℝ} (hb : 0 < b) (m n : ℕ) (hm : m ≠ 0)
    (he : m*x = n*(1:ℝ)) (hp : (2.719:ℝ)^n < b^m) : exp x < b := by
  rw [← pow_lt_pow_iff_left₀ (exp_pos x).le hb.le hm, ← exp_nat_mul, he, exp_nat_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9]) _) hp

private theorem harmonic_estimate {k : ℕ} (hk : 25 ≤ k) :
    (harmonic k:ℝ) ≤ log k + 62/100 := by
  have hm := strictAnti_eulerMascheroniSeq'.antitone hk
  have hh : (harmonic 25:ℝ) ≤ 382/100 := by norm_num [harmonic, Finset.sum_range_succ]
  have hl : 16/5 < log 25 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact exp_upper (by norm_num) 5 16 (by decide) (by norm_num) (by norm_num)
  have hn : k ≠ 0 := by omega
  simp only [eulerMascheroniSeq', hn, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat] at hm
  linarith

private theorem log_radius : 398/1000 ≤ log (149/100) := by
  have he : exp (5*(398/1000)) * (1 + 1/100) ≤ exp (1+1) := by
    rw [show (1:ℝ)+1 = 5*(398/1000) + 1/100 by norm_num, exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (1/100)]) (exp_pos _).le
  rw [exp_add] at he
  have h : exp (5*(398/1000)) ≤ (149/100:ℝ)^5 := by
    nlinarith [exp_one_lt_d9, exp_pos 1]
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow] at h
  norm_num at h
  linarith

private theorem exp_lower : 100 < exp (14/3) := by
  rw [← pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 100) (exp_pos _).le
    (by decide : (3:ℕ) ≠ 0), ← exp_nat_mul, show (↑(3:ℕ):ℝ)*(14/3) = (14:ℕ)*(1:ℝ) by norm_num,
    exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num : (100:ℝ)^3 < (2.718:ℝ)^14)
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

private theorem tail_estimate {D : ℕ} {u : ℝ} (hu : 57/10 ≤ u)
    (hd : log D ≤ exp u) : tailCost (height D + 2) ⌊46/10*u⌋₊ ≤ 1/10 := by
  let k := ⌊46/10*u⌋₊
  have h : 100 < exp u := exp_lower.trans_le (exp_monotone (by linarith))
  have h1 : 2 * (height D + 2) / (1-100/149) ≤ 10 * exp u := by
    unfold height
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hk : 46/10*u < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : (100/149:ℝ)^(k+1) ≤ exp (-(u+14/3)) := by
    rw [show (100/149:ℝ) = (149/100)⁻¹ by norm_num, inv_pow, exp_neg]
    rw [← one_div, ← one_div (exp _)]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [← le_log_iff_exp_le (by positivity), log_pow, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left log_radius (by positivity : 0 ≤ (k:ℝ)+1)]
  rw [tailCost, mul_div_right_comm]
  refine (mul_le_mul h1 hr (by positivity) (by positivity)).trans ?_
  rw [exp_neg, exp_add]
  have hp := exp_pos u
  field_simp
  linarith [exp_lower]

def logScale (D : ℕ) := max (57/10) (log (log D))

variable {D : ℕ} (h : Fundamental D)

include h in
theorem littlewood_residue (erh : ExtendedRiemannHypothesis.Statement) :
    1 < (207/100) * (46/10 * logScale D) * dedekindZeta_residue (K D) := by
  let u := logScale D
  have hu : 57/10 ≤ u := le_max_left _ _
  have hd : log D ≤ exp u := by
    have hD : 1 < (D:ℝ) := by exact_mod_cast (show 1 < D by have := h.large; omega)
    exact (log_le_iff_le_exp (log_pos hD)).mp (le_max_right _ _)
  let k := ⌊46/10*u⌋₊
  have hk : 25 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc := dedekindZeta_residue_pos (K D)
  have hl : 0 ≤ 72/100 + log k + log (dedekindZeta_residue (K D)) := by
    have ht : tailCost (height D + 2) k ≤ 1/10 := tail_estimate hu hd
    linarith [residue_cutoff h erh k, harmonic_estimate hk]
  have he := exp_monotone hl
  rw [exp_zero, exp_add, exp_add, exp_log hk', exp_log hc] at he
  have ha : exp (72/100) < 207/100 :=
    exp_upper (by norm_num) 25 18 (by decide) (by norm_num) (by norm_num)
  have hb : (k:ℝ) ≤ 46/10*u := Nat.floor_le (by linarith)
  apply lt_of_le_of_lt he
  exact mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_right ha hk').trans_le
    (mul_le_mul_of_nonneg_left hb (by norm_num))) hc

include h in
theorem littlewood_class (erh : ExtendedRiemannHypothesis.Statement) :
    Real.sqrt D / (30 * logScale D) < (classNumber (K D) : ℝ) := by
  have hu : 0 < logScale D := lt_max_of_lt_left (by norm_num)
  have hs : 0 < Real.sqrt D := by linarith [sqrt_ge h]
  have hl := littlewood_residue h erh
  rw [residue_formula h, ← mul_div_assoc, lt_div_iff₀ hs, one_mul] at hl
  rw [div_lt_iff₀ (by positivity)]
  have hp : (207/100)*(46/10)*π ≤ 30 := by linarith [pi_lt_d4]
  linarith [mul_le_mul_of_nonneg_right hp
    (show 0 ≤ logScale D * classNumber (K D) by positivity)]

include h in
theorem littlewood_class_large (erh : ExtendedRiemannHypothesis.Statement)
    (hD : 57/10 ≤ log (log D)) :
    Real.sqrt D / (30 * log (log D)) < (classNumber (K D) : ℝ) := by
  simpa only [logScale, max_eq_right hD] using littlewood_class h erh

private theorem loglog_range {n : ℕ} (h1 : 2^522 < n) (h2 : n < 2^523) :
    57/10 ≤ log (log n) ∧ log (log n) < 119/20 := by
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := log_lt_log (by positivity) (show (2:ℝ)^522 < n by exact_mod_cast h1)
  have hu := log_lt_log (by positivity) (show (n:ℝ) < 2^523 by exact_mod_cast h2)
  rw [log_pow] at hl hu
  norm_num at hl hu
  rw [le_log_iff_exp_le (log_pos hn), log_lt_iff_lt_exp (log_pos hn)]
  constructor
  · apply le_trans (b := 320)
    · exact (exp_upper (by norm_num) 10 57 (by decide) (by norm_num) (by norm_num)).le
    linarith [log_two_gt_d9]
  · apply lt_trans (b := 365)
    · linarith [log_two_lt_d9]
    rw [← pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 365) (exp_pos _).le
      (by decide : (20:ℕ) ≠ 0), ← exp_nat_mul,
      show (↑(20:ℕ):ℝ)*(119/20) = (119:ℕ)*(1:ℝ) by norm_num, exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (365:ℝ)^20 < (2.7:ℝ)^119)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

theorem p521_littlewood (erh : ExtendedRiemannHypothesis.Statement) :
    (2:ℝ)^254 < Real.sqrt p521_cm_disc / (30 * log (log p521_cm_disc)) ∧
    Real.sqrt p521_cm_disc / (30 * log (log p521_cm_disc)) < (classNumber K521 : ℝ) := by
  obtain ⟨hl,hu⟩ := loglog_range (n := p521_cm_disc) (by decide +kernel) (by decide +kernel)
  refine ⟨?_, littlewood_class_large p521_fundamental erh hl⟩
  rw [lt_div_iff₀ (by linarith)]
  have hs : 179 * (2:ℝ)^254 < Real.sqrt p521_cm_disc := by
    apply Real.lt_sqrt_of_sq_lt
    exact_mod_cast (show (179 * (2:ℕ)^254)^2 < p521_cm_disc by decide +kernel)
  linarith

/-- Specialize the factorization version of the crater question to the field. -/
theorem p521_crater_gt_254 (erh : ExtendedRiemannHypothesis.Statement)
    {D_K f : ℕ} (hfac : p521_cm_disc = D_K * f ^ 2) :
    2 ^ 254 < classNumber (K D_K) := by
  rw [(RhoFloor.XedniLiftingAndERHRigidity.p521_exact_conductor_one hfac).2.1]
  exact p521_class_gt_254 erh

end RhoFloor.Frontier.Track78
