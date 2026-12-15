module

public import RhoFloor.Frontier.Track77Cuts

@[expose] public section
noncomputable section
namespace RhoFloor.Track77
open Real

/-- Integer power certificates avoid evaluating transcendental functions. -/
theorem log_certificate {a d b p q : ℕ} {t : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hb : 1 < b) (hq : 0 < q)
    (hc : a^q < d^q * b^p) (ht : (p:ℝ) ≤ 2 * q * t) :
    binary ((a:ℝ)/d) b < t := by
  have bp : (1:ℝ) < b := by exact_mod_cast hb
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have hh : ((a:ℝ)/d)^q < (b:ℝ)^p := by
    rw [div_pow,div_lt_iff₀ (by positivity),mul_comm]
    exact_mod_cast hc
  have hl := log_lt_log (by positivity) hh
  rw [log_pow, log_pow] at hl
  have hp := log_pos bp
  apply (div_lt_iff₀ (by positivity : 0 < 2 * log (b:ℝ))).mpr
  apply lt_of_mul_lt_mul_left _ qp.le
  linarith [mul_le_mul_of_nonneg_right ht hp.le]

theorem bh_raw_numeric : binary (5/3) 5 < 0.1587 := by
  exact_mod_cast log_certificate (a := 5) (d := 3) (b := 5) (p := 166) (q := 523)
    (t := 0.1587) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num)

theorem bh_pad_numeric : binary (7/5) 7 < 0.0865 := by
  exact_mod_cast log_certificate (a := 7) (d := 5) (b := 7) (p := 23) (q := 133)
    (t := 0.0865) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num)

theorem pg9_raw_numeric : binary (157/147) 5 < 0.0205 := by
  exact_mod_cast log_certificate (a := 157) (d := 147) (b := 5) (p := 5) (q := 122)
    (t := 0.0205) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num)

theorem pg9_pad_numeric : binary (1099/1049) 7 < 0.0120 := by
  exact_mod_cast log_certificate (a := 1099) (d := 1049) (b := 7) (p := 3) (q := 125)
    (t := 0.0120) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num)

theorem wire_numeric : binary (5/4) 4 < 0.0805 := by
  exact_mod_cast log_certificate (a := 5) (d := 4) (b := 4) (p := 33) (q := 205)
    (t := 0.0805) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num)

end RhoFloor.Track77
