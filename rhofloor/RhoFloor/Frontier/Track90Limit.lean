module

public import RhoFloor.Frontier.Track90Rows
public import RhoFloor.Frontier.Track90Ceilings

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

open Filter Topology

private theorem two_rows (k : ℕ) : 2 ≤ rowSum k := by
  have h₁ : 2 ≤ ∑ i ∈ range (k+1-2*0+1), (k+1).choose i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono
      (show 2 ≤ k+1-2*0+1 by omega)) (fun _ _ _ => Nat.zero_le _))
    simp [sum_range_succ]; omega
  have h₂ := single_le_sum (s := range ((k+1)/2+1)) (f := fun j => (k-1).choose j *
    ∑ i ∈ range (k+1-2*j+1), (k+1).choose i) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ range ((k+1)/2+1) by simp)
  rw [Nat.choose_zero_right,one_mul] at h₂
  exact h₁.trans h₂

theorem weighted_row_limit {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (root : 2*b^3+b^2 = 1) :
    Tendsto (fun k : ℕ => lg (rows k) / k) atTop (𝓝 (rowRate b)) := by
  let C := Real.log (1+b) - Real.log (1+b^2) - Real.log b
  let E := Real.log (1+b) - Real.log (1+b^2) + 3*Real.log b - Real.log 6
  have limits (a : ℝ) : Tendsto (fun k : ℕ => a / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun k : ℕ => Real.log k / (k:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun k : ℕ => rowRate b + (E / k - 2 * (Real.log k / k)) / Real.log 2)
      atTop (𝓝 (rowRate b)) := by
    simpa using (tendsto_const_nhds (x := rowRate b)).add
      (((limits E).sub (hlog.const_mul 2)).div_const (Real.log 2))
  have up : Tendsto (fun k : ℕ => rowRate b + C / k / Real.log 2) atTop (𝓝 (rowRate b)) := by
    simpa using (tendsto_const_nhds (x := rowRate b)).add ((limits C).div_const (Real.log 2))
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine lo.squeeze' up ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h₀ : 0 < (k:ℝ) := by linarith
    have hr : 0 < (rows k : ℝ) := by exact_mod_cast (show 0 < rows k by unfold rows; have := two_rows k; omega)
    have hc : (rowSum k:ℝ) ≤ 2*rows k := by
      exact_mod_cast (show rowSum k ≤ 2*rows k by unfold rows; have := two_rows k; omega)
    have h : (1+b)^(k+1)*(1+b^2)^(k-1)*b^4 ≤ 6*(k:ℝ)^2 * rows k * b^(k+1) := by
      apply (row_lower hk hb hb' root).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (mul_le_mul (mul_le_mul_of_nonneg_right (show (k:ℝ)+2 ≤ 3*k by linarith) h₀.le)
        hc (by positivity) (by positivity)).trans_eq
      ring
    have hh := Real.log_le_log (by positivity) h
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_sub hk] at hh
    push_cast at hh
    unfold rowRate lg E
    rw [Real.log_div (by positivity) hb.ne',Real.log_mul (by positivity) (by positivity)]
    field_simp
    linarith
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hr : 0 < (rows k : ℝ) := by exact_mod_cast (show 0 < rows k by unfold rows; have := two_rows k; omega)
  have h := (mul_le_mul_of_nonneg_right (show (rows k:ℝ) ≤ rowSum k from by
    exact_mod_cast Nat.sub_le _ _) (show 0 ≤ b^(k+1) by positivity)).trans (row_upper k hb hb')
  have hh := Real.log_le_log (by positivity) h
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_sub hk] at hh
  push_cast at hh
  unfold rowRate lg C
  rw [Real.log_div (by positivity) hb.ne',Real.log_mul (by positivity) (by positivity)]
  field_simp
  linarith

end RhoFloor.Track90
