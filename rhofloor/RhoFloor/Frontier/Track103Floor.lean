module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

theorem log_two_interval :
    0.6931471805599 < log 2 ∧ log 2 < 0.6931471805600 := by
  have h := sum_range_sub_log_div_le (by norm_num : |(1/3:ℝ)| < 1) 14
  rw [show (1+(1/3:ℝ))/(1-1/3) = 2 by norm_num,abs_le] at h
  norm_num [sum_range_succ] at h
  constructor <;> linarith

theorem contact_interval :
    0.0505631300403 < log (2/(1+√13/4)) ∧ log (2/(1+√13/4)) < 0.0505631300404 := by
  let a : ℝ := 0.025276180096001
  let b : ℝ := 0.025276180096002
  have lo : 3.60555127546398 < √13 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hi : √13 < 3.60555127546399 := by
    rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have l := sum_range_sub_log_div_le (show |a| < 1 by norm_num [a]) 4
  have u := sum_range_sub_log_div_le (show |b| < 1 by norm_num [b]) 4
  have m := log_le_log (show 0 < (1+a)/(1-a) by norm_num [a])
    (show (1+a)/(1-a) ≤ 2/(1+√13/4) by unfold a; field_simp; linarith)
  have n := log_le_log (show 0 < 2/(1+√13/4) by positivity)
    (show 2/(1+√13/4) ≤ (1+b)/(1-b) by unfold b; field_simp; linarith)
  rw [abs_le] at l u
  norm_num [sum_range_succ,a,b] at l u m n
  constructor <;> linarith

def twoSaving : ℝ := logb 2 (2/(1+√13/4))/2

theorem forest_floor :
    82.251298130 < 3/twoSaving ∧ 3/twoSaving < 82.251298131 := by
  obtain ⟨u,v⟩ := log_two_interval
  obtain ⟨a,b⟩ := contact_interval
  have h : 0 < log 2 := by linarith
  have h' : 0 < log (2/(1+√13/4)) := by linarith
  unfold twoSaving logb
  generalize log (2/(1+√13/4)) = y at *
  constructor <;> field_simp <;> linarith

theorem two_group_floor {s k ν : ℝ} (h : 0 < ν) (slots : 6*s ≤ k)
    (rate : ν ≤ s*twoSaving) : 82.251298130 < k/(2*ν) := by
  have p : 0 < twoSaving := div_pos (div_pos (by linarith [contact_interval.1])
    (log_pos (by norm_num))) (by norm_num)
  apply forest_floor.1.trans_le
  rw [div_le_div_iff₀ p (by positivity)]
  linarith [mul_le_mul_of_nonneg_right slots p.le]

end RhoFloor.Track103
