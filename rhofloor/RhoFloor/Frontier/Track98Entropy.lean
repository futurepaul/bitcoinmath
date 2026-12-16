module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Finset
open scoped Classical

open Real

def oddSum (z : ℚ) : ℕ → ℚ :=
  Nat.rec 0 (fun k acc => acc + z^(2*k+1)/(2*k+1:ℚ))

private theorem cast_series (z : ℚ) (k : ℕ) :
    (oddSum z k : ℝ) = ∑ i ∈ range k, (z:ℝ)^(2*i+1)/(2*i+1:ℝ) := by
  induction k with
  | zero => simp [oddSum]
  | succ k ih =>
    change ((oddSum z k + z^(2*k+1)/(2*k+1:ℚ) : ℚ) : ℝ) = _
    simp [sum_range_succ,ih]

def checkLog (x : ℚ) (e k : ℕ) (lo hi : ℚ) : Prop :=
  let v := 2^e*x
  let z := (v-1)/(v+1)
  let err := |z|^(2*k+1)/(1-z^2)
  0 < x ∧ |z| < 1 ∧ lo ≤ 2*(oddSum z k-err) ∧ 2*(oddSum z k+err) ≤ hi

theorem checked_log (x : ℚ) (e k : ℕ) (lo hi : ℚ) (h : checkLog x e k lo hi) :
    (lo:ℝ) ≤ log x + e*log 2 ∧ log x + e*log 2 ≤ hi := by
  let v := 2^e*x
  let z := (v-1)/(v+1)
  obtain ⟨pos,hz,l,u⟩ := h
  change |z| < 1 at hz
  change lo ≤ 2*(oddSum z k - |z|^(2*k+1)/(1-z^2)) at l
  change 2*(oddSum z k + |z|^(2*k+1)/(1-z^2)) ≤ hi at u
  have hz' : |(z:ℝ)| < 1 := by exact_mod_cast hz
  have s := abs_le.mp (sum_range_sub_log_div_le hz' k)
  have hv : 0 < v := by unfold v; positivity
  have e₁ : (1+(z:ℝ))/(1-z) = v := by
    unfold z
    push_cast
    have hh : 0 < (v:ℝ) := by exact_mod_cast hv
    field_simp
    ring
  have e₂ : log v = log x + e*log 2 := by
    unfold v
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,add_comm]
  have ca : (lo:ℝ) ≤ 2*((oddSum z k : ℝ)-|(z:ℝ)|^(2*k+1)/(1-(z:ℝ)^2)) := by
    exact_mod_cast l
  have cb : 2*((oddSum z k : ℝ)+|(z:ℝ)|^(2*k+1)/(1-(z:ℝ)^2)) ≤ hi := by
    exact_mod_cast u
  rw [e₁,e₂,← cast_series] at s
  constructor <;> linarith

theorem log_two_bounds :
    (0.69314718055 : ℝ) ≤ log 2 ∧ log 2 ≤ 0.69314718057 := by
  have h := checked_log 2 0 12 0.69314718055 0.69314718057 (by
    unfold checkLog
    decide +kernel)
  norm_num at h ⊢
  exact h

theorem entropy_crossing :
    binEntropy 0.2270921952 < (1-0.2270921952)*log 2 ∧
    (1-0.2270921953)*log 2 < binEntropy 0.2270921953 := by
  have a0 := checked_log 0.2270921952 2 9 (-0.096104836581) (-0.096104836579)
    (by unfold checkLog; decide +kernel)
  have b0 := checked_log (1-0.2270921952) 0 9 (-0.257595506849) (-0.257595506847)
    (by unfold checkLog; decide +kernel)
  have a1 := checked_log 0.2270921953 2 9 (-0.096104836141) (-0.096104836139)
    (by unfold checkLog; decide +kernel)
  have b1 := checked_log (1-0.2270921953) 0 9 (-0.257595506978) (-0.257595506977)
    (by unfold checkLog; decide +kernel)
  norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def] at a0 a1 b0 b1 ⊢
  constructor <;> linarith [log_two_bounds]

theorem crossing_exists :
    ∃ r ∈ Set.Icc (0.2270921952:ℝ) 0.2270921953, binEntropy r = (1-r)*log 2 := by
  let f (x : ℝ) := binEntropy x - (1-x)*log 2
  have c : Continuous f := binEntropy_continuous.sub ((continuous_const.sub continuous_id).mul continuous_const)
  obtain ⟨r,h,e⟩ := intermediate_value_Icc (a := (0.2270921952:ℝ)) (b := 0.2270921953)
    (by norm_num) c.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨sub_nonpos.mpr entropy_crossing.1.le,sub_nonneg.mpr entropy_crossing.2.le⟩)
  exact ⟨r,h,sub_eq_zero.mp e⟩

end RhoFloor.Track98
