module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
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

end RhoFloor.Track94
