module

public import RhoFloor.Frontier.Track93Geometry
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Real

def series (z : ℚ) := ∑ i ∈ range 11, z ^ (2*i+1) / (2*(i:ℚ)+1)

def logTest (z l u : ℚ) : Bool :=
  decide (0 ≤ z ∧ z < 1 ∧ l ≤ 2*series z ∧ 2*(series z + z^23/(1-z^2)) ≤ u)

theorem log_test_sound {z l u : ℚ} (ht : logTest z l u = true) :
    (l:ℝ) ≤ log ((1+(z:ℝ))/(1-z)) ∧ log ((1+(z:ℝ))/(1-z)) ≤ u := by
  unfold logTest at ht
  obtain ⟨hz,hz',hl,hu⟩ := of_decide_eq_true ht
  have h₀ : 0 ≤ (z:ℝ) := by exact_mod_cast hz
  have h₁ : (z:ℝ) < 1 := by exact_mod_cast hz'
  have a := sum_range_le_log_div h₀ h₁ 11
  have b := le_of_abs_le (sum_range_sub_log_div_le (by rwa [abs_of_nonneg h₀]) 11)
  rw [abs_of_nonneg h₀] at b
  have l' : (l:ℝ) ≤ 2*(series z:ℝ) := by exact_mod_cast hl
  have u' : 2*((series z:ℝ) + (z:ℝ)^23/(1-z^2)) ≤ u := by exact_mod_cast hu
  unfold series at l' u'
  push_cast at l' u'
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at b
  constructor <;> linarith only [l',u',a,b]

theorem log_two : (693147180:ℝ)/10^9 ≤ log 2 ∧ log 2 ≤ (693147182:ℝ)/10^9 := by
  have h := log_test_sound (z := 1/3) (l := 693147180/10^9) (u := 693147182/10^9)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

end RhoFloor.Track93
