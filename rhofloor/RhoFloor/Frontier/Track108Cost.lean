module
public import RhoFloor.Frontier.Track108Moments

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

/-- A saving in the uniform negative moment survives the change of measure. -/
theorem many_pairs {X : Type} (D : Finset X) (u : X → ℝ) (s : ℝ) (g : ℕ)
    (many : s/2048 ≤ g) (mass : ∑ d ∈ D, (2:ℝ)^u d ≤ 2^s)
    (moment : ∑ d ∈ D, (2:ℝ)^(-u d) ≤ 2^s*((7:ℝ)/8)^g) :
    ∑ d ∈ D, (2:ℝ)^(23*u d/24) ≤ 2^(524287*s/524288) := by
  have m : ∑ d ∈ D, (2:ℝ)^(-u d) ≤ 2^(s-3*g/16) := by
    apply moment.trans
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) rate_78 g)
      (by positivity : (0:ℝ) ≤ 2^s)).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact le_of_eq (congrArg ((2:ℝ)^·) (by ring : s+ -3/16*g = s-3*g/16))
  apply (holder_saving D u s (3*g/16) mass m).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

theorem conditional_pairs {X : Type} (D : Finset X) (u : X → ℝ) (s : ℝ)
    (pos : 0 ≤ s) (mass : ∑ d ∈ D, (2:ℝ)^u d ≤ 2^s)
    (moment : ∑ d ∈ D, (2:ℝ)^(-u d) ≤ 2^s*((3:ℝ)/4)^(s/512)) :
    ∑ d ∈ D, (2:ℝ)^(23*u d/24) ≤ 2^(524287*s/524288) := by
  have m : ∑ d ∈ D, (2:ℝ)^(-u d) ≤ 2^(s-s/2048) := by
    apply moment.trans
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) rate_34
      (by positivity : 0 ≤ s/512)) (by positivity : (0:ℝ) ≤ 2^s)).trans ?_
    rw [← Real.rpow_mul (by norm_num),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply le_of_eq
    congr 1
    ring
  apply (holder_saving D u s (s/2048) mass m).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

theorem late_prefix {X : Type} (D : Finset X) (u : X → ℝ) (s : ℝ)
    (pos : 0 ≤ s) (mass : ∑ d ∈ D, (2:ℝ)^u d ≤ 2^s)
    (moment : ∑ d ∈ D, (2:ℝ)^(-u d) ≤ 2^s*((3:ℝ)/4)^(s/2048)) :
    (D.card:ℝ) ≤ 2^s*((3:ℝ)/4)^(s/4096) ∧
    2^s*((3:ℝ)/4)^(s/4096) ≤ 2^(s-s/16384) := by
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    apply ((prefix_cauchy D u).trans (mul_le_mul mass moment (by positivity) (by positivity))).trans
    rw [mul_pow,sq,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/4),Nat.cast_ofNat,
      show s/4096*2 = s/2048 by ring,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) rate_34
    (by positivity : 0 ≤ s/4096)) (by positivity : (0:ℝ) ≤ 2^s)).trans ?_
  rw [← Real.rpow_mul (by norm_num),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply le_of_eq
  congr 1
  ring

theorem raw_cost (s r : ℕ) (work : ℝ) (dual : work ≤ (2:ℝ)^((2287*(s:ℝ)-766*r)/2000)) :
    (if 2766*r ≤ 2287*s then (2:ℝ)^r else work) ≤ 2^(2287*(s:ℝ)/2766) := by
  split_ifs with h
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show 2766*(r:ℝ) ≤ 2287*s by exact_mod_cast h]
  apply dual.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [show 2287*(s:ℝ) < 2766*r by exact_mod_cast lt_of_not_ge h]

end
end RhoFloor.Track108
