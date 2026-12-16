module
public import RhoFloor.Frontier.Track108Base
public import Mathlib.InformationTheory.Coding.Kraft

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

theorem empty_system {X : Type} [Fintype X] (Z A B : Fin 0 → X → Bit) :
    #{x | ∀ i, Z i x = A i x*B i x} = Fintype.card X := by simp

theorem cyclic_split : ∀ z a b : Bit, (z = a*b ↔ (a = 0 ∧ z = 0) ∨ (a = 1 ∧ z = b)) ∧
    #{p : Port | p.2.1 = a ∧ p.1 = a*p.2.2} = 2 := by
  unfold Port Bit
  decide +kernel

theorem plane_exclusion : ∀ a b u v : Bit, ((a,b) ≠ (u,v)) ↔ (a+u+1)*(b+v+1) = 0 := by
  unfold Bit
  decide

theorem forbidden_walsh : ∀ a b : Bit,
    3 + signBit a + signBit b - signBit (a+b) = if a*b = 0 then 4 else 0 := by
  unfold signBit Bit
  decide

theorem cyclic_terminal (t d : ℝ) (ht : 0 ≤ t) :
    min (7*d/10) (2*t-d) ≤ 14*t/17 ∧ 14*t/17 ≤ 5*t/6 ∧
    (0 < t → 14*t/17 < 5*t/6) := by
  refine ⟨?_,by linarith,by intro; linarith⟩
  rw [min_le_iff]
  by_cases h : 17*d ≤ 20*t
  · left; linarith
  right; linarith

theorem cyclic_clock (u D j : ℝ) (hu : 0 ≤ u) (drops : 2*j ≤ D) :
    (3*u ≤ 2*D → (3053*u-766*D)/2000 ≤ 952*u/1000 ∧ 952*u/1000 ≤ 23*u/24) ∧
    (2*D < 3*u → j+5*(u-j)/6 ≤ 23*u/24) := by
  constructor
  · intro; constructor <;> linarith
  intro; linarith

theorem binary_prefix (paths : Finset (List Bool))
    (free : InformationTheory.IsPrefixFree (paths : Set (List Bool))) :
    ∑ p ∈ paths, (1/2 : ℝ)^p.length ≤ 1 := by
  simpa using free.finsetSum_one_div_card_pow_length_le_one

theorem cyclic_tree (paths : Finset (List Bool))
    (free : InformationTheory.IsPrefixFree (paths : Set (List Bool)))
    (u D : ℝ) (hu : 0 ≤ u) (low : 2*D < 3*u)
    (drops : ∀ p ∈ paths, 2*(p.length : ℝ) ≤ D) :
    (∑ p ∈ paths, (2:ℝ)^(5*(u-p.length)/6)) ≤ 2^(23*u/24) := by
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity) (binary_prefix paths free))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [(cyclic_clock u D p.length hu (drops p hp)).2 low]

end
end RhoFloor.Track108
