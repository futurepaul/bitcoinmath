module
public import RhoFloor.Frontier.Track114Base
public import Mathlib.InformationTheory.Coding.Kraft

@[expose] public section
namespace RhoFloor.Track114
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

theorem empty_rank {X : Type} [AddCommGroup X] [Module Bit X]
    (A : X →ₗ[Bit] Cube (3*0)) : finrank Bit A.range = 0 := by
  exact Nat.eq_zero_of_le_zero (A.range.finrank_le.trans (by simp [Cube]))

theorem split_drop {V : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]
    (pin : V →ₗ[Bit] Cube 2) (onto : Function.Surjective pin)
    {Y : Type} [AddCommGroup Y] [Module Bit Y] (project : pin.ker →ₗ[Bit] Y) :
    finrank Bit project.range + 2 ≤ finrank Bit V := by
  have eq := pin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at eq
  simp only [Cube,finrank_pi,Fintype.card_fin] at eq
  have := project.finrank_range_add_finrank_ker
  omega

theorem cyclic_terminal (t d : ℝ) (hd : 0 ≤ d) :
    min (2777*d/4000) (2*t-d) ≤ (1101*d+2798*t)/5000 ∧
    2777*(8000*t/6777)/4000 = 2*t-8000*t/6777 ∧
    (2777:ℝ)/4000*(1+2*(1101/5000)) ≤ 1 := by
  refine ⟨?_,by ring,by norm_num⟩
  rw [min_le_iff]
  by_cases h : 6777*d ≤ 8000*t
  · left; linarith
  right; linarith

theorem cyclic_clock (u D : ℝ) (hu : 0 ≤ u) :
    (399*u ≤ 250*D → (31581*u-8371*D)/20000 ≤ 9110442*u/10000000 ∧
      9110442*u/10000000 ≤ 18221*u/20000) ∧
    (250*D ≤ 399*u → (1101*D+2798*u)/5000 ≤ 9110392*u/10000000 ∧
      9110392*u/10000000 ≤ 18221*u/20000) := by
  constructor <;> intro <;> constructor <;> linarith

theorem binary_prefix (paths : Finset (List Bool))
    (free : InformationTheory.IsPrefixFree (paths : Set (List Bool))) :
    ∑ p ∈ paths, (1/2 : ℝ)^p.length ≤ 1 := by
  simpa using free.finsetSum_one_div_card_pow_length_le_one

theorem cyclic_tree (paths : Finset (List Bool))
    (free : InformationTheory.IsPrefixFree (paths : Set (List Bool)))
    (u D : ℝ) (low : 250*D ≤ 399*u)
    (drops : ∀ p ∈ paths, 2*(p.length : ℝ) ≤ D) :
    (∑ p ∈ paths, (2:ℝ)^((1101*(D-2*p.length)+2798*(u-p.length))/5000)) ≤ 2^(18221*u/20000) := by
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity) (binary_prefix paths free))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [drops p hp]

end
end RhoFloor.Track114
