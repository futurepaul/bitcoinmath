module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
namespace RhoFloor.Track105
open Finset Module
noncomputable section

theorem integer_checks :
    10000^500 < (5897:ℕ)^500 * 2^381 ∧
    10000^500 < (4101:ℕ)^500 * 2^643 ∧
    10000^500 < (2852:ℕ)^500 * 2^905 := by decide +kernel

private theorem fraction_lt (n z : ℕ) (h : 10000^500 < z^500 * 2^n) :
    (2:ℝ)^(-(n:ℝ)/500) < z/10000 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 500 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_neg (by norm_num),Real.rpow_natCast,div_pow,← one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

theorem rank_fractions :
    (2:ℝ)^(-(381:ℝ)/500) + 2^(-(643:ℝ)/500) < 1 ∧
    (2:ℝ)^(-(381:ℝ)/500) + 2^(-(905:ℝ)/500) < 1 := by
  obtain ⟨a,b,c⟩ := integer_checks
  have u := fraction_lt _ _ a
  have v := fraction_lt _ _ b
  have w := fraction_lt _ _ c
  norm_num only [Nat.cast_ofNat] at u v w
  constructor <;> linarith

def budget (k m : ℕ) : ℝ := (262*k+119*m : ℝ)/500

theorem terminal_bound (k m : ℕ) :
    (131:ℝ)/250 + 2*(119/500) = 1 ∧ min (k:ℝ) ((m:ℝ)/2) ≤ budget k m := by
  unfold budget
  refine ⟨by norm_num,?_⟩
  rcases le_total (k:ℝ) (m/2:ℝ) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem split_bound (k m k₁ k₂ m₁ m₂ j : ℕ)
    (rank : j = 2 ∨ j = 3) (one : k₁+1 ≤ k) (zero : k₂+j ≤ k)
    (left : m₁+1 ≤ m) (right : m₂+1 ≤ m) :
    (2:ℝ)^budget k₁ m₁ + 2^budget k₂ m₂ < 2^budget k m := by
  have e₁ : budget k₁ m₁ ≤ budget k m + -(381:ℝ)/500 := by
    unfold budget
    linarith [show (k₁:ℝ)+1 ≤ k by exact_mod_cast one,show (m₁:ℝ)+1 ≤ m by exact_mod_cast left]
  have e₂ : budget k₂ m₂ ≤ budget k m + -((262:ℝ)*j+119)/500 := by
    unfold budget
    linarith [show (k₂:ℝ)+j ≤ k by exact_mod_cast zero,show (m₂:ℝ)+1 ≤ m by exact_mod_cast right]
  refine lt_of_le_of_lt (add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) e₁)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) e₂)) ?_
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_add (by norm_num : (0:ℝ) < 2),← mul_add]
  apply mul_lt_of_lt_one_right (by positivity)
  rcases rank with rfl|rfl
  · convert rank_fractions.1 using 2; norm_num
  · convert rank_fractions.2 using 2; norm_num

/-- Arbitrary finite depth. Unary edges include failed restrictions and closure steps.
A child absent because of inconsistency can be charged zero. -/
theorem tree_bound (cost : ℕ → ℕ → ℕ → ℝ)
    (base : ∀ k m, cost 0 k m ≤ 2^min (k:ℝ) ((m:ℝ)/2))
    (step : ∀ d k m, cost (d+1) k m ≤ 2^min (k:ℝ) ((m:ℝ)/2) ∨
      (∃ u ≤ k, ∃ v ≤ m, cost (d+1) k m ≤ cost d u v) ∨
      (∃ i j u v r, (r = 2 ∨ r = 3) ∧ i+1 ≤ k ∧ j+r ≤ k ∧ u+1 ≤ m ∧ v+1 ≤ m ∧
        cost (d+1) k m ≤ cost d i u + cost d j v)) (d k m : ℕ) :
    cost d k m ≤ 2^budget k m := by
  have term (i j : ℕ) := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (terminal_bound i j).2
  induction d generalizing k m with
  | zero => exact (base k m).trans (term k m)
  | succ d ih =>
    rcases step d k m with e|⟨u,hu,v,hv,e⟩|⟨i,j,u,v,r,a,b,c,f,g,e⟩
    · exact e.trans (term k m)
    · apply (e.trans (ih u v)).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold budget
      gcongr
    · exact (e.trans (add_le_add (ih i u) (ih j v))).trans (split_bound k m i j u v r a b c f g).le

theorem primal_dual (s r m : ℕ) (hr : r ≤ 2*s) (hm : m ≤ s) :
    min (r:ℝ) (budget (2*s-r) m) ≤ 643/762*(s:ℝ) := by
  unfold budget
  rw [Nat.cast_sub hr,Nat.cast_mul,Nat.cast_ofNat]
  rcases le_total (r:ℝ) (643/762*(s:ℝ)) with l|l
  · exact min_le_of_left_le l
  exact min_le_of_right_le (by linarith [show (m:ℝ) ≤ s by exact_mod_cast hm])

theorem ratio_window :
    (1.1850699:ℚ) < 762/643 ∧ (762:ℚ)/643 < 1.1850700 ∧
    ∀ c : ℝ, c < 762/643 → ∃ ε : ℝ, 0 < ε ∧ ∀ n s : ℕ,
      (s:ℝ) ≤ c*n → 643/762*(s:ℝ) ≤ (1-ε)*n := by
  refine ⟨by norm_num,by norm_num,fun c h => ⟨1-643/762*c,by linarith,fun n s hs => ?_⟩⟩
  linarith

end
end RhoFloor.Track105
