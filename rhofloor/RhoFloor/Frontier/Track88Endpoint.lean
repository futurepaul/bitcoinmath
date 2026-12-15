module

public import RhoFloor.Frontier.Track88Tensor

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Real
variable {B t r : ℕ}

/-- Nonnegative integer comparison for a requested dyadic tolerance. -/
theorem dyadic_cutoff (j : ℕ) (h : 24*(j:ℝ) ≤ deleted * B) :
    exp (-deleted * B / 24) ≤ (1:ℝ)/2^j := by
  have base : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  rw [neg_mul,neg_div,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine (pow_le_pow_left₀ (by norm_num) base j).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  linarith

theorem fallback (j : ℕ) (h : deleted * B < 24*(j:ℝ)) :
    (2:ℝ)^(75*(B:ℝ)/2^84) ≤ 2^j := by
  have hn : 75*(B:ℝ)/2^84 ≤ j := by linarith [saved_bits B,Nat.cast_nonneg (α := ℝ) j]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hn).trans_eq
    (Real.rpow_natCast ..)

theorem block_guarantee (B r : ℕ) :
    ∃ t, (∀ (x : Fin B → Block) (left : ℂ), ‖left‖ = 1 →
      ‖left*(∏ i, phase (x i))-left*trimmed t (adjust ∘ x) ((fun y => phase y-adjust y) ∘ x)‖
        ≤ exp (-deleted * B / 24)) ∧
      (2:ℝ)^r * (univ.filter (fun x : Fin B → Block =>
        (univ.filter fun i => x i ∈ singletons).card ≤ t)).card ≤
      (2:ℝ)^((75:ℝ)*B+r-75*(B:ℝ)/2^84) := by
  let u := 15/16 * deleted * B
  have hu : 0 ≤ u := by unfold u deleted; positivity
  refine ⟨⌊u⌋₊,?_,?_⟩
  · intro x left hl
    rw [← mul_sub,norm_mul,hl,one_mul]
    exact trim_error x _ (Nat.lt_floor_add_one u).le
  · refine (candidate_budget B ⌊u⌋₊ r (Nat.floor_le hu)).trans ?_
    have hh : log 2 ≤ 1 := by
      rw [← exp_le_exp,exp_log (by norm_num : (0:ℝ) < 2)]
      linarith [add_one_le_exp 1]
    have eq : (2:ℝ)^(75*B+r) = (2:ℝ)^((75:ℝ)*B+r) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [eq,rpow_def_of_pos (by norm_num : (0:ℝ) < 2),rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      ← exp_add,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 75*(B:ℝ)/2^84)]

theorem pair_phase (q : ℕ) (hq : q ≤ 1) :
    -(q:ℤ) = ↑(1-q : ℕ)-1 := by omega

theorem merge_blocks (M : ℕ) : M = 75*(M/75)+M%75 ∧ M%75 ≤ 74 ∧
    2*((M+1)/2) ≤ M+1 := by omega

end RhoFloor.Track88
