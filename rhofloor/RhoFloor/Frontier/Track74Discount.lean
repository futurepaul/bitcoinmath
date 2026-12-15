module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

/-- Logarithms are base two. The witness costs 2^w and testing costs
2^(ell-saving) times that amount. -/
def Discount (ell w saving : ℝ) :=
  (2:ℝ)^w < 2^ell ∧ (2:ℝ)^(ell-saving) * 2^w < 2^ell

theorem discount_iff (ell w saving : ℝ) :
    Discount ell w saving ↔ w < ell ∧ w < saving := by
  unfold Discount
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2),
    Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

theorem guess_barrier {r c k : ℝ} (hr : 0 ≤ r) (hk : k ≤ c) (saving : ℝ) :
    ¬Discount (k*r) (c*r) saving := by
  rw [discount_iff]
  exact fun h => (mul_le_mul_of_nonneg_right hk hr).not_gt h.1

theorem sqrt_discount {ell w : ℝ} (hw : 0 ≤ w) (hl : 1 ≤ ell) :
    Discount ell w (Real.sqrt ell) ↔ w^2 < ell := by
  rw [discount_iff, ← Real.lt_sqrt hw]
  exact and_iff_right_of_imp fun h => h.trans_le (Real.sqrt_le_self_iff.mpr (.inr hl))

theorem polynomial_barrier {k c r : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hk : k ≤ c^2*r) : ¬Discount (k*r) (c*r) (Real.sqrt (k*r)) := by
  rw [discount_iff]
  have h : k*r ≤ (c*r)^2 := by nlinarith [mul_le_mul_of_nonneg_right hk hr]
  exact fun hh => (Real.sqrt_le_iff.mpr ⟨mul_nonneg hc hr,h⟩).not_gt hh.2

theorem quasipoly_discount {ell c r : ℝ} (hc : 0 ≤ c) (hr : 1 ≤ r) (h : c < r)
    (he : r^4 ≤ ell) : Discount ell (c*r) (Real.sqrt ell) := by
  have hp : 0 < r := by linarith
  have hl : 1 ≤ r^4 := one_le_pow₀ hr
  rw [sqrt_discount (mul_nonneg hc hp.le) (hl.trans he)]
  have hh := pow_lt_pow_left₀ h hc (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow]
  exact (mul_lt_mul_of_pos_right hh (pow_pos hp 2)).trans_le
    (by rw [← pow_add]; exact he)

theorem fourth_le_exp {r : ℕ} (hr : 16 ≤ r) : r^4 ≤ 2^r := by
  induction hr with
  | refl => decide
  | @step r hr ih =>
    have h0 : 16 ≤ r := hr
    have h := Nat.pow_le_pow_left (show 16*(r+1) ≤ 17*r by omega) 4
    rw [mul_pow,mul_pow] at h
    rw [pow_succ (2:ℕ)]
    norm_num at h
    change (r+1)^4 ≤ 2^r*2
    omega

theorem exponential_discount (r : ℕ) (c : ℝ) (hr : 16 ≤ r) (hc : 0 ≤ c) (h : c < r) :
    Discount (2^r) (c*r) (Real.sqrt (2^r)) := by
  apply quasipoly_discount hc (by exact_mod_cast (show 1 ≤ r by omega)) h
  exact_mod_cast fourth_le_exp hr

theorem discount_examples :
    (∀ k : ℕ, 3 ≤ k → k ≤ 6 → ¬Discount (k*12) 48 (Real.sqrt (k*12))) ∧
    Discount 20736 48 (Real.sqrt 20736) ∧ Discount 4096 48 (Real.sqrt 4096) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk hk'
    have h : (3:ℝ) ≤ k := by exact_mod_cast hk
    have h' : (k:ℝ) ≤ 6 := by exact_mod_cast hk'
    rw [sqrt_discount (by norm_num) (by linarith)]
    linarith
  · rw [sqrt_discount (by norm_num) (by norm_num)]; norm_num
  · rw [sqrt_discount (by norm_num) (by norm_num)]; norm_num

end RhoFloor.Track74
