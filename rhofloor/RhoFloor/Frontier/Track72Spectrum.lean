module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The growth argument uses only powers, so it applies without any
choice of preorder, addition or underlying circuit technology. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Filter
open scoped Topology NNReal

theorem geometric_dominates (C : ℝ) (d : ℕ) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ k : ℕ in atTop, C * (k : ℝ)^d < r^k := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one] with k hk
  have hp : 0 < r := by linarith
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hk
  exact hk

theorem multiplicative_cap {S : Type*} (power : S → ℕ → S) (M φ : S → ℝ≥0)
    (C : ℝ≥0) (d : ℕ)
    (cost : ∀ f k, 0 < k → M (power f k) + 1 ≤ k * (M f + 1))
    (mult : ∀ f k, 0 < k → φ (power f k) = φ f ^ k)
    (bound : ∀ f, φ f ≤ C * (M f + 1)^d) (f : S) : φ f ≤ 1 := by
  by_contra! bad
  have hr : 1 < (φ f : ℝ) := by exact_mod_cast bad
  obtain ⟨k,hk,lt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (geometric_dominates (C * (M f + 1)^d : ℝ≥0) d hr)).exists
  have h : φ f^k ≤ C * (M f + 1)^d * k^d := by
    rw [← mult f k hk,mul_assoc,← mul_pow,mul_comm (M f+1)]
    exact (bound _).trans (by gcongr; exact cost _ _ hk)
  exact lt.not_ge (by exact_mod_cast h)

theorem multiplicative_one {S : Type*} [Monoid S] (M φ : S → ℝ≥0)
    (C : ℝ≥0) (d : ℕ)
    (cost : ∀ f (k : ℕ), 0 < k → M (f^k) + 1 ≤ (k : ℝ≥0) * (M f + 1))
    (mult : ∀ f (k : ℕ), 0 < k → φ (f^k) = φ f ^ k)
    (bound : ∀ f, φ f ≤ C * (M f + 1)^d)
    (lower : ∀ f, 1 ≤ φ f) : ∀ f, φ f = 1 :=
  fun f => le_antisymm (multiplicative_cap (· ^ ·) M φ C d cost mult bound f) (lower f)

theorem composition_size (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (ha : ∀ k, 0 ≤ a k) (start : a 0 = 0)
    (step : ∀ k, a (k+1) ≤ a 1 + n*a k) (k : ℕ) :
    a k ≤ a 1 * k * (n : ℝ)^k := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    have ge : 1 ≤ (n : ℝ)^(k+1) := one_le_pow₀ (by exact_mod_cast hn)
    refine (step k).trans ?_
    rw [Nat.cast_succ]
    have le := mul_le_mul_of_nonneg_left ge (ha 1)
    rw [pow_succ] at le ⊢
    nlinarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) n)]

theorem composition_ceiling (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (ha : ∀ k, 0 ≤ a k) (start : a 0 = 0)
    (step : ∀ k, a (k+1) ≤ a 1 + n*a k) :
    limsup (fun k => a k ^ ((k : ℝ)⁻¹)) atTop ≤ n := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have py := pn.trans hy
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall (fun k => Real.rpow_nonneg (ha k) ((k : ℝ)⁻¹))))
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    geometric_dominates (a 1) 1 ((one_lt_div pn).mpr hy)] with k hk hs
  rw [pow_one,div_pow,lt_div_iff₀ (by positivity)] at hs
  have le := (composition_size a n hn ha start step k).trans hs.le
  exact (Real.rpow_le_rpow (ha _) le (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans
    (Real.pow_rpow_inv_natCast py.le hk.ne').le

end RhoFloor.Track72
