module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import RhoFloor.Frontier.Track102Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Module Finset
open scoped Classical BigOperators

def χ (b : Bit) : ℝ := phase b

theorem sign_add (a b : Bit) : χ (a+b) = χ a * χ b := by
  unfold χ
  rw [phase_add,Int.cast_mul]

theorem sign_unit (b : Bit) : |χ b| = 1 ∧ χ b ^ 2 = 1 := by
  unfold χ phase
  split <;> norm_num

variable {V I : Type} [AddCommGroup V] [Module Bit V] [Fintype V]
  [Fintype (Dual Bit V)] [Fintype I] [Nonempty I]

def coeff (g : V → ℝ) (a : Dual Bit V) := 𝔼 x, g x * χ (a x)

theorem dual_card (V : Type) [AddCommGroup V] [Module Bit V] [Fintype V]
    [Fintype (Dual Bit V)] : Fintype.card (Dual Bit V) = Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K := Bit) (V := Dual Bit V),
    Module.card_eq_pow_finrank (K := Bit) (V := V)]
  unfold Dual
  rw [finrank_linearMap Bit Bit,finrank_self,mul_one]

theorem transform_inverse (g : V → ℝ) (x : V) :
    ∑ a : Dual Bit V, coeff g a * χ (a x) = g x := by
  have delta (y : V) : ∑ a : Dual Bit V, χ (a y) * χ (a x) =
      if y = x then (Fintype.card V : ℝ) else 0 := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) (fourier_indicator y x)
    simpa [χ,dual_card,apply_ite] using h
  simp only [coeff,expect_mul,← expect_sum_comm, mul_assoc,← mul_sum,delta]
  rw [Fintype.expect_eq_sum_div_card,sum_eq_single x]
  · simp [Fintype.card_ne_zero]
  · intro y _ ne; simp [ne]
  · simp

theorem parseval (g : V → ℝ) :
    ∑ a : Dual Bit V, coeff g a ^ 2 = 𝔼 x, g x ^ 2 := by
  calc
    _ = ∑ a : Dual Bit V, 𝔼 x, g x * (coeff g a * χ (a x)) := by
      apply sum_congr rfl
      intro a _
      rw [sq]
      conv_lhs => lhs; unfold coeff
      rw [expect_mul]
      apply expect_congr rfl
      intros
      ring
    _ = _ := by simp only [← expect_sum_comm,← mul_sum,transform_inverse,sq]

def Bias (X : I → V) (β : ℝ) := ∀ a : Dual Bit V, a ≠ 0 → |𝔼 i, χ (a (X i))| ≤ β

def smooth (X : I → V) (g : V → ℝ) (y : V) := 𝔼 i, g (y+X i)

omit [Fintype (Dual Bit V)] [Nonempty I] in
theorem convolution (X : I → V) (g : V → ℝ) (a : Dual Bit V) :
    coeff (smooth X g) a = coeff g a * (𝔼 i, χ (a (X i))) := by
  unfold coeff smooth
  conv_lhs => simp only [expect_mul]; rw [expect_comm]
  rw [mul_expect]
  apply expect_congr rfl
  intro i _
  rw [expect_mul]
  apply Fintype.expect_equiv (Equiv.addRight (X i))
  intro y
  simp only [Equiv.coe_addRight,map_add,sign_add,mul_assoc,← sq,(sign_unit _).2,mul_one]

theorem smooth_square (X : I → V) (β : ℝ) (bias : Bias X β)
    (g : V → ℝ) (unit : ∀ x, g x^2 = 1) :
    (𝔼 y, smooth X g y ^ 2) ≤ (𝔼 y, g y)^2 + β^2 := by
  have total := parseval g
  simp only [unit,Fintype.expect_const] at total
  rw [← parseval]
  calc
    _ ≤ ∑ a : Dual Bit V, ((if a = 0 then (𝔼 y, g y)^2 else 0) + coeff g a ^ 2 * β^2) := by
      apply sum_le_sum
      intro a _
      rw [convolution,mul_pow]
      by_cases h : a = 0
      · subst a
        have zero : χ 0 = 1 := by simp [χ,phase]
        simp only [coeff,LinearMap.zero_apply,zero,Fintype.expect_const,mul_one,one_pow,↓reduceIte]
        exact le_add_of_nonneg_right (by positivity)
      rw [ite_eq_right h,zero_add]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((bias a h).trans (le_abs_self _))) (sq_nonneg _)
    _ = _ := by rw [sum_add_distrib,← sum_mul,total]; simp

theorem support_bias (samples : I → V) (β : ℝ) (bias : Bias samples β) :
    (Fintype.card V : ℝ) / Fintype.card I ≤ 1 + (Fintype.card V - 1 : ℝ)*β^2 := by
  let b := fun a : Dual Bit V => 𝔼 i, χ (a (samples i))
  have upper : ∑ a, b a ^ 2 ≤ 1 + (Fintype.card V - 1 : ℝ)*β^2 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Dual Bit V))]
    have one : b 0 = 1 := by simp [b,χ,phase]
    rw [one,one_pow]
    apply add_le_add le_rfl
    have h := sum_le_card_nsmul (univ.erase 0) (fun a => b a ^ 2) (β^2) (fun a ha =>
      sq_le_sq.mpr ((bias a (mem_erase.mp ha).1).trans (le_abs_self _)))
    simpa [nsmul_eq_mul,card_erase_of_mem,dual_card,Nat.cast_sub (Fintype.card_pos (α := V))] using h
  apply le_trans _ upper
  have delta (i j : I) : ∑ a : Dual Bit V, χ (a (samples i))*χ (a (samples j)) =
      if samples i = samples j then (Fintype.card V : ℝ) else 0 := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) (fourier_indicator (samples i) (samples j))
    simpa [χ,dual_card,apply_ite] using h
  simp only [b,sq,expect_mul_expect,← expect_sum_comm,delta]
  apply le_expect univ_nonempty
  intro i _
  rw [Fintype.expect_eq_sum_div_card]
  gcongr
  exact le_trans (by simp) (single_le_sum (f := fun j =>
    if samples i = samples j then (Fintype.card V : ℝ) else 0) (by intros; split <;> positivity) (mem_univ i))

end RhoFloor.Track102
