module
public import RhoFloor.Frontier.Track108Base

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

/-- Bidiagonal U with x m = 0. The boundary term makes the induction telescope. -/
theorem bidiagonal (x y : ℕ → Bit) (m : ℕ) :
    (∑ i ∈ range m, (x i+x (i+1))*(∑ j ∈ range (i+1), y j)) =
      (∑ i ∈ range m, x i*y i) + x m*(∑ j ∈ range m, y j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i => x i*y i),sum_range_succ y]
    have step : ∀ a b c d e : Bit, a+b*c+(b+d)*(c+e) = a+b*e+d*(c+e) := by
      unfold Bit; decide
    exact step _ _ _ _ _

theorem bilinear_cancel (x y : ℕ → Bit) (m : ℕ) (boundary : x m = 0) :
    (∑ i ∈ range m, x i*y i) +
    (∑ i ∈ range m, (x i+x (i+1))*(∑ j ∈ range (i+1), y j)) = 0 := by
  rw [bidiagonal,boundary,zero_mul,add_zero,bit_cancel]

def spectral (a b : Bit) : ℤ := ∑ x : Bit, ∑ y : Bit, signBit (x*y+x*a+y*b+0)

theorem matched_mass (m : ℕ) (a b : Cube m) :
    Fintype.card (Cube m × Cube m) = 2^(2*m) ∧
    (∏ i, spectral (a i) (b i))^2 = 2^(2*m) := by
  have e (x y : Bit) : spectral x y ^ 2 = 4 := by
    rw [spectral,cross_term]
    unfold signBit
    split <;> norm_num
  constructor
  · simp [Cube,Bit,ZMod.card,two_mul,pow_add]
  rw [← prod_pow]
  simp only [e,prod_const,card_univ,Fintype.card_fin,pow_mul]
  rfl

theorem support_block : ∀ a : Bit,
    (∑ b : Bit, weight (1+a,b,0)*signBit (a*b)) = 2 := by
  unfold weight signBit Bit
  decide +kernel

theorem support_masses (m : ℕ) (a : Cube m) :
    Fintype.card (Cube m) = 2^m ∧
    (∑ b : Cube m, ∏ i, weight (1+a i,b i,0)*signBit (a i*b i)) = 2^m := by
  refine ⟨by simp [Cube,Bit,ZMod.card],?_⟩
  rw [← Fintype.prod_sum (fun i b => weight (1+a i,b,0)*signBit (a i*b))]
  simp [support_block]

theorem retain_error (n k : ℕ) (few : k ≤ 2^n) :
    |(1:ℝ)/2 - k/(2*2^n)| = (1-k/2^n)/2 := by
  have h : (k:ℝ) ≤ 2^n := by exact_mod_cast few
  have b : (k:ℝ)/2^n ≤ 1 := (div_le_one (by positivity)).mpr h
  rw [show (k:ℝ)/(2*2^n) = (k/2^n)/2 by ring,abs_of_nonneg (by linarith)]
  ring

/-- The final frequency on each side is forced by parity. -/
theorem repeated_abs (m : ℕ) (pos : 2 ≤ m) :
    (Fintype.card (Cube (m-1) × Cube (m-1)) : ℝ)/2^m = 2^(m-2) ∧
    (Even m → ∀ x y : Bit, (∑ _ : Fin m, x*y) = 0) := by
  constructor
  · rw [div_eq_iff (by positivity)]
    simp [Cube,Bit,ZMod.card,← pow_add,show m-1+(m-1) = m-2+m by omega]
  rintro ⟨k,rfl⟩ x y
  rw [sum_const,card_univ,Fintype.card_fin,add_smul,bit_cancel]

theorem law_lift {X : Type} [Fintype X] (μ : X → ℝ) (f p : X → ℝ) (ξ : ℝ)
    (pos : ∀ x, 0 ≤ μ x) (law : ∑ x, μ x = 1) (point : ∀ x, |f x-p x| ≤ ξ) :
    |(∑ x, μ x*f x) - ∑ x, μ x*p x| ≤ ξ := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  conv_rhs => rw [← one_mul ξ,← law,sum_mul]
  apply sum_le_sum
  intro x _
  rw [← mul_sub,abs_mul,abs_of_nonneg (pos x)]
  exact mul_le_mul_of_nonneg_left (point x) (pos x)

theorem additive_lift (truth approx generator estimate ε ξ : ℝ)
    (uniform : |truth-approx| ≤ ξ) (fool : |approx-generator| ≤ ε)
    (seed : |generator-estimate| ≤ ξ) : |truth-estimate| ≤ ε+2*ξ := by
  obtain ⟨a,b⟩ := abs_le.mp uniform
  obtain ⟨c,d⟩ := abs_le.mp fool
  obtain ⟨e,f⟩ := abs_le.mp seed
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end RhoFloor.Track108
