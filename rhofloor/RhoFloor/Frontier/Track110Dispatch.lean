module
public import RhoFloor.Frontier.Track110Moment
public import RhoFloor.Frontier.Track110Cyclic
public import RhoFloor.Frontier.Track110Filtration

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

theorem high_work {X : Type} (S : Finset X) (u C : X → ℝ) (i T : ℝ)
    (moment : ∑ x ∈ S, (2:ℝ)^(u x-i)*2^(lam*C x-delta*u x) ≤ 1) :
    ∑ x ∈ S with T ≤ C x, (2:ℝ)^(1139*u x/1250) ≤ 2^(i-lam*T) := by
  apply le_trans _ (mul_le_of_le_one_right (by positivity) moment)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => T ≤ C x) S) (by intros; positivity))
  apply sum_le_sum
  intro x hx
  rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold lam delta
  linarith [(mem_filter.mp hx).2]

theorem traversal {X : Type} (S : Finset X) (u C : X → ℝ) (i s T : ℝ) (hi : i ≤ s)
    (nonneg : ∀ x ∈ S, 0 ≤ u x)
    (moment : ∑ x ∈ S, (2:ℝ)^(u x-i)*2^(lam*C x-delta*u x) ≤ 1) :
    (#{x ∈ S | T ≤ C x+6*(s-i)}:ℝ) ≤ (2:ℝ)^(i-lam*T+6*lam*(s-i)) ∧
    (2:ℝ)^(i-lam*T+6*lam*(s-i)) ≤ 2^(s-lam*T) := by
  constructor
  · simp_rw [← sub_le_iff_le_add]
    rw [show i-lam*T+6*lam*(s-i) = i-lam*(T-6*(s-i)) by ring]
    refine le_trans ?_ (high_work S u C i _ moment)
    rw [← sum_boole (R := ℝ),← sum_filter]
    apply sum_le_sum
    intro x hx
    exact Real.one_le_rpow (by norm_num) (by linarith [nonneg _ (mem_filter.mp hx).1])
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold lam
  linarith

theorem low_charge (P : Finset (List Bool))
    (free : InformationTheory.IsPrefixFree (P : Set (List Bool)))
    (b q : List Bool → ℕ) (T : ℕ) (size : ∀ p ∈ P, q p = p.length+b p)
    (low : ∀ p ∈ P, 3*p.length+b p < T) :
    (∑ p ∈ P, (2:ℝ)^(q p+p.length)) =
      (∑ p ∈ P, (1/2:ℝ)^p.length * 2^(3*p.length+b p)) ∧
    (∑ p ∈ P, (2:ℝ)^(q p+p.length)) ≤ 2^T := by
  have eq : (∑ p ∈ P, (2:ℝ)^(q p+p.length)) =
      (∑ p ∈ P, (1/2:ℝ)^p.length * 2^(3*p.length+b p)) := by
    apply sum_congr rfl
    intro p hp
    rw [show 3*p.length+b p = p.length+(q p+p.length) by have := size p hp; omega,
      pow_add (2:ℝ) p.length,← mul_assoc,← mul_pow]
    norm_num
  refine ⟨eq,?_⟩
  rw [eq]
  apply le_trans _ (mul_le_of_le_one_left (by positivity) (binary_prefix P free))
  rw [sum_mul]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (low p hp).le) (by positivity)

theorem shared_substitution {V : Type} [AddCommGroup V] [Module Bit V] {q : ℕ}
    (K : V →ₗ[Bit] Cube q) (z z' : V) (w : Cube q) (diff : K (z+z') = w) :
    ∃! y : Cube q, K z = y ∧ ∀ h : Dual Bit (Cube q), h (K z') = h (y+w) := by
  refine ⟨K z,⟨rfl,fun h => ?_⟩,fun _ e => e.1.symm⟩
  rw [← diff,map_add K,← add_assoc,show K z+K z = 0 by funext i; exact bit_cancel _,zero_add]

/-- The common variable is summed exactly once. No normalization for y. -/
theorem low_characters {q f : ℕ} [Fintype (Dual Bit (Cube q × Cube f))]
    (A B : Cube q → Cube q × Cube f) (cost : Cube q → ℤ) :
    (∑ φ : Dual Bit (Cube q × Cube f), ∑ y, cost y*(signBit (φ (A y))*signBit (φ (B y)))) =
      (∑ y, if A y = B y then cost y else 0) * 2^(q+f) := by
  have size : Fintype.card (Dual Bit (Cube q × Cube f)) = 2^(q+f) := by
    rw [Module.card_eq_pow_finrank (K := Bit),Subspace.dual_finrank_eq,finrank_prod]
    simp [Cube,Bit,ZMod.card]
  rw [sum_comm,sum_mul]
  simp_rw [← mul_sum,fourier_indicator,size]
  apply sum_congr rfl
  intro y _
  split <;> simp

theorem pair_crossing (s : ℝ) (hs : 0 ≤ s) :
    let t := 97300000*s/2106926607
    let T := ⌈t⌉₊
    s-lam*t = 2106480000*s/2106926607 ∧
    20000*s/20973+t = 2106480000*s/2106926607 ∧
    s-lam*T ≤ 2106480000*s/2106926607 ∧
    20000*s/20973+T < 2106480000*s/2106926607+1 := by
  intro t T
  have lo : t ≤ T := Nat.le_ceil _
  have hi : (T:ℝ) < t+1 := Nat.ceil_lt_add_one (by unfold t; positivity)
  unfold lam
  unfold t at *
  exact ⟨by ring,by ring,by linarith,by linarith⟩

theorem boost : (111:ℚ) < (1-2106480000/2106926607)/(1-524287/524288) ∧
    (2106926607:ℚ)/2106480000 < 101/100 := by norm_num

end
end RhoFloor.Track110
