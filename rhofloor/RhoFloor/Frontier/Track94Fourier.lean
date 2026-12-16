module

public import RhoFloor.Frontier.Track94Orientation

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

variable {Ω C I : Type} [Fintype Ω] [Fintype C]

def chance (law : Ω → ℚ) (E : Ω → Prop) : ℚ := ∑ x, if E x then law x else 0

theorem chance_union (law : Ω → ℚ) (nn : ∀ x, 0 ≤ law x)
    (s : Finset I) (E : I → Ω → Prop) (bad : Ω → Prop)
    (cover : ∀ x, bad x → ∃ i ∈ s, E i x)
    {δ : ℚ} (bound : ∀ i ∈ s, chance law (E i) ≤ δ) :
    chance law bad ≤ s.card*δ := by
  apply le_trans _ (show (∑ i ∈ s, chance law (E i)) ≤ s.card*δ by
    simpa using sum_le_card_nsmul s (fun i => chance law (E i)) δ bound)
  unfold chance
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro x _
  have h (i) (_ : i ∈ s) : 0 ≤ if E i x then law x else 0 := by split <;> simp [nn]
  split
  · next hx =>
    obtain ⟨i,hi,he⟩ := cover x hx
    simpa [he] using single_le_sum h hi
  exact sum_nonneg h

variable [AddCommGroup C]

private theorem character_nonnegative (f : C → B)
    (linear : ∀ a b, f (a+b) = f a+f b) :
    0 ≤ ∑ a, paritySign (f a) := by
  by_cases hz : ∀ a, f a = 0
  · simp [hz,paritySign]
  obtain ⟨a,h⟩ := not_forall.mp hz
  have e := Equiv.sum_comp (Equiv.addLeft a) (fun b => paritySign (f b))
  simp only [Equiv.coe_addLeft,linear,parity_add,← mul_sum] at e
  rw [show paritySign (f a) = -1 by simp [paritySign,h]] at e
  linarith

/-- Averaging all characters costs one exceptional zero character. -/
theorem fourier_average (law : Ω → ℚ) (nn : ∀ x, 0 ≤ law x) (norm : ∑ x, law x = 1)
    (test : Ω → C → B) (bad : Ω → Prop)
    (linear : ∀ x a b, test x (a+b) = test x a+test x b)
    (detect : ∀ x, bad x → ∀ a, test x a = 0)
    {δ : ℚ} (err : 0 ≤ δ)
    (bias : ∀ a ≠ 0, ∑ x, law x * paritySign (test x a) ≤ δ) :
    chance law bad ≤ 1/(Fintype.card C : ℚ)+δ := by
  let M := (Fintype.card C : ℚ)
  let S (a : C) := ∑ x, law x * paritySign (test x a)
  have upper (a) : S a ≤ (if a = 0 then (1:ℚ) else 0)+δ := by
    by_cases h : a = 0
    · subst a
      have zero (x) : test x 0 = 0 := by simpa using (linear x 0 0)
      simp [S,zero,paritySign,norm,err]
    simpa [h] using bias a h
  have total : ∑ a, S a ≤ 1+M*δ := by
    apply (sum_le_sum (s := univ) (fun a _ => upper a)).trans
    simp [sum_add_distrib,M]
  have lower : chance law bad*M ≤ ∑ a, S a := by
    unfold chance S
    rw [sum_mul,sum_comm]
    apply sum_le_sum
    intro x _
    rw [← mul_sum]
    split
    · next h => simp [detect x h,M,paritySign]
    rw [zero_mul]
    exact mul_nonneg (nn x) (character_nonnegative _ (linear x))
  have pos : 0 < M := by unfold M; positivity
  apply le_of_mul_le_mul_right _ pos
  rw [add_mul,div_mul_cancel₀ _ pos.ne']
  linarith

theorem conditional_bias (law err : Ω → ℚ) (nn : ∀ x, 0 ≤ law x) (norm : ∑ x, law x = 1)
    (empty full : Ω → Prop) {δ a b : ℚ}
    (lo : chance law empty ≤ a) (hi : chance law full ≤ b)
    (bounded : ∀ x, |err x| ≤ 1) (small : ∀ x, ¬empty x → ¬full x → |err x| ≤ δ)
    (pos : 0 ≤ δ) : |∑ x, law x * err x| ≤ a+b+δ := by
  apply (abs_sum_le_sum_abs ..).trans
  have step (x) : |law x * err x| ≤
      (if empty x then law x else 0)+(if full x then law x else 0)+law x*δ := by
    rw [abs_mul,abs_of_nonneg (nn x)]
    have le := mul_le_mul_of_nonneg_left (bounded x) (nn x)
    have p := mul_nonneg (nn x) pos
    split_ifs with hx hy hz
    · linarith [nn x]
    · linarith
    · linarith
    simpa using mul_le_mul_of_nonneg_left (small x hx hz) (nn x)
  apply (sum_le_sum (s := univ) fun x _ => step x).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,norm,one_mul]
  exact add_le_add_left (add_le_add lo hi) _

end RhoFloor.Track94
