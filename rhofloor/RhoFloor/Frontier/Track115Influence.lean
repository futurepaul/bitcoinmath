module
public import RhoFloor.Frontier.Track115Sampling

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {X I : Type} [Fintype X] [Fintype I]

theorem symmetrize (τ : X ≃ X) (inv : ∀ x, τ (τ x) = x) (w f : X → ℚ) :
    (∑ x, (w x+w (τ x))/2 * f x * f (τ x)) = ∑ x, w x * f x * f (τ x) := by
  have h := Equiv.sum_comp τ (fun x => w x*f x*f (τ x))
  simp only [inv] at h
  have e (x) : (w x+w (τ x))/2 * f x * f (τ x) =
      (w x*f x*f (τ x)+w (τ x)*f (τ x)*f x)/2 := by ring
  simp_rw [e,← sum_div,sum_add_distrib,h]
  ring

omit [Fintype X] in
theorem hash_isolation {G : Type} [AddCommGroup G] [Module Bit G] [Fintype G]
    [Fintype (Dual Bit G)] (H : I → G) (inj : Function.Injective H) (score : I → ℤ) (d : I) :
    (∑ r : Dual Bit G, ∑ i, score i*(signBit (r (H i))*signBit (r (H d)))) =
      score d * Fintype.card (Dual Bit G) := by
  rw [sum_comm]
  simp_rw [← mul_sum,fourier_indicator,inj.eq_iff]
  simp [mul_ite]

theorem hash_halving (pairs : I → X → Bool) (fair : ∀ i,
    2*#{r | pairs i r} = Fintype.card X) [Nonempty X] :
    ∃ r, 2*#{i | pairs i r} ≤ Fintype.card I := by
  by_contra! bad
  have lt := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset X).Nonempty)
    (fun r _ => bad r)
  simp only [← mul_sum,card_filter] at lt
  rw [sum_comm,mul_sum] at lt
  simp only [← card_filter,fair,sum_const,card_univ,smul_eq_mul] at lt
  nlinarith

omit [Fintype X] [Fintype I] in
theorem representative_flip (P : X → Bool) (f : X → Bool → ℚ) (x : X) (t : Bool) :
    let g := fun u => if u && P x then -f x u else f x u
    (f x t*f x (!t)-g t*g (!t))/2 = if P x then f x t*f x (!t) else 0 := by
  cases t <;> cases P x <;> simp

omit [Fintype X] in
theorem squared_insertion (a : I → ℚ) (P : I → Bool) (f : ℚ) :
    let w := ∑ i, if P i then a i else 0
    (∑ i, a i * (if P i then w*f else 0)) = w^2*f := by
  intro w
  have eq (i : I) : a i*(if P i then w*f else 0) = (if P i then a i else 0)*(w*f) := by
    split <;> simp
  simp_rw [eq,← sum_mul]
  change w*(w*f) = _
  ring

theorem fourth_moment (W : X → ℝ) (β P : ℝ) (pos : 0 < β)
    (norm : ∑ x, W x^2 = Fintype.card X*β)
    (cap : ∑ x, W x^4 ≤ Fintype.card X*P*β^2) :
    (∑ x, (W x^2/β-1)) = 0 ∧ (∑ x, (W x^2/β-1)^2) ≤ Fintype.card X*(P-1) := by
  constructor
  · rw [sum_sub_distrib,← sum_div,norm,sum_const,card_univ,nsmul_eq_mul]
    field_simp
    ring
  have e (x) : (W x^2/β-1)^2 = (W x^4-2*β*W x^2+β^2)/β^2 := by field_simp; ring
  simp_rw [e,← sum_div,sum_add_distrib,sum_sub_distrib,← mul_sum,norm,sum_const,
    card_univ,nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  linarith

variable [AddCommGroup X]

theorem translate_average (D : X → ℝ) (zero : ∑ x, D x = 0) (m : ℕ) :
    ∃ t : Fin m → X, (∑ x, (∑ i, D (x+t i))^2) ≤ m*∑ x, (D x)^2 := by
  induction m with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨t,h⟩ := ih
    let u (x) := ∑ i, D (x+t i)
    have neg : ∃ a, ∑ x, u x*D (x+a) ≤ 0 := by
      by_contra! bad
      have z (x : X) : (∑ a, D (x+a)) = 0 := (Equiv.sum_comp (Equiv.addLeft x) D).trans zero
      have pos := sum_pos (s := univ) (fun a _ => bad a) univ_nonempty
      rw [sum_comm] at pos
      simp [← mul_sum,z] at pos
    obtain ⟨a,ha⟩ := neg
    refine ⟨Fin.cons a t,?_⟩
    have e (x) : (∑ i, D (x+(Fin.cons a t : Fin (m+1) → X) i))^2 =
        u x^2+2*(u x*D (x+a))+D (x+a)^2 := by
      simp [Fin.sum_univ_succ,u]
      ring
    have z : (∑ x, D (x+a)^2) = ∑ x, D x^2 :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => D x^2)
    simp_rw [e,sum_add_distrib,← mul_sum,z,Nat.cast_succ]
    change (∑ x, u x^2) ≤ _ at h
    linarith

theorem every_sign (S f : X → ℝ) (sign : ∀ x, f x^2 = 1)
    (P : ℝ) (m : ℕ) (pos : 0 < m)
    (cap : ∑ x, S x^2 ≤ (m:ℝ)*(Fintype.card X*(P-1))) :
    (avg (fun x => S x*f x)/m)^2 ≤ (P-1)/m := by
  have h := avg_square (fun x => S x*f x)
  simp only [mul_pow,sign,mul_one] at h
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have b : avg (fun x => S x^2) ≤ m*(P-1) := by
    rw [avg,div_le_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right (h.trans b) (Nat.cast_nonneg (α := ℝ) m)]

end
end RhoFloor.Track115
