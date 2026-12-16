module
public import RhoFloor.Frontier.Track114Barrier

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

/-- Two operand orders with a nonzero quadratic part, plus the affine case.
Here w is the number of linear shifts, h the number of old quadratic parts. -/
theorem conditioned_step (w h a b c : ℕ) (wpos : 0 < w) (rw1 : a ≤ 4*w)
    (rw2 : b ≤ 4*w) (affine : (2*h ≤ w ∧ c ≤ 3*w+6*h) ∨ c ≤ 1) :
    2*(a+b+c) ≤ 32*w := by omega

/-- A pass of the nonexceptional tests, with cardinalities on full random
tapes. Conditioning on a prescribed bit doubles the permitted fraction. -/
theorem nonexceptional (k : ℕ) (mass : ℕ → ℕ)
    (shrink : ∀ i, mass (i+1)*2^(k-1) ≤ 32*mass i) (hk : 6 ≤ k) (n : ℕ) :
    mass n * 2^((k-6)*n) ≤ mass 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := shrink n
    rw [show k-1 = k-6+5 by omega,pow_add,← mul_assoc] at h
    have le : mass (n+1)*2^(k-6) ≤ mass n := by norm_num at h; omega
    rw [Nat.mul_succ,pow_add,mul_comm (2^_),← mul_assoc]
    exact (Nat.mul_le_mul_right _ le).trans ih

theorem no_quadratic_prefix {X A : Type} [Fintype X] [Nonempty X] [Fintype A]
    (N k t : ℕ) (hk : 6 ≤ k) (flats : Fintype.card A ≤ 2^((k+1)*N))
    (bad : A → X → Prop)
    (tapes : A → Finset (Fin t) → ℕ → ℕ)
    (start : ∀ a e, tapes a e 0 ≤ Fintype.card X)
    (step : ∀ a e i, tapes a e (i+1)*2^(k-1) ≤ 32*tapes a e i)
    (cover : ∀ a, #{x | bad a x} ≤ ∑ e, tapes a e (t-k))
    (negative : (k+1)*N+t < (k-6)*(t-k)) :
    ∃ x, ∀ a, ¬ bad a x := by
  by_contra! h
  let D := 2^((k-6)*(t-k))
  have le (a : A) : #{x | bad a x} * D ≤ 2^t * Fintype.card X := by
    apply (Nat.mul_le_mul_right D (cover a)).trans
    rw [sum_mul]
    have e := sum_le_sum (s := (univ : Finset (Finset (Fin t)))) (fun e _ =>
      (nonexceptional k (tapes a e) (step a e) hk (t-k)).trans (start a e))
    simpa [D] using e
  have union : (univ : Finset X) ⊆ univ.biUnion (fun a => univ.filter (bad a)) := by
    intro x _
    obtain ⟨a,ha⟩ := h x
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have c := Nat.mul_le_mul_right D ((card_le_card union).trans card_biUnion_le)
  rw [sum_mul,card_univ] at c
  have d := c.trans (sum_le_sum (fun a _ => le a))
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc] at d
  have lt : Fintype.card A*2^t < D :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ flats) (by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) negative)
  exact (Nat.mul_lt_mul_of_pos_right lt (Fintype.card_pos (α := X))).not_ge
    (by rwa [mul_comm D])

theorem cut_size (N k : ℕ) (hk : 8 ≤ k) :
    let t := k+((k+1)*N+k)/(k-7)+1
    (k+1)*N+t < (k-6)*(t-k) ∧
    (k-7)*t ≤ (k-7)*k+(k+1)*N+2*k ∧
    2*(t+(N+1)/2) ≤ 2*t+N+1 := by
  intro t
  let m := (k+1)*N+k
  have pos : 0 < k-7 := by omega
  have le := Nat.mul_div_le m (k-7)
  have lt := Nat.lt_mul_div_succ m pos
  change (k+1)*N+(k+m/(k-7)+1) < (k-6)*(k+m/(k-7)+1-k) ∧
    (k-7)*(k+m/(k-7)+1) ≤ _ ∧ _
  rw [show k+m/(k-7)+1-k = m/(k-7)+1 by rw [add_assoc,Nat.add_sub_cancel_left],show k-6 = (k-7)+1 by omega,
    add_mul (k-7) 1,one_mul, mul_add (k-7) (k+_),mul_add (k-7) k,
    mul_add (k-7) (m/_),mul_one]
  rw [Nat.mul_succ] at lt
  omega

theorem ordered_barrier {X Y : Type} (t : ℕ) (T : ℕ → X → Y) (good : ℕ → Prop)
    (expose : ∀ i < t, Function.Injective (T i)) (atCut : Function.Injective (T t))
    (fails : ¬ good t) (restricts : ∀ i, t ≤ i → good i → good t) :
    ¬ ∃ i, good i ∧ ∃ x y, x ≠ y ∧ T i x = T i y := by
  rintro ⟨i,h,x,y,ne,eq⟩
  rcases lt_trichotomy i t with lt|rfl|gt
  · exact ne (expose _ lt eq)
  · exact ne (atCut eq)
  exact fails (restricts i gt.le h)

end
end RhoFloor.Track114
