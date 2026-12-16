module
public import RhoFloor.Frontier.Track104Cover

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {n a m : ℕ}

def miss (v : Bits n) (coins : Fin a → Bits n) := v ≠ 0 ∧ ∀ i, dot v (coins i) = 0

theorem parity_error (v : Bits n) :
    2^a * #{r : Fin a → Bits n | miss v r} ≤ Fintype.card (Fin a → Bits n) := by
  by_cases e : v = 0
  · simp [e,miss]
  let S := univ.filter fun w => dot v w = 0
  let f (r : Fin a → ↥S) := fun i => (r i).val
  have sub : (univ.filter fun r : Fin a → Bits n => miss v r) ⊆ univ.image f := by
    intro r h
    exact mem_image.mpr ⟨fun i => ⟨r i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2 i⟩⟩,mem_univ _,rfl⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)).trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← mul_pow,Fintype.card_fun,
    Fintype.card_fin,bits_card]
  exact le_of_eq (congrArg (fun b => b^a) (parity_fair v e))

def zeroPoly (r : Fin a → Bits n) (v : Bits n) := ∏ i, (1-dot v (r i))

theorem true_input (r : Fin a → Bits n) (v : Bits n) (ok : ¬miss v r) :
    zeroPoly r v = if v = 0 then 1 else 0 := by
  by_cases e : v = 0
  · simp [e,zeroPoly,dot]
  have bad : ¬∀ i, dot v (r i) = 0 := fun h => ok ⟨e,h⟩
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  have h := (show ∀ t : Bit, t ≠ 0 → t = 1 by decide) _ hi
  rw [ite_eq_right e,zeroPoly,prod_eq_zero (mem_univ i) (by rw [h,sub_self])]

theorem parity_degree {V : Type} [AddCommGroup V] (r : Fin a → Bits n) (h : ℕ)
    (v : V → Bits n) (deg : ∀ i, Degree (a^h) (fun x => v x i)) :
    Degree (a^(h+1)) (fun x => zeroPoly r (v x)) := by
  have one (i : Fin a) (S : Finset (Fin n)) :
      Degree (a^h) (fun x => ∑ j ∈ S, v x j * r i j) := by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact degree_const ..
    | @insert j S hj ih =>
      simp only [sum_insert hj]
      have d := degree_scale _ (r i j) _ (deg j)
      simp_rw [mul_comm (r i j)] at d
      exact degree_sum _ _ _ d ih
  unfold zeroPoly
  rw [show a^(h+1) = #(univ : Finset (Fin a))*a^h by simp [pow_succ']]
  apply system_degree
  intro i _
  simp only [sub_eq_add_neg,CharTwo.neg_eq]
  exact degree_sum _ _ _ (degree_const _ _) (one i univ)

variable {X J : Type} [Fintype X] [Fintype J]

omit [Fintype X] in
theorem first_error (trueWords : X → J → Bits n) (truth : X → Bit)
    (approx : (Fin a → Bits n) → X → Bit)
    (sound : ∀ r x, (∀ j, ¬ miss (trueWords x j) r) → approx r x = truth x)
    (budget : 65536 * Fintype.card J ≤ 2^a) (x : X) :
    65536 * #{r | approx r x ≠ truth x} ≤ Fintype.card (Fin a → Bits n) := by
  let E (j : J) := univ.filter (miss (trueWords x j) (a := a))
  have sub : (univ.filter fun r => approx r x ≠ truth x) ⊆ univ.biUnion E := by
    intro r h
    by_contra no
    apply (mem_filter.mp h).2 (sound r x ?_)
    exact fun j bad => no (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,bad⟩⟩)
  have e := (card_le_card sub).trans card_biUnion_le
  have q : 2^a * ∑ j, #(E j) ≤ Fintype.card J * Fintype.card (Fin a → Bits n) := by
    rw [mul_sum,← card_univ (α := J),← smul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ => parity_error _
  apply le_of_mul_le_mul_left _ (show 0 < 2^a by positivity)
  exact le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e))
    ((Nat.mul_le_mul_left 65536 q).trans (by rw [← mul_assoc]; gcongr))

-- e=0 and e>0 use the same fixing but different integral roundings.
omit [Fintype X] in
theorem fix_coins {R : Type} [Fintype R] [Nonempty R] (D : Finset X)
    (wrong : R → X → Prop) (risk : ∀ x, 65536*#{r | wrong r x} ≤ Fintype.card R) :
    ∃ r, 65536 * #{x ∈ D | wrong r x} ≤ #D := by
  by_contra! no
  have h := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => no i)
  simp only [sum_const,card_univ,smul_eq_mul,← mul_sum] at h
  conv_rhs at h => arg 2; arg 2; ext r; rw [card_filter]
  rw [sum_comm,mul_sum] at h
  have u := sum_le_card_nsmul D (fun x => 65536*∑ r, if wrong r x then 1 else 0)
    (Fintype.card R) (fun x _ => by simpa using risk x)
  rw [smul_eq_mul,mul_comm] at u
  exact h.not_ge u

theorem corruption {R : Type} [Fintype R] [Nonempty R] {ρ : ℕ} (length : Fintype.card X = 65536*ρ)
    (truth y : X → Bit) (approx : R → X → Bit)
    (risk : ∀ x, 65536*#{r | approx r x ≠ truth x} ≤ Fintype.card R)
    (edits : distance y truth ≤ ρ) :
    ∃ r, 65536*#{x | y x = truth x ∧ approx r x ≠ truth x} ≤ 65536*ρ-distance y truth ∧
      distance y (approx r) ≤ (if distance y truth = 0 then ρ else 2*ρ-1) := by
  let D := univ.filter fun x => y x = truth x
  obtain ⟨r,hr⟩ := fix_coins D (fun r x => approx r x ≠ truth x) (by convert risk using 1; congr! 5)
  let E := univ.filter fun x => y x ≠ truth x
  let F := univ.filter fun x => y x = truth x ∧ approx r x ≠ truth x
  have split : #D + #E = 65536*ρ := by
    rw [← length,← card_univ]
    exact card_filter_add_card_filter_not _
  have b : 65536*#F ≤ #D := by
    unfold D at hr
    rw [filter_filter] at hr
    convert hr using 1; congr! 4
  have u : distance y (approx r) ≤ #E + #F := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro x h
    simp only [mem_filter, mem_univ, true_and] at h
    have ne := h
    by_cases e : y x = truth x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e,fun z => ne (e.trans z.symm)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have q : distance y truth = #E := by unfold distance E; congr! 3
  refine ⟨r,?_,?_⟩
  · change 65536*#F ≤ _
    omega
  · split <;> omega

theorem row_charge {Y : Type} [Fintype Y] (f g : X → Y → Bit) :
    distance f g ≤ distance (Function.uncurry f) (Function.uncurry g) := by
  unfold distance
  apply le_trans _ (card_image_le (f := Prod.fst))
  apply card_le_card
  intro x h
  simp only [mem_image,mem_filter,mem_univ,true_and] at h ⊢
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  exact ⟨(x,y),hy,rfl⟩

theorem errors_paid {ρ : ℕ} (f g y : X → Bit)
    (paid : distance y f + distance f g ≤ ρ) : distance y g ≤ ρ := by
  apply le_trans _ paid
  unfold distance
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x
  simp only [mem_filter,mem_univ,true_and,mem_union]
  exact fun h => or_iff_not_imp_left.mpr fun e => fun a => h ((not_not.mp e).trans a)

end RhoFloor.Track104
