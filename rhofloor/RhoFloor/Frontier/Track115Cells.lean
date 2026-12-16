module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {X I : Type}

theorem unlabeled_test (U : Finset X) (incident : X → Finset I) (D : ℕ) :
    (∀ x ∈ U, (incident x).card ≤ D) ↔
      ∀ S : Finset I, S.card = D+1 → {x ∈ U | S ⊆ incident x} = ∅ := by
  constructor
  · intro cap S size
    apply filter_eq_empty_iff.mpr
    intro x hx sub
    have := (card_le_card sub).trans (cap x hx)
    omega
  intro test x hx
  by_contra! fail
  obtain ⟨S,sub,hS⟩ := exists_subset_card_eq (show D+1 ≤ (incident x).card from fail)
  exact (filter_eq_empty_iff.mp (test S hS)) hx sub

theorem dictionary_subtraction (U B : Finset X) (p : X → Prop) [DecidablePred p] :
    ((U \ B).filter p).card = (U.filter p).card - ((U ∩ B).filter p).card := by
  rw [← card_sdiff_of_subset (filter_subset_filter p inter_subset_left)]
  congr 1
  ext x
  simp
  tauto

theorem one_label {L : Type} (parts : Finset (I × L))
    (unique : ∀ a ∈ parts, ∀ b ∈ parts, a.1 = b.1 → a = b) :
    (parts.image Prod.fst).card = parts.card := card_image_of_injOn unique

variable [Fintype I]

omit [Fintype I] in
def population (U : Finset X) (key : X → Finset I) (S : Finset I) :=
  #{x ∈ U | key x = S}

theorem descending (U : Finset X) (key : X → Finset I) (S : Finset I) :
    population U key S = #{x ∈ U | S ⊆ key x} -
      ∑ T : Finset I with S ⊂ T, population U key T := by
  have h : (∑ T : Finset I, if S ⊆ T then population U key T else 0) =
      #{x ∈ U | S ⊆ key x} := by
    have e (T : Finset I) : (if S ⊆ T then population U key T else 0) =
        ∑ x ∈ U with key x = T, if S ⊆ key x then 1 else 0 := by
      rw [← sum_filter]
      by_cases sub : S ⊆ T
      · rw [ite_eq_left sub,filter_true_of_mem (fun x hx => by rw [(mem_filter.mp hx).2]; exact sub)]
        simp [population]
      rw [ite_eq_right sub,filter_eq_empty_iff.mpr (fun x hx => by rw [(mem_filter.mp hx).2]; exact sub)]
      simp
    simp_rw [e]
    rw [sum_fiberwise,← sum_filter]
    simp
  rw [← h,← sum_filter]
  let upper := univ.filter (fun T : Finset I => S ⊆ T)
  have strict : univ.filter (fun T : Finset I => S ⊂ T) = upper.erase S := by
    ext T
    simp [upper,Finset.ssubset_iff_subset_ne,ne_comm,and_comm]
  rw [strict,← add_sum_erase upper _ (show S ∈ upper by simp [upper])]
  omega

omit [Fintype I] in
theorem fill_cells (U : Finset X) (key : X → Finset I) (want : Finset I → ℕ)
    (cap : ∀ S, want S ≤ population U key S) :
    ∃ word : X → Bool, ∀ S, #{x ∈ U | key x = S ∧ word x} = want S := by
  choose A sub count using fun S => exists_subset_card_eq (cap S)
  refine ⟨fun x => decide (x ∈ A (key x)),?_⟩
  intro S
  rw [← count]
  congr 1
  ext x
  simp only [mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,eq,mem⟩
    rwa [← eq]
  intro h
  obtain ⟨hx,e⟩ := mem_filter.mp (sub S h)
  exact ⟨hx,e,by rwa [e]⟩

theorem marginal (U : Finset X) (key : X → Finset I) (word : X → Bool) (i : I) :
    #{x ∈ U | i ∈ key x ∧ word x} =
      ∑ S : Finset I with i ∈ S, #{x ∈ U | key x = S ∧ word x} := by
  have e := sum_fiberwise U key (fun x => if i ∈ key x ∧ word x then 1 else 0 : X → ℕ)
  rw [sum_filter]
  rw [card_filter,← e]
  apply sum_congr rfl
  intro S _
  rw [sum_filter,card_filter,Finset.ite_sum_zero]
  apply sum_congr rfl
  intro x _
  by_cases h : key x = S <;> by_cases t : i ∈ S <;> simp [h,t]

end
end RhoFloor.Track115
