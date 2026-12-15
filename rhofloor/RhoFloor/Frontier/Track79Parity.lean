module

public import RhoFloor.Frontier.Track79Chart

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

theorem select_update {A : Frame J k} {s : Edge J k} {v : J}
    (hv : v ∉ s.val) (r : Word (Fin k)) :
    select (update A v r) (enumeration s) = select A (enumeration s) := by
  ext i j
  have h : enumeration s i ≠ v := fun he => hv (he ▸ enum_mem s i)
  simp [select,h]

theorem inside {A : Frame J k} {s : Edge J k} (i : Fin k) (r : Word (Fin k)) :
    select (update A (enumeration s i) r) (enumeration s) =
      (select A (enumeration s)).updateRow i r := by
  ext j w
  by_cases hj : j = i <;> simp [hj,select,Matrix.updateRow_apply]

theorem linear_entry (A : Frame J k) (v : J) (s : Edge J k) (h : v ∈ s.val)
    (x y : Word (Fin k)) :
    plucker (update A v (x+y)) s = plucker (update A v x) s + plucker (update A v y) s := by
  obtain ⟨i,rfl⟩ := (show v ∈ Set.range (enumeration s) by rw [enum_range]; exact h)
  simp only [plucker,inside,det_updateRow_add]

variable [Fintype J]

theorem pivot_sum (s : Edge J k) (f : Form J k → Bit) :
    ∑ p ∈ points J k, p s * f p =
      ∑ A : Frame J k with select A (enumeration s) = 1, f (plucker A) := by
  rw [← chart_sum,sum_filter]
  apply sum_congr rfl
  intro p _
  rw [entry_enum]
  rcases bit_cases (p s) with h|h <;> simp [h]

theorem row_cancel (s : Edge J k) (v : J) (hv : v ∉ s.val) (f : Form J k → Bit)
    (h : ∀ A, select A (enumeration s) = 1 → ∃ d : Word (Fin k), d ≠ 0 ∧
      ∀ x, f (plucker (update A v (x+d))) = f (plucker (update A v x))) :
    ∑ p ∈ points J k, p s * f p = 0 := by
  rw [pivot_sum,← sum_fiberwise _ (fun A => update A v 0)]
  apply sum_eq_zero
  intro A _
  by_cases he : select A (enumeration s) = 1
  · obtain ⟨d,hd,hf⟩ := h A he
    apply sum_involution (fun B _ => update B v (B v+d))
    · intro B hB
      have e := (mem_filter.mp hB).2
      subst A
      simpa using congrArg (fun z => f (plucker B)+z) (hf (B v))
    · intro B _ _ hB
      have hz := congrFun hB v
      simp [hd] at hz
    · intro B _; simp [cancel₂]
    · intro B hB
      simpa only [mem_filter,mem_univ,select_update hv,update_idem] using hB
  · apply sum_eq_zero
    intro B hB
    obtain ⟨hh,hb⟩ := mem_filter.mp hB
    exact (he (by rw [← hb,select_update hv]; exact (mem_filter.mp hh).2)).elim

def mon (H : Finset (Edge J k)) (p : Form J k) := ∏ s ∈ H, p s

theorem light_row (H : Finset (Edge J k)) (s : Edge J k) (v : J)
    (hv : v ∉ s.val) (hd : (H.filter fun t => v ∈ t.val).card < k) :
    ∑ p ∈ points J k, p s * mon H p = 0 := by
  apply row_cancel s v hv
  intro A _
  let T := H.filter fun t => v ∈ t.val
  let F (x : Word (Fin k)) : T → Bit := fun t => plucker (update A v x) t.val
  have hc : Fintype.card (T → Bit) < Fintype.card (Word (Fin k)) := by
    simp only [Word,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
      show Fintype.card Bit = 2 from ZMod.card 2]
    exact Nat.pow_lt_pow_right (by decide) hd
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F hc
  refine ⟨x+y,fun h => hne (by rw [← cancel₂ x y,h,zero_add]),fun z => ?_⟩
  apply prod_congr rfl
  intro t ht
  by_cases hm : v ∈ t.val
  · have e : plucker (update A v x) t = plucker (update A v y) t :=
      congrFun he ⟨t,mem_filter.mpr ⟨ht,hm⟩⟩
    rw [linear_entry _ _ _ hm,linear_entry _ _ _ hm,e,twice,add_zero]
  · simp only [plucker,select_update hm]

theorem small_moment (H : Finset (Edge J k)) (hne : H.Nonempty)
    (hh : H.card < Fintype.card J) (hk : 0 < k) (he : k < Fintype.card J) :
    ∑ p ∈ points J k, mon H p = 0 := by
  let d (v : J) := (H.filter fun t => v ∈ t.val).card
  have total : ∑ v, d v = H.card*k := by
    simp only [d,card_filter]
    rw [sum_comm]
    simp [show ∀ t : Edge J k, t.val.card = k from fun t => t.property]
  obtain ⟨v,hv,hhv⟩ : ∃ v, d v < k ∧ ∃ s ∈ H, v ∉ s.val := by
    by_cases h : H.card < k
    · obtain ⟨t,ht⟩ := hne
      obtain ⟨v,hv⟩ := not_subset.mp (show ¬(univ : Finset J) ⊆ t.val from
        fun h => he.not_ge (by simpa [t.property] using card_le_card h))
      exact ⟨v,lt_of_le_of_lt (card_filter_le _ _) h,t,ht,hv.2⟩
    by_contra! hn
    have hu : ∀ v, k ≤ d v := by
      intro v
      by_contra! ht
      have e : H.filter (fun t => v ∈ t.val) = H := filter_true_of_mem (hn v ht)
      simp [d,e] at ht
      omega
    have hle := sum_le_sum (s := univ) fun v _ => hu v
    rw [total,sum_const,card_univ,smul_eq_mul] at hle
    exact (Nat.mul_lt_mul_of_pos_right hh hk).not_ge hle
  obtain ⟨s,hs,hvs⟩ := hhv
  have hf : ((H.erase s).filter fun t => v ∈ t.val).card < k :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ (erase_subset _ _))) hv
  simpa only [mon,mul_prod_erase _ _ hs] using light_row (H.erase s) s v hvs hf

end Grass

end
end RhoFloor.Track79
