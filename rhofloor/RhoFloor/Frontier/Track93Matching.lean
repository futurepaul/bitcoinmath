module

public import RhoFloor.Frontier.Track93Cycles

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Equiv
variable {α : Type} [DecidableEq α] [Fintype α]

def Propagates (X H S : Finset α) (P : Perm α) : Prop :=
  ∀ h : Word α, (∀ x ∈ X, h x = h (P x)) →
    (∀ x ∈ S, ∃ b ∈ X \ S, h x = h b) → ∃ c, ∀ x ∈ X ∪ H, h x = c

omit [Fintype α] in
theorem chain_value (L : List α) (y : α) (hn : (L ++ [y]).Nodup)
    (h : Word α) (he : ∀ b ∈ L, h b = h ((L ++ [y]).formPerm b)) :
    ∀ b ∈ L ++ [y], h b = h y := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.cons_append] at hn ⊢
    have e : ∀ b ∈ L ++ [y], (a :: (L ++ [y])).formPerm b = (L ++ [y]).formPerm b ∨ b = y := by
      intro b hb
      by_cases by' : b = y
      · exact Or.inr by'
      left
      rw [← List.singleton_append,List.formPerm_eq_of_isRotated (show ([a] ++ (L ++ [y])).Nodup from hn) List.isRotated_append]
      simp only [List.append_assoc,List.singleton_append,List.formPerm_append_pair,Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne by' (by rintro rfl; exact hn.notMem hb)]
    have tail := ih hn.of_cons fun b hb => by
      have ne : b ≠ y := by
        rintro rfl
        exact (List.nodup_append.mp hn.of_cons).2.2 b hb b (by simp) rfl
      exact (he b (by simp [hb])).trans (congrArg h ((e b (by simp [hb])).resolve_right ne))
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · refine (he _ List.mem_cons_self).trans (tail _ ?_)
      change (b :: (L ++ [y])).formPerm b ∈ L ++ [y]
      generalize ht : L ++ [y] = T at *
      cases T with
      | nil => simp at ht
      | cons c T => rw [List.formPerm_apply_head _ _ _ hn]; simp
    exact tail _ hb

private theorem order_exists (X H S : Finset α) (hs : S ⊆ X) (hd : Disjoint X H)
    (hn : H.Nonempty) (hc : H.card ≤ S.card + 1) (hb : (X \ S).Nonempty) :
    ∃ L : List α, ∃ z ∈ H, (L ++ [z]).Nodup ∧ (L ++ [z]).toFinset = X ∪ H ∧
      Propagates X H S (L ++ [z]).formPerm ∧
      (2 ≤ H.card → ∃ P : Perm α, Perm.sign P = 1 ∧
        (∀ a ∈ X, P a = (L ++ [z]).formPerm a) ∧ ∀ a, a ∉ X → a ∉ H → P a = a) := by
  induction H using Finset.induction_on generalizing S X with
  | empty => simp at hn
  | @insert y H hy ih =>
    have dy : y ∉ X := fun h => disjoint_left.mp hd h (by simp)
    rw [card_insert_of_notMem hy] at hc
    by_cases nh : H.Nonempty
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by have := card_pos.mpr nh; omega)
      have xx := hs hx
      have sub : S.erase x ⊆ X.erase x := erase_subset_erase _ hs
      have diff : X.erase x \ S.erase x = X \ S := by
        ext a
        by_cases e : a = x <;> simp [e,hx]
      obtain ⟨L,z,hz,nd,ls,prop,_⟩ := ih _ _ sub
        (hd.mono (erase_subset _ _) (subset_insert _ _)) nh
        (by rw [card_erase_of_mem hx]; omega) (by rwa [diff])
      have fresh : x ∉ L ++ [z] := by
        rw [← List.mem_toFinset,ls]
        simp [show x ∉ H from fun h => disjoint_left.mp hd xx (mem_insert_of_mem h)]
      have last : y ∉ L ++ [z,x] := by
        rw [show L ++ [z,x] = (L ++ [z]) ++ [x] by simp,← List.mem_toFinset]
        rw [List.toFinset_append,ls]
        simp [hy,dy,show y ≠ x by rintro rfl; contradiction]
      have n₁ : (L ++ [z,x]).Nodup := by
        rw [show L ++ [z,x] = (L ++ [z]) ++ [x] by simp]
        exact nd.append (by simp) (List.disjoint_left.mpr (by intro a ha he; rw [List.mem_singleton.mp he] at ha; exact fresh ha))
      have n₂ := n₁.append (show [y].Nodup by simp) (List.disjoint_left.mpr (by intro a ha he; rw [List.mem_singleton.mp he] at ha; exact last ha))
      have eq : ((L ++ [z,x]) ++ [y]).toFinset = X ∪ insert y H := by
        rw [show L ++ [z,x] = (L ++ [z]) ++ [x] by simp,List.toFinset_append,List.toFinset_append,ls]
        ext a
        by_cases ax : a = x <;> simp [ax,xx]
      have zX : z ∉ X := fun h => disjoint_left.mp hd h (mem_insert_of_mem hz)
      have len : 2 ≤ (L ++ [z]).length := by
        rw [← List.toFinset_card_of_nodup nd,ls]
        obtain ⟨b,hb⟩ := hb
        have hn' : (X.erase x).Nonempty := ⟨b,mem_erase.mpr
          ⟨by rintro rfl; exact (mem_sdiff.mp hb).2 hx,(mem_sdiff.mp hb).1⟩⟩
        rw [card_union_of_disjoint (hd.mono (erase_subset _ _) (subset_insert _ _))]
        exact Nat.add_le_add (card_pos.mpr hn') (card_pos.mpr nh)
      refine ⟨L ++ [z,x],y,by simp,n₂,eq,?_,?_⟩
      · intro h he center
        have step (a) (ha : a ∈ X.erase x) : h a = h ((L ++ [z]).formPerm a) := by
          obtain ⟨ne,ma⟩ := mem_erase.mp ha
          have az : a ≠ z := by rintro rfl; contradiction
          have ay : a ≠ y := by rintro rfl; contradiction
          have e := he a ma
          rwa [show (L ++ [z,x]) ++ [y] = (L ++ [z]) ++ [x,y] by simp,
            List.formPerm_append_pair,show (L ++ [z]) ++ [x] = L ++ [z,x] by simp,
            List.formPerm_append_pair,Perm.mul_apply,swap_apply_of_ne_of_ne ne ay,
            Perm.mul_apply,swap_apply_of_ne_of_ne az ne] at e
        obtain ⟨c,hc'⟩ := prop h step (by
          rw [diff]; exact fun a ha => center a (mem_of_mem_erase ha))
        obtain ⟨b,mb,eb⟩ := center x hx
        have ex := eb.trans (hc' b (mem_union_left _ (mem_erase.mpr
          ⟨by rintro rfl; exact (mem_sdiff.mp mb).2 hx,(mem_sdiff.mp mb).1⟩)))
        have ey := he x xx
        rw [show (L ++ [z,x]) ++ [y] = (L ++ [z]) ++ [x,y] by simp,
          List.formPerm_append_pair,Perm.mul_apply,swap_apply_left,
          List.formPerm_apply_of_notMem (by simpa using last)] at ey
        refine ⟨c,fun a ha => ?_⟩
        by_cases ax : a = x
        · rwa [ax]
        by_cases ay : a = y
        · exact ay ▸ ey.symm.trans ex
        exact hc' a (by simpa [ax,ay] using ha)
      · intro _
        obtain ⟨ev,keep⟩ := split_even nd len fresh last
        refine ⟨finish L z x y,ev,?_,?_⟩
        · intro a ha
          rw [show (L ++ [z,x]) ++ [y] = L ++ [z,x,y] by simp]
          exact keep a (by rintro rfl; contradiction) (by rintro rfl; contradiction)
        intro a ha hm
        rw [keep a (by rintro rfl; exact hm (mem_insert_of_mem hz)) (by rintro rfl; simp at hm),
          ← show (L ++ [z,x]) ++ [y] = L ++ [z,x,y] by simp]
        exact List.formPerm_apply_of_notMem (by rw [← List.mem_toFinset,eq]; simp only [mem_union,ha,hm,or_self,not_false_eq_true])
    · rw [not_nonempty_iff_eq_empty.mp nh] at *
      have nd : (X.toList ++ [y]).Nodup :=
        X.nodup_toList.append (by simp) (List.disjoint_left.mpr (by simpa using dy))
      refine ⟨X.toList,y,by simp,nd,by simp,?_,by simp⟩
      intro h he _
      refine ⟨h y,fun a ha => chain_value _ _ nd h (by simpa using he) a (by simpa [or_comm] using ha)⟩

theorem even_matching (X H S : Finset α) (hs : S ⊆ X) (hd : Disjoint X H)
    (hn : 2 ≤ H.card) (hc : H.card ≤ S.card + 1) (hb : (X \ S).Nonempty) :
    ∃ P : Perm α, Perm.sign P = 1 ∧ Propagates X H S P ∧ ∀ a, a ∉ X → a ∉ H → P a = a := by
  obtain ⟨L,z,_,_,_,pr,ev⟩ := order_exists X H S hs hd (card_pos.mp (by omega)) hc hb
  obtain ⟨P,e,k,f⟩ := ev hn
  exact ⟨P,e,fun h he => pr h fun a ha => by rw [← k a ha]; exact he _ ha,f⟩

end RhoFloor.Track93
