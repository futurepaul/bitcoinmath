module

public import RhoFloor.Frontier.Track96Pivots

@[expose] public section
namespace RhoFloor.Track96

open Finset Track73
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [AddCommGroup I] {k : ℕ}

omit [DecidableEq I] [AddCommGroup I] in
theorem match_labels (hn : Fintype.card I = 2^k-1) : Nonempty (I ≃ ↥(labels k)) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe,hn,(label_count k).1])⟩

def codes (e : I ≃ ↥(labels k)) (i : I) := labelVec (e i).val

omit [Fintype I] [DecidableEq I] [AddCommGroup I] in
theorem code_injective (e : I ≃ ↥(labels k)) : Function.Injective (codes e) :=
  fun _ _ h => e.injective (Subtype.ext (label_injection h))

def leaf (t i : I) : Pin I := (i,i+t)

omit [Fintype I] [DecidableEq I] in
theorem make_line (t : I) (L : I → Fin k → Bit) (i j l : I)
    (a : i ≠ j) (b : j ≠ l) (c : l ≠ i) (h : L i+L j+L l = 0) :
    Line L (leaf t i) (leaf t j) (leaf t l) := by
  simp only [Line,shift,leaf,Apart,add_sub_cancel_left,ne_eq,add_left_inj]
  exact ⟨trivial,trivial,⟨a,a⟩,⟨b,b⟩,⟨c,c⟩,h⟩

omit [Fintype I] [DecidableEq I] in
theorem independent_line (e : I ≃ ↥(labels k)) (t i : I) (hi : 1 < (e i).val.card) :
    ∃ j l, Line (codes e) (leaf t i) (leaf t j) (leaf t l) ∧
      (e j).val = (e i).val.erase ((e i).val.min' (card_pos.mp (by omega))) ∧ (e l).val.card = 1 := by
  let s := (e i).val
  let a := s.min' (card_pos.mp (by unfold s; omega))
  have ha : a ∈ s := s.min'_mem _
  have hc := card_erase_of_mem ha
  have h₁ : s.erase a ∈ labels k :=
    mem_erase.mpr ⟨(card_pos.mp (by unfold s at *; omega : 0 < (s.erase a).card)).ne_empty,mem_univ _⟩
  have h₂ : ({a} : Finset (Fin k)) ∈ labels k := by simp [labels]
  obtain ⟨j,hj⟩ := e.surjective ⟨_,h₁⟩
  obtain ⟨l,hl⟩ := e.surjective ⟨_,h₂⟩
  have ej : (e j).val = s.erase a := congrArg Subtype.val hj
  have el : (e l).val = {a} := congrArg Subtype.val hl
  refine ⟨j,l,make_line _ _ _ _ _ ?_ ?_ ?_ ?_,ej,by simp [el]⟩
  · intro h
    have he : s = s.erase a := (congrArg (fun u => (e u).val) h).trans ej
    exact (notMem_erase _ _) (he ▸ ha)
  · rintro rfl
    have he := ej.symm.trans el
    exact (notMem_erase _ _) (he.symm ▸ mem_singleton_self a)
  · intro h
    rw [← h,el] at hi
    simp at hi
  unfold codes
  rw [ej,el]
  exact pivot_line s a ha

theorem line_capacity (k : ℕ) :
    let P := (univ : Finset (Fin k → Bit)).erase 0
    let T := P.offDiag.image fun p => ({p.1,p.2,p.1+p.2} : Finset (Fin k → Bit))
    P.card = 2^k-1 ∧ P.card*(P.card-1) ≤ 6*T.card ∧
      ∀ t ∈ T, t.card = 3 ∧ t ⊆ P ∧ ∑ v ∈ t, v = 0 := by
  intro P T
  have two (x : Fin k → Bit) : x+x = 0 := by
    funext i
    exact (show ∀ z : Bit, z+z = 0 by decide) (x i)
  have law (t) (ht : t ∈ T) : t.card = 3 ∧ t ⊆ P ∧ ∑ v ∈ t, v = 0 := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h
    change x ≠ y at hne
    have a : x ≠ 0 := (mem_erase.mp hx).1
    have b : y ≠ 0 := (mem_erase.mp hy).1
    have c : x+y ≠ 0 := fun e => hne (add_right_cancel (e.trans (two y).symm))
    have d : x ≠ x+y := by simpa using b
    have f : y ≠ x+y := by simpa using a
    change ({x,y,x+y} : Finset _).card = 3 ∧ _ ∧ _
    refine ⟨by simp [hne,d,f],insert_subset hx (insert_subset hy
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨c,mem_univ _⟩))),?_⟩
    simp only [sum_insert (by simp [hne,d] : x ∉ ({y,x+y} : Finset _)),
      sum_insert (by simp [f] : y ∉ ({x+y} : Finset _)),sum_singleton]
    rw [← add_assoc,two]
  refine ⟨by simp [P,card_erase_of_mem,Bit,ZMod.card],?_,law⟩
  rw [Nat.mul_sub_one,← offDiag_card]
  apply card_le_mul_card_image
  intro t ht
  have sub : (P.offDiag.filter (fun p => ({p.1,p.2,p.1+p.2} : Finset _) = t)) ⊆ t.offDiag := by
    intro p hp
    obtain ⟨hp₁,rfl⟩ := mem_filter.mp hp
    exact mem_offDiag.mpr ⟨by simp,by simp,(mem_offDiag.mp hp₁).2.2⟩
  apply (card_le_card sub).trans
  rw [offDiag_card,(law t ht).1]

def rectangle (w : (Fin 7 → Bool) × (Fin 11 → Bool)) (j : Fin 5 × Fin 4) :=
  let p := fun i : Fin 7 => w.1 i && w.2 ⟨j.1.val+i.val,by omega⟩
  let t : Fin 7 × Fin 7 × Fin 7 :=
    ![(0,1,2),(0,3,4),(1,3,5),(0,5,6)] j.2
  p t.1 ^^ p t.2.1 ^^ p t.2.2

theorem rectangle_hole : Avoid rectangle := by
  by_contra h
  have hs : Function.Surjective rectangle := by unfold Avoid at h; push Not at h; exact h
  have hk := Fintype.card_le_of_surjective rectangle hs
  norm_num [Fintype.card_fun] at hk

theorem project_rectangle {X J : Type} (G : X → J → Bool)
    (read : (J → Bool) → (Fin 5 × Fin 4) → Bool)
    (set : ((Fin 5 × Fin 4) → Bool) → J → Bool)
    (hset : ∀ y, read (set y) = y)
    (h : ∀ x y, G x = set y → ∃ w, read (G x) = rectangle w) : Avoid G := by
  obtain ⟨y,hy⟩ := rectangle_hole
  refine ⟨set y,fun x hx => ?_⟩
  obtain ⟨w,hw⟩ := h x y hx
  exact hy w (hw.symm.trans ((congrArg read hx).trans (hset y)))
