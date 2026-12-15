module

public import RhoFloor.Frontier.Track89Radius

@[expose] public section
namespace RhoFloor.Track89
open Finset
noncomputable section

variable {V : Type} [DecidableEq V]

def incident (E : Finset (V × V)) (x : V) := E.filter (fun e => e.1 = x ∨ e.2 = x)

theorem small_degree (E : Finset (V × V)) (h : E.card ≤ 4) (x y : V) (hxy : x ≠ y)
    (he : (x,y) ∈ E) :
    ∃ z, (incident E z).Nonempty ∧ (incident (E.erase (y,x)) z).card ≤ 2 ∧ (z = x ∨ z = y) := by
  let A := incident (E.erase (y,x)) x
  let B := incident (E.erase (y,x)) y
  have hx : (x,y) ∈ A := mem_filter.mpr ⟨mem_erase.mpr ⟨by simp [hxy],he⟩,Or.inl rfl⟩
  have hy : (x,y) ∈ B := mem_filter.mpr ⟨mem_erase.mpr ⟨by simp [hxy],he⟩,Or.inr rfl⟩
  have hu : A ∪ B ⊆ E := union_subset
    ((filter_subset _ _).trans (erase_subset _ _)) ((filter_subset _ _).trans (erase_subset _ _))
  have hi : A ∩ B ⊆ {(x,y)} := by
    rintro ⟨a,b⟩ hab
    simp only [A,B,incident,mem_inter,mem_filter,mem_erase,mem_singleton,Prod.mk.injEq] at hab ⊢
    grind
  have hc := card_union_add_card_inter A B
  have h₁ := (card_le_card hu).trans h
  have h₂ := card_le_card hi
  rw [card_singleton] at h₂
  have hm : A.card ≤ 2 ∨ B.card ≤ 2 := by omega
  rcases hm with ha|hb
  · exact ⟨x,⟨(x,y),mem_filter.mpr ⟨he,Or.inl rfl⟩⟩,ha,Or.inl rfl⟩
  exact ⟨y,⟨(x,y),mem_filter.mpr ⟨he,Or.inr rfl⟩⟩,hb,Or.inr rfl⟩

theorem three_color (E : Finset (V × V)) (h : E.card ≤ 4) (hl : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ f : V → Fin 3, ∀ e ∈ E, f e.1 ≠ f e.2 := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|⟨⟨x,y⟩,he⟩
    · exact ⟨fun _ => 0,by simp⟩
    have hxy : x ≠ y := hl _ he
    obtain ⟨z,_,hd,hz⟩ := small_degree E h x y hxy he
    let A := E.filter fun e => e.1 ≠ z ∧ e.2 ≠ z
    have hA : A ⊂ E := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _,fun h' => ?_⟩
      have hm := (mem_filter.mp (show (x,y) ∈ A by rwa [h'])).2
      exact hz.elim (fun e => hm.1 e.symm) (fun e => hm.2 e.symm)
    obtain ⟨f,hf⟩ := ih A hA ((card_le_card hA.1).trans h) (fun e hh => hl _ (hA.1 hh))
    let g (e : V × V) := if e.1 = z then f e.2 else f e.1
    let B := (incident (E.erase (y,x)) z).image g
    have hc : B.card < (univ : Finset (Fin 3)).card := by
      rw [card_fin]
      exact lt_of_le_of_lt (card_image_le.trans hd) (by decide)
    obtain ⟨c,_,hc'⟩ := exists_mem_notMem_of_card_lt_card hc
    have hdiff (e) (he' : e ∈ E) (ht : e.1 = z ∨ e.2 = z) : c ≠ g e := by
      intro eq
      apply hc'
      by_cases hrev : e = (y,x)
      · refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_erase.mpr ⟨by simp [hxy],he⟩,?_⟩,?_⟩
        · exact hz.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
        · rw [eq,hrev]
          rcases hz with rfl|rfl <;> simp [g,hxy,Ne.symm hxy]
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_erase.mpr ⟨hrev,he'⟩,ht⟩,eq.symm⟩
    refine ⟨Function.update f z c,fun e he' => ?_⟩
    by_cases h₁ : e.1 = z
    · have h₂ := hl e he'
      simpa [Function.update_apply,g,h₁,show e.2 ≠ z by grind] using hdiff e he' (Or.inl h₁)
    by_cases h₂ : e.2 = z
    · simpa [Function.update_apply,g,h₁,h₂] using (hdiff e he' (Or.inr h₂)).symm
    simpa [Function.update_apply,h₁,h₂] using hf e (mem_filter.mpr ⟨he',h₁,h₂⟩)
