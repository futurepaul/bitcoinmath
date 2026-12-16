module

public import RhoFloor.Frontier.Track96Elimination

@[expose] public section
namespace RhoFloor.Track96

open Finset Module Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {s : Finset I} {E : Finset (Finset I)}

theorem branches (h : Cuts s E) :
    ∀ t ∈ E, 1 < t.card → ∃ a ∈ E, ∃ b ∈ E, Disjoint a b ∧ a ∪ b = t := by
  suffices k : s ∈ E ∧ ∀ t ∈ E, 1 < t.card → ∃ a ∈ E, ∃ b ∈ E, Disjoint a b ∧ a ∪ b = t from k.2
  refine h (fun s E => s ∈ E ∧ ∀ t ∈ E, 1 < t.card →
    ∃ a ∈ E, ∃ b ∈ E, Disjoint a b ∧ a ∪ b = t) (by simp) ?_
  intro a b A B hd ha hb
  have hA : A ⊆ insert (a ∪ b) (A ∪ B) := subset_union_left.trans (subset_insert ..)
  have hB : B ⊆ insert (a ∪ b) (A ∪ B) := subset_union_right.trans (subset_insert ..)
  refine ⟨mem_insert_self ..,fun t ht h₁ => ?_⟩
  rcases mem_insert.mp ht with rfl|ht
  · exact ⟨a,hA ha.1,b,hB hb.1,hd,rfl⟩
  rcases mem_union.mp ht with e|e
  · obtain ⟨u,hu,v,hv,he⟩ := ha.2 t e h₁
    exact ⟨u,hA hu,v,hA hv,he⟩
  obtain ⟨u,hu,v,hv,he⟩ := hb.2 t e h₁
  exact ⟨u,hB hu,v,hB hv,he⟩

def interior (E : Finset (Finset I)) := E.filter fun t => 1 < t.card

theorem internal_count (h : Cuts s E) : (interior E).card+1 = s.card := by
  obtain ⟨_,_,hc,he,hs⟩ := cut_count h
  let f := fun i : I => ({i} : Finset I)
  have hf : Function.Injective f := by intro i j e; simpa [f] using e
  have sub : s.image f ⊆ E := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hs i hi
  have eq : interior E = E \ s.image f := by
    ext t
    rw [interior,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨ht,hh⟩
      refine ⟨ht,fun k => ?_⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp k
      simp [f] at hh
    rintro ⟨ht,hn⟩
    have h₁ : 1 ≤ t.card := card_pos.mpr (he t ht).1
    refine ⟨ht,lt_of_le_of_ne h₁ (fun eq => ?_)⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp eq.symm
    exact hn (mem_image.mpr ⟨i,(he _ ht).2 (mem_singleton_self i),rfl⟩)
  rw [eq,card_sdiff_of_subset sub,card_image_of_injective _ hf]
  omega

def treeRows (a b : ↥(interior E) → ↥E) :
    (↥E → Bit) →ₗ[Bit] (↥(interior E) → Bit) where
  toFun p t := p ⟨t.val,(mem_filter.mp t.property).1⟩ - p (a t) - p (b t)
  map_add' p q := by funext t; simp; ring
  map_smul' c p := by funext t; simp; ring

private theorem pivot_zero (h : Cuts s E) (a b : ↥(interior E) → ↥E)
    (split : ∀ t, Disjoint (a t).val (b t).val ∧ (a t).val ∪ (b t).val = t.val)
    (p : ↥E → Bit) (hz : treeRows a b p = 0)
    (hleaf : ∀ t : ↥E, t.val.card = 1 → p t = 0) : p = 0 := by
  have he := (cut_count h).2.2.2.1
  funext t
  suffices k : ∀ u : Finset I, ∀ hu : u ∈ E, p ⟨u,hu⟩ = 0 from k _ t.property
  intro u
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    intro hu
    rcases eq_or_lt_of_le (show 1 ≤ u.card from card_pos.mpr (he u hu).1) with e|e
    · exact hleaf _ e.symm
    let j : ↥(interior E) := ⟨u,mem_filter.mpr ⟨hu,e⟩⟩
    obtain ⟨hd,eq⟩ := split j
    change (a j).val ∪ (b j).val = u at eq
    have small (v w : ↥E) (dis : Disjoint v.val w.val) (eq : v.val ∪ w.val = u) :
        p v = 0 := by
      apply ih v.val _ v.property
      rw [← eq]
      apply (ssubset_iff_of_subset subset_union_left).mpr
      obtain ⟨i,hi⟩ := (he w.val w.property).1
      exact ⟨i,mem_union_right _ hi,fun hj => disjoint_left.mp dis hj hi⟩
    have k := congrFun hz j
    change p ⟨u,hu⟩ - p (a j) - p (b j) = 0 at k
    rwa [small _ _ hd eq,small _ _ hd.symm ((union_comm ..).trans eq),sub_zero,sub_zero] at k

theorem tree_rank (h : Cuts s E) :
    ∃ a b : ↥(interior E) → ↥E,
      (∀ t, Disjoint (a t).val (b t).val ∧ (a t).val ∪ (b t).val = t.val) ∧
      finrank Bit (LinearMap.range (treeRows a b)) = s.card-1 ∧
      finrank Bit (LinearMap.ker (treeRows a b)) = s.card := by
  have split (t : ↥(interior E)) : ∃ a b : ↥E, Disjoint a.val b.val ∧ a.val ∪ b.val = t.val := by
    obtain ⟨ht,hc⟩ := mem_filter.mp t.property
    obtain ⟨a,ha,b,hb,e⟩ := branches h t.val ht hc
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,e⟩
  choose a b hab using split
  let X := treeRows a b
  have hs := (cut_count h).2.2.2.2
  let R : LinearMap.ker X →ₗ[Bit] (↥s → Bit) :=
    { toFun := fun p i => p.val ⟨{i.val},hs i.val i.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    intro p hp
    apply Subtype.ext
    refine pivot_zero h a b hab p.val p.property ?_
    rintro ⟨t,ht⟩ he
    obtain ⟨i,rfl⟩ := card_eq_one.mp he
    exact congrFun hp ⟨i,((cut_count h).2.2.2.1 _ ht).2 (mem_singleton_self i)⟩
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have hr : finrank Bit X.range ≤ finrank Bit (↥(interior E) → Bit) := X.range.finrank_le
  have he := X.finrank_range_add_finrank_ker
  simp only [finrank_pi,Fintype.card_coe] at he hr hk
  have hc := (cut_count h).2.2.1
  have ht := internal_count h
  exact ⟨a,b,hab,by change finrank Bit X.range = _; omega,by change finrank Bit X.ker = _; omega⟩
