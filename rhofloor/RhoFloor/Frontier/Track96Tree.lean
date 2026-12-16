module

public import RhoFloor.Frontier.Track96Chart

@[expose] public section
namespace RhoFloor.Track96

open Finset Module Submodule
variable {I : Type} [DecidableEq I]

/-- Root the tree at a distinguished product leaf. Index all remaining
edges by their sets of descendant leaves, including the edge to the root. -/
def Cuts (s : Finset I) (E : Finset (Finset I)) :=
  ∀ P : Finset I → Finset (Finset I) → Prop,
    (∀ i, P {i} {{i}}) →
    (∀ a b A B, Disjoint a b → P a A → P b B → P (a ∪ b) (insert (a ∪ b) (A ∪ B))) →
    P s E

theorem cut_count {s : Finset I} {E : Finset (Finset I)} (h : Cuts s E) :
    s.Nonempty ∧ s ∈ E ∧ E.card+1 = 2*s.card ∧
    (∀ t ∈ E, t.Nonempty ∧ t ⊆ s) ∧ ∀ i ∈ s, ({i} : Finset I) ∈ E := by
  refine h (fun s E => s.Nonempty ∧ s ∈ E ∧ E.card+1 = 2*s.card ∧
    (∀ t ∈ E, t.Nonempty ∧ t ⊆ s) ∧ ∀ i ∈ s, ({i} : Finset I) ∈ E) ?_ ?_
  · simp
  intro a b A B hd ha hb
  obtain ⟨i,hi⟩ := ha.1
  obtain ⟨j,hj⟩ := hb.1
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨x,hx⟩ := (ha.2.2.2.1 t ht).1
    exact disjoint_left.mp hd ((ha.2.2.2.1 t ht).2 hx) ((hb.2.2.2.1 t ht').2 hx)
  have fresh : a ∪ b ∉ A ∪ B := by
    intro ht
    rcases mem_union.mp ht with e|e
    · exact disjoint_left.mp hd ((ha.2.2.2.1 _ e).2 (mem_union_right _ hj)) hj
    exact disjoint_left.mp hd hi ((hb.2.2.2.1 _ e).2 (mem_union_left _ hi))
  refine ⟨⟨i,mem_union_left _ hi⟩,mem_insert_self ..,?_,?_,?_⟩
  · rw [card_insert_of_notMem fresh,card_union_of_disjoint dis,card_union_of_disjoint hd]
    omega
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨⟨i,mem_union_left _ hi⟩,Subset.rfl⟩
    rcases mem_union.mp ht with e|e
    · exact ⟨(ha.2.2.2.1 _ e).1,(ha.2.2.2.1 _ e).2.trans subset_union_left⟩
    exact ⟨(hb.2.2.2.1 _ e).1,(hb.2.2.2.1 _ e).2.trans subset_union_right⟩
  intro k hk
  apply mem_insert_of_mem
  rcases mem_union.mp hk with e|e
  · exact mem_union_left _ (ha.2.2.2.2 _ e)
  exact mem_union_right _ (hb.2.2.2.2 _ e)

def mask (t : Finset I) (x : I → Bit) := ∑ i ∈ t, x i

theorem mask_injective : Function.Injective (mask (I := I)) := by
  intro s t h
  ext i
  have e := congrFun h (Pi.single i 1)
  simp only [mask,Pi.single_apply,sum_ite_eq'] at e
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

open scoped Classical in
theorem effective_edges {s : Finset I} {E : Finset (Finset I)} (h : Cuts s E) :
    (E.image mask).card = 2*(s.card+1)-3 ∧ (0 : (I → Bit) → Bit) ∉ E.image mask := by
  classical
  obtain ⟨_,_,hc,he,_⟩ := cut_count h
  refine ⟨by rw [card_image_of_injective _ mask_injective]; omega,?_⟩
  intro hz
  obtain ⟨t,ht,eq⟩ := mem_image.mp hz
  have h₀ : t = ∅ := mask_injective (eq.trans (by ext; simp [mask]))
  exact (he t ht).1.ne_empty h₀

def Consistent (E : Finset (Finset I)) (p : Finset I → Bit) :=
  ∀ a ∈ E, ∀ b ∈ E, Disjoint a b → a ∪ b ∈ E → p (a ∪ b) = p a+p b

theorem tree_lift {s : Finset I} {E : Finset (Finset I)} (h : Cuts s E)
    (p : Finset I → Bit) :
    Consistent E p ↔ ∀ t ∈ E, p t = mask t (fun i => p {i}) := by
  constructor
  · suffices aux : s ∈ E ∧ (Consistent E p → ∀ t ∈ E, p t = mask t (fun i => p {i})) from aux.2
    refine h (fun s E => s ∈ E ∧ (Consistent E p → ∀ t ∈ E, p t = mask t (fun i => p {i}))) ?_ ?_
    · simp [mask]
    intro a b A B hd ih jh
    obtain ⟨ha,ih⟩ := ih
    obtain ⟨hb,jh⟩ := jh
    refine ⟨mem_insert_self ..,fun hp => ?_⟩
    have sub (T : Finset (Finset I)) (ht : T ⊆ insert (a ∪ b) (A ∪ B)) : Consistent T p :=
      fun u hu v hv dis he => hp u (ht hu) v (ht hv) dis (ht he)
    have hA : A ⊆ insert (a ∪ b) (A ∪ B) := subset_union_left.trans (subset_insert ..)
    have hB : B ⊆ insert (a ∪ b) (A ∪ B) := subset_union_right.trans (subset_insert ..)
    specialize ih (sub _ hA)
    specialize jh (sub _ hB)
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · rw [hp _ (hA ha) _ (hB hb) hd (mem_insert_self ..),ih _ ha,jh _ hb]
      exact (sum_union hd).symm
    exact (mem_union.mp ht).elim (ih t) (jh t)
  intro e a ha b hb hd ht
  rw [e _ ht,e _ ha,e _ hb,mask,sum_union hd]
  rfl

omit [DecidableEq I] in
theorem quotient_cell (s : Finset I) (v y : I → Bit) (z target : Bit) :
    (∃ x : I → Bit, (∀ i ∈ s, y i = v i + x i) ∧ target = z - mask s x) ↔
    target + mask s y = z + mask s v := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have he : mask s y = mask s v + mask s x := by
      unfold mask
      rw [← sum_add_distrib]
      exact sum_congr rfl hx
    rw [he]; abel
  intro h
  refine ⟨fun i => y i-v i,fun i _ => by simp,?_⟩
  unfold mask at *
  rw [sum_sub_distrib]
  exact eq_sub_of_add_eq (by rw [← add_sub_assoc,h]; abel)
