module

public import RhoFloor.Frontier.Track96Restriction

@[expose] public section
namespace RhoFloor.Track96

open Finset Track73
variable {I D : Type} [Fintype I] [DecidableEq I]

theorem omitted_triples (L : List (Finset I))
    (h : ∀ t ∈ L, t.card + 3*L.length ≤ Fintype.card I) :
    ∃ s : Finset I, s.card = 3*L.length ∧ ∀ t ∈ L, (s \ t).card ≥ 3 := by
  induction L with
  | nil => exact ⟨∅,by simp⟩
  | cons t l ih =>
    obtain ⟨s,hs,he⟩ := ih (fun u hu => by
      have hv := h u (List.mem_cons_of_mem _ hu)
      simp only [List.length_cons] at hv
      omega)
    have ht := h t List.mem_cons_self
    have ha := card_sdiff_add_card_eq_card (subset_univ (s ∪ t))
    rw [card_univ] at ha
    rw [List.length_cons] at ht
    obtain ⟨a,ha',hc⟩ := exists_subset_card_eq
      (show 3 ≤ (univ \ (s ∪ t)).card by have := card_union_le s t; omega)
    have dis : Disjoint s a := disjoint_left.mpr fun _ hi hj =>
      (mem_sdiff.mp (ha' hj)).2 (mem_union_left _ hi)
    refine ⟨s ∪ a,by rw [card_union_of_disjoint dis,List.length_cons]; omega,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · rw [← hc]
      exact card_le_card (fun i hi => mem_sdiff.mpr ⟨mem_union_right _ hi,
        fun hj => (mem_sdiff.mp (ha' hi)).2 (mem_union_right _ hj)⟩)
    exact (he u hu).trans (card_le_card (sdiff_subset_sdiff (subset_union_left) (Subset.refl u)))

private theorem short_table {w : I → ℕ} {F : Eval I D} (h : Reads w F)
    (s : Finset I) (hs : s.card = 12) (ht : (s \ supportOf w).card ≥ 3) :
    ∃ S : Finset ((↥s → Bool) → Bool), S.card ≤ 2^512 ∧ ∀ d,
      (fun x => F d (fun i => if hi : i ∈ s then x ⟨i,hi⟩ else false)) ∈ S := by
  classical
  let t := s ∩ supportOf w
  have h₁ : t.card ≤ 9 := by
    have he := card_sdiff_add_card_eq_card (show t ⊆ s from inter_subset_left)
    rw [show s \ t = s \ supportOf w by ext; simp [t]] at he
    omega
  let read := fun (x : ↥s → Bool) (i : I) => if hi : i ∈ s then x ⟨i,hi⟩ else false
  let shrink := fun (x : ↥s → Bool) (i : ↥t) => read x i
  refine ⟨univ.image (fun f : (↥t → Bool) → Bool => f ∘ shrink),card_image_le.trans ?_,fun d => ?_⟩
  · simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h₁
  refine mem_image.mpr ⟨fun x => F d (fun i => if hi : i ∈ t then x ⟨i,hi⟩ else false),mem_univ _,?_⟩
  funext x
  apply h
  intro i hi
  by_cases k : i ∈ s <;> simp [t,supportOf,hi,k,shrink,read]

theorem centroid_hole {w : I → ℕ} {F : Eval I D} (h : Formula w F)
    (hp : 1 < ∑ i, w i) (hm : (∑ i, w i)/2+12 ≤ Fintype.card I) : Avoid F := by
  classical
  obtain ⟨u,v,e,U,V,q,H,g,_,hu,hv,he,hU,hV,hq,hH,hF⟩ := weighted_centroid h hp
  have bound (a : I → ℕ) (ha : (∑ i, a i) ≤ (∑ i, w i)/2) :
      (supportOf a).card+12 ≤ Fintype.card I := by
    have hi := table_size a
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hi
    have hx : (supportOf a).card ≤ ∑ i, a i := le_of_not_gt fun hn =>
      hi.not_gt (pow_lt_pow_right₀ (by decide) hn)
    omega
  obtain ⟨s,hs,ht⟩ := omitted_triples [supportOf u,supportOf v,supportOf e,supportOf e] (by
    intro t h'
    simp at h'
    rcases h' with rfl|rfl|rfl <;> first | exact bound u hu | exact bound v hv | exact bound e he)
  obtain ⟨A,ha,hA⟩ := short_table hU s hs (ht _ (by simp))
  obtain ⟨B,hb,hB⟩ := short_table hV s hs (ht _ (by simp))
  obtain ⟨C,hc,hC⟩ := short_table hq s hs (ht _ (by simp))
  obtain ⟨E,hd,hE⟩ := short_table hH s hs (ht _ (by simp))
  let read := fun (x : ↥s → Bool) (i : I) => if hi : i ∈ s then x ⟨i,hi⟩ else false
  let S := (A ×ˢ B ×ˢ C ×ˢ E).image (fun p x => p.2.2.1 x ^^ (p.2.2.2 x && g (p.1 x) (p.2.1 x)))
  have le : S.card < 2^Fintype.card (↥s → Bool) := by
    apply lt_of_le_of_lt card_image_le
    simp only [card_product,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,hs]
    apply lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc hd)))
    rw [← pow_add,← pow_add,← pow_add]
    exact pow_lt_pow_right₀ (by decide)  (by norm_num)
  obtain ⟨y,hy⟩ := small_hole (fun d x => F d (read x)) S le (fun d =>
    mem_image.mpr ⟨(U d ∘ read,V d ∘ read,q d ∘ read,H d ∘ read),mem_product.mpr ⟨hA d,mem_product.mpr ⟨hB d,mem_product.mpr ⟨hC d,hE d⟩⟩⟩,
      funext (fun x => (hF d (read x)).symm)⟩)
  exact ⟨fun x => y (fun i => x i),fun d eq => hy d (by
    funext x
    simpa [read] using congrFun eq (read x))⟩
