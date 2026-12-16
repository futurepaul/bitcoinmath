module

public import RhoFloor.Frontier.Track95Translate

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n i h : ℕ} {A B S T : Finset ℕ}

private theorem separated (hi : 0 < i) (ha : ∀ j ∈ A, below (2*i) j)
    (hb : ∀ j ∈ B, below (2*i+1) j) : Disjoint A B :=
  disjoint_left.mpr fun j a b => disjoint_child hi (ha j a) (hb j b)

private theorem factor (hi : 0 < i) (ha : ∀ j ∈ A, below (2*i) j)
    (hb : ∀ j ∈ B, below (2*i+1) j) (y : Cube n) (f : Cube n → ℕ → F)
    (loc : ∀ x z j, 1 ≤ j → (∀ k, below j k → node x k = node z k) → f x j = f z j) :
    top (A ∪ B) (fun a => f (y+toggleSet a) (2*i) * f (y+toggleSet a) (2*i+1)) =
      top A (fun a => f (y+toggleSet a) (2*i)) *
      top B (fun a => f (y+toggleSet a) (2*i+1)) := by
  apply top_product (separated hi ha hb)
  intro a a' b b'
  constructor
  · refine loc _ _ _ (by omega) fun k hk => toggle_outside _ _ _ _ ?_
    exact fun e => disjoint_child hi hk (hb k (b' e))
  rw [union_comm]
  refine loc _ _ _ (by omega) fun k hk => toggle_outside _ _ _ _ ?_
  exact fun e => disjoint_child hi (ha k (a' e)) hk

private theorem fixed (y : Cube n) (j : ℕ) (hj : j ∉ B) (hb : B.Nonempty) :
    top B (fun a => node (y+toggleSet a) j) = 0 := by
  rw [← top_const hb (node y j)]
  apply sum_congr rfl
  intro a ha
  have e := toggle_outside y ∅ a j (fun h => hj (mem_powerset.mp ha h))
  simpa [show (toggleSet ∅ : Cube n) = 0 by ext; simp [toggleSet]] using e

theorem boundary_step (hi : 0 < i) (hm : i ≤ 2*(n/2)+1)
    (ha : ∀ j ∈ A, below (2*i) j) (hb : ∀ j ∈ B, below (2*i+1) j)
    (hne : (A ∪ B).Nonempty) (y v : Cube n) :
    top (A ∪ B) (fun a => moved (y+toggleSet a) v i) =
      top A (fun a => node (y+toggleSet a) (2*i)) *
      top B (fun a => node (y+toggleSet a) (2*i+1)) +
      top A (fun a => moved (y+toggleSet a) v (2*i)) *
      top B (fun a => moved (y+toggleSet a) v (2*i+1)) := by
  have hn : i ∉ A ∪ B := by
    intro e
    rcases mem_union.mp e with e|e
    · have := below_le (ha i e); omega
    have := below_le (hb i e); omega
  simp_rw [fun a => delta_equation (y+toggleSet a) v i hi hm]
  rw [top_add,top_add,top_add,fixed y i hn hne,top_const hne,zero_add,zero_add,
    factor hi ha hb y node (fun _ _ j _ h => h j (self_below _)),
    factor hi ha hb y (fun z j => moved z v j)
      (fun _ _ j hj h => subtree_local _ _ _ _ j hj h (fun _ _ => rfl))]

def boundaryForm (n i h : ℕ) (S B : Finset ℕ) :=
  (∀ j ∈ B, below i j) ∧
  (S = ∅ → B = {i}) ∧
  (S.Nonempty → i ∉ B ∧ B.card ≤ S.card*h) ∧
  (B = ∅ → S = {i}) ∧
  ∀ y : Cube n, ∃ c : ℕ → F, (∀ j ∈ S, c j = 0 ∨ c j = node y j) ∧
    ∀ v, top B (fun a => moved (y+toggleSet a) v i) =
      ∏ j ∈ S, (moved y v j + c j)

private theorem origin (y : Cube n) (hi : 2 ≤ i) (hm : i ≤ 2*(n/2)+1)
    (e : boundaryForm n i h S A) (ha : A.Nonempty) :
    top A (fun a => node (y+toggleSet a) i) = if S = ∅ then 1 else 0 := by
  split
  next hs =>
    rw [e.2.1 hs,top,show ({i} : Finset ℕ).powerset = {∅,{i}} by ext s; simp [subset_singleton_iff],sum_pair (by simp)]
    simp [toggle_node y _ hi hm,← add_assoc]
  next hs => exact fixed _ _ (e.2.2.1 (nonempty_iff_ne_empty.mpr hs)).1 ha

private theorem merge_terms (y : Cube n) (h : Disjoint S T)
    (f : Cube n → F) (a b : Cube n → ℕ → F) (u v : ℕ → F)
    (hu : ∀ j ∈ S, u j = 0 ∨ u j = node y j)
    (hv : ∀ j ∈ T, v j = 0 ∨ v j = node y j)
    (ha : ∀ z j, a z j = moved y z j + u j) (hb : ∀ z j, b z j = moved y z j + v j)
    (he : ∀ z, f z = (∏ j ∈ S, a z j) * ∏ j ∈ T, b z j) :
    ∃ c : ℕ → F, (∀ j ∈ S ∪ T, c j = 0 ∨ c j = node y j) ∧
      ∀ z, f z = ∏ j ∈ S ∪ T, (moved y z j+c j) := by
  refine ⟨fun j => if j ∈ S then u j else v j,?_,?_⟩
  · intro j hj
    dsimp only
    split
    next hj' => exact hu j hj'
    next hj' => exact hv j ((mem_union.mp hj).resolve_left hj')
  intro z
  rw [he,prod_union h]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [ha,hj]
  exact prod_congr rfl fun j hj => by simp [hb,disjoint_left.mp h.symm hj]

private theorem combine (hi : 0 < i) (hm : 2*i+1 ≤ 2*(n/2)+1)
    (hs : ∀ j ∈ S, below (2*i) j) (ht : ∀ j ∈ T, below (2*i+1) j)
    (hn : (S ∪ T).Nonempty) (hne : (A ∪ B).Nonempty)
    (ea : boundaryForm n (2*i) h S A) (eb : boundaryForm n (2*i+1) h T B) :
    boundaryForm n i (h+1) (S ∪ T) (A ∪ B) := by
  have hd := separated hi hs ht
  refine ⟨?_,fun e => (hn.ne_empty e).elim,fun _ => ⟨?_,?_⟩,fun e => (hne.ne_empty e).elim,?_⟩
  · intro j hj
    exact (mem_union.mp hj).elim (fun e => below_trans (left_below _) (ea.1 j e))
      (fun e => below_trans (right_below _) (eb.1 j e))
  · intro e
    rcases mem_union.mp e with e|e
    · have := below_le (ea.1 i e); omega
    have := below_le (eb.1 i e); omega
  · rw [card_union_of_disjoint hd,mul_add,add_mul,mul_one]
    apply le_trans (card_union_le ..)
    rcases eq_empty_or_nonempty S with e|e
    · rw [ea.2.1 e,card_singleton,e,card_empty,zero_mul]
      have hT : T.Nonempty := by simpa [e] using hn
      have := card_pos.mpr hT; have := (eb.2.2.1 hT).2; omega
    have := (ea.2.2.1 e).2
    rcases eq_empty_or_nonempty T with g|g
    · rw [eb.2.1 g,card_singleton,g,card_empty,zero_mul]
      have := card_pos.mpr e; omega
    have := (eb.2.2.1 g).2; omega
  intro y
  have eq := boundary_step hi (show i ≤ 2*(n/2)+1 by omega) ea.1 eb.1 hne y
  obtain ⟨u,hu,fu⟩ := ea.2.2.2.2 y
  obtain ⟨v,hv,fv⟩ := eb.2.2.2.2 y
  rcases eq_empty_or_nonempty A with e|e
  · have g : B.Nonempty := by simpa [e] using hne
    rw [ea.2.2.2.1 e]
    let c : ℕ → F := fun j => if T = ∅ then node y j else 0
    apply merge_terms y (ea.2.2.2.1 e ▸ hd) _ _ _ c v
      (fun _ _ => by unfold c; split <;> simp) hv (fun _ _ => rfl) (fun _ _ => rfl)
    intro z
    rw [eq,origin _ (by omega) hm eb g,fv,prod_singleton]
    by_cases t : T = ∅ <;>
      simp [e,top,show (toggleSet ∅ : Cube n) = 0 by ext; simp [toggleSet],c,t,add_comm]
  rcases eq_empty_or_nonempty B with g|g
  · rw [eb.2.2.2.1 g]
    let c : ℕ → F := fun j => if S = ∅ then node y j else 0
    apply merge_terms y (eb.2.2.2.1 g ▸ hd) _ _ _ u c hu
      (fun _ _ => by unfold c; split <;> simp) (fun _ _ => rfl) (fun _ _ => rfl)
    intro z
    rw [eq,origin _ (by omega) (by omega) ea e,fu,prod_singleton]
    by_cases t : S = ∅ <;>
      simp [g,top,show (toggleSet ∅ : Cube n) = 0 by ext; simp [toggleSet],c,t,add_comm]
  apply merge_terms y hd _ _ _ u v hu hv (fun _ _ => rfl) (fun _ _ => rfl)
  intro z
  rw [eq,origin _ (by omega) (by omega) ea e,origin _ (by omega) hm eb g,fu,fv]
  by_cases t : S = ∅
  · have : T ≠ ∅ := by simpa [t] using hn.ne_empty
    simp [this]
  simp [t]


theorem boundary_expansion {n i h : ℕ} {S : Finset ℕ} (hi : 0 < i) (hm : i ≤ 2*(n/2)+1)
    (heightBound : 2*(n/2)+1 < i*2^(h+1)) (root : i = 1 → S.Nonempty)
    (hs : ∀ j ∈ S, below i j ∧ j ≤ 2*(n/2)+1)
    (ha : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → apart j k) :
    ∃ B, boundaryForm n i h S B := by
  classical
  rcases eq_empty_or_nonempty S with e|e
  · subst S
    have lo : 2 ≤ i := by
      by_contra! hh
      exact not_nonempty_empty (root (by omega))
    refine ⟨{i},fun j hj => by rw [mem_singleton.mp hj]; exact self_below _,
      fun _ => rfl,fun g => (not_nonempty_empty g).elim,by simp,fun y => ⟨0,by simp,?_⟩⟩
    intro v
    rw [top,show ({i} : Finset ℕ).powerset = {∅,{i}} by ext; simp [subset_singleton_iff],
      sum_pair (by simp),boundary_flip _ _ lo hm,prod_empty]
    simp [show (toggleSet ∅ : Cube n) = 0 by ext; simp [toggleSet],← add_assoc]
  by_cases hmem : i ∈ S
  · have eq : S = {i} := by
      apply e.subset_singleton_iff.mp
      intro j hj
      exact mem_singleton.mpr (by
        by_contra ne
        exact (ha i hmem j hj (Ne.symm ne)).1 (hs j hj).1)
    subst S
    refine ⟨∅,by simp,by simp,by simp,by simp,fun y => ⟨0,by simp,?_⟩⟩
    simp [top,show (toggleSet ∅ : Cube n) = 0 by ext; simp [toggleSet]]
  let L := S.filter fun j => below (2*i) j
  let R := S.filter fun j => below (2*i+1) j
  have splitS : L ∪ R = S := by
    ext j
    simp only [L,R,mem_union,mem_filter]
    exact ⟨fun g => g.elim And.left And.left,fun g =>
      (below_child _ _ (hs j g).1 (by rintro rfl; contradiction)).elim
        (fun p => .inl ⟨g,p⟩) (fun p => .inr ⟨g,p⟩)⟩
  obtain ⟨j,hj⟩ := id e
  have low : 2*i ≤ j := by
    have h' := below_child _ _ (hs j hj).1 (show j ≠ i by rintro rfl; contradiction)
    rcases h' with g|g <;> have := below_le g <;> omega
  have mh : 2*i+1 ≤ 2*(n/2)+1 := by have := (hs j hj).2; omega
  cases h with
  | zero => norm_num at heightBound; omega
  | succ h =>
    rw [pow_succ _ (h+1),← mul_assoc,mul_right_comm] at heightBound
    have sub (k : ℕ) (hk : 2*i ≤ k) (hk' : k ≤ 2*i+1) :
        ∃ B, boundaryForm n k h (S.filter (below k)) B := by
      apply boundary_expansion (by omega) (by omega)
        (heightBound.trans_le (Nat.mul_le_mul_right _ (by omega : i*2 ≤ k))) (by intro; omega)
      · intro p hp
        exact ⟨(mem_filter.mp hp).2,(hs _ (mem_filter.mp hp).1).2⟩
      exact fun _ hp _ hq => ha _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1
    obtain ⟨A,hA⟩ := sub (2*i) le_rfl (by omega)
    obtain ⟨B,hB⟩ := sub (2*i+1) (by omega) le_rfl
    have nonempty : (A ∪ B).Nonempty := by
      by_contra! hn
      have a := hA.2.2.2.1 (union_eq_empty.mp hn).1
      have b := hB.2.2.2.1 (union_eq_empty.mp hn).2
      have h1 := (mem_filter.mp (a.symm ▸ mem_singleton_self (2*i) :
        2*i ∈ S.filter (below (2*i)))).1
      have h2 := (mem_filter.mp (b.symm ▸ mem_singleton_self (2*i+1) :
        2*i+1 ∈ S.filter (below (2*i+1)))).1
      exact (ha _ h1 _ h2 (by omega)).2.2 (by omega)
    refine ⟨A ∪ B,?_⟩
    rw [← splitS]
    exact combine hi mh (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2)
      (by rw [splitS]; exact ⟨j,hj⟩) nonempty hA hB
termination_by h

end RhoFloor.Track95
