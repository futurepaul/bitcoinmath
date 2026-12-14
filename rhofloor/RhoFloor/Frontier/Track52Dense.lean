module

public import RhoFloor.Frontier.Track52Reduction

/-! Elimination of a full or nearly full row and reduction from rectangles to squares.
All degree inequalities allow products of degree strictly above the threshold. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

namespace Reduction

variable {I J R : Type*} [CommRing R] {A : Finset I} {B : Finset J}
variable {X : I → J → R} {i : I} {k : ℕ} {p : R} {E : Finset (I × J)}
variable [DecidableEq I] [DecidableEq J]

def neighbors (E : Finset (I × J)) (i : I) := (E.filter (fun z => z.1 = i)).image Prod.snd

omit [DecidableEq I] in
lemma low_col (he : E ⊆ A ×ˢ B) (hb : 1 < B.card) (hd : k*B.card < E.card) :
    ∃ j ∈ B, k*(B.erase j).card < (E.filter fun z => z.2 ≠ j).card := by
  have h := card_eq_sum_card_fiberwise (s := E) (t := B) (f := Prod.snd)
    (fun _ hz => (mem_product.mp (he hz)).2)
  obtain ⟨j,hj,hmin⟩ := exists_min_image B (fun j => (E.filter fun z => z.2 = j).card)
    (card_pos.mp (by omega))
  have hm := sum_le_sum hmin
  rw [sum_const,smul_eq_mul,← h] at hm
  refine ⟨j,hj,?_⟩
  have heq := card_filter_add_card_filter_not (s := E) (fun z => z.2 = j)
  have hh : k * (B.erase j).card + k = k*B.card := by
    rw [← Nat.mul_succ,card_erase_of_mem hj,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  change (E.filter fun z => z.2 = j).card + (E.filter fun z => z.2 ≠ j).card = E.card at heq
  by_contra! ht
  have hl : k+1 ≤ (E.filter fun z => z.2 = j).card := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hl
  rw [ha] at hm heq
  nlinarith [Nat.mul_le_mul_right a hb.le]

lemma mem_neighbors {j : J} : j ∈ neighbors E i ↔ (i,j) ∈ E := by
  simp [neighbors]

lemma neighbors_card (E : Finset (I × J)) (i : I) :
    (neighbors E i).card = (E.filter fun z => z.1 = i).card := by
  exact card_image_of_injOn fun a ha b hb h =>
    Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h

lemma split_row (he : E ⊆ A ×ˢ B) (i : I) (X : I → J → R) :
    neighbors E i ⊆ B ∧ ∃ F ⊆ A.erase i ×ˢ B,
      E.card = F.card + (neighbors E i).card ∧ mono X E = row X i (neighbors E i) * mono X F := by
  refine ⟨fun _ h => (mem_product.mp (he (mem_neighbors.mp h))).2,
    E.filter (fun z => z.1 ≠ i),?_,?_,?_⟩
  · intro z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp (he h)
    exact mem_product.mpr ⟨mem_erase.mpr ⟨h',ha⟩,hb⟩
  · rw [neighbors_card,add_comm,card_filter_add_card_filter_not]
  · unfold mono
    rw [← prod_filter_mul_prod_filter_not E (fun z => z.1 = i)]
    congr 1
    unfold row neighbors
    rw [prod_image (fun a ha b hb h => Prod.ext ((mem_filter.mp ha).2.trans
      (mem_filter.mp hb).2.symm) h)]
    exact prod_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

omit [DecidableEq I] in
lemma split_col (he : E ⊆ A ×ˢ B) {j : J} (X : I → J → R) :
    (E.filter fun z => z.2 ≠ j) ⊆ A ×ˢ B.erase j ∧
    E.card = (E.filter fun z => z.2 ≠ j).card + (E.filter fun z => z.2 = j).card ∧
    mono X E = mono X (E.filter fun z => z.2 = j) * mono X (E.filter fun z => z.2 ≠ j) := by
  refine ⟨?_,by rw [add_comm,card_filter_add_card_filter_not],
    (prod_filter_mul_prod_filter_not E (fun z => z.2 = j) _).symm⟩
  intro z hz
  obtain ⟨h,h'⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp (he h)
  exact mem_product.mpr ⟨ha,mem_erase.mpr ⟨h',hb⟩⟩

lemma lift_top (hn : NilSq X) (hb : 1 < B.card)
    (ih : ∀ j ∈ B, Top X A (B.erase j) k) : Top X A B k := by
  rintro p d x hd (rfl|⟨E,he,rfl,rfl⟩) h
  · rw [mul_zero]
  obtain ⟨j,hj,he'⟩ := low_col he hb hd
  obtain ⟨hf,hc,hx⟩ := split_col (j := j) he X
  rw [hx,← mul_assoc]
  rw [hc] at h
  exact ih j hj he' (word_of _ hf)
    (h.strip hn (word_of _ ((filter_subset _ E).trans he)) (Subset.refl _) (erase_subset ..))

lemma full (hn : NilSq X) (hi : i ∈ A) (he : E ⊆ A ×ˢ B) (hfull : neighbors E i = B)
    (hk : k+1 < B.card) (hd : (k+1)*B.card < E.card)
    (ih : Top X (A.erase i) B k) (h : Test X A B (k+1) E.card p) : p * mono X E = 0 := by
  obtain ⟨_,F,hf,hc,hx⟩ := split_row he i X
  rw [hfull] at hc hx
  rw [hc] at h
  rw [hx,← mul_assoc]
  rw [Nat.succ_mul] at hd
  exact ih (by omega) (word_of _ hf) (RowMinorReduction hn hi (Subset.refl _) hk h)

theorem zrow_le_one_elimination (hn : NilSq X) (hi : i ∈ A) (he : E ⊆ A ×ˢ B)
    (hdense : B.card ≤ (neighbors E i).card + 1)
    (hk : k+2 < B.card) (hd : (k+1)*B.card < E.card)
    (ih : ∀ j ∈ B, Top X (A.erase i) (B.erase j) k)
    (h : Test X A B (k+1) E.card p) : p * mono X E = 0 := by
  obtain ⟨j,hj,hlo⟩ := low_col he (by omega) hd
  let D := B.erase j
  let C := E.filter fun z => z.2 = j
  let G := E.filter fun z => z.2 ≠ j
  obtain ⟨hg,hc,hx⟩ := split_col (j := j) he X
  obtain ⟨hs,F,hf,hfcard,hg'⟩ := split_row hg i X
  let S := neighbors G i
  have heq : S = (neighbors E i).erase j := by
    ext c
    simp only [S,G,mem_neighbors,mem_filter,mem_erase,and_comm]
  have hD : D.card+1 = B.card := by unfold D; rw [card_erase_of_mem hj]; omega
  change (k+1)*D.card < G.card at hlo
  rw [Nat.succ_mul] at hlo
  change G.card = F.card + S.card at hfcard
  change E.card = G.card + C.card at hc
  change mono X E = mono X C * mono X G at hx
  change mono X G = row X i S * mono X F at hg'
  have hC : C ⊆ A ×ˢ B := (filter_subset _ E).trans he
  rw [hx,hg',← mul_assoc,← mul_assoc]
  by_cases hS : S = D
  · rw [hS] at hfcard ⊢
    unfold D at *
    rw [hc,hfcard] at h
    have hh := h.strip hn (word_of _ hC) (Subset.refl _) (Subset.refl _)
    exact ih j hj (by omega) (word_of _ hf)
      (RowMinorReduction hn hi (erase_subset ..) (by omega) hh)
  have hlt : S.card < D.card := lt_of_le_of_ne (card_le_card hs)
    (fun h' => hS (eq_of_subset_of_card_le hs h'.ge))
  have hj' : j ∈ neighbors E i := by
    by_contra hh
    rw [heq,erase_eq_of_notMem hh] at hlt
    omega
  have hcj : (i,j) ∈ C := mem_filter.mpr ⟨mem_neighbors.mp hj',rfl⟩
  have hsize : D.card ≤ S.card+1 := by rw [heq,card_erase_of_mem hj']; omega
  let C' := C.erase (i,j)
  have hc' : C'.card + 1 = C.card := by
    unfold C'; rw [card_erase_of_mem hcj]; have := card_pos.mpr ⟨_,hcj⟩; omega
  have hc'' : mono X C = mono X C' * X i j := (prod_erase_mul _ _ hcj).symm
  obtain ⟨d,hd'⟩ := Nat.exists_eq_succ_of_ne_zero (show F.card ≠ 0 by omega)
  rw [show E.card = d+1+(S.card+1)+C'.card by omega] at h
  have hh := h.strip hn (word_of _ ((erase_subset _ _).trans hC)) (Subset.refl _) (Subset.refl _)
  unfold D at *
  have hw := TwoTermSwap hn hi hj hs hsize (by omega) (d := d) (by omega) (ih j hj) hh
  have hf' := word_of X hf
  rw [hd'] at hf'
  rw [hc'',show p * (mono X C' * X i j) * row X i S = p * mono X C' * (row X i S * X i j) by ring]
  exact ih j hj (by omega) hf' hw

lemma many_neighbors (he : E ⊆ A ×ˢ B) (hd : k*A.card < E.card) :
    ∃ i ∈ A, k < (neighbors E i).card := by
  have h := card_eq_sum_card_fiberwise (s := E) (t := A) (f := Prod.fst)
    (fun _ hz => (mem_product.mp (he hz)).1)
  by_contra! hh
  have ht := sum_le_sum fun i hi => (neighbors_card E i).symm.le.trans (hh i hi)
  rw [← h,sum_const,smul_eq_mul,mul_comm] at ht
  omega

lemma lift_many (hn : NilSq X) (ha : 1 ≤ A.card) (hab : A.card ≤ B.card)
    (ih : ∀ C : Finset J, A.card = C.card → Top X A C k) : Top X A B k := by
  induction B using Finset.strongInductionOn with
  | _ B ind =>
    rcases hab.eq_or_lt with he|hlt
    · exact ih B he
    apply lift_top hn (by omega)
    intro j hj
    apply ind _ (erase_ssubset hj)
    rw [card_erase_of_mem hj]
    omega

theorem top_near (hn : NilSq X) (hab : A.card ≤ B.card) (hk : k < A.card)
    (hc : A.card ≤ k+2) : Top X A B k := by
  induction k generalizing A B with
  | zero => exact top_zero ..
  | succ k ih =>
    apply lift_many hn (by omega) hab
    intro C heq
    rintro p d x hd (rfl|⟨E,he,rfl,rfl⟩) h
    · rw [mul_zero]
    obtain ⟨i,hi,hc'⟩ := many_neighbors (k := k+1) he (by rwa [heq])
    have hai : (A.erase i).card = A.card-1 := card_erase_of_mem hi
    by_cases hh : k+2 < C.card
    · exact zrow_le_one_elimination hn hi he (by omega) hh hd
        (fun j hj => ih (by rw [card_erase_of_mem hj]; omega) (by omega) (by omega)) h
    have hs := (split_row he i X).1
    exact full hn hi he (eq_of_subset_of_card_le hs (by omega)) (by omega) hd
      (ih (by omega) (by omega) (by omega)) h

omit [DecidableEq I] [DecidableEq J] in
private lemma pair_proj {L M : Type*} [Fintype M] {s : Finset L} (f : L → M)
    (h : Fintype.card M < s.card) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a = f b := by
  classical
  by_contra! hh
  have hi : Set.InjOn f s := fun a ha b hb he => by_contra fun hn => hh a ha b hb hn he
  have := card_le_univ (s.image f)
  rw [card_image_of_injOn hi] at this
  omega

omit [DecidableEq I] [DecidableEq J] in
private lemma divisors {L : Type*} [DecidableEq L] {s : Finset L}
    (f : L → R) {a b : L} (ha : a ∈ s) (hb : b ∈ s) (hn : a ≠ b) :
    f a * f b ∣ ∏ i ∈ s, f i := by
  rw [← mul_prod_erase s f ha,← mul_prod_erase _ f (mem_erase.mpr ⟨hn.symm,hb⟩),← mul_assoc]
  exact dvd_mul_right ..

lemma rank_one_zero [Fintype I] [Fintype J] (hn : NilSq X)
    (h : ∀ i i' j j', X i j * X i' j' = X i j' * X i' j)
    (ha : Fintype.card I < E.card) (hb : Fintype.card J < E.card) : mono X E = 0 := by
  obtain ⟨a,ha',b,hb',hab,he⟩ := pair_proj Prod.fst ha
  obtain ⟨c,hc,d,hd,hcd,hf⟩ := pair_proj Prod.snd hb
  let i := a.1
  let j := c.2
  let f (z : I × J) := X z.1 z.2
  have he' : b.1 = i := he.symm
  have hf' : d.2 = j := hf.symm
  by_cases hx : (i,j) ∈ E
  · obtain ⟨u,hu,hui,hu'⟩ : ∃ u ∈ E, u.1 = i ∧ u ≠ (i,j) := by
      by_cases ha'' : a = (i,j)
      · exact ⟨b,hb',he',by grind⟩
      · exact ⟨a,ha',rfl,ha''⟩
    obtain ⟨v,hv,hvj,hv'⟩ : ∃ v ∈ E, v.2 = j ∧ v ≠ (i,j) := by
      by_cases hc' : c = (i,j)
      · exact ⟨d,hd,hf',by grind⟩
      · exact ⟨c,hc,rfl,hc'⟩
    have huv : u ≠ v := fun e => hu' (Prod.ext hui (e ▸ hvj))
    obtain ⟨z,hz⟩ := divisors f (mem_erase.mpr ⟨hu',hu⟩) (mem_erase.mpr ⟨hv',hv⟩) huv
    change ∏ e ∈ E, f e = 0
    rw [← mul_prod_erase _ _ hx,hz]
    simp only [f,hui,hvj]
    rw [h i v.1 u.2 j,← mul_assoc,← mul_assoc,hn,zero_mul,zero_mul]
  · have ht (u v : I × J) (hu : u ∈ E) (hi : u.1 = i) (hj : v.2 = j) : v ≠ u := by
      intro heq
      exact hx ((Prod.ext hi (heq ▸ hj) : u = (i,j)) ▸ hu)
    have hm (v : I × J) (hv : v ∈ E) (hj : v.2 = j) : v ∈ (E.erase a).erase b :=
      mem_erase.mpr ⟨ht b v hb' he' hj,mem_erase.mpr ⟨ht a v ha' rfl hj,hv⟩⟩
    obtain ⟨z,hz⟩ := divisors f (hm c hc rfl) (hm d hd hf') hcd
    change ∏ e ∈ E, f e = 0
    rw [← mul_prod_erase E _ ha',← mul_prod_erase _ _ (mem_erase.mpr ⟨hab.symm,hb'⟩),hz]
    change X i a.2 * (X b.1 b.2 * (X c.1 j * X d.1 d.2 * z)) = 0
    rw [he',hf',show ∀ a b c d : R, a*(b*(c*d*z)) = (a*c)*(b*d)*z from fun _ _ _ _ => by ring,
      h i c.1 a.2 j,h i d.1 b.2 j,mul_mul_mul_comm (X i j),hn,zero_mul,zero_mul]
