module

public import RhoFloor.Frontier.Track52SquareFree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-! Homogeneous tests for minor relations on a finite rectangle of square-zero elements.
Laplace expansion gives the row reduction and the two-term swap. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

namespace Reduction

variable {I J R : Type*} [CommRing R]
variable {A A' : Finset I} {B B' : Finset J} {X : I → J → R}
variable {i : I} {j : J} {k d e : ℕ} {p x y : R}

def mono (X : I → J → R) (E : Finset (I × J)) := ∏ z ∈ E, X z.1 z.2

def NilSq (X : I → J → R) := ∀ i j, X i j * X i j = 0

/-- A product of d generators in the indicated rectangle, allowing repetitions. -/
def Word (X : I → J → R) (A : Finset I) (B : Finset J) (d : ℕ) (x : R) :=
  x = 0 ∨ ∃ E ⊆ A ×ˢ B, E.card = d ∧ x = mono X E

lemma word_of (X : I → J → R) {E : Finset (I × J)} (h : E ⊆ A ×ˢ B) :
    Word X A B E.card (mono X E) := Or.inr ⟨_,h,rfl,rfl⟩

lemma Word.weaken (h : Word X A B d x) (ha : A ⊆ A') (hb : B ⊆ B') :
    Word X A' B' d x := by
  rcases h with h|⟨E,hs,hc,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨E,hs.trans (product_subset_product ha hb),hc,he⟩

lemma word_one (X : I → J → R) (A : Finset I) (B : Finset J) : Word X A B 0 1 :=
  Or.inr ⟨∅,empty_subset _,rfl,by simp [mono]⟩

lemma word_x (X : I → J → R) (hi : i ∈ A) (hj : j ∈ B) : Word X A B 1 (X i j) :=
  Or.inr ⟨{(i,j)},singleton_subset_iff.mpr (mem_product.mpr ⟨hi,hj⟩),rfl,by simp [mono]⟩

variable [DecidableEq I] [DecidableEq J]

lemma overlap_zero (h : NilSq X) {E F : Finset (I × J)} (hn : ¬Disjoint E F) :
    mono X E * mono X F = 0 := by
  obtain ⟨z,he,hf⟩ := not_disjoint_iff.mp hn
  unfold mono
  rw [← mul_prod_erase _ _ he,← mul_prod_erase F _ hf,mul_mul_mul_comm,h,zero_mul]

lemma Word.times (hx : Word X A B d x) (hy : Word X A B e y) (h : NilSq X) :
    Word X A B (d+e) (x*y) := by
  rcases hx with rfl|⟨E,he,rfl,rfl⟩
  · exact Or.inl (zero_mul _)
  rcases hy with rfl|⟨F,hf,rfl,rfl⟩
  · exact Or.inl (mul_zero _)
  by_cases hd : Disjoint E F
  · exact Or.inr ⟨E ∪ F,union_subset he hf,card_union_of_disjoint hd,(prod_union hd).symm⟩
  · exact Or.inl (overlap_zero h hd)

lemma word_prod (h : NilSq X) {L : Type*} (s : Finset L) (u : L → I) (v : L → J)
    (hu : ∀ l ∈ s, u l ∈ A) (hv : ∀ l ∈ s, v l ∈ B) :
    Word X A B s.card (∏ l ∈ s, X (u l) (v l)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using word_one X A B
  | @insert l s hl ih =>
    rw [prod_insert hl,card_insert_of_notMem hl,add_comm,mul_comm]
    rw [add_comm]
    exact (ih (fun a ha => hu _ (mem_insert_of_mem ha)) (fun a ha => hv _ (mem_insert_of_mem ha))).times
      (word_x X (hu l (mem_insert_self ..)) (hv l (mem_insert_self ..))) h

/-- Test only multiples of minors of a fixed total degree. -/
def Test (X : I → J → R) (A : Finset I) (B : Finset J) (k d : ℕ) (p : R) :=
  ∀ (q : ℕ) (z : R), Word X A B q z → q+(k+1) = d →
    ∀ (u : Fin (k+1) → I) (v : Fin (k+1) → J),
      (∀ l, u l ∈ A) → (∀ l, v l ∈ B) → p*z*minor X u v = 0

def Top (X : I → J → R) (A : Finset I) (B : Finset J) (k : ℕ) :=
  ∀ ⦃p d x⦄, k*B.card < d → Word X A B d x → Test X A B k d p → p*x = 0

lemma Test.strip (h : Test X A B k (d+e) p) (hn : NilSq X) (hx : Word X A B e x)
    (ha : A' ⊆ A) (hb : B' ⊆ B) : Test X A' B' k d (p*x) := by
  intro q z hz hq u v hu hv
  rw [mul_assoc p]
  exact h _ _ (hx.times (hz.weaken ha hb) hn) (by omega) _ _ (fun l => ha (hu l))
    (fun l => hb (hv l))

lemma top_zero (X : I → J → R) (A : Finset I) (B : Finset J) : Top X A B 0 := by
  rintro p d x hd (rfl|⟨E,he,rfl,rfl⟩) h
  · rw [mul_zero]
  obtain ⟨z,hz⟩ := card_pos.mp (by simpa using hd : 0 < E.card)
  obtain ⟨ha,hb⟩ := mem_product.mp (he hz)
  have ht := h _ _ (word_of X ((erase_subset z E).trans he)) (by rw [card_erase_of_mem hz]; omega)
    (fun _ => z.1) (fun _ => z.2) (fun _ => ha) (fun _ => hb)
  simpa [minor,Matrix.det_fin_one,mul_assoc,mono,prod_erase_mul _ _ hz] using ht

def row (X : I → J → R) (i : I) (S : Finset J) := ∏ c ∈ S, X i c

lemma word_row (hn : NilSq X) (hi : i ∈ A) {S : Finset J} (hs : S ⊆ B) :
    Word X A B S.card (row X i S) :=
  word_prod hn S (fun _ => i) id (fun _ _ => hi) (fun _ h => hs h)

omit [DecidableEq I] in
lemma row_kill (hn : NilSq X) (i : I) (hj : j ∈ B) : row X i B * X i j = 0 := by
  unfold row
  rw [← prod_erase_mul _ _ hj,mul_assoc,hn,mul_zero]

private def prepend {L : Type*} (z : L) (u : Fin k → L) : Fin (k+1) → L := Fin.cons z u

private lemma prepend_mem {L : Type*} {C : Finset L} {z : L} {u : Fin k → L}
    (hz : z ∈ C) (hu : ∀ l, u l ∈ C) : ∀ l, prepend z u l ∈ C := by
  intro l
  cases l using Fin.cases with
  | zero => exact hz
  | succ l => simpa [prepend] using hu l

omit [DecidableEq I] [DecidableEq J] in
private lemma expand (X : I → J → R) (u : Fin k → I) (v : Fin k → J) (i : I) (j : J) :
    minor X (prepend i u) (prepend j v) =
      X i j * minor X u v + ∑ l : Fin k, (-1:R) ^ l.succ.val * X i (v l) *
        minor X u (prepend j v ∘ l.succ.succAbove) := by
  unfold minor
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [Matrix.submatrix,prepend]

/-- A full row kills all but one cofactor. -/
theorem RowMinorReduction (hn : NilSq X) (hi : i ∈ A) {S : Finset J} (hs : S ⊆ B)
    (hsize : k+1 < S.card) (h : Test X A B (k+1) (d+S.card) p) :
    Test X (A.erase i) S k d (p*row X i S) := by
  intro q z hz hq u v hu hv
  have hh : ¬ S ⊆ univ.image v := by
    intro he
    have := (card_le_card he).trans card_image_le
    rw [card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨c,hc,hc'⟩ := not_subset.mp hh
  let D := S.erase c
  have hd : ∀ l, v l ∈ D := fun l => mem_erase.mpr
    ⟨fun he => hc' (mem_image.mpr ⟨l,mem_univ _,he⟩),hv l⟩
  have hw := (word_row hn hi ((erase_subset c S).trans hs)).times
    (hz.weaken (erase_subset ..) hs) hn
  have ht := h _ _ hw (by rw [card_erase_of_mem hc]; omega) _ _
    (prepend_mem hi fun l => (mem_erase.mp (hu l)).2) (prepend_mem (hs hc) fun l => hs (hv l))
  rw [expand, mul_add, mul_sum] at ht
  have hz' (l : Fin (k+1)) : ∀ y : R,
      p*(row X i D*z) * ((-1:R)^l.succ.val * X i (v l) * y) = 0 := by
    intro y
    rw [show p*(row X i D*z) * ((-1:R)^l.succ.val * X i (v l) * y) =
        row X i D * X i (v l) * (p*z*(-1)^l.succ.val*y) by ring, row_kill hn _ (hd l),zero_mul]
  rw [sum_eq_zero (fun l _ => hz' l _),add_zero] at ht
  rw [show row X i S = row X i D * X i c from (prod_erase_mul _ _ hc).symm]
  convert ht using 1
  ring

/-- If the chosen column occurs in the row, the cofactor expansion has at most
one other surviving column for an injective minor. The argument below works
also for repeated columns, by killing every such cofactor separately. -/
theorem TwoTermSwap (hn : NilSq X) (hi : i ∈ A) (hj : j ∈ B)
    {S : Finset J} (hs : S ⊆ B.erase j) (hsize : (B.erase j).card ≤ S.card + 1)
    (hwide : k+1 < (B.erase j).card) (hd : k*(B.erase j).card < d)
    (ih : Top X (A.erase i) (B.erase j) k)
    (h : Test X A B (k+1) (d+1+(S.card+1)) p) :
    Test X (A.erase i) (B.erase j) k (d+1) (p*(row X i S*X i j)) := by
  intro q z hz hq u v hu hv
  have hw := (word_row hn hi (hs.trans (erase_subset ..))).times
    (hz.weaken (erase_subset ..) (erase_subset ..)) hn
  have ht := h _ _ hw (by omega) _ _ (prepend_mem hi fun l => (mem_erase.mp (hu l)).2)
    (prepend_mem hj fun l => (mem_erase.mp (hv l)).2)
  rw [expand,mul_add,mul_sum] at ht
  suffices hzero : ∀ l : Fin (k+1),
      p*(row X i S*z)*((-1:R)^l.succ.val * X i (v l) *
        minor X u (prepend j v ∘ l.succ.succAbove)) = 0 by
    rw [sum_eq_zero (fun l _ => hzero l),add_zero] at ht
    convert ht using 1
    ring
  intro l
  rw [show ∀ y : R, p*(row X i S*z)*((-1:R)^l.succ.val * X i (v l) * y) =
    (-1:R)^l.succ.val * (p*(row X i S*X i (v l))*z*y) from fun y => by ring]
  apply mul_eq_zero_of_right
  by_cases hl : v l ∈ S
  · rw [row_kill hn _ hl]; simp
  have he : insert (v l) S = B.erase j :=
    eq_of_subset_of_card_le (insert_subset (hv l) hs) (by rwa [card_insert_of_notMem hl])
  have hs' : S.card+1 = (B.erase j).card := by rw [← he,card_insert_of_notMem hl]
  rw [show row X i S * X i (v l) = row X i (B.erase j) by
    rw [← he]; unfold row; rw [prod_insert hl,mul_comm]]
  let w := prepend j v ∘ l.succ.succAbove
  have hw0 : w 0 = j := by simp [w,prepend]
  have hw' (a : Fin k) : w a.succ ∈ B.erase j := by
    obtain ⟨t,ht'⟩ := Fin.exists_succ_eq_of_ne_zero
      (Fin.succAbove_pos l.succ a.succ (Fin.succ_pos _)).ne'
    unfold w
    rw [Function.comp_apply,← ht']
    simpa only [prepend,Fin.cons_succ] using hv t
  change _ * minor X u w = _
  unfold minor
  rw [Matrix.det_apply',mul_sum]
  refine sum_eq_zero fun σ _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Matrix.of_apply,hw0]
  let a := u (σ 0)
  have ha := (mem_erase.mp (hu (σ 0))).2
  have ht' : Test X A B (k+1) (d+(B.erase j).card) (p*X a j) := by
    apply Test.strip _ hn (word_x X ha hj) (Subset.refl _) (Subset.refl _)
    convert h using 1
    omega
  have hr := RowMinorReduction hn hi (erase_subset ..) hwide ht'
  have hm := hz.times (word_prod hn univ (fun t : Fin k => u (σ t.succ))
    (fun t => w t.succ) (fun t _ => hu _) (fun t _ => hw' t)) hn
  rw [card_univ,Fintype.card_fin,show q+k=d by omega] at hm
  have hz' := ih hd hm hr
  rw [show ∀ c y : R, p * row X i (B.erase j) * z * (c * (X (u (σ 0)) j * y)) =
    c * (p * X a j * row X i (B.erase j) * (z*y)) from fun c y => by unfold a; ring,
    hz',mul_zero]
