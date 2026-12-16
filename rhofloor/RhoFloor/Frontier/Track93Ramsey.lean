module

public import RhoFloor.Frontier.Track93Syndrome

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {I : Type} [DecidableEq I] {n : ℕ}

def Clique (R : I → I → Prop) (V : Finset I) (k : ℕ) :=
  ∃ T ⊆ V, T.card = k ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → R i j

theorem insert_clique {R : I → I → Prop} (sym : ∀ ⦃x y⦄, R x y → R y x)
    {V W : Finset I} {a : I} (ha : a ∈ V) (sub : W ⊆ V.erase a)
    (color : ∀ i ∈ W, R a i) {k : ℕ} (h : Clique R W k) : Clique R V (k+1) := by
  obtain ⟨T,ht,st,c⟩ := h
  have ne : a ∉ T := fun e => (mem_erase.mp (sub (ht e))).1 rfl
  refine ⟨insert a T,insert_subset ha (ht.trans (sub.trans (erase_subset _ _))),
    by rw [card_insert_of_notMem ne,st],?_⟩
  intro i hi j hj ij
  rcases mem_insert.mp hi with rfl|mi <;> rcases mem_insert.mp hj with rfl|mj
  · contradiction
  · exact color _ (ht mj)
  · exact sym (color _ (ht mi))
  exact c _ mi _ mj ij

omit [DecidableEq I] in
private theorem singleton_clique (R : I → I → Prop) {V : Finset I} (h : 1 ≤ V.card) :
    Clique R V 1 := by
  obtain ⟨a,ha⟩ := card_pos.mp h
  exact ⟨{a},singleton_subset_iff.mpr ha,card_singleton _,by simp⟩

theorem ramsey (R : I → I → Prop) (sym : ∀ ⦃x y⦄, R x y → R y x) (i j : ℕ)
    (V : Finset I) (size : (i+j).choose i ≤ V.card) :
    Clique R V (i+1) ∨ Clique (fun x y => ¬R x y) V (j+1) := by
  classical
  induction i generalizing j V with
  | zero => exact Or.inl (singleton_clique _ (by simpa using size))
  | succ i ih =>
    induction j generalizing V with
    | zero => exact Or.inr (singleton_clique _ (by simpa using size))
    | succ j jh =>
      obtain ⟨a,ha⟩ := card_pos.mp ((Nat.choose_pos (by omega : i+1 ≤ i+1+(j+1))).trans_le size)
      rw [show i+1+(j+1) = i+(j+1)+1 by omega,Nat.choose_succ_succ] at size
      simp only [Nat.succ_eq_add_one] at size
      let W := V.erase a
      let A := W.filter (R a)
      let B' := W.filter fun x => ¬R a x
      have eq : A.card+B'.card = V.card-1 :=
        (card_filter_add_card_filter_not _).trans (card_erase_of_mem ha)
      by_cases big : (i+(j+1)).choose i ≤ A.card
      · rcases ih _ A big with r|b
        · exact Or.inl (insert_clique sym ha (filter_subset _ _) (fun _ h => (mem_filter.mp h).2) r)
        obtain ⟨T,ht,st,c⟩ := b
        exact Or.inr ⟨T,ht.trans ((filter_subset _ _).trans (erase_subset _ _)),st,c⟩
      have small : (i+1+j).choose (i+1) ≤ B'.card := by rw [show i+1+j=i+(j+1) by omega]; omega
      rcases jh _ small with r|b
      · obtain ⟨T,ht,st,c⟩ := r
        exact Or.inl ⟨T,ht.trans ((filter_subset _ _).trans (erase_subset _ _)),st,c⟩
      exact Or.inr (insert_clique (R := fun x y => ¬R x y) (fun ⦃_ _⦄ h e => h (sym e)) ha (filter_subset _ _)
        (fun _ h => (mem_filter.mp h).2) b)

theorem syndrome_class {k m : ℕ} {w : Cube n} {U : Set (Cube n)}
    (flat : Flat n k w U) (V : Finset (Cube n)) (large : m*2^k < V.card) :
    ∃ T ⊆ V, m < T.card ∧ ∀ i ∈ T, ∀ j ∈ T, w+i+j ∈ U := by
  obtain ⟨A,hl,ha,hu⟩ := flat
  let v (x : Cube n) : Cube A.length := fun i => A.get i x
  obtain ⟨b,hb⟩ : ∃ b, m < (V.filter (fun i => v i = b)).card := by
    by_contra! e
    have bound := V.card_le_mul_card_image (f := v) m (fun b _ => e b)
    have l := card_le_univ (V.image v)
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at l
    exact (not_lt.mpr (bound.trans (Nat.mul_le_mul_left m
      (l.trans (Nat.pow_le_pow_right (by decide) hl))))) large
  refine ⟨_,filter_subset _ _,hb,?_⟩
  intro i hi j hj
  rw [hu]
  intro a h
  obtain ⟨l,rfl⟩ := List.get_of_mem h
  have e : A.get l i = A.get l j := congrFun ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) l
  rw [affine_add (ha _ h),affine_add (ha _ h),e,add_right_comm _ (A.get l 0),
    add_assoc (A.get l w),twice,add_zero,add_assoc,twice,add_zero]

end RhoFloor.Track93
