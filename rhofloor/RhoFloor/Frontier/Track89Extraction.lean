module

public import RhoFloor.Frontier.Track89Gluing

@[expose] public section
namespace RhoFloor.Track89
open Finset
noncomputable section

variable {m n r : ℕ} {C : Finset (Fin r)} {J : Finset (Label m n)}
    {p : Chain m n r} {s : ℤ} {k : Fin r}

def extractPair (i : Label m n) (k : Fin r) (p : Chain m n r) : Chain m n r :=
  fun e S => if Disjoint S (atomPair i k) then p e (S ∪ atomPair i k) else 0

theorem extract_low (i : Label m n) (k : Fin r) (hp : low s p) :
    low (s-2) (extractPair i k p) := by
  intro e S hs
  unfold extractPair
  split
  · rename_i h
    apply hp
    rw [card_union_of_disjoint h,atom_card]
    omega
  rfl

theorem pair_color (i : Label m n) (k : Fin r) (x) (h : x ∈ atomPair i k) : color x = k := by
  simp only [atomPair,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> rfl

theorem face_disjoint {S : Mono m n r} (h : fits (C.erase k) S) (i : Label m n) :
    Disjoint S (atomPair i k) := by
  exact disjoint_left.mpr fun x hx hy => (mem_erase.mp (h x hx)).1 (pair_color _ _ _ hy)

private theorem face_step (i j : Label m n) (k l : Fin r) (p : Chain m n r) (e S)
    (h : fits (C.erase k) S) :
    squareStep (j,l) p e (S ∪ atomPair i k) =
      squareStep (j,l) (extractPair i k p) e S +
      if j = i ∧ l = k then shift i p e S else 0 := by
  have hd := face_disjoint h i
  have hd' := face_disjoint h j
  have hne : ¬atomPair j k ⊆ S := fun he =>
    disjoint_left.mp hd' (he (show Sum.inl (j.1,k) ∈ atomPair j k by simp [atomPair]))
      (by simp [atomPair])
  by_cases hl : l = k
  · subst l
    have he : atomPair j k ⊆ S ∪ atomPair i k ↔ j = i := by
      constructor
      · intro ht
        have sub : atomPair j k ⊆ atomPair i k := fun x hx =>
          (mem_union.mp (ht hx)).resolve_left (fun he => disjoint_left.mp hd' he hx)
        have a := sub (show Sum.inl (j.1,k) ∈ atomPair j k by simp [atomPair])
        have b := sub (show Sum.inr (k,j.2) ∈ atomPair j k by simp [atomPair])
        exact Prod.ext (by simpa [atomPair] using a) (by simpa [atomPair] using b)
      rintro rfl
      exact subset_union_right
    simp only [squareStep,he,hne,ite_false,zero_add,and_true]
    split
    · rename_i hji
      subst j
      rw [union_comm,union_sdiff_cancel_left hd.symm]
      rfl
    rfl
  have hm : Disjoint (atomPair i k) (atomPair j l) := disjoint_left.mpr fun x hx hy =>
    hl ((pair_color j l x hy).symm.trans (pair_color i k x hx))
  have he : atomPair j l ⊆ S ∪ atomPair i k ↔ atomPair j l ⊆ S := by
    refine ⟨fun ht x hx => ?_,fun ht => ht.trans subset_union_left⟩
    exact (mem_union.mp (ht hx)).resolve_right fun hy => disjoint_left.mp hm hy hx
  have hs : Disjoint (S \ atomPair j l) (atomPair i k) := Disjoint.mono_left sdiff_subset hd
  simp only [squareStep,he,hl,and_false,ite_false,add_zero,extractPair,ite_eq_left hs,
    union_sdiff_distrib,sdiff_eq_self_of_disjoint hm]

theorem extract_cycle (h : localZero C (diff J p)) (i : Label m n) (hi : i ∈ J)
    (k : Fin r) (hk : k ∈ C) :
    localZero (C.erase k) (shift i p + diff J (extractPair i k p)) := by
  intro e S hs
  have hf : fits C (S ∪ atomPair i k) := by
    intro x hx
    rcases mem_union.mp hx with ht|ht
    · exact (mem_erase.mp (hs x ht)).2
    rwa [pair_color i k x ht]
  have hz := h e _ hf
  simp only [diff,Finset.sum_apply,sum_product,face_step i _ k _ p e S hs,
    sum_add_distrib,ite_and] at hz
  rw [Pi.add_apply,add_comm]
  simpa [diff,Finset.sum_apply,sum_product,hi] using hz
