module

public import RhoFloor.Frontier.Track93Ramsey
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {I : Type} [DecidableEq I] {n : ℕ}

theorem paired_changes (X A U : Finset I) (f : I → I) (group : I → ℕ)
    (sub : A ⊆ X) (inj : Set.InjOn f ↑A) (free : Disjoint X (A.image f))
    (res : Disjoint (X ∪ A.image f) U) (later : ∀ i ∈ A, group i < group (f i))
    (nonzero : A.Nonempty ∨ U.Nonempty) :
    let Y := ((X \ A) ∪ A.image f) ∪ U
    Y.card = X.card + U.card ∧
    ¬(Y.card = X.card ∧ (∑ i ∈ Y, group i) = ∑ i ∈ X, group i) := by
  have dis := free.mono_left (sdiff_subset (t := A))
  have dis' := res.mono_left (union_subset_union (sdiff_subset (t := A)) (Subset.refl _))
  have size : (((X \ A) ∪ A.image f) ∪ U).card = X.card + U.card := by
    rw [card_union_of_disjoint dis',card_union_of_disjoint dis,card_image_of_injOn inj,
      card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
  refine ⟨size,fun ⟨h,e⟩ => ?_⟩
  rw [size] at h
  have hu := card_eq_zero.mp (by omega : U.card = 0)
  have ne := nonzero.resolve_right (by simp [hu])
  have lt := sum_lt_sum_of_nonempty ne later
  have eq := sum_sdiff sub (f := group)
  rw [sum_union dis',sum_union dis,sum_image inj,hu,sum_empty,add_zero] at e
  omega

omit [DecidableEq I] in
theorem mean_distance (U : Finset I) (θ : I → ℝ) (b : ℝ)
    (mass : ∑ i ∈ U, θ i = U.card*b) :
    ∑ i ∈ U, 2*θ i*(1-θ i) ≤ U.card*(2*b*(1-b)) := by
  have le := sum_nonneg (s := U) (fun i _ => sq_nonneg (θ i-b))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_assoc,← sum_mul,← mul_sum,mass] at le
  simp only [show ∀ i, 2*θ i*(1-θ i) = 2*θ i-2*(θ i)^2 from fun i => by ring,
    sum_sub_distrib,← mul_sum,mass]
  linarith

def Excludes (V : Finset (Cube n)) (m : ℕ) (R : Cube n → Cube n → Prop) : Prop :=
  ∀ T ⊆ V, T.card = m+1 → ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ ¬R i j

theorem center_hit {w : Cube n} {k a r b : ℕ} (S H V : Finset (Cube n))
    (large : (r+b).choose r * 2^k < V.card)
    (off : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → w+i+j ∉ S)
    (weight : Excludes V r (fun i j => a < (support (w+i+j)).card))
    (cost : Excludes V b (fun i j => w+i+j ∈ H))
    {U : Set (Cube n)} (flat : Flat n k w U) :
    ∃ y ∈ (univ.filter fun x => (support x).card ≤ a ∧ x ∉ H) \ S, y ∈ U := by
  obtain ⟨T,sub,st,fiber⟩ := syndrome_class flat V large
  let R (i j : Cube n) := a < (support (w+i+j)).card
  rcases ramsey R (by intro i j; unfold R; rw [add_right_comm]; exact id) r b T st.le with red|blue
  · obtain ⟨A,sa,ca,cl⟩ := red
    obtain ⟨i,hi,j,hj,ne,e⟩ := weight A (sa.trans sub) ca
    exact (e (cl i hi j hj ne)).elim
  obtain ⟨A,sa,ca,cl⟩ := blue
  obtain ⟨i,hi,j,hj,ne,e⟩ := cost A (sa.trans sub) ca
  exact ⟨_,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,not_lt.mp (cl i hi j hj ne),e⟩,
    off _ (sub (sa hi)) _ (sub (sa hj)) ne⟩,fiber i (sa hi) j (sa hj)⟩

theorem exclude_total {V : Finset (Cube n)} {k a : ℕ} (f : Cube n → Cube n → ℕ)
    (mean : ∀ T ⊆ V, T.card = k+1 →
      ∑ i ∈ T, ∑ j ∈ T.erase i, f i j < T.card*k*a) :
    Excludes V k (fun i j => a ≤ f i j) := by
  intro T sub size
  by_contra! h
  apply (not_le.mpr (mean T sub size))
  have row (i) (hi : i ∈ T) : k*a ≤ ∑ j ∈ T.erase i, f i j := by
    have bound : ∑ _j ∈ T.erase i, a ≤ ∑ j ∈ T.erase i, f i j := by
      apply sum_le_sum
      intro j hj
      have e := h i hi j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm
      omega
    simpa [card_erase_of_mem hi,size] using bound
  simpa [Nat.mul_assoc] using sum_le_sum row

end RhoFloor.Track93
