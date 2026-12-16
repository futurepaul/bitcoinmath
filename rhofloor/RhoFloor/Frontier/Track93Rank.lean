module

public import RhoFloor.Frontier.Track93Simplex

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Module
variable {I : Type} [DecidableEq I] {n : ℕ}

def dirs (x : I → Cube n) (T : Finset I) :=
  (T ×ˢ T).image fun p => x p.1 + x p.2

def brank (D : Finset (Cube n)) := dim (span B (D : Set (Cube n)))

omit [DecidableEq I] in
theorem dir_mem {T : Finset I} (x : I → Cube n) {i j : I} (hi : i ∈ T) (hj : j ∈ T) :
    x i + x j ∈ dirs x T := mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

theorem anchor_rank (x : I → Cube n) (T R : Finset I) (V : Finset (Cube n)) {a : I}
    (ha : a ∈ R) (cover : ∀ i ∈ T, ∃ j ∈ R, x i = x j ∨ ∃ v ∈ V, x i = x j + v) :
    brank (dirs x T) ≤ R.card - 1 + V.card := by
  let D := ((R.erase a).image fun i => x i + x a) ∪ V
  let W := span B (D : Set (Cube n))
  have mem (i) (hi : i ∈ T) : x i + x a ∈ W := by
    obtain ⟨j,hj,e⟩ := cover i hi
    have hj' : x j + x a ∈ W := by
      by_cases eq : j = a
      · rw [eq,double]; exact zero_mem _
      exact subset_span (s := (D : Set (Cube n)))
        (mem_union_left _ (mem_image.mpr ⟨j,mem_erase.mpr ⟨eq,hj⟩,rfl⟩))
    rcases e with e|⟨v,hv,e⟩
    · rwa [e]
    rw [e,add_right_comm]
    exact add_mem hj' (subset_span (s := (D : Set (Cube n))) (mem_union_right _ hv))
  have sub : span B (dirs x T : Set (Cube n)) ≤ W := by
    apply span_le.mpr
    rintro _ h
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    change x i + x j ∈ W
    simpa only [add_add_add_comm (x i) (x a) (x j),double,add_zero] using add_mem (mem i hi) (mem j hj)
  apply (finrank_mono sub).trans
  have le : dim W ≤ D.card := finrank_span_finset_le_card D
  exact le.trans ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_erase_of_mem ha).le) le_rfl))

theorem affine_size (x : I → Cube n) (T : Finset I) (h : T.Nonempty) :
    brank (dirs x T) ≤ T.card - 1 := by
  obtain ⟨a,ha⟩ := h
  exact anchor_rank x T T ∅ ha fun i hi => ⟨i,hi,Or.inl rfl⟩

variable [Fintype I]

theorem pair_count (x : I → Cube n) (hx : Function.Injective x) (T : Finset I)
    (v : Cube n) (hv : v ≠ 0) :
    (∑ i ∈ T, ∑ j ∈ T, hit v (x i+x j)) ≤
      2*((T.card:ℝ)-brank (dirs x T)) := by
  classical
  by_cases ne : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne,dirs,brank]
  let e := Fintype.equivFin I
  let A := T.filter fun i => ∃ j ∈ T, e i < e j ∧ v = x i + x j
  let R := T \ A
  have rest (i) (hi : i ∈ A) : ∃ j ∈ R, x i = x j + v := by
    obtain ⟨mi,j,mj,lt,eq⟩ := mem_filter.mp hi
    refine ⟨j,mem_sdiff.mpr ⟨mj,?_⟩,by rw [eq,add_left_comm,double,add_zero]⟩
    intro h
    obtain ⟨_,k,_,lt',eq'⟩ := mem_filter.mp h
    have ik := hx (add_left_cancel ((add_comm (x j) (x i)).trans (eq.symm.trans eq')))
    exact (lt.trans lt').ne (congrArg e ik)
  obtain ⟨a,ha⟩ : R.Nonempty := by
    obtain ⟨i,hi⟩ := ne
    by_cases h : i ∈ A
    · obtain ⟨j,hj,_⟩ := rest i h; exact ⟨j,hj⟩
    exact ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩
  have rank := anchor_rank x T R {v} ha fun i hi => by
    by_cases h : i ∈ A
    · obtain ⟨j,hj,eq⟩ := rest i h
      exact ⟨j,hj,Or.inr ⟨v,by simp,eq⟩⟩
    exact ⟨i,mem_sdiff.mpr ⟨hi,h⟩,Or.inl rfl⟩
  rw [card_singleton] at rank
  have ar : A.card + brank (dirs x T) ≤ T.card := by
    have := card_pos.mpr (show R.Nonempty from ⟨a,ha⟩)
    have := show R.card = T.card - A.card from card_sdiff_of_subset (filter_subset _ _)
    have := card_le_card (show A ⊆ T from filter_subset _ _)
    omega
  let f (i j) := if e i < e j then hit v (x i+x j) else 0
  have split (i j) : hit v (x i+x j) = f i j + f j i := by
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [f,h,not_lt_of_ge h.le]
    · obtain rfl := e.injective h
      simp [f,hit,hv]
    simp [f,h,not_lt_of_ge h.le,add_comm (x j)]
  have up : ∑ i ∈ T, ∑ j ∈ T, f i j ≤ (A.card:ℝ) := by
    rw [← sum_boole (s := T) (p := fun i => ∃ j ∈ T, e i < e j ∧ v = x i+x j)]
    apply sum_le_sum
    intro i _
    split
    next h =>
      obtain ⟨j,hj,lt,eq⟩ := h
      rw [sum_eq_single_of_mem j hj]
      · simp [f,lt,eq,hit]
      intro k _ nk
      simp [f,hit,eq,hx.eq_iff,Ne.symm nk]
    next h =>
      exact (sum_eq_zero fun j hj => by
        unfold f hit
        split
        next he => exact ite_eq_right fun hh => h ⟨j,hj,he,hh⟩
        rfl).le
  simp_rw [split,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  have ar' : (A.card:ℝ) + brank (dirs x T) ≤ T.card := by exact_mod_cast ar
  linarith

def Retained (x : I → Cube n) (z : Cube n → ℝ) : Prop :=
  ∀ T : Finset I, ∑ v ∈ dirs x T, z v ≤ brank (dirs x T)

theorem set_bound (x : I → Cube n) (hx : Function.Injective x) {z : Cube n → ℝ}
    (hz : z 0 = 0) (pos : ∀ v, 0 ≤ z v) (ret : Retained x z) (T : Finset I) :
    2*(∑ i ∈ T, ∑ j ∈ T, z (x i+x j)) ≤ (T.card:ℝ)^2 := by
  by_cases ne : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  let D := dirs x T
  let r := (brank D:ℝ)
  let m := (T.card:ℝ)
  have le : r ≤ m := by
    unfold r m D
    exact_mod_cast ((affine_size x T ne).trans (Nat.sub_le _ _))
  have eq (i) (hi : i ∈ T) (j) (hj : j ∈ T) :
      z (x i+x j) = ∑ v ∈ D, z v * hit v (x i+x j) := by
    simp [hit,dir_mem x hi hj,D]
  have bound : (∑ i ∈ T, ∑ j ∈ T, z (x i+x j)) ≤ r * (2*(m-r)) := by
    calc
      _ = ∑ i ∈ T, ∑ j ∈ T, ∑ v ∈ D, z v * hit v (x i+x j) :=
        sum_congr rfl fun i hi => sum_congr rfl (eq i hi)
      _ = ∑ v ∈ D, z v * (∑ i ∈ T, ∑ j ∈ T, hit v (x i+x j)) := by
        simp_rw [sum_comm (s := T) (t := D)]
        simp only [mul_sum]
      _ ≤ ∑ v ∈ D, z v * (2*(m-r)) := by
        apply sum_le_sum; intro v _
        by_cases h : v = 0
        · simp [h,hz]
        exact mul_le_mul_of_nonneg_left (pair_count x hx T v h) (pos _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (ret T) (by linarith)
  change _ ≤ m^2
  nlinarith [sq_nonneg (m-2*r)]

end RhoFloor.Track93
