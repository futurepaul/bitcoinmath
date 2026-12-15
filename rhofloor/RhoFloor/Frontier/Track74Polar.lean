module

public import RhoFloor.Frontier.Track74Dense

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

open Submodule Module
variable {n s : ℕ}

def nonconstant (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.powersetCard 1 ∪ univ.powersetCard 2

def space (B : Finset (Finset (Fin n))) :=
  span F (Set.range fun t : B => mon t.val)

def RM2 (n : ℕ) := space (insert ∅ (nonconstant n))

theorem space_dimension (B : Finset (Finset (Fin n))) : finrank F (space B) = B.card :=
  (finrank_span_eq_card (mon_independent B)).trans (Fintype.card_coe B)

theorem small_count (n : ℕ) : (nonconstant n).card = n.choose 2 + n := by
  unfold nonconstant
  rw [card_union_of_disjoint, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin,
    Nat.choose_one_right,add_comm]
  rw [Finset.disjoint_left]
  intro a h1 h2
  have := (mem_powersetCard.mp h1).2
  have := (mem_powersetCard.mp h2).2
  omega

theorem pair_mem (i j : Fin n) : (fun x : Cube n => x i * x j) ∈ space (nonconstant n) := by
  apply subset_span
  by_cases h : i = j
  · subst j
    refine ⟨⟨{i},by simp [nonconstant]⟩,?_⟩
    funext x
    simp only [mon,prod_singleton]
    revert x
    exact fun x => (show ∀ a : F, a = a*a by decide) (x i)
  · refine ⟨⟨{i,j},by simp [nonconstant,h]⟩,?_⟩
    funext x; simp [mon,h]

theorem dot_product_mem (a b : Cube n) :
    (fun x => dot a x * dot b x) ∈ space (nonconstant n) := by
  have he : (fun x => dot a x * dot b x) =
      ∑ i, ∑ j, (a i * b j) • (fun x : Cube n => x i * x j) := by
    funext x
    simp only [dot, sum_mul, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _; apply sum_congr rfl
    intro j _; ring
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (pair_mem i j)

def products (w : Weights n s) : Table n := fun x =>
  ∑ k, dot (w.2.2.1 k) x * dot (w.2.2.2 k) x

theorem products_mem (w : Weights n s) : products w ∈ space (nonconstant n) := by
  have he : products w = ∑ k, (fun x => dot (w.2.2.1 k) x * dot (w.2.2.2 k) x) := by
    funext x; simp [products,Finset.sum_apply]
  rw [he]; exact Submodule.sum_mem _ fun _ _ => dot_product_mem _ _

theorem polar_cancel (u v : Weights n s) :
    polar u v = products (u+v) + products u + products v := by
  funext x
  let a := u.1 + dot u.2.1 x
  let b := v.1 + dot v.2.1 x
  change (u.1+v.1 + dot (u.2.1 + v.2.1) x + products (u+v) x) +
    (a + products u x) + (b + products v x) = _
  rw [dot_left, add_add_add_comm u.1 v.1, add_add_add_comm _ (products (u+v) x),
    add_add_add_comm _ (products (u+v) x + products u x)]
  change (a+b+a+b) + _ = _
  rw [add_assoc (a+b), twice,zero_add]
  rfl

theorem polar_space (k : Fin s) : polarSpan n s = space (nonconstant n) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨u,v,rfl⟩
    rw [polar_cancel]
    exact Submodule.add_mem _ (Submodule.add_mem _ (products_mem _) (products_mem _)) (products_mem _)
  · apply span_le.mpr
    rintro _ ⟨⟨t,ht⟩,rfl⟩
    apply subset_span
    simp only [nonconstant,mem_union, mem_powersetCard,subset_univ,true_and] at ht
    change ∃ u v : Weights n s, polar u v = mon t
    rcases ht with ht|ht
    · obtain ⟨i,rfl⟩ := card_eq_one.mp ht
      refine ⟨leftWeight k i,rightWeight k i,?_⟩
      rw [cross_term]
      funext x
      simp only [mon,prod_singleton]
      exact (show ∀ a : F, a*a = a by decide) _
    · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ht
      refine ⟨leftWeight k i,rightWeight k j,?_⟩
      rw [cross_term]; funext x; simp [mon,hij]

theorem small_le : space (nonconstant n) ≤ RM2 n := by
  apply span_mono
  rintro _ ⟨⟨t,ht⟩,rfl⟩
  exact ⟨⟨t,mem_insert_of_mem ht⟩,rfl⟩

theorem affine_mem (c : F) (a : Cube n) : (fun x => c + dot a x) ∈ RM2 n := by
  have he : (fun x => c + dot a x) = c • mon (∅ : Finset (Fin n)) +
      ∑ i, a i • (fun x : Cube n => x i) := by
    funext x; simp [dot, mon, Finset.sum_apply]
  rw [he]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (subset_span ⟨⟨∅,mem_insert_self ..⟩, rfl⟩)
  · apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply subset_span
    refine ⟨⟨{i},by simp [nonconstant]⟩,?_⟩
    funext x; simp [mon]

theorem polar_plus_linear (k : Fin s) : polarSpan n s ⊔ linearSpan n = RM2 n := by
  rw [polar_space k]
  apply le_antisymm
  · refine sup_le small_le (span_le.mpr ?_)
    rintro _ ⟨c,a,rfl⟩
    exact affine_mem c a
  · refine span_le.mpr ?_
    rintro _ ⟨⟨t,ht⟩,rfl⟩
    rcases mem_insert.mp ht with rfl|ht
    · apply (le_sup_right : linearSpan n ≤ space (nonconstant n) ⊔ linearSpan n)
      apply subset_span
      refine ⟨1,0,?_⟩
      funext x; simp [mon]
    · apply (le_sup_left : space (nonconstant n) ≤ space (nonconstant n) ⊔ linearSpan n)
      exact subset_span ⟨⟨t,ht⟩,rfl⟩

theorem dense_mem (w : Weights n s) : dense w ∈ RM2 n :=
  (RM2 n).add_mem (affine_mem w.1 w.2.1) (small_le (products_mem w))

theorem polar_dimensions (n : ℕ) (k : Fin s) :
    finrank F (polarSpan n s) = n.choose 2 + n ∧
    finrank F ↥(polarSpan n s ⊔ linearSpan n) = finrank F (RM2 n) ∧
    finrank F (RM2 n) = n.choose 2 + n + 1 := by
  rw [polar_plus_linear k,polar_space k,space_dimension,small_count,RM2,space_dimension,
    card_insert_of_notMem (by simp [nonconstant]),small_count]
  exact ⟨rfl,rfl,rfl⟩

end RhoFloor.Track74
