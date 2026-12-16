module
public import RhoFloor.Frontier.Track104Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

def smallSets (n d : ℕ) := univ.filter (fun s : Finset (Fin n) => #s ≤ d)

theorem half_ball (h p : ℕ) (e : h ≤ 2*p) : 2^h < #(smallSets (h+1) (p+1)) := by
  let B := smallSets (h+1) (p+1)
  let C := B.image (fun s => sᶜ)
  have u : B ∪ C = univ := by
    apply eq_univ_of_forall
    intro s
    by_cases t : #s ≤ p+1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩)
    exact mem_union_right _ (mem_image.mpr ⟨sᶜ,mem_filter.mpr ⟨mem_univ _,by
      rw [card_compl,Fintype.card_fin]; omega⟩,compl_compl s⟩)
  let a := univ (α := Fin (h+1))
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := a) (n := h/2) (by simp [a]; omega)
  have pos : 0 < #(B ∩ C) := card_pos.mpr ⟨s,mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_image.mpr ⟨sᶜ,mem_filter.mpr
      ⟨mem_univ _,by rw [card_compl,Fintype.card_fin]; omega⟩,compl_compl s⟩⟩⟩
  have r := card_union_add_card_inter B C
  rw [u,card_univ,Fintype.card_finset,Fintype.card_fin,pow_succ] at r
  have t : #C ≤ #B := card_image_le
  change _ < #B
  omega

variable {V : Type} [AddCommGroup V] [Module Bit V] {n d : ℕ}

def evaluate (B : Finset (Finset (Fin n))) (c : ↥B → Bit) (x : Bits n) :=
  ∑ s : ↥B, c s * ∏ i ∈ s.val, x i

theorem triangular (B : Finset (Finset (Fin n))) (c : ↥B → Bit) (h : c ≠ 0) :
    ∃ x, evaluate B c x ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  obtain ⟨s,hs,mi⟩ := exists_min_image (univ.filter fun i => c i ≠ 0) (fun i => #i.val)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  refine ⟨fun i => if i ∈ s.val then 1 else 0,?_⟩
  unfold evaluate
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · rw [prod_eq_one (fun i hi => ite_eq_left hi),mul_one]
    exact (mem_filter.mp hs).2
  intro t _ ne
  by_cases e : c t = 0
  · simp [e]
  have sub : ¬ t.val ⊆ s.val := fun a => ne (Subtype.ext (eq_of_subset_of_card_le a
    (mi t (mem_filter.mpr ⟨mem_univ _,e⟩))))
  obtain ⟨i,hi,hni⟩ := not_subset.mp sub
  rw [prod_eq_zero hi (ite_eq_right hni),mul_zero]

theorem annihilator {J : Type} [Fintype J] (M : V →ₗ[Bit] Bits n)
    (onto : Function.Surjective M) (points : J → Bits n)
    (bill : Fintype.card J < #(smallSets n d)) :
    ∃ f : V → Bit, Degree d f ∧ (∃ x, f x ≠ 0) ∧
      ∀ x j, M x = points j → f x = 0 := by
  let B := smallSets n d
  let E (c : ↥B → Bit) (j : J) := evaluate B c (points j)
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt E (by
    simp [Bit,ZMod.card,B]; exact Nat.pow_lt_pow_right (by decide) bill)
  let c := a-b
  obtain ⟨w,hw⟩ := triangular B c (sub_ne_zero.mpr ne)
  obtain ⟨x,hx⟩ := onto w
  refine ⟨fun x => evaluate B c (M x),?_,⟨x,by simpa only [hx] using hw⟩,?_⟩
  · have step (s : ↥B) : Degree d (fun x => c s * ∏ i ∈ s.val, M x i) := by
      apply degree_scale
      apply raise_degree (system_degree s.val 1 (fun i x => M x i) ?_)
      · rw [mul_one]; exact (mem_filter.mp s.property).2
      intro i _
      rw [degree_step]
      intro v
      rw [degree_base]
      intros
      simp [derivBit]
    unfold evaluate
    generalize (univ : Finset ↥B) = S
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact degree_const ..
    | @insert i S hi ih =>
      simp only [sum_insert hi]
      exact degree_sum _ _ _ (step i) ih
  · intro y j h
    dsimp only
    rw [h]
    simp only [evaluate,c,Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun eq j)

theorem projection [FiniteDimensional Bit V] (e : n ≤ finrank Bit V) :
    ∃ L : V →ₗ[Bit] Bits n, Function.Surjective L := by
  let b := (Module.finBasis Bit V).equivFun
  refine ⟨LinearMap.pi fun i => (LinearMap.proj (Fin.castLE e i)).comp b.toLinearMap,?_⟩
  intro x
  obtain ⟨v,h⟩ := b.surjective (fun j => if h : j.val < n then x ⟨j.val,h⟩ else 0)
  exact ⟨v,funext fun i => by change b v (Fin.castLE e i) = _; simp [h]⟩

-- Raw operand map R has 2p rows. The remaining term may be an
-- arbitrary function of all these values, including a full product DAG.
theorem mc_lower {U : Type} [AddCommGroup U] [Module Bit U]
    [FiniteDimensional Bit U] [FiniteDimensional Bit V] {p l k : ℕ}
    (R : U →ₗ[Bit] Bits (2*p)) (A : U →ₗ[Bit] V) (g : Bits (2*p) → V)
    (π : V →ₗ[Bit] Bits l) (onto : Function.Surjective π)
    (stretch : finrank Bit U < finrank Bit V)
    (cover : ∀ y, weight (π y) ≤ k → ∃ x, A x + g (R x) = y) : k ≤ p := by
  by_contra! below
  let h := finrank Bit R.range
  have hr : h ≤ 2*p := by simpa [Bits,finrank_pi] using R.range.finrank_le
  let W := R.ker.map A
  have dim : h+1 ≤ finrank Bit (V ⧸ W) := by
    have u : finrank Bit W ≤ finrank Bit R.ker := Submodule.finrank_map_le A _
    have v := W.finrank_quotient_add_finrank
    have t := R.finrank_range_add_finrank_ker
    unfold h; omega
  obtain ⟨L,hl⟩ := projection dim
  let M := L.comp W.mkQ
  have van (x : U) (e : R x = 0) : M (A x) = 0 := by
    have a : W.mkQ (A x) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr ⟨x,e,rfl⟩
    simp [M,a]
  let lift := Function.surjInv R.surjective_rangeRestrict
  let pts (i : R.range) := M (A (lift i) + g i.val)
  let : Fintype R.range := Fintype.ofFinite _
  have count : Fintype.card R.range < #(smallSets (h+1) (p+1)) := by
    rw [Module.card_eq_pow_finrank (K := Bit)]
    simpa only [Bit,ZMod.card] using half_ball h p hr
  obtain ⟨f,hf,⟨w,hw⟩,kill⟩ := annihilator M (hl.comp W.mkQ_surjective) pts count
  apply hw
  apply ball_test π onto _ f hf _ w
  intro y hy
  obtain ⟨x,rfl⟩ := cover y (by omega)
  apply kill _ (R.rangeRestrict x)
  have e : R (lift (R.rangeRestrict x)) = R x :=
    congrArg Subtype.val (Function.surjInv_eq R.surjective_rangeRestrict _)
  have z := van (x-lift (R.rangeRestrict x)) (by rw [map_sub,e,sub_self])
  rw [map_sub,map_sub] at z
  unfold pts
  rw [map_add,map_add,sub_eq_zero.mp z]
  rfl

end RhoFloor.Track104
