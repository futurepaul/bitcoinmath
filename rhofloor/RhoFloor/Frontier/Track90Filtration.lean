module

public import RhoFloor.Frontier.Track90Graph

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {X I : Type} {n k : ℕ}

private theorem inside (w : I → Word X) {P : Space X} (h : ∀ i, w i ∈ P) (S : Finset I) :
    ∏ i ∈ S, w i ∈ P ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,pow_zero]; exact one_le.mp le_rfl
  | insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact mul_mem_mul (h i) ih

/-- Retain up to k+1 pure input forms from the ambient operand and
readout space. The other dimensions, including fiber directions,
cost at most k even after adding arbitrary test masks. -/
theorem filtered_span [Fintype X] {R Y H : Space X}
    (hr : R ≤ H) (hy : Y ≤ H) (hd : dim R ≤ 2*k+1) (hh : dim H ≤ dim Y+k) :
    ∃ E : Space X, E ≤ R ⊓ Y ∧ dim E ≤ k+1 ∧
      ∀ M : Space X, dim (R ⊔ M) ≤ k + dim (E ⊔ M) := by
  have he : dim (R ⊔ Y) + dim (R ⊓ Y) = dim R + dim Y := finrank_sup_add_finrank_inf_eq _ _
  have hle : dim (R ⊔ Y) ≤ dim H := finrank_mono (sup_le hr hy)
  obtain ⟨E,_,hE,dE⟩ := extend_masks ⊥ (R ⊓ Y) bot_le
    (show dim (⊥ : Space X) ≤ min (k+1) (dim (R ⊓ Y)) by simp [dim]) (min_le_right ..)
  refine ⟨E,hE,by omega,fun M => ?_⟩
  have hER := hE.trans inf_le_left
  have h := cut_bound (P := R) (Q := E ⊔ M) hER le_sup_left
  rw [← sup_assoc,sup_eq_left.mpr hER] at h
  omega

/-- Fiber-summed graph coefficients outside the filtration vanish.
For an adapted basis take M to be the complementary coordinate span.
Then n minus dim (E ⊔ M) counts the selected late coordinates. -/
theorem graph_filtration (A : PairSpace k →ₗ[B] Word (Cube (n+k)))
    (r : Fin k → Word (Cube (n+k))) (L : Word (Cube (n+k)))
    (Y : Space (Cube (n+k))) (hy : Y ≤ linearInputs (n+k)) (dy : dim Y = n)
    (ha : LinearMap.range A ≤ linearInputs (n+k)) (hr : ∀ i, r i ∈ inputs (n+k))
    (hl : L ∈ linearInputs (n+k)) :
    ∃ E : Space (Cube (n+k)), E ≤ Y ∧ dim E ≤ k+1 ∧
      ∀ d ≤ n, ∀ M : Space (Cube (n+k)), M ≤ Y → k+1+dim (E ⊔ M) < d+n →
        ∀ b ∈ (1 ⊔ M)^(n-d), ∑ x, (graphProduct A r * (L*b)) x = 0 := by
  let R := plus (LinearMap.range A) L
  let H := linearInputs (n+k)
  have hR : R ≤ H := plus_le ha hl
  have dR : dim R ≤ 2*k+1 := by
    refine (dim_plus _ _).trans (Nat.add_le_add_right ?_ _)
    exact A.finrank_range_le.trans (by rw [finrank_pi_fintype]; simp [Cube,Word,mul_comm])
  have dh : dim H ≤ dim Y+k := by rw [dy]; exact (lin_dim _).trans (Fintype.card_fin _).le
  obtain ⟨E,he,de,hf⟩ := filtered_span hR hy dR dh
  refine ⟨E,he.trans inf_le_right,de,?_⟩
  intro d hd M hm hx b hb
  let T := R ⊔ M
  have ht : T ≤ H := sup_le hR (hm.trans hy)
  have hl' : L*b ∈ (1 ⊔ T)^(1+(n-d)) := by
    rw [pow_add,pow_one]
    exact mul_mem_mul (mem_sup_right (mem_sup_left (new_mem _ _)))
      (pow_mono (sup_le_sup_left le_sup_right 1) _ hb)
  have hpair (i j) : operand A i j ∈ 1 ⊔ T :=
    mem_sup_right (mem_sup_left (mem_sup_left (show operand A i j ∈ LinearMap.range A from ⟨_,rfl⟩)))
  rw [graphProduct,Finset.prod_add,sum_mul]
  simp only [Finset.sum_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro S hS
  have hs : S.card ≤ k := (card_le_univ S).trans (Fintype.card_fin _).le
  have hdeg : dim T ≤ k + dim (E ⊔ M) := hf M
  have hp := inside r hr (univ \ S)
  rw [card_sdiff_of_subset (mem_powerset.mp hS),card_univ,Fintype.card_fin] at hp
  have h₁ := inside _ (fun i => hpair i 0) S
  have h₂ := inside _ (fun i => hpair i 1) S
  rw [Finset.prod_mul_distrib]
  simp_rw [mul_right_comm _ (∏ i ∈ univ \ S, r i) (L*b)]
  apply low_sum (d := min (dim T) (S.card+S.card+(1+(n-d))) + (k-S.card)) _
    (by rw [Fintype.card_fin]; omega)
  rw [pow_add]
  apply Submodule.mul_mem_mul _ hp
  have ht' := mul_mem_mul (mul_mem_mul h₁ h₂) hl'
  rw [← pow_add,← pow_add] at ht'
  rcases min_choice (dim T) (S.card+S.card+(1+(n-d))) with h|h <;> rw [h]
  · exact degree_cap T H ht le_rfl _ ht'
  exact pow_mono (sup_le_sup_left ht 1) _ ht'

end RhoFloor.Track90
