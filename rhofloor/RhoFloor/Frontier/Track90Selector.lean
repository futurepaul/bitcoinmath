module

public import RhoFloor.Frontier.Track67Program

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {V : Type} [AddCommGroup V] [Module B V] [FiniteDimensional B V]
  {s q : ℕ}

private theorem impose (f : Fin s → V →ₗ[B] Cube 2)
    (W : Submodule B V) (P : Fin s → Space (Fin 2)) (A : Finset (Fin s))
    (b : ℕ) (h : ∀ i ∈ A, 2 ≤ dim (P i) + b) :
    ∃ Z ≤ W, finrank B W ≤ finrank B Z + A.card * b ∧
      ∀ i ∈ A, ∀ x ∈ Z, f i x ∈ P i := by
  induction A using Finset.induction_on with
  | empty => exact ⟨W,le_rfl,by simp,by simp⟩
  | @insert i A hi ih =>
    obtain ⟨Z,hZ,hd,hf⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    let g := (P i).mkQ.comp (f i)
    have he : finrank B (LinearMap.range g) ≤ b := by
      apply (finrank_le _).trans
      have ht := (P i).finrank_quotient_add_finrank
      rw [finrank_pi,Fintype.card_fin] at ht
      have hb := h i (mem_insert_self ..)
      unfold dim at hb
      omega
    refine ⟨Z ⊓ LinearMap.ker g,le_trans inf_le_left hZ,?_,?_⟩
    · have heq := g.finrank_range_add_finrank_ker
      have hs := finrank_sup_add_finrank_inf_eq Z (LinearMap.ker g)
      have hm := finrank_le (Z ⊔ LinearMap.ker g)
      rw [card_insert_of_notMem hi,add_mul,one_mul]
      omega
    intro j hj x hx
    rcases mem_insert.mp hj with rfl|hj
    · exact (Submodule.Quotient.mk_eq_zero _).mp hx.2
    exact hf _ hj _ hx.1

private theorem grow (W : Submodule B V) (x : V) (hx : x ∉ W) :
    finrank B ↥(W ⊔ B ∙ x) = finrank B W + 1 := by
  have hn : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  have h := finrank_sup_add_finrank_inf_eq W (B ∙ x)
  rw [finrank_span_singleton hn] at h
  have : W < (W ⊔ B ∙ x : Submodule B V) := lt_of_le_not_ge le_sup_left
    (fun hh => hx (hh (mem_sup_right (mem_span_singleton_self _))))
  have := finrank_lt_finrank_of_lt this
  omega

def threshold (q : ℕ) := (q-1)*2^q + 1

/-- The dimension can exceed the number of pairs. Untouched means that
the entire chosen subspace maps to zero on that pair. -/
theorem selector_stage (f : Fin s → V →ₗ[B] Cube 2)
    (hs : s ≤ finrank B V) (hq : threshold q ≤ s) (i : ℕ) (hi : i ≤ q) :
    ∃ W : Submodule B V, finrank B W = i ∧ (∀ j, dim (W.map (f j)) ≤ 1) ∧
      ∃ A : Finset (Fin s), (q-1)*2^(q-i)+1 ≤ A.card+i ∧
        ∀ j ∈ A, W.map (f j) = ⊥ := by
  classical
  induction i with
  | zero =>
    exact ⟨⊥,by simp,by intro j; rw [Submodule.map_bot]; simp [dim],univ,by simpa [threshold] using hq,by simp⟩
  | succ i ih =>
    obtain ⟨W,hW,hline,A,hA,hzero⟩ := ih (by omega)
    let U := univ.filter fun j => W.map (f j) = ⊥
    have hAU : A ⊆ U := fun j hj => mem_filter.mpr ⟨mem_univ _,hzero _ hj⟩
    have bound := card_le_card hAU
    let r := (U.card-i-1)/2
    obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (show r ≤ U.card by unfold r; omega)
    obtain ⟨Y,_,hy,hY⟩ := impose f ⊤ (fun j => W.map (f j)) (univ \ U) 1 (by
      intro j hj
      have hn : W.map (f j) ≠ ⊥ := fun e => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
      have : dim (W.map (f j)) ≠ 0 := fun e => hn (finrank_eq_zero.mp e)
      omega)
    obtain ⟨Z,hZY,hz,hZ⟩ := impose f Y (fun _ => ⊥) C 2 (by simp)
    have he : (q-1)*2^(q-i) = (q-1)*2^(q-(i+1))*2 := by
      rw [show q-i = q-(i+1)+1 by omega,pow_succ,← mul_assoc]
    have hn := Nat.mul_le_mul_left (q-1) (show 1 ≤ 2^(q-(i+1)) from Nat.one_le_pow _ _ (by decide))
    have hiu : i+1 ≤ U.card := by omega
    have hus : U.card ≤ s := by simpa using card_le_univ U
    have big : i < finrank B Z := by
      rw [finrank_top,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hy
      unfold r at hc
      have := Nat.div_mul_le_self (U.card-i-1) 2
      omega
    obtain ⟨x,hx,hxW⟩ := Set.not_subset.mp (show ¬(Z : Set V) ⊆ W from
      fun h => big.not_ge ((finrank_mono (show Z ≤ W from h)).trans hW.le))
    refine ⟨W ⊔ B ∙ x, (grow W x hxW).trans (by rw [hW]), ?_, C, ?_, ?_⟩
    · intro j
      rw [Submodule.map_sup,map_span,Set.image_singleton]
      by_cases hj : j ∈ U
      · rw [(mem_filter.mp hj).2,bot_sup_eq]
        by_cases he : f j x = 0
        · rw [he,span_zero_singleton]; simp [dim]
        exact (finrank_span_singleton he).le
      have hle := (span_singleton_le_iff_mem _ _).mpr
        (hY j (mem_sdiff.mpr ⟨mem_univ _,hj⟩) x (hZY hx))
      rw [sup_eq_left.mpr hle]
      exact hline j
    · unfold r at hc
      omega
    · intro j hj
      have e : f j x = 0 := hZ _ hj x hx
      rw [Submodule.map_sup,map_span,Set.image_singleton,(mem_filter.mp (hC hj)).2,e]
      simp

theorem paired_selector (f : Fin s → V →ₗ[B] Cube 2)
    (hs : s ≤ finrank B V) (hq : threshold q ≤ s) :
    ∃ W : Submodule B V, finrank B W = q ∧ ∀ j, dim (W.map (f j)) ≤ 1 := by
  obtain ⟨W,hW,h,_⟩ := selector_stage f hs hq q le_rfl
  exact ⟨W,hW,h⟩

theorem selector_thresholds :
    threshold 1 = 1 ∧ threshold 2 = 5 ∧ threshold 3 = 17 ∧ threshold 4 = 49 := by decide

end RhoFloor.Track90
