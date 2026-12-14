module

public import QuotientDimDeg5Koszul.ZeroCutAndFactorization

/-!
# Quotient-Dimension `degQuotDim 3 ≤ t₄` Unstructured Deg-4 Collapse & Rim Wall 36A

Front A (Sections 1.3–1.4):
1. Core quotient-dimension collapse engine (`quotient_dim_deg4_collapse_to_deg3_subspace`) with
   `d_diff` rank-nullity cancellation, yielding `2 d₂ + 4 t₄² + 8 t₄` (`track36_quotient_dim_deg4_mm`),
   quad-shifted `d₂ + 4 t₄² + 8 t₄` (`track36_quotient_dim_deg4_quad_shifted_mm`), and linear-scale
   extraction (`track36_quotient_dim_deg4_linear_scale`).
2. Rim Wall 36A: exact Hamming weight (`cubicDiffWall_wt_exact`) and individual hyperplane
   resistance (`wall36A_quotient_dim_2cut_cubic_diff`) of `cubicDiffWall r`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QuotientDimDeg5Koszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

section FrontAQuotientDimCollapse

/-! ### 1.3 Quotient-Dimension `degQuotDim 3 ≤ t₄` Unstructured Deg-4 Collapse Engine & `MM_n` Headlines -/

lemma isDeg3OrUnstructured22ProgramOn_top {N m : ℕ} {P : MCProgram N m}
    (h22 : IsDeg3OrUnstructured22Program P) : IsDeg3OrUnstructured22ProgramOn P ⊤ := by
  intro g hg
  obtain ⟨L₁, L₂, hgate, hbranch⟩ := h22 g hg
  refine ⟨L₁, L₂, fun x => hgate x.1, ?_⟩
  rcases hbranch with ⟨hw3, hu3, hv3⟩ | ⟨hu2, hv2⟩
  · exact Or.inl ⟨isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hw3,
      isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hu3,
      isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hv3⟩
  · exact Or.inr ⟨isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hu2,
      isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hv2⟩

private lemma sum_symm_alt_zmod2 {ι : Type*} [LinearOrder ι] (J : Finset ι)
    (W : ι → ι → ZMod 2)
    (hW_self : ∀ a ∈ J, W a a = 0)
    (hW_comm : ∀ a ∈ J, ∀ b ∈ J, W a b = W b a)
    (M : ι → ι → ZMod 2) (hsymm : ∀ a ∈ J, ∀ b ∈ J, M a b = M b a) :
    ∑ a ∈ J, ∑ b ∈ J, M a b * W a b = 0 := by
  have hsplit : (∑ a ∈ J, ∑ b ∈ J, M a b * W a b) =
      (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * W a b) +
      (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * W a b) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha => ?_
    have hdecomp : J = insert a (J.filter (fun b => a < b) ∪ J.filter (fun b => b < a)) := by
      ext b; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hb; rcases lt_trichotomy a b with h | rfl | h
        · exact Or.inr (Or.inl ⟨hb, h⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hb, h⟩)
      · rintro (rfl | ⟨hb, _⟩ | ⟨hb, _⟩) <;> assumption
    have hdisj : Disjoint (J.filter (fun b => a < b)) (J.filter (fun b => b < a)) := by
      rw [Finset.disjoint_left]; intro b h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_insert (by simp), hW_self a ha, mul_zero, zero_add, Finset.sum_union hdisj]
  rw [hsplit]
  have hswap : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * W a b) =
      (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * W a b) := by
    have hL : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * W a b) =
        ∑ p ∈ (J ×ˢ J).filter (fun p => p.2 < p.1), M p.1 p.2 * W p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    have hR : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * W a b) =
        ∑ p ∈ (J ×ˢ J).filter (fun p => p.1 < p.2), M p.1 p.2 * W p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
      dsimp only; rw [hsymm p.1 hp.1.1 p.2 hp.1.2, hW_comm p.1 hp.1.1 p.2 hp.1.2]
  rw [hswap, zmod2_add_self]

private lemma fold_wedge_sum_to_upper_tri {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {ι : Type*} [LinearOrder ι] (J : Finset ι) (eJ : Fin J.card ≃ J)
    (B : ι → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (M : ι → ι → ZMod 2) :
    ∃ γ : Fin J.card → Fin J.card → ZMod 2,
      ∀ v₁ v₂ v₃ v₄ : E,
        ∑ a ∈ J, ∑ b ∈ J, M a b * wedge22EvalBilin (B a) (B b) v₁ v₂ v₃ v₄ =
          ∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => i < j),
            γ i j * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄ := by
  let γ : Fin J.card → Fin J.card → ZMod 2 := fun i j => M (eJ i).1 (eJ j).1 + M (eJ j).1 (eJ i).1
  refine ⟨γ, fun v₁ v₂ v₃ v₄ => ?_⟩
  have h1 : (∑ a ∈ J, ∑ b ∈ J, M a b * wedge22EvalBilin (B a) (B b) v₁ v₂ v₃ v₄) =
      ∑ i : Fin J.card, ∑ j : Fin J.card,
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄ := by
    rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
  rw [h1]
  have hsplit : (∑ i : Fin J.card, ∑ j : Fin J.card,
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) =
      (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => i < j),
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) +
      (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => j < i),
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    have hdecomp : (Finset.univ : Finset (Fin J.card)) =
        insert i ((Finset.univ.filter fun j => i < j) ∪ (Finset.univ.filter fun j => j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin J.card => i < j)
        (Finset.univ.filter fun j : Fin J.card => j < i) := by
      rw [Finset.disjoint_left]; intro j h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_insert (by simp), wedge22EvalBilin_self, mul_zero, zero_add, Finset.sum_union hdisj]
  rw [hsplit]
  have hswap : (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => j < i),
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) =
      (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => i < j),
        M (eJ j).1 (eJ i).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) := by
    have hL : (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => j < i),
          M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) =
        ∑ p ∈ (Finset.univ : Finset (Fin J.card × Fin J.card)).filter (fun p => p.2 < p.1),
          M (eJ p.1).1 (eJ p.2).1 * wedge22EvalBilin (B (eJ p.1).1) (B (eJ p.2).1) v₁ v₂ v₃ v₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    have hR : (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => i < j),
          M (eJ j).1 (eJ i).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) =
        ∑ p ∈ (Finset.univ : Finset (Fin J.card × Fin J.card)).filter (fun p => p.1 < p.2),
          M (eJ p.2).1 (eJ p.1).1 * wedge22EvalBilin (B (eJ p.1).1) (B (eJ p.2).1) v₁ v₂ v₃ v₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; exact ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq, rfl⟩
    · intro p _; dsimp only; rw [wedge22EvalBilin_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [γ]; ring

lemma build_deg3_program_from_elim_on {N m : ℕ} (P : MCProgram N m)
    (V₀ Vstar W₂ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hVstar_le : Vstar ≤ V₀) (hW₂_le : W₂ ≤ Vstar)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (hgate : ∀ (g : ℕ) (hg : g < m) (x : V₀),
      P.wireZ2 ⟨N + g, by omega⟩ x.1 =
        (boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))
    (hdeg3_ops : ∀ (g : ℕ) (hg : g < m),
      IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
      IsDegLe 3 (fun z : Vstar => boolToZ2 (L₁ g hg).const +
        ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) ∧
      IsDegLe 3 (fun z : Vstar => boolToZ2 (L₂ g hg).const +
        ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1))
    (hchron_elim : ∀ (idx : ℕ), idx ≤ N + m →
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), β j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1)) ∧
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P.wireZ2 j x.1) :
    ∃ P' : MCProgram N m,
      (∀ i : Fin (N + m), IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1) →
        ∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∧
      (∀ i : Fin (N + m), ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1) →
        ∀ x : W₂, P'.wireZ2 i x.1 = 0) ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  have hgate_elim : ∀ (g : ℕ) (hg : g < m),
      ∃ (gate' : MCGate N g),
        (IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
          (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨j.1, by omega⟩ z.1)) ∧
          (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨j.1, by omega⟩ z.1)) ∧
          (∀ x : W₂, uOp g hg x.1 = boolToZ2 gate'.lhs.const +
            ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
          (∀ x : W₂, vOp g hg x.1 = boolToZ2 gate'.rhs.const +
            ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        (¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
          gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := by
    intro g hg
    by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1)
    · have ⟨hu3, hv3⟩ := hdeg3_ops g hg h3
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun z : Vstar =>
            boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) →
          ∃ L' : MCAffine (N + g),
            (∀ j : Fin (N + g), L'.mask j = true → IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨j.1, by omega⟩ z.1)) ∧
            ∀ x : W₂,
              boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := by
        intro L hL3
        let αL : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x : Fin N → ZMod 2,
            boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
              boolToZ2 L.const + ∑ j : Fin (N + m), αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩) (fun j hj => by simp [αL, (Finset.mem_filter.mp hj).2])
        obtain ⟨c', β', hβ_supp, hβ_eq⟩ := hchron_elim (N + g) (by omega) (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by dsimp only [αL]; simp [hge]))
          (by rw [show (fun z : Vstar => boolToZ2 L.const + ∑ j : Fin (N + m), αL j * P.wireZ2 j z.1) =
              fun z : Vstar => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 from funext fun z => (hL_eq z.1).symm]; exact hL3)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩,
          fun j hj => (hβ_supp ⟨j.1, by omega⟩ (fun h0 => by simp [h0, z2ToBool] at hj)).2, fun x => ?_⟩
        rw [hL_eq x.1, hβ_eq x, boolToZ2_z2ToBool]; congr 1
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [show β' j = 0 by by_contra hne; exact hj (hβ_supp j hne).1, zero_mul]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩) (fun _ _ => by simp [boolToZ2_z2ToBool])
      obtain ⟨L₁', hL₁'_mask, hL₁'_eq⟩ := elimAff (L₁ g hg) hu3
      obtain ⟨L₂', hL₂'_mask, hL₂'_eq⟩ := elimAff (L₂ g hg) hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨hL₁'_mask, hL₂'_mask, hL₁'_eq, hL₂'_eq⟩, fun hnot => absurd h3 hnot⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h3' => absurd h3' h3, fun _ => rfl⟩
  choose gates' hgates'_good hgates'_bad using hgate_elim
  let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : W₂),
      (IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨idx, hidx⟩ z.1) → P'.wireZ2 ⟨idx, hidx⟩ x.1 = P.wireZ2 ⟨idx, hidx⟩ x.1) ∧
      (¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨idx, hidx⟩ z.1) → P'.wireZ2 ⟨idx, hidx⟩ x.1 = 0) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx x
        by_cases hin : idx < N
        · have h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨idx, hidx⟩ z.1) := by
            have hlin : (fun z : Vstar => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                fun z : Vstar => (coordLin ⟨idx, hin⟩).comp Vstar.subtype z :=
              funext fun y => mcProgram_input_wire_eq P ⟨idx, hin⟩ y.1
            rw [hlin]; exact isDegLe_linear 3 (by omega) _
          exact ⟨fun _ => by rw [mcProgram_input_wire_eq P' ⟨idx, hin⟩ x.1, mcProgram_input_wire_eq P ⟨idx, hin⟩ x.1],
            fun hnot => absurd h3 hnot⟩
        · let g : ℕ := idx - N
          have hg : g < m := by omega
          have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
          rw [hidx_eq]
          constructor
          · intro h3
            have ⟨hml, hmr, hul, hur⟩ := hgates'_good g hg h3
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgate g hg ⟨x.1, hVstar_le (hW₂_le x.2)⟩]
            congr 1
            · change _ = uOp g hg x.1; rw [hul x]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).lhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (hml j hm)]
            · change _ = vOp g hg x.1; rw [hur x]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).rhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (hmr j hm)]
          · intro hnot
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgates'_bad g hg hnot]; simp [boolToZ2]
  refine ⟨P', fun i h3 x => (hP'_wires i.1 i.isLt x).1 h3,
    fun i hnot x => (hP'_wires i.1 i.isLt x).2 hnot, ?_, ?_⟩
  · intro i
    by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1)
    · have hfn : (fun x : W₂ => P'.wireZ2 i x.1) = fun x : W₂ => P.wireZ2 i (⟨x.1, hW₂_le x.2⟩ : Vstar).1 :=
        funext fun x => (hP'_wires i.1 i.isLt x).1 h3
      rw [hfn]; exact isDegLe_comp_add (fun x : W₂ => (⟨x.1, hW₂_le x.2⟩ : Vstar)) (fun _ _ => rfl) h3
    · have hfn : (fun x : W₂ => P'.wireZ2 i x.1) = fun _ : W₂ => 0 :=
        funext fun x => (hP'_wires i.1 i.isLt x).2 h3
      rw [hfn]; exact isDegLe_const 3 0
  · intro c₀ α h3V
    obtain ⟨c', β, hβ_supp, hβ_eq⟩ := hchron_elim (N + m) (le_refl _) c₀ α (fun j _ => j.isLt) h3V
    refine ⟨c', β, fun x => ?_⟩
    rw [hβ_eq x]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hβ0 : β j = 0
    · rw [hβ0, zero_mul, zero_mul]
    · rw [(hP'_wires j.1 j.isLt x).1 (hβ_supp j hβ0).2]

/-- Modular algebraic expansion of `u · v + ∑ p, c p * opB(2p) * opB(2p+1)` when `u, v, opB` are
expressed in basis `{opB a | a ∈ J}` plus linear tails `ℓL, ℓR, LtailB` and the combined quadratic
cross-term matrix `Mtot` is symmetric! Used ONCE for BOTH `Vsub` (modulo `IsDegLe 2`) AND `W₂`! -/
private lemma heavy_delta_algebraic_identity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {k : ℕ} (J : Finset (Fin (2 * k)))
    (opB : Fin (2 * k) → E → ZMod 2)
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (LtailB : Fin (2 * k) → E → ZMod 2) (ctailB : Fin (2 * k) → ZMod 2)
    (hopB : ∀ κ z, opB κ z = LtailB κ z + ctailB κ + ∑ a ∈ J, lamB κ a * opB a z)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (u v : E → ZMod 2) (cP : Fin k → ZMod 2)
    (lamL lamR : Fin (2 * k) → ZMod 2)
    (ℓL ℓR : E → ZMod 2) (cL cR : ZMod 2)
    (hu : ∀ z, u z = ℓL z + cL + ∑ a ∈ J, lamL a * opB a z)
    (hv : ∀ z, v z = ℓR z + cR + ∑ a ∈ J, lamR a * opB a z)
    (hM_symm : ∀ a ∈ J, ∀ b ∈ J,
      lamL a * lamR b + ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b =
      lamL b * lamR a + ∑ p : Fin k, cP p * lamB (leftIdx p) b * lamB (rightIdx p) a)
    (z : E) :
    (u z * v z + ∑ p : Fin k, cP p * (opB (leftIdx p) z * opB (rightIdx p) z)) =
      (ℓL z + cL) * (ℓR z + cR) +
      (∑ p : Fin k, cP p * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) * (LtailB (rightIdx p) z + ctailB (rightIdx p)))) +
      (∑ a ∈ J,
        (lamL a * ℓR z + lamR a * ℓL z +
          (∑ p : Fin k, cP p * lamB (leftIdx p) a * LtailB (rightIdx p) z) +
          (∑ p : Fin k, cP p * lamB (rightIdx p) a * LtailB (leftIdx p) z)) * opB a z) +
      (∑ a ∈ J,
        ((lamL a * lamR a + ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) a) +
          lamL a * cR + cL * lamR a +
          (∑ p : Fin k, cP p * lamB (leftIdx p) a * ctailB (rightIdx p)) +
          (∑ p : Fin k, cP p * ctailB (leftIdx p) * lamB (rightIdx p) a)) * opB a z) := by
  let Mtot : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    lamL a * lamR b + ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b
  rw [hu z, hv z]
  have hB_exp : ∀ p : Fin k,
      cP p * (opB (leftIdx p) z * opB (rightIdx p) z) =
        cP p * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) * (LtailB (rightIdx p) z + ctailB (rightIdx p))) +
        (∑ a ∈ J, cP p * lamB (leftIdx p) a * LtailB (rightIdx p) z * opB a z) +
        (∑ a ∈ J, cP p * lamB (leftIdx p) a * ctailB (rightIdx p) * opB a z) +
        (∑ a ∈ J, cP p * lamB (rightIdx p) a * LtailB (leftIdx p) z * opB a z) +
        (∑ a ∈ J, cP p * ctailB (leftIdx p) * lamB (rightIdx p) a * opB a z) +
        (∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z)) := fun p => by
    rw [hopB (leftIdx p) z, hopB (rightIdx p) z]
    set aL := LtailB (leftIdx p) z; set kL := ctailB (leftIdx p); set aR := LtailB (rightIdx p) z; set kR := ctailB (rightIdx p)
    set sL := ∑ a ∈ J, lamB (leftIdx p) a * opB a z; set sR := ∑ b ∈ J, lamB (rightIdx p) b * opB b z
    rw [show cP p * ((aL + kL + sL) * (aR + kR + sR)) = cP p * ((aL + kL) * (aR + kR)) + (cP p * aR) * sL +
      (cP p * kR) * sL + (cP p * aL) * sR + (cP p * kL) * sR + cP p * (sL * sR) by ring]
    rw [show (cP p * aR) * sL = ∑ a ∈ J, cP p * lamB (leftIdx p) a * aR * opB a z by dsimp only [sL]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show (cP p * kR) * sL = ∑ a ∈ J, cP p * lamB (leftIdx p) a * kR * opB a z by dsimp only [sL]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show (cP p * aL) * sR = ∑ a ∈ J, cP p * lamB (rightIdx p) a * aL * opB a z by dsimp only [sR]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show (cP p * kL) * sR = ∑ a ∈ J, cP p * kL * lamB (rightIdx p) a * opB a z by dsimp only [sR]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show cP p * (sL * sR) = ∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z) by
        dsimp only [sL, sR]; rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  have hg_exp : (ℓL z + cL + ∑ a ∈ J, lamL a * opB a z) * (ℓR z + cR + ∑ b ∈ J, lamR b * opB b z) =
      (ℓL z + cL) * (ℓR z + cR) + (∑ a ∈ J, lamL a * ℓR z * opB a z) + (∑ a ∈ J, lamL a * cR * opB a z) +
      (∑ a ∈ J, lamR a * ℓL z * opB a z) + (∑ a ∈ J, cL * lamR a * opB a z) +
      (∑ a ∈ J, ∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z)) := by
    set sL := ∑ a ∈ J, lamL a * opB a z; set sR := ∑ b ∈ J, lamR b * opB b z
    rw [show (ℓL z + cL + sL) * (ℓR z + cR + sR) = (ℓL z + cL) * (ℓR z + cR) + ℓR z * sL + cR * sL + ℓL z * sR + cL * sR + sL * sR by ring]
    rw [show ℓR z * sL = ∑ a ∈ J, lamL a * ℓR z * opB a z by dsimp only [sL]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show cR * sL = ∑ a ∈ J, lamL a * cR * opB a z by dsimp only [sL]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show ℓL z * sR = ∑ a ∈ J, lamR a * ℓL z * opB a z by dsimp only [sR]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show cL * sR = ∑ a ∈ J, cL * lamR a * opB a z by dsimp only [sR]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show sL * sR = ∑ a ∈ J, ∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z) by
        dsimp only [sL, sR]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [hg_exp]; simp_rw [hB_exp, Finset.sum_add_distrib]
  have hQ_tot : (∑ a ∈ J, ∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z)) +
        (∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z)) =
      ∑ a ∈ J, Mtot a a * opB a z := by
    have hswap : (∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z)) =
        ∑ a ∈ J, ∑ b ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b) * (opB a z * opB b z) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    rw [hswap, ← Finset.sum_add_distrib]
    rw [show (∑ a ∈ J, (∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z) +
          ∑ b ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b) * (opB a z * opB b z))) =
        ∑ a ∈ J, ∑ b ∈ J, Mtot a b * (opB a z * opB b z) from Finset.sum_congr rfl fun _ _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [Mtot]; ring]
    exact sum_symm_quad_zmod2 J Mtot hM_symm (fun a => opB a z)
  have hswap1 : ∀ (f : Fin k → Fin (2 * k) → ZMod 2), (∑ p : Fin k, ∑ a ∈ J, f p a * opB a z) = ∑ a ∈ J, (∑ p : Fin k, f p a) * opB a z :=
    fun _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  rw [hswap1 (fun p a => cP p * lamB (leftIdx p) a * LtailB (rightIdx p) z),
    hswap1 (fun p a => cP p * lamB (rightIdx p) a * LtailB (leftIdx p) z),
    hswap1 (fun p a => cP p * lamB (leftIdx p) a * ctailB (rightIdx p)),
    hswap1 (fun p a => cP p * ctailB (leftIdx p) * lamB (rightIdx p) a)]
  set T1 := (ℓL z + cL) * (ℓR z + cR)
  set T2 := ∑ p : Fin k, cP p * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) * (LtailB (rightIdx p) z + ctailB (rightIdx p)))
  set A1 := ∑ a ∈ J, lamL a * ℓR z * opB a z; set A2 := ∑ a ∈ J, lamR a * ℓL z * opB a z
  set A3 := ∑ a ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * LtailB (rightIdx p) z) * opB a z
  set A4 := ∑ a ∈ J, (∑ p : Fin k, cP p * lamB (rightIdx p) a * LtailB (leftIdx p) z) * opB a z
  set B1 := ∑ a ∈ J, lamL a * cR * opB a z; set B2 := ∑ a ∈ J, cL * lamR a * opB a z
  set B3 := ∑ a ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * ctailB (rightIdx p)) * opB a z
  set B4 := ∑ a ∈ J, (∑ p : Fin k, cP p * ctailB (leftIdx p) * lamB (rightIdx p) a) * opB a z
  set Q1 := ∑ a ∈ J, ∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z)
  set Q2 := ∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z)
  calc (T1 + A1 + B1 + A2 + B2 + Q1) + (T2 + A3 + B3 + A4 + B4 + Q2)
      = T1 + T2 + (A1 + A2 + A3 + A4) + ((Q1 + Q2) + B1 + B2 + B3 + B4) := by ring
    _ = T1 + T2 + (A1 + A2 + A3 + A4) + ((∑ a ∈ J, Mtot a a * opB a z) + B1 + B2 + B3 + B4) := by rw [hQ_tot]
    _ = _ := by
        congr 1
        · congr 1; simp only [A1, A2, A3, A4, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        · simp only [B1, B2, B3, B4, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [Mtot]; ring

private lemma basis_deg4_sum_collapse_on_W1 {N k : ℕ}
    (V₀ Vstar W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (_hVstar_le : Vstar ≤ V₀)
    (opB : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * k) → Alt2FormOn V₀)
    (hBop : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * k))) (eJ : Fin J.card ≃ J)
    (hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)))
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict (Vstar.comap V₀.subtype)).bilin =
      ∑ a ∈ J, lamB κ a • ((Bop a).restrict (Vstar.comap V₀.subtype)).bilin)
    (ctailB : Fin (2 * k) → ZMod 2)
    (hopB_W₁ : ∀ κ (x : W₁), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (γ : Fin k → ZMod 2)
    (hdeg3 : IsDegLe 3 (fun z : Vstar =>
      ∑ p : Fin k, (γ p * opB (leftIdx p) z.1) * opB (rightIdx p) z.1)) :
    ∃ (c_bad : ZMod 2) (eta : Fin (2 * k) → ZMod 2),
      (∀ a ∈ J, eta a ≠ 0 →
        ∃ p : Fin k, γ p ≠ 0 ∧ (lamB (leftIdx p) a ≠ 0 ∨ lamB (rightIdx p) a ≠ 0)) ∧
      ∀ x : W₁,
        (∑ p : Fin k, γ p * (opB (leftIdx p) x.1 * opB (rightIdx p) x.1)) =
          c_bad + ∑ a ∈ J, eta a * opB a x.1 := by
  let Vsub : Submodule (ZMod 2) V₀ := Vstar.comap V₀.subtype
  let ωJ : Fin J.card → Alt2FormOn Vsub := fun idx => (Bop (eJ idx).1).restrict Vsub
  have hdeg3_sub : IsDegLe 3 (fun z : Vsub =>
      ∑ p : Fin k, (γ p * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1) :=
    isDegLe_comp_add (fun z : Vsub => (⟨z.1.1, z.2⟩ : Vstar)) (fun _ _ => rfl) hdeg3
  have h4syz : ∀ v₁ v₂ v₃ v₄ : Vsub,
      ∑ p : Fin k, γ p *
        wedge22EvalBilin ((Bop (leftIdx p)).restrict Vsub).bilin
          ((Bop (rightIdx p)).restrict Vsub).bilin v₁ v₂ v₃ v₄ = 0 := by
    have hbr := (sum_quad_mul_isDegLe3_iff_syzygy
      (q := fun p (z : Vsub) => γ p * opB (leftIdx p) z.1.1)
      (r := fun p (z : Vsub) => opB (rightIdx p) z.1.1)
      (fun p => isDegLe_smul (γ p) (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (leftIdx p))))
      (fun p => isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (rightIdx p)))
      (Bq := fun p => γ p • ((Bop (leftIdx p)).restrict Vsub).bilin)
      (Br := fun p => ((Bop (rightIdx p)).restrict Vsub).bilin)
      (fun p x y => by change γ p * (Bop (leftIdx p)).bilin x.1 y.1 = _; rw [hBop, polarForm_smul_fn]; rfl)
      (fun p x y => by change (Bop (rightIdx p)).bilin x.1 y.1 = _; rw [hBop]; rfl)).mp hdeg3_sub
    intro v₁ v₂ v₃ v₄; rw [← hbr v₁ v₂ v₃ v₄]
    exact Finset.sum_congr rfl fun p _ => (wedge22EvalBilin_smul_left _ _ _ _ _ _ _).symm
  let M : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    ∑ p : Fin k, γ p * lamB (leftIdx p) a * lamB (rightIdx p) b
  have hM_symm : ∀ a ∈ J, ∀ b ∈ J, M a b = M b a := by
    let Mmat : Matrix (Fin J.card) (Fin J.card) (ZMod 2) := fun i₁ i₂ => M (eJ i₁).1 (eJ i₂).1
    have hM_sum : ∀ v₁ v₂ v₃ v₄ : Vsub,
        ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
          Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄ = 0 := by
      intro v₁ v₂ v₃ v₄; rw [← h4syz v₁ v₂ v₃ v₄]
      calc ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
              Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄
          = ∑ a ∈ J, ∑ b ∈ J, M a b * wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
            rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
            exact Finset.sum_congr rfl fun i₁ _ => by rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
        _ = ∑ p : Fin k, γ p * (∑ a ∈ J, ∑ b ∈ J, lamB (leftIdx p) a * lamB (rightIdx p) b *
              wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) := by
            simp only [M, Finset.sum_mul]
            calc _ = ∑ a ∈ J, ∑ p : Fin k, ∑ b ∈ J,
                    γ p * lamB (leftIdx p) a * lamB (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J,
                    γ p * lamB (leftIdx p) a * lamB (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun p _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := Finset.sum_congr rfl fun p _ => by
            congr 1; rw [hlamB_eq (leftIdx p), hlamB_eq (rightIdx p), wedge22EvalBilin_sum_left]
            refine Finset.sum_congr rfl fun a _ => by
              rw [wedge22EvalBilin_sum_right]; exact Finset.sum_congr rfl fun b _ => by
                rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
    have hsym := exterior_wedge_pair_symmetric_of_sum_zero ωJ hωJ_rk Mmat hM_sum
    intro a ha b hb; simpa [Mmat] using hsym (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩)
  let c_bad : ZMod 2 := ∑ p : Fin k, γ p * ctailB (leftIdx p) * ctailB (rightIdx p)
  let eta : Fin (2 * k) → ZMod 2 := fun a =>
    M a a + (∑ p : Fin k, γ p * lamB (leftIdx p) a * ctailB (rightIdx p)) +
    (∑ p : Fin k, γ p * ctailB (leftIdx p) * lamB (rightIdx p) a)
  refine ⟨c_bad, eta, ?_, ?_⟩
  · intro a _ heta_ne; by_contra hall; push Not at hall; apply heta_ne; dsimp only [eta, M]
    have h1 : ∀ p : Fin k, γ p * lamB (leftIdx p) a * lamB (rightIdx p) a = 0 := fun p => by
      by_cases hγ : γ p = 0; · rw [hγ, zero_mul, zero_mul]
      · rw [(hall p hγ).1, mul_zero, zero_mul]
    have h2 : ∀ p : Fin k, γ p * lamB (leftIdx p) a * ctailB (rightIdx p) = 0 := fun p => by
      by_cases hγ : γ p = 0; · rw [hγ, zero_mul, zero_mul]
      · rw [(hall p hγ).1, mul_zero, zero_mul]
    have h3 : ∀ p : Fin k, γ p * ctailB (leftIdx p) * lamB (rightIdx p) a = 0 := fun p => by
      by_cases hγ : γ p = 0; · rw [hγ, zero_mul, zero_mul]
      · rw [(hall p hγ).2, mul_zero]
    simp [h1, h2, h3]
  · intro x
    have hid := heavy_delta_algebraic_identity J (fun κ (y : W₁) => opB κ y.1) lamB
      (fun _ _ => 0) ctailB (fun κ y => by simpa using hopB_W₁ κ y) leftIdx rightIdx
      (fun _ => 0) (fun _ => 0) γ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0
      (fun _ => by simp) (fun _ => by simp)
      (fun a ha b hb => by simpa [M] using hM_symm a ha b hb) x
    simp only [zero_mul, zero_add, add_zero, mul_zero, Finset.sum_const_zero] at hid
    rw [hid]; congr 1
    exact Finset.sum_congr rfl fun p _ => by ring

/-- Part A of `heavy_gate_factor_on_Vsub`: applies Exterior Factorization Rigidity (`4s + 6`)
to express `αg, βg` in the earlier basis `{Bop a | a ∈ J, gateOfB a < g_idx}`. -/
private lemma heavy_gate_factor_coeffs_on_Vsub {N k : ℕ}
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) (Vsub : Submodule (ZMod 2) V₀)
    (g_idx : ℕ) (gateOfB : Fin (2 * k) → ℕ)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * k)}, κ₁ ≤ κ₂ → gateOfB κ₁ ≤ gateOfB κ₂)
    (opB : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * k) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * k))) (eJ : Fin J.card ≃ J)
    (hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)))
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict Vsub).bilin = ∑ a ∈ J, lamB κ a • ((Bop a).restrict Vsub).bilin)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (hgl : ∀ p, gateOfB (leftIdx p) = gateOfB (rightIdx p))
    (cP : Fin k → ZMod 2)
    (hcP_lt : ∀ p, cP p ≠ 0 → gateOfB (leftIdx p) < g_idx)
    (u v : (Fin N → ZMod 2) → ZMod 2)
    (hu2 : IsDegLe 2 (fun x : V₀ => u x.1)) (hv2 : IsDegLe 2 (fun x : V₀ => v x.1))
    (hnot3 : ¬ IsDegLe 3 (fun z : Vsub => u z.1.1 * v z.1.1))
    (hδ3 : IsDegLe 3 (fun z : Vsub => u z.1.1 * v z.1.1 +
      ∑ p : Fin k, (cP p * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1)) :
    ∃ (αg βg : Alt2FormOn Vsub) (lamL lamR : Fin (2 * k) → ZMod 2),
      (∀ x y : Vsub, αg.bilin x y = polarForm (fun z : Vsub => u z.1.1) x y) ∧
      (∀ x y : Vsub, βg.bilin x y = polarForm (fun z : Vsub => v z.1.1) x y) ∧
      (∃ v₁ v₂ v₃ v₄ : Vsub, wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ ≠ 0) ∧
      (∀ v₁ v₂ v₃ v₄ : Vsub, wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ =
        ∑ a ∈ J, ∑ b ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b) *
          wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) ∧
      (∀ a, lamL a ≠ 0 → a ∈ J ∧ gateOfB a < g_idx) ∧
      (∀ a, lamR a ≠ 0 → a ∈ J ∧ gateOfB a < g_idx) ∧
      αg.bilin = ∑ a ∈ J, lamL a • ((Bop a).restrict Vsub).bilin ∧
      βg.bilin = ∑ a ∈ J, lamR a • ((Bop a).restrict Vsub).bilin := by
  classical
  obtain ⟨BuRaw, hBuRaw⟩ := polarForm_bilinear (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hu2)
  obtain ⟨BvRaw, hBvRaw⟩ := polarForm_bilinear (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hv2)
  let αg : Alt2FormOn Vsub := ⟨BuRaw, fun x => by rw [hBuRaw x x, polarForm_self]⟩
  let βg : Alt2FormOn Vsub := ⟨BvRaw, fun x => by rw [hBvRaw x x, polarForm_self]⟩
  have hαβ_ne : ∃ v₁ v₂ v₃ v₄ : Vsub, wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnot3 ((quad_mul_isDegLe3_iff_wedge_zero (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hu2)
      (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hv2)
      (B₁ := αg.bilin) (B₂ := βg.bilin) hBuRaw hBvRaw).mpr hall)
  have hwedge_eq : ∀ v₁ v₂ v₃ v₄ : Vsub,
      wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ =
        ∑ p : Fin k, cP p * wedge22EvalBilin ((Bop (leftIdx p)).restrict Vsub).bilin
          ((Bop (rightIdx p)).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
    let qAll : Fin (k + 1) → Vsub → ZMod 2 := Fin.cons (fun z : Vsub => u z.1.1)
      (fun p (z : Vsub) => cP p * opB (leftIdx p) z.1.1)
    let rAll : Fin (k + 1) → Vsub → ZMod 2 := Fin.cons (fun z : Vsub => v z.1.1)
      (fun p (z : Vsub) => opB (rightIdx p) z.1.1)
    let BqAll : Fin (k + 1) → Vsub →ₗ[ZMod 2] Vsub →ₗ[ZMod 2] ZMod 2 := Fin.cons αg.bilin
      (fun p => cP p • ((Bop (leftIdx p)).restrict Vsub).bilin)
    let BrAll : Fin (k + 1) → Vsub →ₗ[ZMod 2] Vsub →ₗ[ZMod 2] ZMod 2 := Fin.cons βg.bilin
      (fun p => ((Bop (rightIdx p)).restrict Vsub).bilin)
    have hbr := (sum_quad_mul_isDegLe3_iff_syzygy (q := qAll) (r := rAll)
      (fun idx => Fin.cases (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hu2)
        (fun p => isDegLe_smul _ (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (leftIdx p)))) idx)
      (fun idx => Fin.cases (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hv2)
        (fun p => isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (rightIdx p))) idx)
      (Bq := BqAll) (Br := BrAll)
      (fun idx x y => Fin.cases (hBuRaw x y) (fun p => by
        change cP p * (Bop (leftIdx p)).bilin x.1 y.1 = _
        rw [hBopRaw]
        exact (polarForm_smul_fn (cP p) (fun z : Vsub => opB (leftIdx p) z.1.1) x y).symm) idx)
      (fun idx x y => Fin.cases (hBvRaw x y) (fun p => by
        change (Bop (rightIdx p)).bilin x.1 y.1 = _; rw [hBopRaw]; rfl) idx)).mp (by
          have hfn : (fun z : Vsub => ∑ idx : Fin (k + 1), qAll idx z * rAll idx z) =
              fun z : Vsub => u z.1.1 * v z.1.1 +
                ∑ p : Fin k, (cP p * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1 :=
            funext fun z => Fin.sum_univ_succ _
          rw [hfn]; exact hδ3)
    intro v₁ v₂ v₃ v₄
    have h0 := hbr v₁ v₂ v₃ v₄
    rw [Fin.sum_univ_succ] at h0
    have htail : ∑ p : Fin k, wedge22EvalBilin (BqAll p.succ) (BrAll p.succ) v₁ v₂ v₃ v₄ =
        ∑ p : Fin k, cP p * wedge22EvalBilin ((Bop (leftIdx p)).restrict Vsub).bilin
          ((Bop (rightIdx p)).restrict Vsub).bilin v₁ v₂ v₃ v₄ :=
      Finset.sum_congr rfl fun p _ => wedge22EvalBilin_smul_left _ _ _ _ _ _ _
    rw [htail] at h0
    set S := ∑ p : Fin k, cP p * wedge22EvalBilin ((Bop (leftIdx p)).restrict Vsub).bilin
      ((Bop (rightIdx p)).restrict Vsub).bilin v₁ v₂ v₃ v₄
    change wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ + S = 0 at h0
    calc wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄
        = (wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ + S) + S := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = S := by rw [h0, zero_add]
  let J_lt : Finset (Fin (2 * k)) := J.filter fun a => gateOfB a < g_idx
  let eJlt : Fin J_lt.card ≃ J_lt := (finCongr (Fintype.card_coe J_lt).symm).trans (Fintype.equivFin J_lt).symm
  let ωlt : Fin J_lt.card → Alt2FormOn Vsub := fun i => (Bop (eJlt i).1).restrict Vsub
  have hJlt_card_le : J_lt.card ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hrk_lt : ∀ c : Fin J_lt.card → ZMod 2, c ≠ 0 →
      4 * J_lt.card + 6 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin J_lt.card, c i • (ωlt i).bilin)) := by
    intro c hc
    let cFull : Fin J.card → ZMod 2 := fun idx =>
      if h : (eJ idx).1 ∈ J_lt then c (eJlt.symm ⟨(eJ idx).1, h⟩) else 0
    have hcFull_ne : cFull ≠ 0 := by
      intro h0; apply hc; funext i
      have hiJ : (eJlt i).1 ∈ J := (Finset.mem_filter.mp (eJlt i).2).1
      have h := congrFun h0 (eJ.symm ⟨(eJlt i).1, hiJ⟩)
      dsimp only [cFull] at h
      have hmem : (eJ (eJ.symm ⟨(eJlt i).1, hiJ⟩)).1 ∈ J_lt := by simp [(eJlt i).2]
      simp only [hmem, ↓reduceDIte] at h
      have heq : (⟨(eJ (eJ.symm ⟨(eJlt i).1, hiJ⟩)).1, hmem⟩ : J_lt) = eJlt i := Subtype.ext (by simp)
      rwa [heq, Equiv.symm_apply_apply] at h
    have hsum_eq : (∑ i : Fin J_lt.card, c i • (ωlt i).bilin) =
        ∑ idx : Fin J.card, cFull idx • ((Bop (eJ idx).1).restrict Vsub).bilin := by
      symm
      calc _ = ∑ idx ∈ Finset.univ.filter (fun idx : Fin J.card => (eJ idx).1 ∈ J_lt),
              cFull idx • ((Bop (eJ idx).1).restrict Vsub).bilin := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hidx => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
            simp only [cFull, hidx, ↓reduceDIte, zero_smul]
        _ = ∑ i : Fin J_lt.card, c i • (ωlt i).bilin := by
            refine Finset.sum_bij (fun idx hidx => eJlt.symm ⟨(eJ idx).1, (Finset.mem_filter.mp hidx).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ hEq
              have h1 := congrArg (fun t => (eJlt t).1) hEq
              simp only [Equiv.apply_symm_apply] at h1; exact eJ.injective (Subtype.ext h1)
            · intro i _
              have hiJ : (eJlt i).1 ∈ J := (Finset.mem_filter.mp (eJlt i).2).1
              refine ⟨eJ.symm ⟨(eJlt i).1, hiJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(eJlt i).2]⟩, ?_⟩
              apply eJlt.injective; apply Subtype.ext; simp
            · intro idx hidx; have hm : (eJ idx).1 ∈ J_lt := (Finset.mem_filter.mp hidx).2
              simp only [cFull, hm, ↓reduceDIte, ωlt, Equiv.apply_symm_apply]
    rw [hsum_eq]; have := hωJ_rk46 cFull hcFull_ne; omega
  let Mb : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b
  have hMb_J : ∀ v₁ v₂ v₃ v₄ : Vsub,
      wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ =
        ∑ a ∈ J, ∑ b ∈ J, Mb a b * wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
    intro v₁ v₂ v₃ v₄; rw [hwedge_eq v₁ v₂ v₃ v₄]
    calc _ = ∑ p : Fin k, cP p * (∑ a ∈ J, ∑ b ∈ J, lamB (leftIdx p) a * lamB (rightIdx p) b *
            wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) :=
          Finset.sum_congr rfl fun p _ => by
            congr 1; rw [hlamB_eq (leftIdx p), hlamB_eq (rightIdx p), wedge22EvalBilin_sum_left]
            refine Finset.sum_congr rfl fun a _ => by
              rw [wedge22EvalBilin_sum_right]; exact Finset.sum_congr rfl fun b _ => by
                rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
      _ = _ := by
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by
            dsimp only [Mb]; rw [Finset.sum_mul]
  have hMb_supp : ∀ a ∈ J, ∀ b ∈ J, Mb a b ≠ 0 → a ∈ J_lt ∧ b ∈ J_lt := by
    intro a ha b hb hne
    have hex : ∃ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero fun p _ => hall p)
    obtain ⟨p, hp⟩ := hex
    have hc_ne : cP p ≠ 0 := fun h0 => hp (by rw [h0, zero_mul, zero_mul])
    have hL_ne : lamB (leftIdx p) a ≠ 0 := fun h0 => hp (by rw [h0, mul_zero, zero_mul])
    have hR_ne : lamB (rightIdx p) b ≠ 0 := fun h0 => hp (by rw [h0, mul_zero])
    have hp_lt := hcP_lt p hc_ne
    have ha_le := hgateOfB_mono (hlamB_supp (leftIdx p) a hL_ne).2
    have hb_le := hgateOfB_mono (hlamB_supp (rightIdx p) b hR_ne).2
    rw [← hgl p] at hb_le
    exact ⟨Finset.mem_filter.mpr ⟨ha, lt_of_le_of_lt ha_le hp_lt⟩,
      Finset.mem_filter.mpr ⟨hb, lt_of_le_of_lt hb_le hp_lt⟩⟩
  have hMb_lt : ∀ v₁ v₂ v₃ v₄ : Vsub,
      wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ =
        ∑ a ∈ J_lt, ∑ b ∈ J_lt, Mb a b * wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
    intro v₁ v₂ v₃ v₄; rw [hMb_J v₁ v₂ v₃ v₄]
    calc _ = ∑ a ∈ J_lt, ∑ b ∈ J, Mb a b * wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha ha_not =>
            Finset.sum_eq_zero fun b hb => by
              have h0 : Mb a b = 0 := by by_contra hne; exact ha_not (hMb_supp a ha b hb hne).1
              rw [h0, zero_mul]
      _ = _ := Finset.sum_congr rfl fun a ha => by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hb_not => by
            have h0 : Mb a b = 0 := by
              by_contra hne; exact hb_not (hMb_supp a (Finset.mem_filter.mp ha).1 b hb hne).2
            rw [h0, zero_mul]
  obtain ⟨γ_lt, hγ_lt⟩ := fold_wedge_sum_to_upper_tri (E := Vsub) J_lt eJlt (fun a => ((Bop a).restrict Vsub).bilin) Mb
  obtain ⟨⟨aCoeff, haEq⟩, ⟨bCoeff, hbEq⟩⟩ := wedge22_mem_span_implies_factors_mem_span ωlt hrk_lt αg βg γ_lt
    (fun v₁ v₂ v₃ v₄ => by rw [hMb_lt, hγ_lt]) hαβ_ne
  let lamL : Fin (2 * k) → ZMod 2 := fun a => if h : a ∈ J_lt then aCoeff (eJlt.symm ⟨a, h⟩) else 0
  let lamR : Fin (2 * k) → ZMod 2 := fun a => if h : a ∈ J_lt then bCoeff (eJlt.symm ⟨a, h⟩) else 0
  have hsum_ext : ∀ (c : Fin J_lt.card → ZMod 2),
      (∑ i : Fin J_lt.card, c i • (ωlt i).bilin) =
      ∑ a ∈ J, (if h : a ∈ J_lt then c (eJlt.symm ⟨a, h⟩) else 0) • ((Bop a).restrict Vsub).bilin := fun c => by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    calc ∑ i : Fin J_lt.card, c i * (ωlt i).bilin x y
        = ∑ a ∈ J_lt, (if h : a ∈ J_lt then c (eJlt.symm ⟨a, h⟩) else 0) * ((Bop a).restrict Vsub).bilin x y := by
            rw [← Finset.sum_coe_sort J_lt, ← Equiv.sum_comp eJlt]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hm : (eJlt i).1 ∈ J_lt := (eJlt i).2
            simp only [hm, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]; rfl
      _ = ∑ a ∈ J, (if h : a ∈ J_lt then c (eJlt.symm ⟨a, h⟩) else 0) * ((Bop a).restrict Vsub).bilin x y :=
            Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha_not => by
              simp only [ha_not, ↓reduceDIte, zero_mul]
  have hα_exp : αg.bilin = ∑ a ∈ J, lamL a • ((Bop a).restrict Vsub).bilin := by rw [haEq]; exact hsum_ext aCoeff
  have hβ_exp : βg.bilin = ∑ a ∈ J, lamR a • ((Bop a).restrict Vsub).bilin := by rw [hbEq]; exact hsum_ext bCoeff
  exact ⟨αg, βg, lamL, lamR, hBuRaw, hBvRaw, hαβ_ne, hMb_J,
    fun a ha => by by_contra hnot; exact ha (by have hna : a ∉ J_lt := fun hm => hnot (Finset.mem_filter.mp hm); simp only [lamL, hna, ↓reduceDIte]),
    fun a ha => by by_contra hnot; exact ha (by have hna : a ∉ J_lt := fun hm => hnot (Finset.mem_filter.mp hm); simp only [lamR, hna, ↓reduceDIte]),
    hα_exp, hβ_exp⟩

/-- Modular helper for Step 4 of `quotient_dim_deg4_collapse_to_deg3_subspace`:
extracts `lamL, lamR, ℓL, ℓR, cL, cR`, the invertible `2 × 2` minor, and symmetry of `Mtot`. -/
private lemma heavy_gate_factor_on_Vsub {N k : ℕ}
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) (Vsub : Submodule (ZMod 2) V₀)
    (g_idx : ℕ) (gateOfB : Fin (2 * k) → ℕ)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * k)}, κ₁ ≤ κ₂ → gateOfB κ₁ ≤ gateOfB κ₂)
    (opB : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * k) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * k))) (eJ : Fin J.card ≃ J)
    (hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)))
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict Vsub).bilin = ∑ a ∈ J, lamB κ a • ((Bop a).restrict Vsub).bilin)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (hgl : ∀ p, gateOfB (leftIdx p) = gateOfB (rightIdx p))
    (cP : Fin k → ZMod 2)
    (hcP_lt : ∀ p, cP p ≠ 0 → gateOfB (leftIdx p) < g_idx)
    (u v : (Fin N → ZMod 2) → ZMod 2)
    (hu2 : IsDegLe 2 (fun x : V₀ => u x.1)) (hv2 : IsDegLe 2 (fun x : V₀ => v x.1))
    (hnot3 : ¬ IsDegLe 3 (fun z : Vsub => u z.1.1 * v z.1.1))
    (hδ3 : IsDegLe 3 (fun z : Vsub => u z.1.1 * v z.1.1 +
      ∑ p : Fin k, (cP p * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1)) :
    ∃ (lamL lamR : Fin (2 * k) → ZMod 2)
      (ℓL ℓR : Vsub →ₗ[ZMod 2] ZMod 2) (cL cR : ZMod 2),
      (∀ a, lamL a ≠ 0 → a ∈ J ∧ gateOfB a < g_idx) ∧
      (∀ a, lamR a ≠ 0 → a ∈ J ∧ gateOfB a < g_idx) ∧
      (∃ a₁ ∈ J, ∃ a₂ ∈ J, lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁ = 1) ∧
      (∀ z : Vsub, u z.1.1 = ℓL z + cL + ∑ a ∈ J, lamL a * opB a z.1.1) ∧
      (∀ z : Vsub, v z.1.1 = ℓR z + cR + ∑ a ∈ J, lamR a * opB a z.1.1) ∧
      (∀ a ∈ J, ∀ b ∈ J,
        lamL a * lamR b + ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b =
        lamL b * lamR a + ∑ p : Fin k, cP p * lamB (leftIdx p) b * lamB (rightIdx p) a) := by
  classical
  obtain ⟨αg, βg, lamL, lamR, hBuRaw, hBvRaw, hαβ_ne, hMb_J, hlamL_supp, hlamR_supp, hα_exp, hβ_exp⟩ :=
    heavy_gate_factor_coeffs_on_Vsub V₀ Vsub g_idx gateOfB hgateOfB_mono opB hopB_deg2 Bop hBopRaw
      J eJ hωJ_rk46 lamB hlamB_supp hlamB_eq leftIdx rightIdx hgl cP hcP_lt u v hu2 hv2 hnot3 hδ3
  let Mb : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b
  have hminor : ∃ a₁ ∈ J, ∃ a₂ ∈ J, lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁ = 1 := by
    by_contra hall; push Not at hall
    have hsymm : ∀ a₁ ∈ J, ∀ a₂ ∈ J, lamL a₁ * lamR a₂ = lamL a₂ * lamR a₁ := fun a₁ ha₁ a₂ ha₂ => by
      rcases zmod2_eq_zero_or_one (lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁) with h0 | h1
      · calc lamL a₁ * lamR a₂ = (lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁) + lamL a₂ * lamR a₁ := by
              rw [add_assoc, zmod2_add_self, add_zero]
          _ = lamL a₂ * lamR a₁ := by rw [h0, zero_add]
      · exact absurd h1 (hall a₁ ha₁ a₂ ha₂)
    obtain ⟨v₁, v₂, v₃, v₄, hvne⟩ := hαβ_ne
    apply hvne; rw [hα_exp, hβ_exp, wedge22EvalBilin_sum_left]
    have hrew : (∑ a ∈ J, wedge22EvalBilin (lamL a • ((Bop a).restrict Vsub).bilin)
          (∑ b ∈ J, lamR b • ((Bop b).restrict Vsub).bilin) v₁ v₂ v₃ v₄) =
        ∑ a ∈ J, ∑ b ∈ J, (lamL a * lamR b) *
          wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ :=
      Finset.sum_congr rfl fun a _ => by
        rw [wedge22EvalBilin_sum_right]; exact Finset.sum_congr rfl fun b _ => by
          rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
    rw [hrew]; exact sum_symm_alt_zmod2 J
      (fun a b => wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄)
      (fun a _ => by
        unfold wedge22EvalBilin
        set B := ((Bop a).restrict Vsub).bilin
        calc B v₁ v₂ * B v₃ v₄ + B v₁ v₃ * B v₂ v₄ + B v₁ v₄ * B v₂ v₃ +
              B v₃ v₄ * B v₁ v₂ + B v₂ v₄ * B v₁ v₃ + B v₂ v₃ * B v₁ v₄
            = (B v₁ v₂ * B v₃ v₄ + B v₁ v₂ * B v₃ v₄) + (B v₁ v₃ * B v₂ v₄ + B v₁ v₃ * B v₂ v₄) +
              (B v₁ v₄ * B v₂ v₃ + B v₁ v₄ * B v₂ v₃) := by ring
          _ = 0 := by simp [zmod2_add_self])
      (fun a _ b _ => by unfold wedge22EvalBilin; ring)
      (fun a b => lamL a * lamR b) hsymm
  have mkAff : ∀ (f : (Fin N → ZMod 2) → ZMod 2) (Bf : Vsub →ₗ[ZMod 2] Vsub →ₗ[ZMod 2] ZMod 2)
      (hBf : ∀ x y : Vsub, Bf x y = polarForm (fun z : Vsub => f z.1.1) x y)
      (lam : Fin (2 * k) → ZMod 2) (hexp : Bf = ∑ a ∈ J, lam a • ((Bop a).restrict Vsub).bilin),
      ∃ (ℓ : Vsub →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ z : Vsub, f z.1.1 = ℓ z + c + ∑ a ∈ J, lam a * opB a z.1.1 := by
    intro f Bf hBf lam hexp
    let diff : Vsub → ZMod 2 := fun z => f z.1.1 + ∑ a ∈ J, lam a * opB a z.1.1
    have hpf0 : ∀ x y : Vsub, polarForm diff x y = 0 := fun x y => by
      have h1 : polarForm diff x y = polarForm (fun z : Vsub => f z.1.1) x y +
          ∑ a ∈ J, lam a * polarForm (fun z : Vsub => opB a z.1.1) x y := by
        change polarForm ((fun z : Vsub => f z.1.1) + fun z : Vsub => ∑ a ∈ J, lam a * opB a z.1.1) x y = _
        rw [polarForm_add_fn, polarForm_sum_fn]; congr 1; exact Finset.sum_congr rfl fun a _ => polarForm_smul_fn _ _ _ _
      rw [h1, ← hBf x y]
      have hB : ∀ a, polarForm (fun z : Vsub => opB a z.1.1) x y = ((Bop a).restrict Vsub).bilin x y :=
        fun a => (hBopRaw a x.1 y.1).symm
      simp_rw [hB]
      have hlin := LinearMap.congr_fun (LinearMap.congr_fun hexp x) y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hlin
      rw [hlin, zmod2_add_self]
    obtain ⟨L, c, hLc⟩ := (polarForm_eq_zero_iff_affine diff).mp hpf0
    exact ⟨L, c, fun z => by
      calc f z.1.1 = diff z + ∑ a ∈ J, lam a * opB a z.1.1 := by dsimp only [diff]; rw [add_assoc, zmod2_add_self, add_zero]
        _ = L z + c + ∑ a ∈ J, lam a * opB a z.1.1 := by rw [hLc z]⟩
  obtain ⟨ℓL, cL, hℓL⟩ := mkAff u αg.bilin hBuRaw lamL hα_exp
  obtain ⟨ℓR, cR, hℓR⟩ := mkAff v βg.bilin hBvRaw lamR hβ_exp
  have hMtot_symm : ∀ a ∈ J, ∀ b ∈ J, lamL a * lamR b + Mb a b = lamL b * lamR a + Mb b a := by
    let Mmat : Matrix (Fin J.card) (Fin J.card) (ZMod 2) := fun i₁ i₂ =>
      lamL (eJ i₁).1 * lamR (eJ i₂).1 + Mb (eJ i₁).1 (eJ i₂).1
    let ωJ : Fin J.card → Alt2FormOn Vsub := fun idx => (Bop (eJ idx).1).restrict Vsub
    have hM_sum : ∀ v₁ v₂ v₃ v₄ : Vsub,
        ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card, Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄ = 0 := by
      intro v₁ v₂ v₃ v₄
      have hstep1 : (∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
            Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄) =
          (∑ a ∈ J, ∑ b ∈ J, (lamL a * lamR b) *
            wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) +
          (∑ a ∈ J, ∑ b ∈ J, Mb a b *
            wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
        refine Finset.sum_congr rfl fun i₁ _ => by
          rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
          exact Finset.sum_congr rfl fun i₂ _ => by dsimp only [Mmat, ωJ]; ring
      have hleft : (∑ a ∈ J, ∑ b ∈ J, (lamL a * lamR b) *
            wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) =
          wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ := by
        rw [hα_exp, hβ_exp, wedge22EvalBilin_sum_left]
        refine Finset.sum_congr rfl fun a _ => by
          rw [wedge22EvalBilin_sum_right]; exact Finset.sum_congr rfl fun b _ => by
            rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
      rw [hstep1, hleft, ← hMb_J v₁ v₂ v₃ v₄, zmod2_add_self]
    have hsym := exterior_wedge_pair_symmetric_of_sum_zero ωJ
      (fun c hc => by
        have := hωJ_rk46 c hc
        change 2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin J.card, c i • ((Bop (eJ i).1).restrict Vsub).bilin))
        omega) Mmat hM_sum
    intro a ha b hb; simpa [Mmat] using hsym (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩)
  exact ⟨lamL, lamR, ℓL, ℓR, cL, cR, hlamL_supp, hlamR_supp, hminor, hℓL, hℓR, hMtot_symm⟩

/-- Modular Step 7 helper: Rank-Nullity drops `degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - |I₂_idx|`
when `|I₂_idx|` linearly independent cubic-difference classes on `Vsub` become `IsDegLe 2` on `W₂`. -/
private lemma quotient_dim_rank_nullity_drop {N m Hcard : ℕ} (P P' : MCProgram N m)
    (V₀ Vstar W₂ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hVstar_le : Vstar ≤ V₀) (hW₂_le_Vstar : W₂ ≤ Vstar)
    (hP'_good : ∀ i : Fin (N + m), IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1) →
      ∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1)
    (hP'_bad : ∀ i : Fin (N + m), ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1) →
      ∀ x : W₂, P'.wireZ2 i x.1 = 0)
    (I₂_idx : Finset (Fin Hcard))
    (δFn : Fin Hcard → (Fin N → ZMod 2) → ZMod 2)
    (hδ_span : ∀ h : I₂_idx,
      Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δFn h.1 z.1) ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => P.wireZ2 i z.1)))
    (hδ_deg2_W₂ : ∀ h : I₂_idx, IsDegLe 2 (fun x : W₂ => δFn h.1 x.1))
    (hI₂_li : LinearIndependent (ZMod 2) (fun h : I₂_idx =>
      (Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δFn h.1 z.1) :
        (Vstar → ZMod 2) ⧸ degLeSubmodule Vstar 2))) :
    I₂_idx.card ≤ degQuotDimOn P 2 V₀ ∧ degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - I₂_idx.card := by
  let S_Vstar := Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
    Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => P.wireZ2 i z.1))
  let S_W₂ := Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
    Submodule.Quotient.mk (p := degLeSubmodule W₂ 2) (fun x : W₂ => P.wireZ2 i x.1))
  let S_P' := Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
    Submodule.Quotient.mk (p := degLeSubmodule W₂ 2) (fun x : W₂ => P'.wireZ2 i x.1))
  have hSP'_le : S_P' ≤ S_W₂ := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1)
    · have hfn : (fun x : W₂ => P'.wireZ2 i x.1) = fun x : W₂ => P.wireZ2 i x.1 := funext fun x => hP'_good i h3 x
      dsimp only; rw [hfn]; exact Submodule.subset_span ⟨i, rfl⟩
    · have hfn : (fun x : W₂ => P'.wireZ2 i x.1) = fun _ : W₂ => 0 := funext fun x => hP'_bad i h3 x
      dsimp only; rw [hfn]
      have h0 : Submodule.Quotient.mk (p := degLeSubmodule W₂ 2) (fun _ : W₂ => (0 : ZMod 2)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const 2 0)
      rw [h0]; exact Submodule.zero_mem _)
  let res : (Vstar → ZMod 2) →ₗ[ZMod 2] (W₂ → ZMod 2) :=
    { toFun := fun f x => f ⟨x.1, hW₂_le_Vstar x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hres_le : degLeSubmodule Vstar 2 ≤ (degLeSubmodule W₂ 2).comap res := fun f hf =>
    isDegLe_comp_add (fun x : W₂ => (⟨x.1, hW₂_le_Vstar x.2⟩ : Vstar)) (fun _ _ => rfl)
      (show IsDegLe 2 f from hf)
  let qmap := Submodule.mapQ (degLeSubmodule Vstar 2) (degLeSubmodule W₂ 2) res hres_le
  let φ : S_Vstar →ₗ[ZMod 2] ((W₂ → ZMod 2) ⧸ degLeSubmodule W₂ 2) := qmap.comp S_Vstar.subtype
  have hrg_φ : LinearMap.range φ = S_W₂ := by
    have hmap : S_Vstar.map qmap = S_W₂ := by
      dsimp only [S_Vstar, S_W₂]; rw [Submodule.map_span]
      congr 1; ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]; rfl
    rw [← hmap]; ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  let δClass : I₂_idx → S_Vstar := fun h =>
    ⟨Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δFn h.1 z.1), hδ_span h⟩
  have hδClass_ker : ∀ h : I₂_idx, δClass h ∈ LinearMap.ker φ := fun h => by
    change qmap (Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δFn h.1 z.1)) = 0
    dsimp only [qmap]; rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hδ_deg2_W₂ h
  have hδClass_li : LinearIndependent (ZMod 2) δClass := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hv : (∑ h : I₂_idx, c h • (δClass h).1) = 0 := by
      have := congrArg Subtype.val hc; rwa [Submodule.coe_sum] at this
    exact (Fintype.linearIndependent_iff.mp hI₂_li) c hv
  have hker_ge : I₂_idx.card ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
    let ψ : (I₂_idx → ZMod 2) →ₗ[ZMod 2] S_Vstar :=
      { toFun := fun c => ∑ h : I₂_idx, c h • δClass h
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by simp [Finset.smul_sum, smul_smul] }
    have hψ_inj : LinearMap.ker ψ = ⊥ := eq_bot_iff.mpr fun c hc => by
      rw [Submodule.mem_bot]; exact funext ((Fintype.linearIndependent_iff.mp hδClass_li) c hc)
    have hψ_le : LinearMap.range ψ ≤ LinearMap.ker φ := by
      rintro _ ⟨c, rfl⟩; exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (hδClass_ker h)
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψ_inj, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    have := Submodule.finrank_mono hψ_le; omega
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg_φ] at hrn_φ
  have hSV_le : finrank (ZMod 2) S_Vstar ≤ degQuotDimOn P 2 V₀ := degQuotDimOn_le_of_le P 2 hVstar_le
  have hSP'_dim_le : degQuotDimOn P' 2 W₂ ≤ finrank (ZMod 2) S_W₂ := Submodule.finrank_mono hSP'_le
  omega

open Classical in
/-- Helper splitting any wire combination into Good (`IsDegLe 3`), Heavy (`δ g`), and Basis (`B₄`) parts. -/
private lemma split_sum_good_heavy_basis {N m : ℕ} (P : MCProgram N m)
    (V₀ Vstar : Submodule (ZMod 2) (Fin N → ZMod 2))
    (B₄ : Finset (Fin m)) (eB₄ : Fin B₄.card ↪o Fin m)
    (heB₄_mem : ∀ p : Fin B₄.card, eB₄ p ∈ B₄)
    (heB₄_range : ∀ b ∈ B₄, ∃ p : Fin B₄.card, eB₄ p = b)
    (cBasis : Fin m → Fin m → ZMod 2)
    (δ : Fin m → (Fin N → ZMod 2) → ZMod 2)
    (hδ_def : ∀ g x, δ g x = P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ B₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x)
    (opB : Fin (2 * B₄.card) → (Fin N → ZMod 2) → ZMod 2)
    (leftIdx rightIdx : Fin B₄.card → Fin (2 * B₄.card))
    (hB_wire : ∀ p (x : V₀), opB (leftIdx p) x.1 * opB (rightIdx p) x.1 = P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1)
    (Heavy : Finset (Fin m))
    (hHeavy_iff : ∀ g : Fin m, g ∈ Heavy ↔
      ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) ∧ g ∉ B₄)
    (idx : ℕ) (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2)
    (hα_supp : ∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) (x : V₀) :
    c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
      (c₀ + ∑ j : Fin (N + m), (if IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0) * P.wireZ2 j x.1) +
      (∑ g : Heavy, (if N + g.1.1 < idx then α ⟨N + g.1.1, by omega⟩ else 0) * δ g.1 x.1) +
      (∑ p : Fin B₄.card,
        ((if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
          then α ⟨N + (eB₄ p).1, by omega⟩ else 0) +
          ∑ g : Heavy, (if N + g.1.1 < idx then α ⟨N + g.1.1, by omega⟩ else 0) * cBasis g.1 (eB₄ p)) *
          (opB (leftIdx p) x.1 * opB (rightIdx p) x.1)) := by
  let αGood : Fin (N + m) → ZMod 2 := fun j => if IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0
  let αH : Heavy → ZMod 2 := fun g => if N + g.1.1 < idx then α ⟨N + g.1.1, by omega⟩ else 0
  let γB : Fin B₄.card → ZMod 2 := fun p =>
    (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
      then α ⟨N + (eB₄ p).1, by omega⟩ else 0) + ∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)
  let BadW : Finset (Fin (N + m)) := Finset.univ.filter fun j => ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1)
  have hBadW_in : ∀ j ∈ BadW, N ≤ j.1 := fun j hj => by
    by_contra hlt; push Not at hlt; apply (Finset.mem_filter.mp hj).2
    have hlin : (fun z : Vstar => P.wireZ2 j z.1) = fun z => (coordLin ⟨j.1, hlt⟩).comp Vstar.subtype z :=
      funext fun z => mcProgram_input_wire_eq P ⟨j.1, hlt⟩ z.1
    rw [hlin]; exact isDegLe_linear 3 (by omega) _
  let BadH : Finset (Fin (N + m)) := BadW.filter fun j => ∃ h : N ≤ j.1, (⟨j.1 - N, by omega⟩ : Fin m) ∉ B₄
  let BadB : Finset (Fin (N + m)) := BadW.filter fun j => ∃ h : N ≤ j.1, (⟨j.1 - N, by omega⟩ : Fin m) ∈ B₄
  have hbad_eq : (∑ j : Fin (N + m), (if ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0) * P.wireZ2 j x.1) =
      (∑ g : Heavy, αH g * P.wireZ2 ⟨N + g.1.1, by omega⟩ x.1) +
      (∑ p : Fin B₄.card,
        (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
          then α ⟨N + (eB₄ p).1, by omega⟩ else 0) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1) := by
    have h1 : (∑ j : Fin (N + m), (if ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0) * P.wireZ2 j x.1) =
        ∑ j ∈ BadW, α j * P.wireZ2 j x.1 := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hdisj : Disjoint BadH BadB := Finset.disjoint_left.mpr fun j h1 h2 => by
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, hnot⟩; rcases (Finset.mem_filter.mp h2).2 with ⟨_, hmem⟩; exact hnot hmem
    have hunion : BadW = BadH ∪ BadB := by
      ext j; simp only [Finset.mem_union, BadH, BadB, Finset.mem_filter]
      exact ⟨fun hj => by have hN := hBadW_in j hj; by_cases hm : (⟨j.1 - N, by omega⟩ : Fin m) ∈ B₄
                          · exact Or.inr ⟨hj, hN, hm⟩
                          · exact Or.inl ⟨hj, hN, hm⟩,
             fun h => h.elim And.left And.left⟩
    rw [h1, hunion, Finset.sum_union hdisj]; congr 1
    · refine Finset.sum_bij (fun j hj =>
        ⟨⟨j.1 - N, by have := hBadW_in j (Finset.mem_filter.mp hj).1; omega⟩, by
          have hjBad := (Finset.mem_filter.mp hj).1; have hN := hBadW_in j hjBad
          rcases (Finset.mem_filter.mp hj).2 with ⟨_, hnotB⟩
          rw [hHeavy_iff]; refine ⟨?_, hnotB⟩
          have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = j := Fin.ext (by dsimp only; omega)
          rw [heq]; exact (Finset.mem_filter.mp hjBad).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        have hN1 := hBadW_in j₁ (Finset.mem_filter.mp hj₁).1; have hN2 := hBadW_in j₂ (Finset.mem_filter.mp hj₂).1
        have hv := congrArg (fun t : Heavy => t.1.1) hEq; dsimp only at hv; exact Fin.ext (by omega)
      · intro g _
        have hg_mem := (hHeavy_iff g.1).mp g.2
        refine ⟨⟨N + g.1.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hg_mem.1⟩, by dsimp only; omega, by
            have heq : (⟨N + g.1.1 - N, by omega⟩ : Fin m) = g.1 := Fin.ext (by dsimp only; omega)
            rw [heq]; exact hg_mem.2⟩, Subtype.ext (Fin.ext (by dsimp only; omega))⟩
      · intro j hj
        have hN := hBadW_in j (Finset.mem_filter.mp hj).1
        have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = j := Fin.ext (by dsimp only; omega)
        dsimp only [αH]; simp only [heq]
        by_cases hlt : N + (j.1 - N) < idx
        · simp only [hlt, ↓reduceIte]
        · have hα0 : α j = 0 := by by_contra hne; exact hlt (by have := hα_supp j hne; omega)
          simp only [hlt, ↓reduceIte, hα0, zero_mul]
    · symm
      calc _ = ∑ p ∈ Finset.univ.filter (fun p : Fin B₄.card =>
              ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)),
              α ⟨N + (eB₄ p).1, by omega⟩ * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hnot3 : ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
            · by_cases hlt : N + (eB₄ p).1 < idx; · simp [hnot3, hlt]
              · have hα0 : α ⟨N + (eB₄ p).1, by omega⟩ = 0 := by by_contra hne; exact hlt (hα_supp _ hne)
                simp [hnot3, hlt, hα0]
            · simp [hnot3]
        _ = ∑ j ∈ BadB, α j * P.wireZ2 j x.1 := by
            refine Finset.sum_bij (fun p _ => (⟨N + (eB₄ p).1, by omega⟩ : Fin (N + m))) ?_ ?_ ?_ ?_
            · intro p hp
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, by dsimp only; omega, ?_⟩
              have heq : (⟨N + (eB₄ p).1 - N, by omega⟩ : Fin m) = eB₄ p := Fin.ext (by dsimp only; omega)
              rw [heq]; exact heB₄_mem p
            · intro _ _ _ _ hEq; apply eB₄.injective; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
            · intro j hj
              have hjBad := (Finset.mem_filter.mp hj).1; have hN := hBadW_in j hjBad
              rcases (Finset.mem_filter.mp hj).2 with ⟨_, hmemB⟩
              obtain ⟨p, hp⟩ := heB₄_range ⟨j.1 - N, by omega⟩ hmemB
              have hval : (eB₄ p).1 = j.1 - N := by rw [hp]
              have heq : (⟨N + (eB₄ p).1, by omega⟩ : Fin (N + m)) = j := Fin.ext (by dsimp only; omega)
              exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact (Finset.mem_filter.mp hjBad).2⟩, heq⟩
            · intro _ _; rfl
  have hδ_B_sum : ∀ g : Heavy, δ g.1 x.1 = P.wireZ2 ⟨N + g.1.1, by omega⟩ x.1 +
      ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1 := fun g => by
    rw [hδ_def g.1 x.1]; congr 1; symm
    refine Finset.sum_bij (fun p _ => eB₄ p) (fun p _ => heB₄_mem p)
      (fun _ _ _ _ h => eB₄.injective h)
      (fun b hb => by obtain ⟨p, hp⟩ := heB₄_range b hb; exact ⟨p, Finset.mem_univ p, hp⟩)
      (fun _ _ => rfl)
  have hbase : c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
      (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) +
      ∑ j : Fin (N + m), (if ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0) * P.wireZ2 j x.1 := by
    rw [add_assoc, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ => by dsimp only [αGood]; split_ifs <;> simp
  change c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
    (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) + (∑ g : Heavy, αH g * δ g.1 x.1) +
    (∑ p : Fin B₄.card, γB p * (opB (leftIdx p) x.1 * opB (rightIdx p) x.1))
  rw [hbase, hbad_eq]; simp_rw [hB_wire _ x, hδ_B_sum, mul_add, Finset.sum_add_distrib]
  have hdouble : (∑ g : Heavy, αH g * ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1) =
      ∑ p : Fin B₄.card, (∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
  rw [hdouble]
  have hγ_split : (∑ p : Fin B₄.card, γB p * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1) =
      (∑ p : Fin B₄.card, (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
        then α ⟨N + (eB₄ p).1, by omega⟩ else 0) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1) +
      ∑ p : Fin B₄.card, (∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by dsimp only [γB]; ring
  rw [hγ_split]
  set S1 := c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1
  set S2 := ∑ g : Heavy, αH g * P.wireZ2 ⟨N + g.1.1, by omega⟩ x.1
  set S3 := ∑ p : Fin B₄.card, (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
      then α ⟨N + (eB₄ p).1, by omega⟩ else 0) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1
  set U4 := ∑ p : Fin B₄.card, (∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1
  calc S1 + (S2 + S3) = S1 + (S2 + S3) + (U4 + U4) := by rw [zmod2_add_self, add_zero]
    _ = S1 + (S2 + U4) + (S3 + U4) := by ring

open Classical in
/-- Modular Step 6 helper: chronological elimination of ALL non-`IsDegLe 3` wires (both basis `B₄`
and arbitrarily many heavy non-basis `Heavy` gates!) on `W₂`. -/
lemma chronological_elim_heavy_and_basis {N m : ℕ} (P : MCProgram N m)
    (V₀ Vstar W₂ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hVstar_le : Vstar ≤ V₀) (hW₂_le_V₀ : W₂ ≤ V₀)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (B₄ : Finset (Fin m)) (eB₄ : Fin B₄.card ↪o Fin m)
    (heB₄_mem : ∀ p : Fin B₄.card, eB₄ p ∈ B₄)
    (heB₄_range : ∀ b ∈ B₄, ∃ p : Fin B₄.card, eB₄ p = b)
    (cBasis : Fin m → Fin m → ZMod 2)
    (hcBasis_supp : ∀ g b, cBasis g b ≠ 0 → b ∈ B₄ ∧ b ≤ g)
    (δ : Fin m → (Fin N → ZMod 2) → ZMod 2)
    (hδ_def : ∀ g x, δ g x = P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ B₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x)
    (hδ_deg3_V₀ : ∀ g : Fin m, IsDegLe 3 (fun x : V₀ => δ g x.1))
    (gateOfB : Fin (2 * B₄.card) → Fin m)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * B₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1)
    (opB : Fin (2 * B₄.card) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_def : ∀ κ x, opB κ x =
      if κ.1 % 2 = 0 then
        boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const +
          ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
      else
        boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const +
          ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * B₄.card) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * B₄.card))) (eJ : Fin J.card ≃ J)
    (hωJ_rk_comap : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)))
    (lamB : Fin (2 * B₄.card) → Fin (2 * B₄.card) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq_comap : ∀ κ, ((Bop κ).restrict (Vstar.comap V₀.subtype)).bilin =
      ∑ a ∈ J, lamB κ a • ((Bop a).restrict (Vstar.comap V₀.subtype)).bilin)
    (ctailB : Fin (2 * B₄.card) → ZMod 2)
    (hopB_W₂ : ∀ κ (x : W₂), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1)
    (leftIdx rightIdx : Fin B₄.card → Fin (2 * B₄.card))
    (hgl_eq : ∀ p, gateOfB (leftIdx p) = eB₄ p)
    (hgr_eq : ∀ p, gateOfB (rightIdx p) = eB₄ p)
    (hB_wire : ∀ p (x : V₀), opB (leftIdx p) x.1 * opB (rightIdx p) x.1 = P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1)
    (Heavy : Finset (Fin m))
    (hHeavy_iff : ∀ g : Fin m, g ∈ Heavy ↔
      ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) ∧ g ∉ B₄)
    (cH : Heavy → ZMod 2) (etaH : Heavy → Fin (2 * B₄.card) → ZMod 2)
    (hδ_W₂ : ∀ (g : Heavy) (x : W₂), δ g.1 x.1 = cH g + ∑ a ∈ J, etaH g a * opB a x.1)
    (hetaH_lt : ∀ (g : Heavy) (a : Fin (2 * B₄.card)), a ∈ J → etaH g a ≠ 0 → (gateOfB a).1 < g.1.1) :
    ∀ (idx : ℕ), idx ≤ N + m →
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), β j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1)) ∧
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P.wireZ2 j x.1 := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
      intro hidx_le c₀ α hα_supp hdeg3
      let αGood : Fin (N + m) → ZMod 2 := fun j => if IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0
      let αH : Heavy → ZMod 2 := fun g => if N + g.1.1 < idx then α ⟨N + g.1.1, by omega⟩ else 0
      let γB : Fin B₄.card → ZMod 2 := fun p =>
        (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
          then α ⟨N + (eB₄ p).1, by omega⟩ else 0) + ∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)
      have hsplit_sum : ∀ x : V₀,
          c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) +
            (∑ g : Heavy, αH g * δ g.1 x.1) +
            (∑ p : Fin B₄.card, γB p * (opB (leftIdx p) x.1 * opB (rightIdx p) x.1)) :=
        split_sum_good_heavy_basis P V₀ Vstar B₄ eB₄ heB₄_mem heB₄_range cBasis δ hδ_def opB leftIdx rightIdx
          hB_wire Heavy hHeavy_iff idx c₀ α hα_supp
      have hγB_deg3 : IsDegLe 3 (fun z : Vstar =>
          ∑ p : Fin B₄.card, (γB p * opB (leftIdx p) z.1) * opB (rightIdx p) z.1) := by
        have hfn : (fun z : Vstar => ∑ p : Fin B₄.card, (γB p * opB (leftIdx p) z.1) * opB (rightIdx p) z.1) =
            (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) +
            (fun z : Vstar => c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j z.1) +
            (fun z : Vstar => ∑ g : Heavy, αH g * δ g.1 z.1) := by
          funext z; simp only [Pi.add_apply]
          have hmul : ∀ p : Fin B₄.card, (γB p * opB (leftIdx p) z.1) * opB (rightIdx p) z.1 =
              γB p * (opB (leftIdx p) z.1 * opB (rightIdx p) z.1) := fun _ => by ring
          simp_rw [hmul]; rw [hsplit_sum ⟨z.1, hVstar_le z.2⟩]
          have hrearr : ∀ a b c : ZMod 2, c = (a + b + c) + a + b := fun a b c => by
            calc c = c + (a + a) + (b + b) := by simp only [zmod2_add_self, add_zero]
              _ = (a + b + c) + a + b := by ring
          exact hrearr _ _ _
        rw [hfn]
        refine isDegLe_add (isDegLe_add hdeg3 (isDegLe_add (isDegLe_const 3 c₀)
          (isDegLe_sum Finset.univ _ fun j _ => ?_)))
          (isDegLe_sum Finset.univ _ fun g _ =>
            isDegLe_smul (αH g) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) (hδ_deg3_V₀ g.1)))
        dsimp only [αGood]; split_ifs with h3
        · exact isDegLe_smul (α j) h3
        · simpa using isDegLe_const 3 (0 : ZMod 2)
      obtain ⟨c_bad, eta_bad, heta_bad_supp, hbad_W₂⟩ :=
        basis_deg4_sum_collapse_on_W1 V₀ Vstar W₂ hVstar_le opB hopB_deg2 Bop hBopRaw
          J eJ hωJ_rk_comap lamB hlamB_eq_comap ctailB hopB_W₂ leftIdx rightIdx γB hγB_deg3
      let c_tot : ZMod 2 := c_bad + ∑ g : Heavy, αH g * cH g
      let eta_tot : Fin (2 * B₄.card) → ZMod 2 := fun a => eta_bad a + ∑ g : Heavy, αH g * etaH g a
      have heta_tot_lt : ∀ a ∈ J, eta_tot a ≠ 0 → N + (gateOfB a).1 < idx := by
        intro a ha heta_ne
        by_cases h1 : eta_bad a ≠ 0
        · obtain ⟨p, hp_ne, hlam_ne⟩ := heta_bad_supp a ha h1
          have hp_lt : N + (eB₄ p).1 < idx := by
            by_contra hge; apply hp_ne; dsimp only [γB]
            have hnotc : ¬ (N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)) :=
              fun hc => hge hc.1
            simp only [hnotc, ↓reduceIte, zero_add]
            refine Finset.sum_eq_zero fun g _ => ?_
            by_cases hαH : αH g = 0; · rw [hαH, zero_mul]
            · have hg_lt : N + g.1.1 < idx := by by_contra hge'; exact hαH (by dsimp only [αH]; simp [hge'])
              have hc0 : cBasis g.1 (eB₄ p) = 0 := by
                by_contra hcne; have : (eB₄ p).1 ≤ g.1.1 := (hcBasis_supp g.1 (eB₄ p) hcne).2; omega
              rw [hc0, mul_zero]
          rcases hlam_ne with hL | hR
          · have hle := hgateOfB_mono (hlamB_supp (leftIdx p) a hL).2; rw [hgl_eq p] at hle; omega
          · have hle := hgateOfB_mono (hlamB_supp (rightIdx p) a hR).2; rw [hgr_eq p] at hle; omega
        · push Not at h1
          have hex : ∃ g : Heavy, αH g * etaH g a ≠ 0 := by
            by_contra hall; push Not at hall; apply heta_ne; dsimp only [eta_tot]; rw [h1, zero_add]
            exact Finset.sum_eq_zero fun g _ => hall g
          obtain ⟨g, hg⟩ := hex
          have hαH_ne : αH g ≠ 0 := fun h0 => hg (by rw [h0, zero_mul])
          have hetaH_ne : etaH g a ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
          have hg_lt : N + g.1.1 < idx := by by_contra hge; exact hαH_ne (by dsimp only [αH]; simp [hge])
          have ha_lt := hetaH_lt g a ha hetaH_ne; omega
      have helim_J : ∀ a : J, ∃ (ca : ZMod 2) (βa : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), βa j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1)) ∧
          ∀ x : W₂, eta_tot a.1 * opB a.1 x.1 = ca + ∑ j : Fin (N + m), βa j * P.wireZ2 j x.1 := by
        intro a
        by_cases heta0 : eta_tot a.1 = 0
        · exact ⟨0, 0, fun _ h => absurd rfl h, fun _ => by simp [heta0]⟩
        · have hlt := heta_tot_lt a.1 a.2 heta0
          let g := gateOfB a.1
          let La : MCAffine (N + g.1) := if a.1.1 % 2 = 0 then L₁ g.1 g.isLt else L₂ g.1 g.isLt
          let αa : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g.1 then boolToZ2 (La.mask ⟨j.1, h⟩) else 0
          have hop_eq : ∀ x : Fin N → ZMod 2,
              opB a.1 x = boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j x := fun x => by
            have hsum_eq : ∑ j : Fin (N + m), αa j * P.wireZ2 j x =
                ∑ j : Fin (N + g.1), boolToZ2 (La.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x := by
              calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g.1), αa j * P.wireZ2 j x := by
                    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αa, hj]
                _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                    (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                    (fun j hj => by have := (Finset.mem_filter.mp hj).2; simp [αa, this])
            rw [hsum_eq, hopB_def a.1 x]; dsimp only [La, g]; split_ifs <;> rfl
          have hdeg3_a : IsDegLe 3 (fun z : Vstar => boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j z.1) := by
            have hfun : (fun z : Vstar => boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j z.1) =
                fun z : Vstar => opB a.1 (⟨z.1, hVstar_le z.2⟩ : V₀).1 := funext fun z => (hop_eq z.1).symm
            rw [hfun]; exact isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) (hopB_deg2 a.1))
          obtain ⟨ca', βa', hβa'_supp, hβa'_eq⟩ := ih (N + g.1) hlt (by omega) (boolToZ2 La.const) αa
            (fun j hj => by by_contra hge; exact hj (by dsimp only [αa]; simp [hge])) hdeg3_a
          refine ⟨eta_tot a.1 * ca', fun j => eta_tot a.1 * βa' j, fun j hj => ?_, fun x => ?_⟩
          · have ⟨h1, h2⟩ := hβa'_supp j (fun h0 => hj (by dsimp only; rw [h0, mul_zero])); exact ⟨by omega, h2⟩
          · rw [hop_eq x.1, hβa'_eq x, mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      choose ca βa hβa_supp hβa_eq using helim_J
      refine ⟨c₀ + c_tot + ∑ a : J, ca a, fun j => αGood j + ∑ a : J, βa a j, ?_, fun x => ?_⟩
      · intro j hj
        by_cases h1 : αGood j ≠ 0
        · dsimp only [αGood] at h1; split_ifs at h1 with h3; · exact ⟨hα_supp j h1, h3⟩
          · exact absurd rfl h1
        · push Not at h1
          have hex : ∃ a : J, βa a j ≠ 0 := by
            by_contra hall; push Not at hall; apply hj; dsimp only; rw [h1, zero_add]
            exact Finset.sum_eq_zero fun a _ => hall a
          obtain ⟨a, ha⟩ := hex; exact hβa_supp a j ha
      · rw [hsplit_sum ⟨x.1, hW₂_le_V₀ x.2⟩, hbad_W₂ x]
        have hH_sum : ∑ g : Heavy, αH g * δ g.1 x.1 =
            (∑ g : Heavy, αH g * cH g) + ∑ a ∈ J, (∑ g : Heavy, αH g * etaH g a) * opB a x.1 := by
          simp_rw [hδ_W₂ _ x, mul_add, Finset.sum_add_distrib]; congr 1
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
        rw [hH_sum]
        have hcomb_J : (∑ a ∈ J, (∑ g : Heavy, αH g * etaH g a) * opB a x.1) +
              (∑ a ∈ J, eta_bad a * opB a x.1) =
            (∑ a : J, ca a) + ∑ j : Fin (N + m), (∑ a : J, βa a j) * P.wireZ2 j x.1 := by
          rw [← Finset.sum_add_distrib]
          have h1 : (∑ a ∈ J, ((∑ g : Heavy, αH g * etaH g a) * opB a x.1 + eta_bad a * opB a x.1)) =
              ∑ a ∈ J, eta_tot a * opB a x.1 := Finset.sum_congr rfl fun a _ => by dsimp only [eta_tot]; ring
          rw [h1, ← Finset.sum_coe_sort J]; simp_rw [hβa_eq _ x, Finset.sum_add_distrib]; congr 1
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        have hrew_add : (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) +
              ((∑ g : Heavy, αH g * cH g) + ∑ a ∈ J, (∑ g : Heavy, αH g * etaH g a) * opB a x.1) +
              (c_bad + ∑ a ∈ J, eta_bad a * opB a x.1) =
            (c₀ + c_tot) + (∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) +
              ((∑ a ∈ J, (∑ g : Heavy, αH g * etaH g a) * opB a x.1) +
                (∑ a ∈ J, eta_bad a * opB a x.1)) := by dsimp only [c_tot]; ring
        rw [hrew_add, hcomb_J]; simp_rw [add_mul, Finset.sum_add_distrib]; ring

/-- Modular Step 5 helper: Lemma L1 (`exterior_threeForm_contraction_rigidity`) plus the
invertible `2 × 2` minor forces EVERY heavy gate's linear tails `ℓL g, ℓR g` to vanish on `K_tot`. -/
private lemma heavy_tails_vanish_on_Ktot {N k Hcard : ℕ}
    (V₀ Vstar : Submodule (ZMod 2) (Fin N → ZMod 2))
    (Vsub : Submodule (ZMod 2) V₀)
    (hVsub_mem : ∀ z : Vsub, z.1.1 ∈ Vstar)
    (opB : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * k) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * k))) (eJ : Fin J.card ≃ J)
    (hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)))
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (LtailB : Fin (2 * k) → (Vsub →ₗ[ZMod 2] ZMod 2))
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (cP : Fin Hcard → Fin k → ZMod 2)
    (δFn : Fin Hcard → (Fin N → ZMod 2) → ZMod 2)
    (lamL lamR : Fin Hcard → Fin (2 * k) → ZMod 2)
    (ℓL ℓR : Fin Hcard → (Vsub →ₗ[ZMod 2] ZMod 2))
    (hminor : ∀ g : Fin Hcard, ∃ a₁ ∈ J, ∃ a₂ ∈ J, lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁ = 1)
    (I₂_idx : Finset (Fin Hcard))
    (hI₂_span : ∀ g : Fin Hcard, ∃ μ : Fin Hcard → ZMod 2,
      Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn g w.1) =
        ∑ h ∈ I₂_idx, μ h • Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn h w.1))
    (Fcub : Fin Hcard → Fin (2 * k) → (Vsub →ₗ[ZMod 2] ZMod 2))
    (hFcub_def : ∀ g a, Fcub g a =
      lamL g a • ℓR g + lamR g a • ℓL g +
      ∑ p : Fin k, (cP g p * lamB (leftIdx p) a) • LtailB (rightIdx p) +
      ∑ p : Fin k, (cP g p * lamB (rightIdx p) a) • LtailB (leftIdx p))
    (hδ_mod_deg2 : ∀ g : Fin Hcard, IsDegLe 2 (fun z : Vsub => δFn g z.1.1 + ∑ a ∈ J, Fcub g a z * opB a z.1.1))
    (g : Fin Hcard) (z : Vsub)
    (hKz_B : ∀ κ, LtailB κ z = 0)
    (hKz_I₂ : ∀ h ∈ I₂_idx, ℓL h z = 0 ∧ ℓR h z = 0) :
    ℓL g z = 0 ∧ ℓR g z = 0 := by
  obtain ⟨μ, hμ_eq⟩ := hI₂_span g
  have hcomb_deg2 : IsDegLe 2 (fun w : Vsub => δFn g w.1.1 + ∑ h ∈ I₂_idx, μ h * δFn h w.1.1) := by
    have hq0 : Submodule.Quotient.mk (p := degLeSubmodule Vstar 2)
        (fun w : Vstar => δFn g w.1 + ∑ h ∈ I₂_idx, μ h * δFn h w.1) = 0 := by
      have hfn : (fun w : Vstar => δFn g w.1 + ∑ h ∈ I₂_idx, μ h * δFn h w.1) =
          (fun w : Vstar => δFn g w.1) + ∑ h ∈ I₂_idx, μ h • (fun w : Vstar => δFn h w.1) := by
        funext w; simp [Finset.sum_apply, smul_eq_mul]
      rw [hfn, Submodule.Quotient.mk_add]
      change Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn g w.1) +
        (degLeSubmodule Vstar 2).mkQ (∑ h ∈ I₂_idx, μ h • (fun w : Vstar => δFn h w.1)) = 0
      rw [map_sum]
      have hsum : (∑ h ∈ I₂_idx, (degLeSubmodule Vstar 2).mkQ (μ h • (fun w : Vstar => δFn h w.1))) =
          ∑ h ∈ I₂_idx, μ h • Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn h w.1) :=
        Finset.sum_congr rfl fun h _ => by rw [map_smul]; rfl
      rw [hsum, ← hμ_eq]
      have h2 := add_smul (1 : ZMod 2) (1 : ZMod 2)
        (Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn g w.1))
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h11, zero_smul, one_smul] at h2; exact h2.symm
    exact isDegLe_comp_add (fun w : Vsub => (⟨w.1.1, hVsub_mem w⟩ : Vstar))
      (fun _ _ => rfl) ((Submodule.Quotient.mk_eq_zero _).mp hq0)
  let Fdiff : Fin J.card → (Vsub →ₗ[ZMod 2] ZMod 2) := fun idx =>
    Fcub g (eJ idx).1 + ∑ h ∈ I₂_idx, μ h • Fcub h (eJ idx).1
  have hFdiff_deg2 : IsDegLe 2 (fun w : Vsub => ∑ idx : Fin J.card, Fdiff idx w * opB (eJ idx).1 w.1.1) := by
    have hfn : (fun w : Vsub => ∑ idx : Fin J.card, Fdiff idx w * opB (eJ idx).1 w.1.1) =
        (fun w : Vsub => δFn g w.1.1 + ∑ h ∈ I₂_idx, μ h * δFn h w.1.1) +
        (fun w : Vsub => δFn g w.1.1 + ∑ a ∈ J, Fcub g a w * opB a w.1.1) +
        (fun w : Vsub => ∑ h ∈ I₂_idx, μ h * (δFn h w.1.1 + ∑ a ∈ J, Fcub h a w * opB a w.1.1)) := by
      funext w; simp only [Pi.add_apply]
      have hLHS : ∑ idx : Fin J.card, Fdiff idx w * opB (eJ idx).1 w.1.1 =
          (∑ a ∈ J, Fcub g a w * opB a w.1.1) + ∑ h ∈ I₂_idx, μ h * (∑ a ∈ J, Fcub h a w * opB a w.1.1) := by
        rw [← Equiv.sum_comp eJ.symm]
        calc ∑ a : J, Fdiff (eJ.symm a) w * opB (eJ (eJ.symm a)).1 w.1.1
            = ∑ a : J, (Fcub g a.1 w * opB a.1 w.1.1 + ∑ h ∈ I₂_idx, μ h * (Fcub h a.1 w * opB a.1 w.1.1)) :=
              Finset.sum_congr rfl fun a _ => by
                simp only [Equiv.apply_symm_apply, Fdiff, LinearMap.add_apply, LinearMap.sum_apply,
                  LinearMap.smul_apply, smul_eq_mul, add_mul, Finset.sum_mul, mul_assoc]
          _ = (∑ a ∈ J, Fcub g a w * opB a w.1.1) + ∑ h ∈ I₂_idx, μ h * (∑ a ∈ J, Fcub h a w * opB a w.1.1) := by
              rw [Finset.sum_add_distrib]
              congr 1
              · exact Finset.sum_coe_sort J (fun a => Fcub g a w * opB a w.1.1)
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun h _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_coe_sort J (fun a => μ h * (Fcub h a w * opB a w.1.1))
      rw [hLHS]; simp_rw [mul_add, Finset.sum_add_distrib]
      have hrearr : ∀ x1 x2 y1 y2 : ZMod 2, y1 + y2 = (x1 + x2) + (x1 + y1) + (x2 + y2) := fun x1 x2 y1 y2 => by
        calc y1 + y2 = (x1 + x1) + (x2 + x2) + (y1 + y2) := by simp only [zmod2_add_self, zero_add]
          _ = (x1 + x2) + (x1 + y1) + (x2 + y2) := by ring
      exact hrearr _ _ _ _
    rw [hfn]
    exact isDegLe_add (isDegLe_add hcomb_deg2 (hδ_mod_deg2 g))
      (isDegLe_sum I₂_idx _ fun h _ => isDegLe_smul (μ h) (hδ_mod_deg2 h))
  let ωJ : Fin J.card → Alt2FormOn Vsub := fun idx => (Bop (eJ idx).1).restrict Vsub
  have h3zero := (sum_lin_mul_quad_isDegLe2_iff_wedge12 (ℓ := Fdiff)
    (q := fun idx (w : Vsub) => opB (eJ idx).1 w.1.1)
    (fun idx => isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (eJ idx).1))
    (fun idx => (ωJ idx).bilin) (fun idx x y => hBopRaw (eJ idx).1 x.1 y.1)).mp hFdiff_deg2
  have hFdiff0 := exterior_threeForm_contraction_rigidity ωJ
    (fun c hc => by
      have := hωJ_rk46 c hc
      change 2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin J.card, c i • ((Bop (eJ i).1).restrict Vsub).bilin))
      omega) Fdiff h3zero
  have hpair0 : ∀ a ∈ J, lamL g a * ℓR g z + lamR g a * ℓL g z = 0 := fun a ha => by
    have h0 := LinearMap.congr_fun (hFdiff0 (eJ.symm ⟨a, ha⟩)) z
    dsimp only [Fdiff] at h0
    simp only [Equiv.apply_symm_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at h0
    have hF_ev : ∀ g' : Fin Hcard, Fcub g' a z = lamL g' a * ℓR g' z + lamR g' a * ℓL g' z := fun g' => by
      rw [hFcub_def g' a]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hKz_B, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hF_ev g] at h0
    have hsum0 : ∑ h ∈ I₂_idx, μ h * Fcub h a z = 0 :=
      Finset.sum_eq_zero fun h hh => by rw [hF_ev h, (hKz_I₂ h hh).1, (hKz_I₂ h hh).2]; ring
    rwa [hsum0, add_zero] at h0
  obtain ⟨a₁, ha₁, a₂, ha₂, hdet⟩ := hminor g
  have heq1 := hpair0 a₁ ha₁; have heq2 := hpair0 a₂ ha₂
  constructor
  · calc ℓL g z = (lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁) * ℓL g z := by rw [hdet, one_mul]
      _ = (lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁) * ℓL g z +
          (lamL g a₁ * lamL g a₂ * ℓR g z + lamL g a₁ * lamL g a₂ * ℓR g z) := by rw [zmod2_add_self, add_zero]
      _ = lamL g a₂ * (lamL g a₁ * ℓR g z + lamR g a₁ * ℓL g z) +
          lamL g a₁ * (lamL g a₂ * ℓR g z + lamR g a₂ * ℓL g z) := by ring
      _ = 0 := by rw [heq1, heq2]; ring
  · calc ℓR g z = (lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁) * ℓR g z := by rw [hdet, one_mul]
      _ = (lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁) * ℓR g z +
          (lamR g a₁ * lamR g a₂ * ℓL g z + lamR g a₁ * lamR g a₂ * ℓL g z) := by rw [zmod2_add_self, add_zero]
      _ = lamR g a₂ * (lamL g a₁ * ℓR g z + lamR g a₁ * ℓL g z) +
          lamR g a₁ * (lamL g a₂ * ℓR g z + lamR g a₂ * ℓL g z) := by ring
      _ = 0 := by rw [heq1, heq2]; ring

/-- Modular Steps 4–7 of `quotient_dim_deg4_collapse_to_deg3_subspace`, treating Steps 1–3
(`B₄, Vsub, Vstar, J, lamB, LtailB, ctailB`) as opaque parameters so kernel checking stays fast. -/
private lemma quotient_dim_collapse_from_peeled_basis {N m t₄ : ℕ} (P : MCProgram N m)
    (V₀ Vstar : Submodule (ZMod 2) (Fin N → ZMod 2)) (Vsub : Submodule (ZMod 2) V₀)
    (hVstar_le : Vstar ≤ V₀)
    (hVstar_dim : finrank (ZMod 2) Vstar = finrank (ZMod 2) Vsub)
    (hVsub_eq_comap : Vstar.comap V₀.subtype = Vsub)
    (hVstar_codim : finrank (ZMod 2) V₀ - finrank (ZMod 2) Vstar ≤ 4 * t₄ ^ 2 + 6 * t₄)
    (hVsub_mem : ∀ z : Vsub, z.1.1 ∈ Vstar)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (hgate : ∀ (g : ℕ) (hg : g < m) (x : V₀),
      P.wireZ2 ⟨N + g, by omega⟩ x.1 =
        (boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))
    (hbranch : ∀ (g : ℕ) (hg : g < m),
      (IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g, by omega⟩ x.1) ∧
       IsDegLe 3 (fun x : V₀ => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
       IsDegLe 3 (fun x : V₀ => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
      (IsDegLe 2 (fun x : V₀ => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
       IsDegLe 2 (fun x : V₀ => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)))
    (B₄ : Finset (Fin m)) (hB₄_card : B₄.card ≤ t₄)
    (hB₄_not3 : ∀ b ∈ B₄, ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1))
    (eB₄ : Fin B₄.card ↪o Fin m)
    (heB₄_mem : ∀ p : Fin B₄.card, eB₄ p ∈ B₄)
    (heB₄_range : ∀ b ∈ B₄, ∃ p : Fin B₄.card, eB₄ p = b)
    (cBasis : Fin m → Fin m → ZMod 2)
    (hcBasis_supp : ∀ g b, cBasis g b ≠ 0 → b ∈ B₄ ∧ b ≤ g)
    (δ : Fin m → (Fin N → ZMod 2) → ZMod 2)
    (hδ_def : ∀ g x, δ g x = P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ B₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x)
    (hδ_deg3_V₀ : ∀ g : Fin m, IsDegLe 3 (fun x : V₀ => δ g x.1))
    (gateOfB : Fin (2 * B₄.card) → Fin m)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * B₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1)
    (opB : Fin (2 * B₄.card) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_def : ∀ κ x, opB κ x =
      if κ.1 % 2 = 0 then
        boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const +
          ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
      else
        boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const +
          ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * B₄.card) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * B₄.card))) (eJ : Fin J.card ≃ J)
    (hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)))
    (lamB : Fin (2 * B₄.card) → Fin (2 * B₄.card) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict Vsub).bilin = ∑ a ∈ J, lamB κ a • ((Bop a).restrict Vsub).bilin)
    (LtailB : Fin (2 * B₄.card) → (Vsub →ₗ[ZMod 2] ZMod 2))
    (ctailB : Fin (2 * B₄.card) → ZMod 2)
    (htailB : ∀ κ (z : Vsub), opB κ z.1.1 = LtailB κ z + ctailB κ + ∑ a ∈ J, lamB κ a * opB a z.1.1)
    (leftIdx rightIdx : Fin B₄.card → Fin (2 * B₄.card))
    (hgl_eq : ∀ p, gateOfB (leftIdx p) = eB₄ p)
    (hgr_eq : ∀ p, gateOfB (rightIdx p) = eB₄ p)
    (hopB_left : ∀ p x, opB (leftIdx p) x =
      boolToZ2 (L₁ (eB₄ p).1 (eB₄ p).isLt).const +
        ∑ j : Fin (N + (eB₄ p).1), boolToZ2 ((L₁ (eB₄ p).1 (eB₄ p).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hopB_right : ∀ p x, opB (rightIdx p) x =
      boolToZ2 (L₂ (eB₄ p).1 (eB₄ p).isLt).const +
        ∑ j : Fin (N + (eB₄ p).1), boolToZ2 ((L₂ (eB₄ p).1 (eB₄ p).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m) (d_diff : ℕ),
      W₂ ≤ V₀ ∧
      d_diff ≤ degQuotDimOn P 2 V₀ ∧
      (IsQuadShiftedQuarticQuotientOn P V₀ → d_diff = 0) ∧
      finrank (ZMod 2) V₀ - finrank (ZMod 2) W₂ ≤ 4 * t₄ ^ 2 + 8 * t₄ + 2 * d_diff ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - d_diff ∧
      (∀ i : Fin (N + m),
        (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : V₀ => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let eVS : Vsub ≃ₗ[ZMod 2] Vstar :=
    { toFun := fun z => ⟨z.1.1, hVsub_mem z⟩
      invFun := fun z => ⟨⟨z.1, hVstar_le z.2⟩, by rw [← hVsub_eq_comap]; exact z.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let Heavy : Finset (Fin m) := Finset.univ.filter fun g : Fin m =>
    ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) ∧ g ∉ B₄
  have hHeavy_factor : ∀ g : Heavy,
      ∃ (lamL lamR : Fin (2 * B₄.card) → ZMod 2)
        (ℓL ℓR : Vsub →ₗ[ZMod 2] ZMod 2) (cL cR : ZMod 2),
        (∀ a, lamL a ≠ 0 → a ∈ J ∧ (gateOfB a).1 < g.1.1) ∧
        (∀ a, lamR a ≠ 0 → a ∈ J ∧ (gateOfB a).1 < g.1.1) ∧
        (∃ a₁ ∈ J, ∃ a₂ ∈ J, lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁ = 1) ∧
        (∀ z : Vsub, uOp g.1.1 g.1.isLt z.1.1 = ℓL z + cL + ∑ a ∈ J, lamL a * opB a z.1.1) ∧
        (∀ z : Vsub, vOp g.1.1 g.1.isLt z.1.1 = ℓR z + cR + ∑ a ∈ J, lamR a * opB a z.1.1) ∧
        (∀ a ∈ J, ∀ b ∈ J,
          lamL a * lamR b + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) b =
          lamL b * lamR a + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) b * lamB (rightIdx p) a) := by
    intro g
    have hg_not3_Vstar := (Finset.mem_filter.mp g.2).2.1
    have hg_notB₄ := (Finset.mem_filter.mp g.2).2.2
    have hg_not3_V₀ : ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1.1, by omega⟩ x.1) := fun h3 =>
      hg_not3_Vstar (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)
    have hg_deg2 : IsDegLe 2 (fun x : V₀ => uOp g.1.1 g.1.isLt x.1) ∧
        IsDegLe 2 (fun x : V₀ => vOp g.1.1 g.1.isLt x.1) := by
      rcases hbranch g.1.1 g.1.isLt with ⟨h3, _, _⟩ | h2
      · exact absurd h3 hg_not3_V₀
      · exact h2
    refine heavy_gate_factor_on_Vsub V₀ Vsub g.1.1 (fun κ => (gateOfB κ).1) hgateOfB_mono
      opB hopB_deg2 Bop hBopRaw J eJ hωJ_rk46 lamB hlamB_supp hlamB_eq leftIdx rightIdx
      (fun p => by rw [hgl_eq p, hgr_eq p]) (fun p => cBasis g.1 (eB₄ p))
      (fun p hcp => by
        rw [hgl_eq p]
        have hle := (hcBasis_supp g.1 (eB₄ p) hcp).2
        have hlt : eB₄ p < g.1 := lt_of_le_of_ne hle fun heq => hg_notB₄ (heq ▸ heB₄_mem p)
        exact hlt)
      (uOp g.1.1 g.1.isLt) (vOp g.1.1 g.1.isLt) hg_deg2.1 hg_deg2.2
      (fun h3 => hg_not3_Vstar (by
        have hfn : (fun z : Vstar => P.wireZ2 ⟨N + g.1.1, by omega⟩ z.1) =
            fun z : Vstar => (fun w : Vsub => uOp g.1.1 g.1.isLt w.1.1 * vOp g.1.1 g.1.isLt w.1.1) (eVS.symm z) :=
          funext fun z => hgate g.1.1 g.1.isLt ⟨z.1, hVstar_le z.2⟩
        rw [hfn]; exact isDegLe_comp_add eVS.symm (fun x y => eVS.symm.map_add x y) h3))
      (by
        have hfn : (fun z : Vsub => uOp g.1.1 g.1.isLt z.1.1 * vOp g.1.1 g.1.isLt z.1.1 +
              ∑ p : Fin B₄.card, (cBasis g.1 (eB₄ p) * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1) =
            fun z : Vsub => δ g.1 z.1.1 := by
          funext z; rw [hδ_def g.1 z.1.1, hgate g.1.1 g.1.isLt z.1]; congr 1
          refine Finset.sum_bij (fun p _ => eB₄ p) (fun p _ => heB₄_mem p) (fun _ _ _ _ h => eB₄.injective h)
            (fun b hb => by obtain ⟨p, hp⟩ := heB₄_range b hb; exact ⟨p, Finset.mem_univ p, hp⟩)
            (fun p _ => by rw [mul_assoc, hopB_left p z.1.1, hopB_right p z.1.1, ← hgate (eB₄ p).1 (eB₄ p).isLt z.1])
        rw [hfn]; exact isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hδ_deg3_V₀ g.1))
  choose lamL lamR ℓL ℓR cL cR hlamL_supp hlamR_supp hminor hℓL hℓR hMtot_symm using hHeavy_factor
  let eH : Fin Heavy.card ≃ Heavy := (finCongr (Fintype.card_coe Heavy).symm).trans (Fintype.equivFin Heavy).symm
  let qδ : Fin Heavy.card → ((Vstar → ZMod 2) ⧸ degLeSubmodule Vstar 2) := fun idx =>
    Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δ (eH idx).1 z.1)
  obtain ⟨I₂_idx, hI₂_li, hI₂_span, hI₂_card_eq⟩ := chronological_basis_subset (K := ZMod 2) qδ
  let d_diff : ℕ := I₂_idx.card
  let K_B : Submodule (ZMod 2) Vsub := ⨅ κ : Fin (2 * B₄.card), LinearMap.ker (LtailB κ)
  let K_I₂ : Submodule (ZMod 2) Vsub :=
    (⨅ h : I₂_idx, LinearMap.ker (ℓL (eH h.1))) ⊓ (⨅ h : I₂_idx, LinearMap.ker (ℓR (eH h.1)))
  let K_tot : Submodule (ZMod 2) Vsub := K_B ⊓ K_I₂
  have hmem_K_tot : ∀ z : Vsub, z ∈ K_tot ↔
      (∀ κ, LtailB κ z = 0) ∧ (∀ h : I₂_idx, ℓL (eH h.1) z = 0) ∧ (∀ h : I₂_idx, ℓR (eH h.1) z = 0) := by
    intro z
    simp only [K_tot, K_B, K_I₂, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  let W₂ : Submodule (ZMod 2) (Fin N → ZMod 2) := (K_tot.map Vsub.subtype).map V₀.subtype
  have hW₂_le_Vstar : W₂ ≤ Vstar := by
    rintro _ ⟨x, ⟨z, _, rfl⟩, rfl⟩; exact hVsub_mem z
  have hW₂_le_V₀ : W₂ ≤ V₀ := le_trans hW₂_le_Vstar hVstar_le
  have hW₂_dim : finrank (ZMod 2) W₂ = finrank (ZMod 2) K_tot := by
    dsimp only [W₂]; rw [Submodule.finrank_map_subtype_eq V₀, Submodule.finrank_map_subtype_eq Vsub]
  have hW₂_codim : finrank (ZMod 2) V₀ - finrank (ZMod 2) W₂ ≤ 4 * t₄ ^ 2 + 8 * t₄ + 2 * d_diff := by
    let eI₂ : Fin d_diff ≃ I₂_idx := (finCongr (Fintype.card_coe I₂_idx).symm).trans (Fintype.equivFin I₂_idx).symm
    let allL : Fin (2 * B₄.card + d_diff + d_diff) → (Vsub →ₗ[ZMod 2] ZMod 2) := fun i =>
      if h1 : i.1 < 2 * B₄.card then LtailB ⟨i.1, h1⟩
      else if h2 : i.1 < 2 * B₄.card + d_diff then ℓL (eH (eI₂ ⟨i.1 - 2 * B₄.card, by omega⟩).1)
      else ℓR (eH (eI₂ ⟨i.1 - (2 * B₄.card + d_diff), by omega⟩).1)
    let eVstar := (Module.finBasis (ZMod 2) Vstar).equivFun
    let eVsub : Vsub ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) Vstar) → ZMod 2) := eVS.trans eVstar
    let Φ : (Fin (finrank (ZMod 2) Vstar) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * B₄.card + d_diff + d_diff) → ZMod 2) :=
      { toFun := fun v i => allL i (eVsub.symm v)
        map_add' := fun x y => funext fun i => by rw [map_add, map_add]; rfl
        map_smul' := fun c x => funext fun i => by rw [map_smul, map_smul]; rfl }
    have hker_le : (LinearMap.ker Φ).map eVsub.symm.toLinearMap ≤ K_tot := by
      rintro _ ⟨v, hv, rfl⟩; have hall : ∀ i, allL i (eVsub.symm v) = 0 := fun i => congrFun hv i
      refine (hmem_K_tot (eVsub.symm v)).mpr ⟨fun κ => by have h1 := hall ⟨κ.1, by omega⟩; dsimp only [allL] at h1; simp only [κ.isLt, ↓reduceDIte] at h1; exact h1,
        fun h => by have h1 := hall ⟨2 * B₄.card + (eI₂.symm h).1, by have := (eI₂.symm h).isLt; omega⟩; dsimp only [allL] at h1
                    have hna : ¬ 2 * B₄.card + (eI₂.symm h).1 < 2 * B₄.card := by omega
                    have hnb : 2 * B₄.card + (eI₂.symm h).1 < 2 * B₄.card + d_diff := by have := (eI₂.symm h).isLt; omega
                    simp only [hna, hnb, ↓reduceDIte] at h1
                    rwa [show (⟨2 * B₄.card + (eI₂.symm h).1 - 2 * B₄.card, by omega⟩ : Fin d_diff) = eI₂.symm h from Fin.ext (by dsimp only; omega), Equiv.apply_symm_apply] at h1,
        fun h => by have h1 := hall ⟨2 * B₄.card + d_diff + (eI₂.symm h).1, by have := (eI₂.symm h).isLt; omega⟩; dsimp only [allL] at h1
                    have hna : ¬ 2 * B₄.card + d_diff + (eI₂.symm h).1 < 2 * B₄.card := by omega
                    have hnb : ¬ 2 * B₄.card + d_diff + (eI₂.symm h).1 < 2 * B₄.card + d_diff := by omega
                    simp only [hna, hnb, ↓reduceDIte] at h1
                    rwa [show (⟨2 * B₄.card + d_diff + (eI₂.symm h).1 - (2 * B₄.card + d_diff), by omega⟩ : Fin d_diff) = eI₂.symm h from Fin.ext (by dsimp only; omega), Equiv.apply_symm_apply] at h1⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ; rw [Module.finrank_fin_fun] at hrn
    have hrg : finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * B₄.card + d_diff + d_diff := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Φ)
    have hmono := Submodule.finrank_mono hker_le; rw [eVsub.symm.finrank_map_eq] at hmono
    have h1 := Submodule.finrank_mono hVstar_le; have h2 : finrank (ZMod 2) K_tot ≤ finrank (ZMod 2) Vstar := by rw [hVstar_dim]; exact Submodule.finrank_le K_tot
    rw [hW₂_dim]; omega
  let Fcub : Heavy → Fin (2 * B₄.card) → (Vsub →ₗ[ZMod 2] ZMod 2) := fun g a =>
    lamL g a • ℓR g + lamR g a • ℓL g +
    ∑ p : Fin B₄.card, (cBasis g.1 (eB₄ p) * lamB (leftIdx p) a) • LtailB (rightIdx p) +
    ∑ p : Fin B₄.card, (cBasis g.1 (eB₄ p) * lamB (rightIdx p) a) • LtailB (leftIdx p)
  have hδ_Vsub_id : ∀ (g : Heavy) (z : Vsub),
      δ g.1 z.1.1 =
        (ℓL g z + cL g) * (ℓR g z + cR g) +
        (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) *
          (LtailB (rightIdx p) z + ctailB (rightIdx p)))) +
        (∑ a ∈ J, Fcub g a z * opB a z.1.1) +
        (∑ a ∈ J,
          ((lamL g a * lamR g a + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) a) +
            lamL g a * cR g + cL g * lamR g a +
            (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * ctailB (rightIdx p)) +
            (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ctailB (leftIdx p) * lamB (rightIdx p) a)) * opB a z.1.1) := by
    intro g z
    have hδ_exp : δ g.1 z.1.1 = uOp g.1.1 g.1.isLt z.1.1 * vOp g.1.1 g.1.isLt z.1.1 +
        ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * (opB (leftIdx p) z.1.1 * opB (rightIdx p) z.1.1) := by
      rw [hδ_def g.1 z.1.1, hgate g.1.1 g.1.isLt z.1]; congr 1
      symm
      refine Finset.sum_bij (fun p _ => eB₄ p) (fun p _ => heB₄_mem p) (fun _ _ _ _ h => eB₄.injective h)
        (fun b hb => by obtain ⟨p, hp⟩ := heB₄_range b hb; exact ⟨p, Finset.mem_univ p, hp⟩)
        (fun p _ => by rw [hopB_left p z.1.1, hopB_right p z.1.1, ← hgate (eB₄ p).1 (eB₄ p).isLt z.1])
    rw [hδ_exp]
    have hid := heavy_delta_algebraic_identity J (fun κ (w : Vsub) => opB κ w.1.1) lamB
      (fun κ w => LtailB κ w) ctailB htailB leftIdx rightIdx
      (fun w => uOp g.1.1 g.1.isLt w.1.1) (fun w => vOp g.1.1 g.1.isLt w.1.1)
      (fun p => cBasis g.1 (eB₄ p)) (lamL g) (lamR g) (fun w => ℓL g w) (fun w => ℓR g w)
      (cL g) (cR g) (hℓL g) (hℓR g) (hMtot_symm g) z
    rw [hid]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [Fcub]; simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hδ_mod_deg2 : ∀ g : Heavy, IsDegLe 2 (fun z : Vsub => δ g.1 z.1.1 + ∑ a ∈ J, Fcub g a z * opB a z.1.1) := fun g => by
    have hfn : (fun z : Vsub => δ g.1 z.1.1 + ∑ a ∈ J, Fcub g a z * opB a z.1.1) =
        fun z : Vsub => (ℓL g z + cL g) * (ℓR g z + cR g) +
          (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) *
            (LtailB (rightIdx p) z + ctailB (rightIdx p)))) +
          (∑ a ∈ J,
            ((lamL g a * lamR g a + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) a) +
              lamL g a * cR g + cL g * lamR g a +
              (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * ctailB (rightIdx p)) +
              (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ctailB (leftIdx p) * lamB (rightIdx p) a)) * opB a z.1.1) := by
      funext z; rw [hδ_Vsub_id g z]
      have hrearr : ∀ t1 t2 f q : ZMod 2, (t1 + t2 + f + q) + f = t1 + t2 + q := fun t1 t2 f q => by
        calc (t1 + t2 + f + q) + f = (t1 + t2 + q) + (f + f) := by ring
          _ = t1 + t2 + q := by rw [zmod2_add_self, add_zero]
      exact hrearr _ _ _ _
    rw [hfn]
    refine isDegLe_add (isDegLe_add ?_ ?_) ?_
    · exact isDegLe_aff_mul_aff (ℓL g) (ℓR g) (cL g) (cR g)
    · exact isDegLe_sum Finset.univ _ fun p _ => isDegLe_smul _
        (isDegLe_aff_mul_aff (LtailB (leftIdx p)) (LtailB (rightIdx p)) (ctailB (leftIdx p)) (ctailB (rightIdx p)))
    · exact isDegLe_sum J _ fun a _ => isDegLe_smul _ (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 a))
  have hℓ_zero_Ktot : ∀ (g : Heavy) (z : Vsub), z ∈ K_tot → ℓL g z = 0 ∧ ℓR g z = 0 := fun g z hz => by
    have hres := heavy_tails_vanish_on_Ktot V₀ Vstar Vsub hVsub_mem
      opB hopB_deg2 Bop hBopRaw J eJ hωJ_rk46 lamB LtailB leftIdx rightIdx
      (fun idx p => cBasis (eH idx).1 (eB₄ p)) (fun idx => δ (eH idx).1)
      (fun idx => lamL (eH idx)) (fun idx => lamR (eH idx))
      (fun idx => ℓL (eH idx)) (fun idx => ℓR (eH idx))
      (fun idx => hminor (eH idx)) I₂_idx
      (fun idx => by obtain ⟨μ, _, hμ⟩ := hI₂_span idx; exact ⟨μ, hμ⟩)
      (fun idx => Fcub (eH idx)) (fun _ _ => rfl) (fun idx => hδ_mod_deg2 (eH idx))
      (eH.symm g) z
      (fun κ => ((hmem_K_tot z).mp hz).1 κ)
      (fun h hh => ⟨((hmem_K_tot z).mp hz).2.1 ⟨h, hh⟩, ((hmem_K_tot z).mp hz).2.2 ⟨h, hh⟩⟩)
    simpa only [Equiv.apply_symm_apply] using hres
  let cH : Heavy → ZMod 2 := fun g =>
    cL g * cR g + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * (ctailB (leftIdx p) * ctailB (rightIdx p))
  let etaH : Heavy → Fin (2 * B₄.card) → ZMod 2 := fun g a =>
    (lamL g a * lamR g a + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) a) +
      lamL g a * cR g + cL g * lamR g a +
      (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * ctailB (rightIdx p)) +
      (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ctailB (leftIdx p) * lamB (rightIdx p) a)
  have hδ_W₂ : ∀ (g : Heavy) (x : W₂), δ g.1 x.1 = cH g + ∑ a ∈ J, etaH g a * opB a x.1 := by
    intro g x
    rcases x.2 with ⟨x₀, ⟨z, hz_K, hzx₀⟩, hx₀x⟩
    have hzx : z.1.1 = x.1 := by change V₀.subtype (Vsub.subtype z) = x.1; rw [hzx₀, hx₀x]
    have hKz_B : ∀ κ, LtailB κ z = 0 := fun κ => ((hmem_K_tot z).mp hz_K).1 κ
    have ⟨hℓLz, hℓRz⟩ := hℓ_zero_Ktot g z hz_K
    rw [← hzx, hδ_Vsub_id g z]
    have hF0 : ∑ a ∈ J, Fcub g a z * opB a z.1.1 = 0 :=
      Finset.sum_eq_zero fun a _ => by
        dsimp only [Fcub]
        simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          hKz_B, hℓLz, hℓRz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [hℓLz, hℓRz, hKz_B, zero_add, hF0, add_zero]; rfl
  have hetaH_lt : ∀ (g : Heavy) (a : Fin (2 * B₄.card)), a ∈ J → etaH g a ≠ 0 → (gateOfB a).1 < g.1.1 := by
    intro g a _ heta_ne; by_contra hge
    have hL0 : lamL g a = 0 := by by_contra hne; exact hge (hlamL_supp g a hne).2
    have hR0 : lamR g a = 0 := by by_contra hne; exact hge (hlamR_supp g a hne).2
    have hB0 : ∀ p : Fin B₄.card, cBasis g.1 (eB₄ p) ≠ 0 → lamB (leftIdx p) a = 0 ∧ lamB (rightIdx p) a = 0 := fun p hcp => by
      have hp_lt : eB₄ p < g.1 := lt_of_le_of_ne (hcBasis_supp g.1 (eB₄ p) hcp).2 fun heq =>
        (Finset.mem_filter.mp g.2).2.2 (heq ▸ heB₄_mem p)
      constructor
      · by_contra hne; have hle := hgateOfB_mono (hlamB_supp (leftIdx p) a hne).2
        rw [hgl_eq p] at hle; exact hge (lt_of_le_of_lt hle hp_lt)
      · by_contra hne; have hle := hgateOfB_mono (hlamB_supp (rightIdx p) a hne).2
        rw [hgr_eq p] at hle; exact hge (lt_of_le_of_lt hle hp_lt)
    apply heta_ne; dsimp only [etaH]
    have hs1 : ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) a = 0 :=
      Finset.sum_eq_zero fun p _ => by by_cases h : cBasis g.1 (eB₄ p) = 0; · simp [h]
                                       · rw [(hB0 p h).1, mul_zero, zero_mul]
    have hs2 : ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * ctailB (rightIdx p) = 0 :=
      Finset.sum_eq_zero fun p _ => by by_cases h : cBasis g.1 (eB₄ p) = 0; · simp [h]
                                       · rw [(hB0 p h).1, mul_zero, zero_mul]
    have hs3 : ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ctailB (leftIdx p) * lamB (rightIdx p) a = 0 :=
      Finset.sum_eq_zero fun p _ => by by_cases h : cBasis g.1 (eB₄ p) = 0; · simp [h]
                                       · rw [(hB0 p h).2, mul_zero]
    rw [hL0, hR0, hs1, hs2, hs3]; ring
  have hopB_W₂ : ∀ κ (x : W₂), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1 := fun κ x => by
    rcases x.2 with ⟨x₀, ⟨z, hz_K, hzx₀⟩, hx₀x⟩
    have hzx : z.1.1 = x.1 := by change V₀.subtype (Vsub.subtype z) = x.1; rw [hzx₀, hx₀x]
    have hKz_B : LtailB κ z = 0 := ((hmem_K_tot z).mp hz_K).1 κ
    rw [← hzx, htailB κ z, hKz_B, zero_add]
  have hωJ_rk_comap : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)) := by
    intro c hc; rw [hVsub_eq_comap]; have := hωJ_rk46 c hc; omega
  have hlamB_eq_comap : ∀ κ, ((Bop κ).restrict (Vstar.comap V₀.subtype)).bilin =
      ∑ a ∈ J, lamB κ a • ((Bop a).restrict (Vstar.comap V₀.subtype)).bilin := by
    rw [hVsub_eq_comap]; exact hlamB_eq
  have hchron_elim := chronological_elim_heavy_and_basis P V₀ Vstar W₂ hVstar_le hW₂_le_V₀ L₁ L₂
    B₄ eB₄ heB₄_mem heB₄_range cBasis hcBasis_supp δ hδ_def hδ_deg3_V₀
    gateOfB hgateOfB_mono opB hopB_def hopB_deg2 Bop hBopRaw J eJ hωJ_rk_comap
    lamB hlamB_supp hlamB_eq_comap ctailB hopB_W₂ leftIdx rightIdx hgl_eq hgr_eq
    (fun p x => by rw [hopB_left p x.1, hopB_right p x.1, ← hgate (eB₄ p).1 (eB₄ p).isLt x])
    Heavy (fun g => by simp only [Heavy, Finset.mem_filter, Finset.mem_univ, true_and]) cH etaH hδ_W₂ hetaH_lt
  have hdeg3_ops : ∀ (g : ℕ) (hg : g < m),
      IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
      IsDegLe 3 (fun z : Vstar => uOp g hg z.1) ∧ IsDegLe 3 (fun z : Vstar => vOp g hg z.1) := fun g hg _ => by
    rcases hbranch g hg with ⟨_, hu3, hv3⟩ | ⟨hu2, hv2⟩
    · exact ⟨isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hu3,
        isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hv3⟩
    · exact ⟨isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hu2),
        isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hv2)⟩
  obtain ⟨P', hP'_good, hP'_bad, hP'_deg3, hP'_elim⟩ :=
    build_deg3_program_from_elim_on P V₀ Vstar W₂ hVstar_le hW₂_le_Vstar L₁ L₂ hgate hdeg3_ops hchron_elim
  have hd_diff_and_dim : d_diff ≤ degQuotDimOn P 2 V₀ ∧ degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - d_diff := by
    refine quotient_dim_rank_nullity_drop P P' V₀ Vstar W₂ hVstar_le hW₂_le_Vstar
      hP'_good hP'_bad I₂_idx (fun idx => δ (eH idx).1) ?_ ?_ hI₂_li
    · intro h
      let coeff : Fin (N + m) → ZMod 2 := fun j =>
        (if j.1 = N + (eH h.1).1.1 then 1 else 0) +
        (if hj : N ≤ j.1 ∧ j.1 - N < m then
          if (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄ then cBasis (eH h.1).1 ⟨j.1 - N, hj.2⟩ else 0 else 0)
      have hfn : (fun z : Vstar => δ (eH h.1).1 z.1) =
          fun z : Vstar => (0 : ZMod 2) + ∑ j : Fin (N + m), coeff j * P.wireZ2 j z.1 := by
        funext z; rw [zero_add, hδ_def (eH h.1).1 z.1]
        have h1 : (∑ j : Fin (N + m), coeff j * P.wireZ2 j z.1) =
            (∑ j : Fin (N + m), (if j.1 = N + (eH h.1).1.1 then (1 : ZMod 2) else 0) * P.wireZ2 j z.1) +
            (∑ j : Fin (N + m), (if hj : N ≤ j.1 ∧ j.1 - N < m then
              if (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄ then cBasis (eH h.1).1 ⟨j.1 - N, hj.2⟩ else 0 else 0) * P.wireZ2 j z.1) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [coeff]; ring
        rw [h1]
        have hL : (∑ j : Fin (N + m), (if j.1 = N + (eH h.1).1.1 then (1 : ZMod 2) else 0) * P.wireZ2 j z.1) =
            P.wireZ2 ⟨N + (eH h.1).1.1, by omega⟩ z.1 := by
          rw [Finset.sum_eq_single ⟨N + (eH h.1).1.1, by omega⟩]
          · simp
          · intro j _ hj; have : j.1 ≠ N + (eH h.1).1.1 := fun h => hj (Fin.ext h); simp [this]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        have hR : (∑ j : Fin (N + m), (if hj : N ≤ j.1 ∧ j.1 - N < m then
              if (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄ then cBasis (eH h.1).1 ⟨j.1 - N, hj.2⟩ else 0 else 0) * P.wireZ2 j z.1) =
            ∑ b ∈ B₄, cBasis (eH h.1).1 b * P.wireZ2 ⟨N + b.1, by omega⟩ z.1 := by
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) =>
                    ∃ hj : N ≤ j.1 ∧ j.1 - N < m, (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄),
                    (if hj : N ≤ j.1 ∧ j.1 - N < m then
                      if (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄ then cBasis (eH h.1).1 ⟨j.1 - N, hj.2⟩ else 0 else 0) *
                      P.wireZ2 j z.1 := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                by_cases hc : N ≤ j.1 ∧ j.1 - N < m
                · have hn : (⟨j.1 - N, hc.2⟩ : Fin m) ∉ B₄ := fun hm => hj ⟨hc, hm⟩; simp [hc, hn]
                · simp [hc]
            _ = _ := by
                symm; refine Finset.sum_bij (fun b _ => (⟨N + b.1, by omega⟩ : Fin (N + m))) ?_ ?_ ?_ ?_
                · intro b hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
                  have heq : (⟨(⟨N + b.1, by omega⟩ : Fin (N + m)).1 - N, by dsimp only; omega⟩ : Fin m) = b :=
                    Fin.ext (by dsimp only; omega)
                  rwa [heq]
                · intro _ _ _ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
                · intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨⟨hN, hlt⟩, hmem⟩
                  exact ⟨⟨j.1 - N, hlt⟩, hmem, Fin.ext (by dsimp only; omega)⟩
                · intro b hb
                  have hc : N ≤ N + b.1 ∧ N + b.1 - N < m := ⟨by omega, by omega⟩
                  simp [hc, hb]
        rw [hL, hR]
      rw [hfn]; exact affine_wire_comb_mem_degQuot_span P Vstar 0 coeff
    · intro h
      have hfn : (fun x : W₂ => δ (eH h.1).1 x.1) = fun x : W₂ => cH (eH h.1) + ∑ a ∈ J, etaH (eH h.1) a * opB a x.1 :=
        funext fun x => hδ_W₂ (eH h.1) x
      rw [hfn]
      exact isDegLe_add (isDegLe_const 2 _) (isDegLe_sum J _ fun a _ =>
        isDegLe_smul _ (isDegLe_comp_add (fun x : W₂ => (⟨x.1, hW₂_le_V₀ x.2⟩ : V₀)) (fun _ _ => rfl) (hopB_deg2 a)))
  have hqs_zero : IsQuadShiftedQuarticQuotientOn P V₀ → d_diff = 0 := fun hqs => by
    have hqδ0 : ∀ idx : Fin Heavy.card, qδ idx = 0 := fun idx => by
      rw [Submodule.Quotient.mk_eq_zero]
      have hg_not3_Vstar := (Finset.mem_filter.mp (eH idx).2).2.1
      have hg_notB₄ := (Finset.mem_filter.mp (eH idx).2).2.2
      have hg_not3_V₀ : ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + (eH idx).1.1, by omega⟩ x.1) := fun h3 =>
        hg_not3_Vstar (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)
      let cFull : Fin m → ZMod 2 := fun b => if b ∈ B₄ then cBasis (eH idx).1 b else 0
      have hδ_eq : ∀ x : V₀, δ (eH idx).1 x.1 =
          P.wireZ2 ⟨N + (eH idx).1.1, by omega⟩ x.1 + ∑ b : Fin m, cFull b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1 := fun x => by
        rw [hδ_def (eH idx).1 x.1]; congr 1; symm
        calc _ = ∑ b ∈ B₄, cFull b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1 := by
              symm; refine Finset.sum_subset (Finset.subset_univ B₄) fun b _ hb => by simp [cFull, hb]
          _ = _ := Finset.sum_congr rfl fun b hb => by simp [cFull, hb]
      have hsupp : ∀ b : Fin m, cFull b ≠ 0 →
          b < (eH idx).1 ∧ ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1) := fun b hb => by
        have hbB : b ∈ B₄ := by by_contra hnot; exact hb (by simp [cFull, hnot])
        have hcb : cBasis (eH idx).1 b ≠ 0 := by simpa [cFull, hbB] using hb
        exact ⟨lt_of_le_of_ne (hcBasis_supp (eH idx).1 b hcb).2 fun heq => hg_notB₄ (heq ▸ hbB), hB₄_not3 b hbB⟩
      have hfn : (fun x : V₀ => δ (eH idx).1 x.1) =
          fun x : V₀ => P.wireZ2 ⟨N + (eH idx).1.1, by omega⟩ x.1 + ∑ b : Fin m, cFull b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1 :=
        funext hδ_eq
      have hδ2_V₀ : IsDegLe 2 (fun x : V₀ => δ (eH idx).1 x.1) := by
        rw [hfn]; exact hqs (eH idx).1 cFull hg_not3_V₀ hsupp (by rw [← hfn]; exact hδ_deg3_V₀ _)
      exact isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hδ2_V₀
    have hsp_bot : Submodule.span (ZMod 2) (Set.range qδ) = ⊥ :=
      Submodule.span_eq_bot.mpr (by rintro _ ⟨idx, rfl⟩; exact hqδ0 idx)
    change I₂_idx.card = 0; rw [hI₂_card_eq, hsp_bot, finrank_bot]
  exact ⟨W₂, P', d_diff, hW₂_le_V₀, hd_diff_and_dim.1, hqs_zero, hW₂_codim, hP'_deg3,
    hd_diff_and_dim.2, fun i => by
      by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1)
      · exact Or.inl (hP'_good i h3)
      · exact Or.inr (hP'_bad i h3),
    fun c₀ α h3 => hP'_elim c₀ α (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)⟩

/-- Shared helper: peels a bank of `k` quadratic functions `opB` (with polar forms `Bop`) on `V₀`
to `min_rank ≥ 2 * (a * |J| + b + 1)` on `Vsub ≤ V₀` (`Vstar = Vsub.map V₀.subtype`), returning
an opaque chronological basis `J` and affine tails `(LtailB, ctailB)` with zero duplicate code. -/
lemma peel_alt2_ops_on_subspace {N k : ℕ}
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (opB : Fin k → (Fin N → ZMod 2) → ZMod 2)
    (Bop : Fin k → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (a b : ℕ) :
    ∃ (Vsub : Submodule (ZMod 2) V₀) (Vstar : Submodule (ZMod 2) (Fin N → ZMod 2))
      (J : Finset (Fin k)) (eJ : Fin J.card ≃ J)
      (lamB : Fin k → Fin k → ZMod 2)
      (LtailB : Fin k → (Vsub →ₗ[ZMod 2] ZMod 2))
      (ctailB : Fin k → ZMod 2) (s₀ : ℕ),
      s₀ ≤ k ∧ Vstar ≤ V₀ ∧ finrank (ZMod 2) Vstar = finrank (ZMod 2) Vsub ∧
      Vstar.comap V₀.subtype = Vsub ∧
      finrank (ZMod 2) V₀ - finrank (ZMod 2) Vstar ≤ a * (s₀ * (s₀ + 1) / 2) + b * s₀ ∧
      (∀ z : Vsub, z.1.1 ∈ Vstar) ∧
      (∀ c : Fin J.card → ZMod 2, c ≠ 0 →
        2 * (a * J.card + b + 1) ≤ finrank (ZMod 2) (LinearMap.range
          (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin))) ∧
      (∀ κ a', lamB κ a' ≠ 0 → a' ∈ J ∧ a' ≤ κ) ∧
      (∀ κ, ((Bop κ).restrict Vsub).bilin = ∑ a' ∈ J, lamB κ a' • ((Bop a').restrict Vsub).bilin) ∧
      (∀ κ (z : Vsub), opB κ z.1.1 = LtailB κ z + ctailB κ + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1) := by
  classical
  let s₀ : ℕ := finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range fun κ : Fin k => ((Bop κ).restrict (⊤ : Submodule (ZMod 2) V₀)).bilin))
  have hs₀_le : s₀ ≤ k :=
    le_trans (finrank_span_range_le_card
      (fun κ : Fin k => ((Bop κ).restrict (⊤ : Submodule (ZMod 2) V₀)).bilin)) (by simp)
  obtain ⟨Vsub, _, hVsub_codim, hVsub_min⟩ := peel_alt2_span_to_min_rank_add Bop a b s₀ ⊤ rfl
  rw [finrank_top] at hVsub_codim
  let Vstar : Submodule (ZMod 2) (Fin N → ZMod 2) := Vsub.map V₀.subtype
  have hVstar_le : Vstar ≤ V₀ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hVstar_dim : finrank (ZMod 2) Vstar = finrank (ZMod 2) Vsub := Submodule.finrank_map_subtype_eq V₀ Vsub
  have hVsub_eq_comap : Vstar.comap V₀.subtype = Vsub := by
    ext z; simp only [Submodule.mem_comap, Vstar, Submodule.mem_map, Submodule.coe_subtype]
    exact ⟨fun ⟨w, hw, heq⟩ => (Subtype.ext heq) ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  obtain ⟨J, hJ_li, hJ_span, hJ_card⟩ :=
    chronological_basis_subset (K := ZMod 2) (fun κ : Fin k => ((Bop κ).restrict Vsub).bilin)
  choose lamB hlamB_supp hlamB_eq using hJ_span
  have hex_affB : ∀ κ : Fin k,
      ∃ (L : Vsub →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
        ∀ z : Vsub, opB κ z.1.1 = L z + c + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1 := fun κ => by
    let diff : Vsub → ZMod 2 := fun z => opB κ z.1.1 + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1
    have hpf0 : ∀ x y : Vsub, polarForm diff x y = 0 := fun x y => by
      have h1 : polarForm diff x y = polarForm (fun z : Vsub => opB κ z.1.1) x y +
          ∑ a' ∈ J, lamB κ a' * polarForm (fun z : Vsub => opB a' z.1.1) x y := by
        change polarForm ((fun z : Vsub => opB κ z.1.1) + fun z : Vsub => ∑ a' ∈ J, lamB κ a' * opB a' z.1.1) x y = _
        rw [polarForm_add_fn, polarForm_sum_fn]; congr 1; exact Finset.sum_congr rfl fun a' _ => polarForm_smul_fn _ _ _ _
      rw [h1]
      have hB : ∀ j, polarForm (fun z : Vsub => opB j z.1.1) x y = ((Bop j).restrict Vsub).bilin x y :=
        fun j => (hBopRaw j x.1 y.1).symm
      simp_rw [hB]
      have hlin := LinearMap.congr_fun (LinearMap.congr_fun (hlamB_eq κ) x) y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hlin
      rw [hlin, zmod2_add_self]
    obtain ⟨L, c, hLc⟩ := (polarForm_eq_zero_iff_affine diff).mp hpf0
    exact ⟨L, c, fun z => by
      calc opB κ z.1.1 = diff z + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1 := by
            dsimp only [diff]; rw [add_assoc, zmod2_add_self, add_zero]
        _ = L z + c + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1 := by rw [hLc z]⟩
  choose LtailB ctailB htailB using hex_affB
  let eJ : Fin J.card ≃ J := (finCongr (Fintype.card_coe J).symm).trans (Fintype.equivFin J).symm
  have hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * (a * J.card + b + 1) ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)) := by
    intro c hc
    have hmem : (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin) ∈
        Submodule.span (ZMod 2) (Set.range fun κ : Fin k => ((Bop κ).restrict Vsub).bilin) :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eJ idx).1, rfl⟩)
    have hne : (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin) ≠ 0 := by
      intro h0; apply hc; funext idx
      have hli_c : ∑ j : J, c (eJ.symm j) • ((Bop j.1).restrict Vsub).bilin = 0 := by
        rw [← h0, ← Equiv.sum_comp eJ]; exact Finset.sum_congr rfl fun i _ => by simp
      simpa using (Fintype.linearIndependent_iff.mp hJ_li) (fun j => c (eJ.symm j)) hli_c (eJ idx)
    have h := hVsub_min _ hmem hne; rw [← hJ_card] at h; exact h
  exact ⟨Vsub, Vstar, J, eJ, lamB, LtailB, ctailB, s₀, hs₀_le, hVstar_le, hVstar_dim, hVsub_eq_comap,
    by rw [hVstar_dim]; exact hVsub_codim, fun z => Submodule.mem_map.mpr ⟨z.1, z.2, rfl⟩,
    hωJ_rk, hlamB_supp, hlamB_eq, htailB⟩

/-- **`[CORE QUOTIENT-DIMENSION DEGREE-4 COLLAPSE ENGINE — QUOTIENT-DIM VARIANT OF B2.4]`:**
For ANY `P : MCProgram N m`, ANY starting subspace `V₀ ≤ 𝔽₂^N` satisfying
`IsDeg3OrUnstructured22ProgramOn P V₀` and `degQuotDimOn P 3 V₀ ≤ t₄` (**arbitrarily many `(2, 2)`
degree-4 gates!**), constructs `W₂ ≤ V₀`, a pure degree-3 program `P' : MCProgram N m` on `W₂`,
and `d_diff ≤ degQuotDimOn P 2 V₀` (`IsQuadShiftedQuarticQuotientOn P V₀ → d_diff = 0`) with:
- `finrank V₀ - finrank W₂ ≤ 4 * t₄² + 8 * t₄ + 2 * d_diff`,
- `degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - d_diff`,
- every wire of `P'` is `IsDegLe 3` on `W₂`, and
- every `IsDegLe 3` affine wire combination of `P` on `V₀` equals an affine wire combination of `P'` on `W₂`! -/
theorem quotient_dim_deg4_collapse_to_deg3_subspace {N m t₄ : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (h22 : IsDeg3OrUnstructured22ProgramOn P V₀)
    (hdim3 : degQuotDimOn P 3 V₀ ≤ t₄) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m) (d_diff : ℕ),
      W₂ ≤ V₀ ∧
      d_diff ≤ degQuotDimOn P 2 V₀ ∧
      (IsQuadShiftedQuarticQuotientOn P V₀ → d_diff = 0) ∧
      finrank (ZMod 2) V₀ - finrank (ZMod 2) W₂ ≤ 4 * t₄ ^ 2 + 8 * t₄ + 2 * d_diff ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - d_diff ∧
      (∀ i : Fin (N + m),
        (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : V₀ => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  choose L₁ L₂ hgate hbranch using h22
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  -- Step 1: Chronological basis `B₄ ⊆ Fin m` of gate wires mod `RM(3)(V₀)` (`|B₄| ≤ t₄`).
  let q3 : Fin m → ((V₀ → ZMod 2) ⧸ degLeSubmodule V₀ 3) := fun g =>
    Submodule.Quotient.mk (p := degLeSubmodule V₀ 3) (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1)
  obtain ⟨B₄, hB₄_li, hB₄_span, hB₄_card_eq⟩ := chronological_basis_subset (K := ZMod 2) q3
  have hB₄_card : B₄.card ≤ t₄ := by
    have hsp_le : Submodule.span (ZMod 2) (Set.range q3) ≤
        Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V₀ 3) (fun x : V₀ => P.wireZ2 i x.1)) :=
      Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨⟨N + g.1, by omega⟩, rfl⟩)
    have hle := Submodule.finrank_mono hsp_le
    unfold degQuotDimOn at hdim3; omega
  choose cBasis hcBasis_supp hcBasis_eq using hB₄_span
  have hB₄_not3 : ∀ b ∈ B₄, ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1) := fun b hb h3 => by
    have hq0 : q3 b = 0 := (Submodule.Quotient.mk_eq_zero (degLeSubmodule V₀ 3)).mpr h3
    exact hB₄_li.ne_zero ⟨b, hb⟩ hq0
  have hB₄_deg2 : ∀ b ∈ B₄,
      IsDegLe 2 (fun x : V₀ => uOp b.1 b.isLt x.1) ∧ IsDegLe 2 (fun x : V₀ => vOp b.1 b.isLt x.1) := fun b hb => by
    rcases hbranch b.1 b.isLt with ⟨h3, _, _⟩ | h2
    · exact absurd h3 (hB₄_not3 b hb)
    · exact h2
  let δ : Fin m → (Fin N → ZMod 2) → ZMod 2 := fun g x =>
    P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ B₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x
  have hδ_deg3_V₀ : ∀ g : Fin m, IsDegLe 3 (fun x : V₀ => δ g x.1) := fun g => by
    have hq : Submodule.Quotient.mk (p := degLeSubmodule V₀ 3) (fun x : V₀ => δ g x.1) = 0 := by
      have hfn : (fun x : V₀ => δ g x.1) =
          (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1) +
          ∑ b ∈ B₄, cBasis g b • (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1) := by
        funext x; simp [δ, Finset.sum_apply, smul_eq_mul]
      rw [hfn, Submodule.Quotient.mk_add]
      change q3 g + (degLeSubmodule V₀ 3).mkQ (∑ b ∈ B₄, cBasis g b • (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1)) = 0
      rw [map_sum]
      have hsum : (∑ b ∈ B₄, (degLeSubmodule V₀ 3).mkQ (cBasis g b • (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1))) =
          ∑ b ∈ B₄, cBasis g b • q3 b := Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
      rw [hsum, ← hcBasis_eq g]
      have h2 := add_smul (1 : ZMod 2) (1 : ZMod 2) (q3 g)
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h11, zero_smul, one_smul] at h2; exact h2.symm
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  -- Step 2: Peel basis operands `Bop` (`≤ 2 t₄`) to `min_rank ≥ 4s* + 6` in `≤ 4 t₄² + 6 t₄` cuts.
  let eB₄ : Fin B₄.card ↪o Fin m := B₄.orderEmbOfFin rfl
  let gateOfB : Fin (2 * B₄.card) → Fin m := fun κ => eB₄ ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOfB_mem : ∀ κ, gateOfB κ ∈ B₄ := fun κ => B₄.orderEmbOfFin_mem rfl ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * B₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1 := fun hle =>
    eB₄.monotone (show (⟨_ / 2, _⟩ : Fin B₄.card) ≤ ⟨_ / 2, _⟩ from Nat.div_le_div_right hle)
  let opB : Fin (2 * B₄.card) → (Fin N → ZMod 2) → ZMod 2 := fun κ =>
    if κ.1 % 2 = 0 then uOp (gateOfB κ).1 (gateOfB κ).isLt else vOp (gateOfB κ).1 (gateOfB κ).isLt
  have hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1) := fun κ => by
    dsimp only [opB]; split_ifs
    · exact (hB₄_deg2 (gateOfB κ) (hgateOfB_mem κ)).1
    · exact (hB₄_deg2 (gateOfB κ) (hgateOfB_mem κ)).2
  -- Step 2–3: Peel `Bop` (`≤ 2 t₄`) and produce opaque `(Vsub, Vstar, J, eJ, lamB, LtailB, ctailB)`.
  have hBop_ex : ∃ (Bop : Fin (2 * B₄.card) → Alt2FormOn V₀),
      ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y := by
    choose BopRaw hBopRaw using fun κ => polarForm_bilinear (hopB_deg2 κ)
    exact ⟨fun κ => ⟨BopRaw κ, fun x => by rw [hBopRaw κ x x, polarForm_self]⟩, hBopRaw⟩
  obtain ⟨Bop, hBopRaw⟩ := hBop_ex
  obtain ⟨Vsub, Vstar, J, eJ, lamB, LtailB, ctailB, s₀, hs₀_le_k, hVstar_le, hVstar_dim, hVsub_eq_comap,
    hVstar_codim0, hVsub_mem, hωJ_rk0, hlamB_supp, hlamB_eq, htailB⟩ :=
    peel_alt2_ops_on_subspace V₀ opB Bop hBopRaw 2 2
  have hVstar_codim : finrank (ZMod 2) V₀ - finrank (ZMod 2) Vstar ≤ 4 * t₄ ^ 2 + 6 * t₄ := by
    have hs₀_le : s₀ ≤ 2 * t₄ := by omega
    have h1 : 2 * (s₀ * (s₀ + 1) / 2) = s₀ * (s₀ + 1) := Nat.mul_div_cancel' (by
      rcases Nat.even_or_odd s₀ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (r + r + 1), by rw [hr]; ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by rw [hr]; ring⟩)
    have h2 : s₀ * (s₀ + 1) + 2 * s₀ ≤ (2 * t₄) * (2 * t₄ + 1) + 2 * (2 * t₄) := by
      have := Nat.mul_le_mul hs₀_le (show s₀ + 1 ≤ 2 * t₄ + 1 by omega); omega
    have h3 : (2 * t₄) * (2 * t₄ + 1) + 2 * (2 * t₄) = 4 * t₄ ^ 2 + 6 * t₄ := by ring
    omega
  have hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)) := fun c hc => by
    have := hωJ_rk0 c hc; omega
  -- Step 4–7: Delegate to `quotient_dim_collapse_from_peeled_basis`!
  let leftIdx : Fin B₄.card → Fin (2 * B₄.card) := fun p => ⟨2 * p.1, by have := p.isLt; omega⟩
  let rightIdx : Fin B₄.card → Fin (2 * B₄.card) := fun p => ⟨2 * p.1 + 1, by have := p.isLt; omega⟩
  have hgl_eq : ∀ p : Fin B₄.card, gateOfB (leftIdx p) = eB₄ p := fun p => by
    dsimp only [gateOfB, leftIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hgr_eq : ∀ p : Fin B₄.card, gateOfB (rightIdx p) = eB₄ p := fun p => by
    dsimp only [gateOfB, rightIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hopB_left : ∀ p x, opB (leftIdx p) x = uOp (eB₄ p).1 (eB₄ p).isLt x := fun p x => by
    have h1 : (leftIdx p).1 % 2 = 0 := by dsimp only [leftIdx]; omega
    dsimp only [opB]; split_ifs; rw [hgl_eq p]
  have hopB_right : ∀ p x, opB (rightIdx p) x = vOp (eB₄ p).1 (eB₄ p).isLt x := fun p x => by
    have h1 : (rightIdx p).1 % 2 ≠ 0 := by dsimp only [rightIdx]; omega
    dsimp only [opB]; split_ifs; · contradiction
    · rw [hgr_eq p]
  exact quotient_dim_collapse_from_peeled_basis P V₀ Vstar Vsub hVstar_le hVstar_dim hVsub_eq_comap
    hVstar_codim hVsub_mem L₁ L₂ hgate hbranch
    B₄ hB₄_card hB₄_not3 eB₄ (fun p => B₄.orderEmbOfFin_mem rfl p)
    (fun b hb => by rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin B₄ rfl] at hb; exact hb)
    cBasis hcBasis_supp δ (fun _ _ => rfl) hδ_deg3_V₀
    gateOfB hgateOfB_mono opB (fun κ x => by dsimp only [opB]; split_ifs <;> rfl) hopB_deg2 Bop hBopRaw J eJ hωJ_rk46
    lamB hlamB_supp hlamB_eq LtailB ctailB htailB leftIdx rightIdx hgl_eq hgr_eq hopB_left hopB_right

/-- Helper: connect ANY collapse engine `(W₂, P')` to `f2MMTensorRank` via `Track23` peeling! -/
lemma mm_tensor_rank_of_deg3_collapse {n h : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (W₂ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (P' : MCProgram (n * n + n * n) C.mcSize)
    (hP'_deg3 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1))
    (hcodim_tot : (n * n + n * n) - finrank (ZMod 2) W₂ + degQuotDimOn P' 2 W₂ ≤ h)
    (helim : ∀ (c₀ : ZMod 2) (α : Fin (n * n + n * n + C.mcSize) → ZMod 2),
      IsDegLe 3 (fun x : Fin (n * n + n * n) → ZMod 2 => c₀ + ∑ j, α j * C.program.wireZ2 j x) →
      ∃ (c' : ZMod 2) (β : Fin (n * n + n * n + C.mcSize) → ZMod 2),
        ∀ x : W₂, c₀ + ∑ j, α j * C.program.wireZ2 j x.1 = c' + ∑ j, β j * P'.wireZ2 j x.1) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ 3150 * C.mcSize := by
  let N := n * n + n * n
  obtain ⟨W₃, hW₃_le, hW₃_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₂) W₂ rfl hP'_deg3
  have hW₃_tot : N - finrank (ZMod 2) W₃ ≤ h := by
    have h1 : finrank (ZMod 2) W₂ ≤ N := by have := Submodule.finrank_le W₂; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₃ ≤ finrank (ZMod 2) W₂ := Submodule.finrank_mono hW₃_le
    omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₃ hW₃_tot G H ?_
  intro i j
  have hout_eq : ∀ x : Fin N → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (N + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1; rw [← h1]
    have h2 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j); rw [← h2]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]; rfl
  obtain ⟨c', β, hβ_W₂⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j)
  choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w : Fin (N + C.mcSize), β w * wcoeff w r, fun x y => ?_⟩
  have hfun_W₃ : (fun z : W₃ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
      (fun _ : W₃ => c') + (fun z : W₃ => ∑ w : Fin (N + C.mcSize), β w * P'.wireZ2 w z.1) := by
    funext z; rw [hout_eq z.1]; exact hβ_W₂ ⟨z.1, hW₃_le z.2⟩
  rw [hfun_W₃, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w : Fin (N + C.mcSize), polarForm (fun z : W₃ => β w * P'.wireZ2 w z.1) x y
      = ∑ w : Fin (N + C.mcSize), β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
        Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = ∑ r : Fin (3150 * C.mcSize), (∑ w : Fin (N + C.mcSize), β w * wcoeff w r) * (G r x * H r y) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- **`[FRONT A HEADLINE — QUOTIENT-DIMENSION degQuotDim 3 ≤ t₄ UNSTRUCTURED DEG-4 MM_n]`:**
Proves a weaker quotient-dimension variant of Blueprint B2.4 under `IsDeg3OrUnstructured22Program`
(with `2 d₂ + 4 t₄² + 8 t₄` rather than `d₂ + 4 t₄² + 2 t₄`, allowing arbitrarily many `(2, 2)` gates):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{2 \cdot d_2(C) + 4 t_4^2 + 8 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_quotient_dim_deg4_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤
      3150 * C.mcSize := by
  obtain ⟨W₂, P', d_diff, _, hd_le, _, hW₂_codim, hP'_deg3, hP'_dim, _, helim⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hdim3
  rw [finrank_top, Module.finrank_fin_fun] at hW₂_codim
  change degQuotDimOn P' 2 W₂ ≤ degQuotDim C.program 2 - d_diff at hP'_dim
  change d_diff ≤ degQuotDim C.program 2 at hd_le
  refine mm_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega) ?_
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

/-- **`[FRONT A HEADLINE — SHARP 1 * d₂ QUOTIENT-DIMENSION BOUND FOR DUPLICATED / QUAD-SHIFTED QUARTICS]`:**
When non-basis `(2, 2)` gates differ from earlier basis quartics by `IsDegLe 2`, `d_diff = 0`:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 4 t_4^2 + 8 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_quotient_dim_deg4_quad_shifted_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄)
    (hqs : IsQuadShiftedQuarticQuotientOn C.program ⊤) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤
      3150 * C.mcSize := by
  obtain ⟨W₂, P', d_diff, _, _, hqs0, hW₂_codim, hP'_deg3, hP'_dim, _, helim⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hdim3
  have hd0 : d_diff = 0 := hqs0 hqs
  rw [hd0] at hW₂_codim hP'_dim
  rw [finrank_top, Module.finrank_fin_fun] at hW₂_codim
  change degQuotDimOn P' 2 W₂ ≤ degQuotDim C.program 2 - 0 at hP'_dim
  refine mm_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega) ?_
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

/-- Linear-scale extraction corollary for the quotient-dimension `degQuotDim 3 ≤ t₄` theorem. -/
theorem track36_quotient_dim_deg4_linear_scale {n t₄ num den : ℕ}
    (hnum : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄)
    (hbudget : den * (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄) ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤
      n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄) ∧
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤
      3150 * C.mcSize :=
  ⟨sub_sqrt_ge_half_gap (by omega) hnum hbudget,
   track36_quotient_dim_deg4_mm C hcomp h22 hdim3⟩

/-! ### 1.4 Rim Wall 36A: Structural 2-Cut Resistance of Quotient-Dimension Cubic Differences `δ = q₁ ℓ₂ + q₂ ℓ₁` -/

/-- Equivalence splitting `Fin (4r + 2) → 𝔽₂` into `(Fin (2r) → 𝔽₂) × (Fin (2r) → 𝔽₂) × 𝔽₂ × 𝔽₂`. -/
def split4r2Equiv (r : ℕ) :
    (Fin (4 * r + 2) → ZMod 2) ≃
      ((Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) × ZMod 2 × ZMod 2) where
  toFun x := (fun j => x ⟨j.1, by omega⟩, fun j => x ⟨2 * r + j.1, by omega⟩,
    x ⟨4 * r, by omega⟩, x ⟨4 * r + 1, by omega⟩)
  invFun p i :=
    if h1 : i.1 < 2 * r then p.1 ⟨i.1, h1⟩
    else if h2 : i.1 < 4 * r then p.2.1 ⟨i.1 - 2 * r, by omega⟩
    else if i.1 = 4 * r then p.2.2.1
    else p.2.2.2
  left_inv x := by
    funext i; dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
    · congr 1; exact Fin.ext h3.symm
    · have h4 : i.1 = 4 * r + 1 := by have := i.isLt; omega
      congr 1; exact Fin.ext h4.symm
  right_inv p := by
    rcases p with ⟨u, v, l₁, l₂⟩
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext ?_ ?_))
    · simp [j.isLt]
    · have h1 : ¬ 2 * r + j.1 < 2 * r := by omega
      have h2 : 2 * r + j.1 < 4 * r := by omega
      simp [h1, h2]
    · have h1 : ¬ 4 * r < 2 * r := by omega
      simp [h1]
    · have h1 : ¬ 4 * r + 1 < 2 * r := by omega
      have h2 : ¬ 4 * r + 1 < 4 * r := by omega
      simp [h1, h2]

/-- Exact Hamming weight of `cubicDiffWall r`: `2 * wtZ2 (cubicDiffWall r) = 3 * 2^{4r} - 2^{3r+1} - 2^{2r}`. -/
theorem cubicDiffWall_wt_exact (r : ℕ) :
    2 * wtZ2 (cubicDiffWall r) + 2 ^ (3 * r + 1) + 2 ^ (2 * r) = 3 * 2 ^ (4 * r) := by
  classical
  let e := split4r2Equiv r
  have hwt_split : wtZ2 (cubicDiffWall r) =
      wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1) +
      wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.2) +
      wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1 + sympQuad r p.2) := by
    have hbij : wtZ2 (cubicDiffWall r) = (Finset.univ.filter fun q : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) × ZMod 2 × ZMod 2 =>
        sympQuad r q.1 * q.2.2.2 + sympQuad r q.2.1 * q.2.2.1 = 1).card := by
      unfold wtZ2
      exact Finset.card_bij (fun x _ => e x) (fun _ hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx) (fun _ _ _ _ h => e.injective h)
        (fun q hq => ⟨e.symm q, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
                                   change sympQuad r (e (e.symm q)).1 * (e (e.symm q)).2.2.2 + sympQuad r (e (e.symm q)).2.1 * (e (e.symm q)).2.2.1 = 1
                                   rw [e.apply_symm_apply]; exact hq, e.apply_symm_apply q⟩)
    rw [hbij]
    let S := Finset.univ.filter fun q : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) × ZMod 2 × ZMod 2 => sympQuad r q.1 * q.2.2.2 + sympQuad r q.2.1 * q.2.2.1 = 1
    let S01 := S.filter fun q => q.2.2.1 = 0 ∧ q.2.2.2 = 1; let S10 := S.filter fun q => q.2.2.1 = 1 ∧ q.2.2.2 = 0; let S11 := S.filter fun q => q.2.2.1 = 1 ∧ q.2.2.2 = 1
    have hS_eq : S = (S01 ∪ S10) ∪ S11 := by
      ext ⟨u, v, l₁, l₂⟩; simp only [Finset.mem_union, S01, S10, S11, Finset.mem_filter, Finset.mem_univ, true_and, S]
      rcases zmod2_eq_zero_or_one l₁ with rfl | rfl <;> rcases zmod2_eq_zero_or_one l₂ with rfl | rfl <;> simp
    have hd1 : Disjoint S01 S10 := Finset.disjoint_left.mpr fun _ h1 h2 => zero_ne_one ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hd2 : Disjoint (S01 ∪ S10) S11 := Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_union.mp h1).elim (fun h01 => zero_ne_one ((Finset.mem_filter.mp h01).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
        (fun h10 => zero_ne_one ((Finset.mem_filter.mp h10).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))
    change S.card = _; rw [hS_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hfiber : ∀ (a b : ZMod 2) (f : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) → ZMod 2),
        (∀ u v, sympQuad r u * b + sympQuad r v * a = f (u, v)) → (S.filter fun q => q.2.2.1 = a ∧ q.2.2.2 = b).card = wtZ2 f := fun a b f hf => by
      unfold wtZ2
      refine Finset.card_bij (fun q _ => (q.1, q.2.1))
        (fun q hq => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; rw [hq.2.1, hq.2.2, hf] at hq; exact hq.1)
        (fun ⟨_, _, _, _⟩ h₁ ⟨_, _, _, _⟩ h₂ hEq => by
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; have l1 := (Finset.mem_filter.mp h₁).2; have l2 := (Finset.mem_filter.mp h₂).2
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext (l1.1.trans l2.1.symm) (l1.2.trans l2.2.symm))))
        (fun p hp => ⟨(p.1, p.2, a, b), by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨by rw [hf]; exact hp, trivial⟩, rfl⟩)
    rw [hfiber 0 1 (fun p => sympQuad r p.1) (fun _ _ => by ring), hfiber 1 0 (fun p => sympQuad r p.2) (fun _ _ => by ring),
        hfiber 1 1 (fun p => sympQuad r p.1 + sympQuad r p.2) (fun _ _ => by ring)]
  have hwt1 : wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1) =
      wtZ2 (sympQuad r) * 2 ^ (2 * r) := by
    unfold wtZ2
    have heq : (Finset.univ.filter fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1 = 1) =
        (Finset.univ.filter fun u : Fin (2 * r) → ZMod 2 => sympQuad r u = 1) ×ˢ Finset.univ := by ext ⟨u, v⟩; simp
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hwt2 : wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.2) =
      2 ^ (2 * r) * wtZ2 (sympQuad r) := by
    unfold wtZ2
    have heq : (Finset.univ.filter fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.2 = 1) =
        Finset.univ ×ˢ (Finset.univ.filter fun v : Fin (2 * r) → ZMod 2 => sympQuad r v = 1) := by ext ⟨u, v⟩; simp
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hwt12 : wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1 + sympQuad r p.2) =
      wtZ2 (sympQuad r) * (2 ^ (2 * r) - wtZ2 (sympQuad r)) +
      (2 ^ (2 * r) - wtZ2 (sympQuad r)) * wtZ2 (sympQuad r) := by
    unfold wtZ2
    let A1 := Finset.univ.filter fun u : Fin (2 * r) → ZMod 2 => sympQuad r u = 1
    let A0 := Finset.univ.filter fun u : Fin (2 * r) → ZMod 2 => sympQuad r u = 0
    have hA0_card : A0.card = 2 ^ (2 * r) - A1.card := by
      have hd : Disjoint A0 A1 := Finset.disjoint_left.mpr fun u h0 h1 =>
        zero_ne_one ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
      have hu : A0 ∪ A1 = Finset.univ := by ext u; simp only [Finset.mem_union, A0, A1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact zmod2_eq_zero_or_one _
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc; omega
    have hfilt : (Finset.univ.filter fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) =>
          sympQuad r p.1 + sympQuad r p.2 = 1) = (A1 ×ˢ A0) ∪ (A0 ×ˢ A1) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product, A0, A1]
      rcases zmod2_eq_zero_or_one (sympQuad r u) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (sympQuad r v) with hv | hv <;> simp [hu, hv]
    have hd : Disjoint (A1 ×ˢ A0) (A0 ×ˢ A1) := Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 =>
      one_ne_zero ((Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.symm.trans (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2)
    rw [hfilt, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product, hA0_card]
  have hsq := sympQuad_wt_exact r
  have hle : wtZ2 (sympQuad r) ≤ 2 ^ (2 * r) := by
    have h1 : wtZ2 (sympQuad r) ≤ (Finset.univ : Finset (Fin (2 * r) → ZMod 2)).card := Finset.card_filter_le _ _
    rwa [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
  have hpow4 : 2 ^ (4 * r) = 2 ^ (2 * r) * 2 ^ (2 * r) := by rw [← pow_add]; congr 1; omega
  have hpow3 : 2 ^ (3 * r + 1) = 2 * (2 ^ r * 2 ^ (2 * r)) := by rw [pow_succ, ← pow_add]; ring_nf
  have hpow2 : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← pow_add]; congr 1; omega
  zify [hle] at hsq hwt_split hwt1 hwt2 hwt12 hpow4 hpow3 hpow2 ⊢
  rw [hwt_split, hwt1, hwt2, hwt12]; nlinarith

/-- **`[RIM WALL 36A — SHARP 2-CUT & QUARTER-WEIGHT OBSTRUCTION FOR QUOTIENT-DIMENSION CUBIC DIFFERENCES]`:**
For EVERY `r ≥ 2` (sharp!), `cubicDiffWall r = q₁ ℓ₂ + q₂ ℓ₁` on `4r + 2` variables has strictly
above-quarter Hamming weight (`2^{4r} < wtZ2 (cubicDiffWall r)`) AND resists EVERY single
hyperplane `ker L` (`codim ≤ 1`) from dropping to `IsDegLe 2`! -/
theorem wall36A_quotient_dim_2cut_cubic_diff (r : ℕ) (hr : 2 ≤ r) :
    2 ^ (4 * r) < wtZ2 (cubicDiffWall r) ∧
    ∀ L : (Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ¬ IsDegLe 2 (fun z : LinearMap.ker L => cubicDiffWall r z.1) := by
  constructor
  · have hwt := cubicDiffWall_wt_exact r
    have ha : 2 ^ (3 * r + 1) ≤ 2 ^ (4 * r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hb : 2 ^ (2 * r) < 2 ^ (4 * r - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hc : 2 ^ (4 * r - 1) + 2 ^ (4 * r - 1) = 2 ^ (4 * r) := by (conv_rhs => rw [show 4 * r = (4 * r - 1) + 1 by omega, pow_succ]); ring
    omega
  · intro L hdeg2
    let K := LinearMap.ker L
    have hK_codim : finrank (ZMod 2) (Fin (4 * r + 2) → ZMod 2) - finrank (ZMod 2) K ≤ 1 := by
      have hrn : finrank (ZMod 2) (LinearMap.range L) + finrank (ZMod 2) K = finrank (ZMod 2) (Fin (4 * r + 2) → ZMod 2) := LinearMap.finrank_range_add_finrank_ker L
      have hrg : finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range L); rwa [Module.finrank_self] at this
      omega
    let l₁ : (Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := coordLin ⟨4 * r, by omega⟩
    let l₂ : (Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := coordLin ⟨4 * r + 1, by omega⟩
    let q₁ : (Fin (4 * r + 2) → ZMod 2) → ZMod 2 := fun x => sympQuad r (fun j => x ⟨j.1, by omega⟩)
    let q₂ : (Fin (4 * r + 2) → ZMod 2) → ZMod 2 := fun x => sympQuad r (fun j => x ⟨2 * r + j.1, by omega⟩)
    have hq₁_deg2 : IsDegLe 2 q₁ := isDegLe_sum Finset.univ _ fun i _ =>
      isDegLe_mul (isDegLe_linear 1 (le_refl 1) (coordLin ⟨2 * i.1, by omega⟩)) (isDegLe_linear 1 (le_refl 1) (coordLin ⟨2 * i.1 + 1, by omega⟩))
    have hq₂_deg2 : IsDegLe 2 q₂ := isDegLe_sum Finset.univ _ fun i _ =>
      isDegLe_mul (isDegLe_linear 1 (le_refl 1) (coordLin ⟨2 * r + 2 * i.1, by omega⟩)) (isDegLe_linear 1 (le_refl 1) (coordLin ⟨2 * r + (2 * i.1 + 1), by omega⟩))
    obtain ⟨B₁, hB₁⟩ := polarForm_bilinear hq₁_deg2; obtain ⟨B₂, hB₂⟩ := polarForm_bilinear hq₂_deg2
    have hB₁_eval : ∀ x y, B₁ x y = ∑ j : Fin (2 * r), x ⟨j.1, by omega⟩ * y ⟨(sympFlip r j).1, by omega⟩ := fun x y => by
      rw [hB₁]; exact polarForm_sympQuad_eq_sum r (fun j => x ⟨j.1, by omega⟩) (fun j => y ⟨j.1, by omega⟩)
    have hB₂_eval : ∀ x y, B₂ x y = ∑ j : Fin (2 * r), x ⟨2 * r + j.1, by omega⟩ * y ⟨2 * r + (sympFlip r j).1, by omega⟩ := fun x y => by
      rw [hB₂]; exact polarForm_sympQuad_eq_sum r (fun j => x ⟨2 * r + j.1, by omega⟩) (fun j => y ⟨2 * r + j.1, by omega⟩)
    let eA : Fin (4 * r + 2) → ZMod 2 := Pi.single ⟨4 * r, by omega⟩ 1; let eB : Fin (4 * r + 2) → ZMod 2 := Pi.single ⟨4 * r + 1, by omega⟩ 1
    obtain ⟨c₁, c₂, hc_ne, hwK⟩ : ∃ c₁ c₂ : ZMod 2, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • eA + c₂ • eB ∈ K := by
      rcases zmod2_eq_zero_or_one (L eA) with hA | hA
      · exact ⟨1, 0, Or.inl one_ne_zero, by change L (1 • eA + 0 • eB) = 0; simp [hA]⟩
      · rcases zmod2_eq_zero_or_one (L eB) with hB | hB
        · exact ⟨0, 1, Or.inr one_ne_zero, by change L (0 • eA + 1 • eB) = 0; simp [hB]⟩
        · exact ⟨1, 1, Or.inl one_ne_zero, by change L (1 • eA + 1 • eB) = 0; simp [map_add, hA, hB, zmod2_add_self]⟩
    let w : K := ⟨c₁ • eA + c₂ • eB, hwK⟩
    have hw_coord : ∀ (k : ℕ) (hk : k < 4 * r), w.1 ⟨k, by omega⟩ = 0 := fun k hk => by
      dsimp only [w, eA, eB]
      simp [Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega : (⟨k, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨4 * r, by omega⟩),
        Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega : (⟨k, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨4 * r + 1, by omega⟩)]
    have hB₁_w : ∀ y, B₁ w.1 y = 0 := fun y => by rw [hB₁_eval]; exact Finset.sum_eq_zero fun j _ => by rw [hw_coord j.1 (by omega), zero_mul]
    have hB₂_w : ∀ y, B₂ w.1 y = 0 := fun y => by rw [hB₂_eval]; exact Finset.sum_eq_zero fun j _ => by rw [hw_coord (2 * r + j.1) (by omega), zero_mul]
    have hl₁_w : l₁ w.1 = c₁ := by change (c₁ • eA + c₂ • eB) ⟨4 * r, by omega⟩ = c₁; simp [eA, eB]
    have hl₂_w : l₂ w.1 = c₂ := by change (c₁ • eA + c₂ • eB) ⟨4 * r + 1, by omega⟩ = c₂; simp [eA, eB]
    have h3zero := (sum_lin_mul_quad_isDegLe2_iff_wedge12 (ℓ := ![l₂.comp K.subtype, l₁.comp K.subtype])
      (q := ![fun z : K => q₁ z.1, fun z : K => q₂ z.1])
      (fun idx => by fin_cases idx; exact isDegLe_comp_add (fun z : K => z.1) (fun _ _ => rfl) hq₁_deg2; exact isDegLe_comp_add (fun z : K => z.1) (fun _ _ => rfl) hq₂_deg2)
      (Bq := ![restrictBilin B₁ K, restrictBilin B₂ K]) (fun idx x y => by fin_cases idx; exact hB₁ x.1 y.1; exact hB₂ x.1 y.1)).mp (by
        have hfn : (fun z : K => ∑ idx : Fin 2, (![l₂.comp K.subtype, l₁.comp K.subtype] idx) z * (![fun z : K => q₁ z.1, fun z : K => q₂ z.1] idx) z) =
            fun z : K => cubicDiffWall r z.1 := funext fun z => by
          rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.comp_apply, Submodule.coe_subtype, l₁, l₂, coordLin, LinearMap.coe_mk, AddHom.coe_mk]
          unfold cubicDiffWall q₁ q₂; ring
        rw [hfn]; exact hdeg2)
    let T := c₂ • B₁ + c₁ • B₂
    have hT_van : ∀ x ∈ K, ∀ y ∈ K, T x y = 0 := fun x hx y hy => by
      have h0 := h3zero w ⟨x, hx⟩ ⟨y, hy⟩; rw [Fin.sum_univ_two] at h0
      change wedge12Eval (l₂.comp K.subtype) (restrictBilin B₁ K) w ⟨x, hx⟩ ⟨y, hy⟩ +
        wedge12Eval (l₁.comp K.subtype) (restrictBilin B₂ K) w ⟨x, hx⟩ ⟨y, hy⟩ = 0 at h0
      unfold wedge12Eval at h0
      change (l₂ w.1 * B₁ x y + l₂ x * B₁ w.1 y + l₂ y * B₁ w.1 x) + (l₁ w.1 * B₂ x y + l₁ x * B₂ w.1 y + l₁ y * B₂ w.1 x) = 0 at h0
      rw [hl₂_w, hl₁_w, hB₁_w y, hB₁_w x, hB₂_w y, hB₂_w x] at h0; simpa [T, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using h0
    have hT_rk_le : finrank (ZMod 2) (LinearMap.range T) ≤ 2 := by have := finrank_range_le_two_mul_codim_of_vanish T K hT_van; omega
    have hT_rk_ge : 2 * r ≤ finrank (ZMod 2) (LinearMap.range T) := by
      have hfrom_block : ∀ (offset : ℕ) (_ : (offset = 0 ∧ c₂ = 1) ∨ (offset = 2 * r ∧ c₁ = 1)), 2 * r ≤ finrank (ZMod 2) (LinearMap.range T) := fun offset hoff => by
        have hli : LinearIndependent (ZMod 2) (fun j : Fin (2 * r) => T (Pi.single ⟨offset + j.1, by omega⟩ 1)) := by
          rw [Fintype.linearIndependent_iff]; intro a ha j
          have hev := LinearMap.congr_fun ha (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ 1)
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hev
          have hpair : ∀ k : Fin (2 * r), T (Pi.single ⟨offset + k.1, by omega⟩ 1) (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ 1) = if k = j then 1 else 0 := fun k => by
            change c₂ * B₁ _ _ + c₁ * B₂ _ _ = _; rw [hB₁_eval, hB₂_eval]
            have h1 : ∀ (off' : ℕ) (h' : off' + 2 * r ≤ 4 * r + 2) (hdisj : off' = offset ∨ off' + 2 * r ≤ offset ∨ offset + 2 * r ≤ off'),
                (∑ i : Fin (2 * r), (Pi.single ⟨offset + k.1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨off' + i.1, by omega⟩ *
                  (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨off' + (sympFlip r i).1, by omega⟩) =
                if offset = off' ∧ k = j then 1 else 0 := fun off' _ hdisj => by
              rcases hdisj with rfl | hdis
              · rw [Finset.sum_eq_single k]
                · simp only [true_and, Pi.single_eq_same, one_mul, Pi.single_apply]
                  have heq : (⟨off' + (sympFlip r k).1, by omega⟩ : Fin (4 * r + 2)) = ⟨off' + (sympFlip r j).1, by omega⟩ ↔ k = j :=
                    ⟨fun h => by have hv : sympFlip r k = sympFlip r j := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
                                 simpa [sympFlip_invol] using congrArg (sympFlip r) hv, by rintro rfl; rfl⟩
                  by_cases hkj : k = j <;> simp [heq, hkj]
                · intro i _ hik; simp [Pi.single_eq_of_ne (fun h => hik (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)) : (⟨off' + i.1, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨off' + k.1, by omega⟩)]
                · intro hm; exact absurd (Finset.mem_univ k) hm
              · have hne : offset ≠ off' := by omega
                simp only [hne, false_and, ↓reduceIte]
                exact Finset.sum_eq_zero fun i _ => by simp [Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega : (⟨off' + i.1, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨offset + k.1, by omega⟩)]
            rw [show (∑ i : Fin (2 * r), (Pi.single ⟨offset + k.1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨i.1, by omega⟩ *
                  (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨(sympFlip r i).1, by omega⟩) =
                ∑ i : Fin (2 * r), (Pi.single ⟨offset + k.1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨0 + i.1, by omega⟩ *
                  (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨0 + (sympFlip r i).1, by omega⟩
              from Finset.sum_congr rfl fun _ _ => by simp]
            rcases hoff with ⟨rfl, hc₂⟩ | ⟨rfl, hc₁⟩
            · rw [h1 0 (by omega) (Or.inl rfl), h1 (2 * r) (by omega) (Or.inr (Or.inr (by omega)))]; simp [hc₂, show (0 : ℕ) ≠ 2 * r by omega]
            · rw [h1 0 (by omega) (Or.inr (Or.inl (by omega))), h1 (2 * r) (by omega) (Or.inl rfl)]; simp [hc₁, show 2 * r ≠ 0 by omega]
          simp_rw [hpair] at hev; rw [Finset.sum_eq_single j] at hev
          · simpa using hev
          · intro k _ hkj; simp [hkj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        let ψ : (Fin (2 * r) → ZMod 2) →ₗ[ZMod 2] ((Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
          ⟨⟨fun a => ∑ j : Fin (2 * r), a j • T (Pi.single ⟨offset + j.1, by omega⟩ 1), fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩,
           fun _ _ => by simp [Finset.smul_sum, smul_smul]⟩
        have hker : LinearMap.ker ψ = ⊥ := eq_bot_iff.mpr fun a ha => by rw [Submodule.mem_bot]; exact funext ((Fintype.linearIndependent_iff.mp hli) a ha)
        have hrg_le : LinearMap.range ψ ≤ LinearMap.range T := by
          rintro _ ⟨a, rfl⟩; change (∑ j : Fin (2 * r), a j • T (Pi.single ⟨offset + j.1, by omega⟩ 1)) ∈ LinearMap.range T
          exact Submodule.sum_mem (LinearMap.range T) fun j _ => Submodule.smul_mem (LinearMap.range T) (a j) ⟨Pi.single ⟨offset + j.1, by omega⟩ 1, rfl⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ; rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
        have := Submodule.finrank_mono hrg_le; omega
      rcases hc_ne with hc₁ | hc₂
      · exact hfrom_block (2 * r) (Or.inr ⟨rfl, (zmod2_eq_zero_or_one c₁).resolve_left hc₁⟩)
      · exact hfrom_block 0 (Or.inl ⟨rfl, (zmod2_eq_zero_or_one c₂).resolve_left hc₂⟩)
    omega

end FrontAQuotientDimCollapse


end QuotientDimDeg5Koszul.Proofs
