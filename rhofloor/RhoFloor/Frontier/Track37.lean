module

public import RhoFloor.Frontier.Track20
public import RhoFloor.Frontier.Track31
public import RhoFloor.Frontier.Track37Rect

/-!
# Track 37 (Open Fences #5 & #6):
# Universal Rectangular Codim-`(b - m + 2)` Surjectivity (`minAvoidCodim(3, b, K) = b`),
# `𝔽_q` `Q_5` Concentration-Subspace Obstruction, Super-Constant All-Affine `𝔽₂` Odd-`b` Bounds,
# & Upgraded `𝔽₄`-Sound `Res(⊕)` Seam Conservation and Rectangular Lower Bounds

100% lightweight, zero-shard Lean 4 formalization importing ONLY `RhoFloor.Frontier.Track20`,
`RhoFloor.Frontier.Track31`, and `RhoFloor.Frontier.Track37Rect` (complete kernel-verified
proofs, standard Lean foundations only).

## Contents
- **Section 1 (`Track37Rect.lean`, re-exported in `RhoFloor.Frontier.Track37`) — `[FRONT B / OPEN FENCE #5]`:**
  - `matmul_surjective_of_codim_le_b_sub_m_add_2` (`3 ≤ m < b`, every field `K`)
  - `matmul_m3_rect_exact_min_avoid_codim` (`minAvoidCodim(3, b, K) = b` for ALL `b ≥ 4`)
  - `matmul_rect_sheet_cover_lb_m3` (`≥ |K|^{b - m + 3}` finite-field cover lower bound)
  - `matmul_35_exact_min_avoid_codim` (`(3, 5) = 5`), `matmul_45_min_avoid_codim_bracket_4_5` (`[4, 5]`),
    `matmul_67_min_avoid_codim_bracket_4_6` (`[4, 6]`).
- **Section 2 — `[FRONT A / OPEN FENCE #6]` Universal `𝔽_q` `Q_5` `W* + ℓ_4` Obstruction,
  Super-Constant All-Affine `𝔽₂` Odd-`b` Bounds, Exact Karamata–Corrádi Upgrades, & `[WALL]`:**
  - Universal `𝔽_q` (`q ≥ 3`) `Q_5` concentration-subspace + `ℓ_4` obstruction
    (`hyperbolic_b5_fq_wstar_obstruction`), upgrading `𝔽₄ Q_5` to `≥ 268` (`[268, 274]`),
    `𝔽₅ Q_5` to `≥ 643` (`[643, 653]`), `𝔽₉ Q_5` to `≥ 6617`, and `𝔽₁₃ Q_5` to `≥ 28678`
    (each strictly beating Track 31's quadratic lower bound by `+1`).
  - Affine maximal extension over `𝔽₂` (`hyperbolic_f2_affine_sheet_extends_to_dim_b`) and
    Corrádi incidence inequalities (`corradi_subset_bounds`).
  - Super-constant all-affine `𝔽₂` odd-`b` lower bound `2^{2k} < 10 (I.card - 2^{2k})³` for all
    `k ≥ 2` (`ip_f2_odd_affine_cover_cube_lb`).
  - Exact Karamata–Corrádi concrete upgrades: `Q_7⁻¹(0) ≥ 68` (`[68, 82]`), full 14-bit cube
    `≥ 195` (`[195, 209]`), `Q_9⁻¹(0) ≥ 261` (`[261, 274]`), full 18-bit cube `≥ 772` (`[772, 785]`).
  - `Q_5⁻¹(0)` hypothetical 19-sheet multiplicity window `6 ≤ max_p m(p) ≤ 18`
    (`ip_f2_b5_affine19_mult_window`) and explicit kernel-verified 6-sheet genuinely non-linear
    `Q_3⁻¹(0)` cover wall with `max_p m(p) = 3` (`q3_f2_nonlinear_cover_6_wall`).
- **Section 3 — `[FRONT C]` Upgraded `𝔽₄`-Sound `Res(⊕)` Seam Conservation & Rectangular Bounds:**
  - Upgraded `t`-block `Q_5` `𝔽₄`-sound `Res(⊕)` first-capture seam cover `≥ 268 · 257^{t - 1}`
    (`res_xor_f4_tblock_q5_seam_cover_ge_268`), certified non-vacuous by
    `Track31.exists_satisfiable_confined_tblock_seam_refutation`.
  - Upgraded general-`(m, b)` (`3 ≤ m < b`) `𝔽₄`-sound `Res(⊕)` width `≥ b - m + 3` (for clauses
    with `(sheet F4 C).Nonempty`), Boolean input-line count `≥ 2^{b - m + 3}`, and `𝔽₄`-domain
    cover `≥ 4^{b - m + 3}` (`res_xor_f4_rect_matmul_m3_upgraded_width_and_count`).
  - Exact `m = 3` (`b ≥ 4`) threshold (`res_xor_f4_matmul_m3_exact_threshold`) with concrete
    `(3, 5)` (`5 / 32 / 1024`) and `(4, 5)` (`4 / 16 / 256`) corollaries.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track37

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track20
open RhoFloor.Frontier.Track31

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
================================================================================
SECTION 2: FRONT A (OPEN FENCE #6) — `𝔽_q` `Q_5` CONCENTRATION-SUBSPACE `W* + ℓ_4`
OBSTRUCTION, SUPER-CONSTANT ALL-AFFINE `𝔽₂` ODD-`b` BOUNDS, KARAMATA–CORRÁDI
UPGRADES (`b = 7`, `b = 9`), `Q_5` 19-SHEET WINDOW, & `Q_3` NON-LINEAR `[WALL]`
================================================================================
-/

section Section2FrontAOddCovers

open scoped BigOperators
open Module RhoFloor.Frontier.Track20 RhoFloor.Frontier.Track31

/-! ### 2.0 Compact Finite-Counting & Hyperbolic Geometry Primitives -/

private lemma card_filter_add_not' {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma card_sub_nz' {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [DecidableEq V] (W : Submodule K V) [DecidablePred (· ∈ W)] :
    ((Finset.univ.filter fun p : V => p ∈ W).erase 0).card =
      Fintype.card K ^ finrank K W - 1 := by
  have h0 : (0 : V) ∈ Finset.univ.filter fun p : V => p ∈ W :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.zero_mem⟩
  rw [Finset.card_erase_of_mem h0,
    show (Finset.univ.filter fun p : V => p ∈ W).card = Fintype.card W from
      (Fintype.card_subtype (· ∈ W)).symm,
    Module.card_eq_pow_finrank (K := K) (V := W)]

private lemma card_affineSheet' {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [DecidableEq V] (z : V) (W : Submodule K V)
    [DecidablePred (· ∈ affineSheetSet z W)] :
    (Finset.univ.filter fun p : V => p ∈ affineSheetSet z W).card =
      Fintype.card K ^ finrank K W := by
  classical
  have hbij : (Finset.univ.filter fun p : V => p ∈ affineSheetSet z W).card = Fintype.card W :=
    Finset.card_bij (fun p hp => ⟨p - z, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun w _ => ⟨z + w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        show (z + w.1) - z ∈ W; rw [add_sub_cancel_left]; exact w.2⟩,
        Subtype.ext (add_sub_cancel_left z w.1)⟩)
  rw [hbij, Module.card_eq_pow_finrank (K := K) (V := W)]

private lemma sum_mult_eq' {α β : Type*} (S : Finset α) (I : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ p ∈ S, (I.filter fun α => R p α).card = ∑ α ∈ I, (S.filter fun p => R p α).card := by
  simp only [Finset.card_filter]; exact Finset.sum_comm

private lemma sum_mult_pair_eq' {α β : Type*} [DecidableEq β]
    (S : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    ∑ p ∈ S, (I.filter fun α => R p α).card * ((I.filter fun α => R p α).card - 1) =
      ∑ α ∈ I, ∑ β ∈ I.erase α, (S.filter fun p => R p α ∧ R p β).card := by
  have h1 : ∀ p ∈ S,
      (I.filter fun α => R p α).card * ((I.filter fun α => R p α).card - 1) =
      ∑ α ∈ I, ∑ β ∈ I.erase α, if R p α ∧ R p β then 1 else 0 := fun p _ => by
    let T := I.filter fun α => R p α
    have hT : T.card * (T.card - 1) = ∑ α ∈ T, ∑ _β ∈ T.erase α, (1 : ℕ) := by
      rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα]]
      simp
    have hstep : ∑ α ∈ T, ∑ _β ∈ T.erase α, (1 : ℕ) =
        ∑ α ∈ T, ∑ β ∈ I.erase α, if R p α ∧ R p β then 1 else 0 := by
      refine Finset.sum_congr rfl fun α hα => ?_
      have hαR : R p α := (Finset.mem_filter.mp hα).2
      have herase : T.erase α = (I.erase α).filter fun β => R p α ∧ R p β := by
        ext β; simp only [T, Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, hαR, h3⟩, fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [herase, Finset.sum_filter]
    rw [hT, hstep]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun α hαI hαnot => ?_
    have hnotR : ¬ R p α := fun hR => hαnot (Finset.mem_filter.mpr ⟨hαI, hR⟩)
    exact Finset.sum_eq_zero fun β _ => by simp [hnotR]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Finset.card_filter]

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma f2_add_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) : x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  rwa [add_smul, one_smul] at h

private lemma stdW0_sing' (K : Type*) [Field K] (b : ℕ) :
    ∀ v ∈ stdW0 K b, hyperbolicQ K b v = 0 := fun v hv => by
  change dotProduct v.1 v.2 = 0; rw [hv, dotProduct_zero]

private lemma stdW0_dim' (K : Type*) [Field K] (b : ℕ) : finrank K (stdW0 K b) = b := by
  let e : (Fin b → K) ≃ₗ[K] stdW0 K b :=
    { toFun := fun x => ⟨(x, 0), rfl⟩
      invFun := fun v => v.1.1
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (Prod.ext rfl v.2.symm)
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
  rw [← e.finrank_eq]; simp

private lemma stdW0_perp' (K : Type*) [Field K] (b : ℕ) : hypPerp (stdW0 K b) = stdW0 K b := by
  have hle : stdW0 K b ≤ hypPerp (stdW0 K b) := fun v₁ hv₁ v₂ hv₂ => by
    change dotProduct v₁.1 v₂.2 + dotProduct v₂.1 v₁.2 = 0
    rw [hv₁, hv₂, dotProduct_zero, dotProduct_zero, add_zero]
  have hsum := finrank_add_finrank_hypPerp (stdW0 K b)
  have hdim := stdW0_dim' K b
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma hyperbolic_linear_extends_to_max' {K : Type*} [Field K] {b : ℕ}
    (U : Submodule K ((Fin b → K) × (Fin b → K)))
    (hU : ∀ u ∈ U, hyperbolicQ K b u = 0) :
    ∃ W' : Submodule K ((Fin b → K) × (Fin b → K)),
      finrank K W' = b ∧ U ≤ W' ∧ ∀ w ∈ W', hyperbolicQ K b w = 0 := by
  have hU_iso : U ≤ hypPerp U := fun u₁ hu₁ u₂ hu₂ => by
    have h1 := hU u₁ hu₁; have h2 := hU u₂ hu₂
    have h3 := hU (u₁ + u₂) (U.add_mem hu₁ hu₂)
    rw [hyperbolicQ_add] at h3; linear_combination h3 - h1 - h2
  let W' : Submodule K ((Fin b → K) × (Fin b → K)) := U ⊔ (hypPerp U ⊓ stdW0 K b)
  refine ⟨W', ?_, le_sup_left, ?_⟩
  · have hinf_eq : U ⊓ (hypPerp U ⊓ stdW0 K b) = U ⊓ stdW0 K b := by
      ext z; exact ⟨fun ⟨hu, _, hw0⟩ => ⟨hu, hw0⟩, fun ⟨hu, hw0⟩ => ⟨hu, hU_iso hu, hw0⟩⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (hypPerp U ⊓ stdW0 K b)
    rw [hinf_eq] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (hypPerp U) (stdW0 K b)
    have h3 : hypPerp U ⊔ stdW0 K b = hypPerp (U ⊓ stdW0 K b) := by
      rw [hypPerp_inf_eq_sup, stdW0_perp']
    rw [h3] at h2
    have h4 := finrank_add_finrank_hypPerp U
    have h5 := finrank_add_finrank_hypPerp (U ⊓ stdW0 K b)
    have h6 := stdW0_dim' K b
    change finrank K ↥(U ⊔ (hypPerp U ⊓ stdW0 K b)) = b; omega
  · intro z hz
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, ⟨hv_perp, hv0⟩, rfl⟩
    rw [hyperbolicQ_add, hU u hu, stdW0_sing' K b v hv0, hyperbolicPolar_symm, hv_perp u hu]; ring

open Classical in
private lemma hyperbolic_outside_perp_card' {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    (p : (Fin b → K) × (Fin b → K)) (hpQ : hyperbolicQ K b p = 0) (hp0 : p ≠ 0) :
    (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) =>
      hyperbolicQ K b z = 0 ∧ hyperbolicPolar K b p z ≠ 0).card =
      (Fintype.card K - 1) * Fintype.card K ^ (2 * b - 2) := by
  classical
  let q := Fintype.card K; have hq_pos : 0 < q := Fintype.card_pos
  let V := (Fin b → K) × (Fin b → K)
  let A : Finset V := Finset.univ.filter fun z : V => hyperbolicQ K b z = 0 ∧ hyperbolicPolar K b p z ≠ 0
  let B : Finset V := Finset.univ.filter fun w : V => hyperbolicPolar K b p w ≠ 0
  have hcard_mul : A.card * q = B.card := by
    have hbij : (A ×ˢ (Finset.univ : Finset K)).card = B.card := by
      refine Finset.card_bij (fun x _ => x.1 + x.2 • p) ?_ ?_ ?_
      · rintro ⟨z, t⟩ hx
        have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_add, map_smul, smul_eq_mul, hyperbolicPolar_self, hpQ, mul_zero, mul_zero, add_zero]
        exact hz.2
      · rintro ⟨z₁, t₁⟩ hx₁ ⟨z₂, t₂⟩ hx₂ hEq
        have hz₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hx₁).1).2
        have hz₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hx₂).1).2
        have hQ1 : hyperbolicQ K b (z₁ + t₁ • p) = t₁ * hyperbolicPolar K b p z₁ := by
          rw [hyperbolicQ_add, hz₁.1, zero_add, hyperbolicQ_smul, hpQ, mul_zero, add_zero,
            map_smul, smul_eq_mul, hyperbolicPolar_symm]
        have hQ2 : hyperbolicQ K b (z₂ + t₂ • p) = t₂ * hyperbolicPolar K b p z₂ := by
          rw [hyperbolicQ_add, hz₂.1, zero_add, hyperbolicQ_smul, hpQ, mul_zero, add_zero,
            map_smul, smul_eq_mul, hyperbolicPolar_symm]
        have hpol_eq : hyperbolicPolar K b p z₁ = hyperbolicPolar K b p z₂ := by
          have h1 := congrArg (hyperbolicPolar K b p) hEq
          simp only [map_add, map_smul, smul_eq_mul, hyperbolicPolar_self, hpQ, mul_zero, add_zero] at h1
          exact h1
        have ht : t₁ = t₂ := by
          have hQeq := congrArg (hyperbolicQ K b) hEq
          rw [hQ1, hQ2, hpol_eq] at hQeq; exact mul_right_cancel₀ hz₂.2 hQeq
        subst ht; exact Prod.ext (add_right_cancel hEq) rfl
      · intro w hwB; have hw := (Finset.mem_filter.mp hwB).2
        let t : K := hyperbolicQ K b w / hyperbolicPolar K b p w
        refine ⟨(w - t • p, t),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_univ _⟩,
          sub_add_cancel w (t • p)⟩
        · have hsub : w - t • p = w + (-t) • p := by rw [sub_eq_add_neg, neg_smul]
          rw [hsub, hyperbolicQ_add, hyperbolicQ_smul, hpQ, mul_zero, add_zero,
            map_smul, smul_eq_mul, hyperbolicPolar_symm]
          simp only [t, neg_mul, div_mul_cancel₀ _ hw, add_neg_cancel]
        · rw [map_sub, map_smul, smul_eq_mul, hyperbolicPolar_self, hpQ, mul_zero, mul_zero, sub_zero]; exact hw
    simpa [Finset.card_product, q] using hbij
  have hB_card : B.card = (q - 1) * q ^ (2 * b - 1) := by
    let L : V →ₗ[K] K := hyperbolicPolar K b p
    have hL_ne : L ≠ 0 := fun h0 => hp0 (hyperbolicPolar_nondegen p fun z => congrArg (fun f => f z) h0)
    have hL_surj : Function.Surjective L := by
      have hex : ∃ v : V, L v ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      obtain ⟨v, hv⟩ := hex; intro c; exact ⟨(c * (L v)⁻¹) • v, by simp [mul_assoc, inv_mul_cancel₀ hv]⟩
    have hker_dim : finrank K (LinearMap.ker L) = 2 * b - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self] at hrn
      have hV : finrank K V = 2 * b := by simp [V]; ring
      omega
    have hker_card : (Finset.univ.filter fun w : V => hyperbolicPolar K b p w = 0).card = q ^ (2 * b - 1) := by
      have h1 : (Finset.univ.filter fun w : V => hyperbolicPolar K b p w = 0).card = Fintype.card (LinearMap.ker L) :=
        (Fintype.card_subtype (· ∈ LinearMap.ker L)).symm
      rw [h1, Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L), hker_dim]
    have hcomp := card_filter_add_not' (Finset.univ : Finset V) (fun w => hyperbolicPolar K b p w = 0)
    have hV_card : (Finset.univ : Finset V).card = q ^ (2 * b) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_add]; congr 1; omega
    rw [hV_card, hker_card] at hcomp
    have hpow : q ^ (2 * b) = q * q ^ (2 * b - 1) := by
      conv_lhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ']
    have hZ : ((B.card : ℕ) : ℤ) = (((q - 1) * q ^ (2 * b - 1) : ℕ) : ℤ) := by
      have hcompZ : (q ^ (2 * b - 1) : ℤ) + (B.card : ℤ) = (q : ℤ) * (q ^ (2 * b - 1) : ℤ) := by
        exact_mod_cast (hpow ▸ hcomp)
      simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q from hq_pos), Nat.cast_one]
      push_cast at hcompZ ⊢; linarith
    exact_mod_cast hZ
  rw [hB_card] at hcard_mul
  have hpow : q ^ (2 * b - 1) = q ^ (2 * b - 2) * q := by
    conv_lhs => rw [show 2 * b - 1 = (2 * b - 2) + 1 by omega, pow_succ]
  rw [hpow, ← mul_assoc] at hcard_mul
  exact Nat.eq_of_mul_eq_mul_right hq_pos hcard_mul

open Classical in
private lemma hyperbolic_sheet_outside_perp_card' {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    (W : Submodule K ((Fin b → K) × (Fin b → K))) (hdW : finrank K W = b)
    (hQ : ∀ w ∈ W, hyperbolicQ K b w = 0) (p : (Fin b → K) × (Fin b → K)) :
    (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) =>
      z ∈ W ∧ hyperbolicPolar K b p z ≠ 0).card =
      if p ∈ W then 0 else (Fintype.card K - 1) * Fintype.card K ^ (b - 1) := by
  classical
  let q := Fintype.card K; have hq_pos : 0 < q := Fintype.card_pos
  have hiso : W ≤ hypPerp W := (hyperbolic_const_sheet_totally_isotropic 0 W 0 (by simpa using hQ)).1
  have hperp : hypPerp W = W :=
    (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp W; omega)).symm
  split_ifs with hpW
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro z _ ⟨hzW, hne⟩; exact hne (hiso hpW z hzW)
  · let L : W →ₗ[K] K := (hyperbolicPolar K b p).comp W.subtype
    have hL_ne : L ≠ 0 := fun h0 => hpW (hperp ▸ fun w hw => congrArg (fun f => f ⟨w, hw⟩) h0)
    have hL_surj : Function.Surjective L := by
      have hex : ∃ w : W, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
    have hker_dim : finrank K (LinearMap.ker L) = b - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self, hdW] at hrn; omega
    have hcard_eq : (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) =>
        z ∈ W ∧ hyperbolicPolar K b p z ≠ 0).card = (Finset.univ.filter fun w : W => L w ≠ 0).card :=
      Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2.1⟩)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨z, hzW⟩ hz => ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzW, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
    rw [hcard_eq]
    have hker_card : (Finset.univ.filter fun w : W => L w = 0).card = q ^ (b - 1) := by
      have h1 : (Finset.univ.filter fun w : W => L w = 0).card = Fintype.card (LinearMap.ker L) :=
        (Fintype.card_subtype (· ∈ LinearMap.ker L)).symm
      rw [h1, Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L), hker_dim]
    have hcomp := card_filter_add_not' (Finset.univ : Finset W) (fun w => L w = 0)
    rw [Finset.card_univ, Module.card_eq_pow_finrank (K := K) (V := W), hdW, hker_card] at hcomp
    have hpow : q ^ b = q * q ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hZ : (((Finset.univ.filter fun w : W => L w ≠ 0).card : ℕ) : ℤ) =
        (((q - 1) * q ^ (b - 1) : ℕ) : ℤ) := by
      have hcompZ : (q ^ (b - 1) : ℤ) + ((Finset.univ.filter fun w : W => L w ≠ 0).card : ℤ) =
          (q : ℤ) * (q ^ (b - 1) : ℤ) := by exact_mod_cast (hpow ▸ hcomp)
      simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q from hq_pos), Nat.cast_one]
      push_cast at hcompZ ⊢; linarith
    exact_mod_cast hZ

open Classical in
private lemma hyperbolic_linear_cover_mult_le' {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι) (W : ι → Submodule K ((Fin b → K) × (Fin b → K)))
    (hdim : ∀ α ∈ I, finrank K (W α) = b)
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K b w = 0)
    (hcov : ∀ z : (Fin b → K) × (Fin b → K), hyperbolicQ K b z = 0 → ∃ α ∈ I, z ∈ W α)
    (p : (Fin b → K) × (Fin b → K)) (hpQ : hyperbolicQ K b p = 0) (hp0 : p ≠ 0) :
    Fintype.card K ^ (b - 1) + (I.filter fun α => p ∈ W α).card ≤ I.card := by
  classical
  let q := Fintype.card K; have hq2 : 2 ≤ q := Fintype.one_lt_card
  let Ep : Finset ((Fin b → K) × (Fin b → K)) :=
    Finset.univ.filter fun z => hyperbolicQ K b z = 0 ∧ hyperbolicPolar K b p z ≠ 0
  let Iout : Finset ι := I.filter fun α => p ∉ W α
  have hEp_cov : Ep ⊆ Iout.biUnion fun α =>
      Finset.univ.filter fun z => z ∈ W α ∧ hyperbolicPolar K b p z ≠ 0 := fun z hz => by
    have hz' := (Finset.mem_filter.mp hz).2; obtain ⟨α, hαI, hzW⟩ := hcov z hz'.1
    have hp_not : p ∉ W α := fun hpW =>
      hz'.2 ((hyperbolic_const_sheet_totally_isotropic 0 (W α) 0 (by simpa using hQ α hαI)).1 hpW z hzW)
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hp_not⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzW, hz'.2⟩⟩
  have hcard_le : Ep.card ≤ Iout.card * ((q - 1) * q ^ (b - 1)) := calc
    Ep.card ≤ (Iout.biUnion fun α => Finset.univ.filter fun z => z ∈ W α ∧ hyperbolicPolar K b p z ≠ 0).card :=
      Finset.card_le_card hEp_cov
    _ ≤ ∑ α ∈ Iout, (Finset.univ.filter fun z => z ∈ W α ∧ hyperbolicPolar K b p z ≠ 0).card :=
      Finset.card_biUnion_le
    _ = ∑ _α ∈ Iout, ((q - 1) * q ^ (b - 1)) := Finset.sum_congr rfl fun α hα => by
        have hα' := Finset.mem_filter.mp hα
        rw [hyperbolic_sheet_outside_perp_card' hb (W α) (hdim α hα'.1) (hQ α hα'.1) p]
        simp only [hα'.2, ↓reduceIte]; rfl
    _ = Iout.card * ((q - 1) * q ^ (b - 1)) := by simp
  rw [hyperbolic_outside_perp_card' hb p hpQ hp0] at hcard_le
  have hpow : q ^ (2 * b - 2) = q ^ (b - 1) * q ^ (b - 1) := by rw [← pow_add]; congr 1; omega
  change (q - 1) * q ^ (2 * b - 2) ≤ _ at hcard_le; rw [hpow] at hcard_le
  have hIout_ge : q ^ (b - 1) ≤ Iout.card := Nat.le_of_mul_le_mul_right
    (by have heq : q ^ (b - 1) * ((q - 1) * q ^ (b - 1)) = (q - 1) * (q ^ (b - 1) * q ^ (b - 1)) := by ring
        rw [heq]; exact hcard_le)
    (Nat.mul_pos (by omega) (Nat.pow_pos Fintype.card_pos))
  have hpart := card_filter_add_not' I (fun α => p ∈ W α)
  change (I.filter fun α => p ∈ W α).card + Iout.card = I.card at hpart
  change q ^ (b - 1) + (I.filter fun α => p ∈ W α).card ≤ I.card; omega

/-! ### 2.1 Universal `𝔽_q` `Q_5` Concentration-Subspace `W* + ℓ_4` Obstruction (`[FRONT A.1]`) -/

private lemma exists_ne_zero_ne_one_of_card_ge_3 {K : Type*} [Field K] [Fintype K]
    (hq3 : 3 ≤ Fintype.card K) : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 := by
  classical
  by_contra h; push Not at h
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun x _ => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr (h x hx0)
  have hle : Fintype.card K ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_le_two)
  omega

open Classical in
/-- Extract the 5-dimensional concentration subspace `W*` for `Q_5⁻¹(0)` over `𝔽_q`:
every point in `W* \ {0}` has exact multiplicity `c`, and every distinct pair in `S` meets inside `W*`. -/
private lemma fq_q5_extract_wstar {K : Type*} [Field K] [Fintype K]
    (S : Finset (Submodule K ((Fin 5 → K) × (Fin 5 → K))))
    (hdim : ∀ U ∈ S, finrank K U = 5)
    (hQ : ∀ U ∈ S, ∀ w ∈ U, hyperbolicQ K 5 w = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 p = 0 → ∃ U ∈ S, p ∈ U)
    (hc2 : 2 ≤ S.card - Fintype.card K ^ 4)
    (htrig : let q := Fintype.card K; let M := S.card; let c := M - q ^ 4
      2 * ((c - 1) ^ 2 * (q ^ 5 - 1) + (c - 1) * (q ^ 4 - 1)) < M * (M - 2) * (q - 1)) :
    ∃ Wstar : Submodule K ((Fin 5 → K) × (Fin 5 → K)),
      finrank K Wstar = 5 ∧
      (∀ w ∈ Wstar, hyperbolicQ K 5 w = 0) ∧
      (∀ p ∈ (Finset.univ.filter fun p : (Fin 5 → K) × (Fin 5 → K) => p ∈ Wstar).erase 0,
        (S.filter fun U => p ∈ U).card = S.card - Fintype.card K ^ 4) ∧
      (∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁ ≠ U₂ → U₁ ⊓ U₂ ≤ Wstar) := by
  classical
  let V := (Fin 5 → K) × (Fin 5 → K)
  let q := Fintype.card K; let M := S.card; let c := M - q ^ 4
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : 0 < q := Fintype.card_pos
  have hq4_ge1 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq_pos
  have hq5_ge1 : 1 ≤ q ^ 5 := Nat.one_le_pow 5 q hq_pos
  have hM_ge : q ^ 4 + 2 ≤ M := by
    have hc2' : 2 ≤ M - q ^ 4 := hc2
    omega
  let Fnz : Finset V := Finset.univ.filter fun p => hyperbolicQ K 5 p = 0 ∧ p ≠ 0
  let m : V → ℕ := fun p => (S.filter fun U => p ∈ U).card
  have hFnz_card : Fnz.card = (q ^ 4 + 1) * (q ^ 5 - 1) := by
    have hF0 := hyperbolic_fiber0_card_general (K := K) (b := 5) (by omega)
    have h0_mem : (0 : V) ∈ Finset.univ.filter fun p : V => hyperbolicQ K 5 p = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : Fnz = (Finset.univ.filter fun p : V => hyperbolicQ K 5 p = 0).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0]
    have hq5_eq : q ^ 5 = q ^ 4 * q := by rw [pow_succ]
    have h1 : 1 ≤ q ^ 4 * (q ^ 5 + q - 1) := Nat.mul_pos hq4_ge1 (by omega)
    have hZ : ((q ^ 4 * (q ^ 5 + q - 1) - 1 : ℕ) : ℤ) = (((q ^ 4 + 1) * (q ^ 5 - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q ^ 5 + q),
        Nat.cast_mul, Nat.cast_add, Nat.cast_sub hq5_ge1]
      have hq5Z : ((q ^ 5 : ℕ) : ℤ) = ((q ^ 4 : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hq5_eq
      push_cast at hq5Z ⊢; nlinarith
    exact_mod_cast hZ
  have hm_bounds : ∀ p ∈ Fnz, 1 ≤ m p ∧ m p ≤ c := fun p hp => by
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨U, hUS, hpU⟩ := hcov p hp'.1
    have h1 : 1 ≤ m p := Finset.card_pos.mpr ⟨U, Finset.mem_filter.mpr ⟨hUS, hpU⟩⟩
    have hle := hyperbolic_linear_cover_mult_le' (by omega) S id hdim hQ hcov p hp'.1 hp'.2
    change q ^ 4 + m p ≤ M at hle
    exact ⟨h1, by omega⟩
  have hsheet_nz : ∀ U ∈ S, (Fnz.filter fun p => p ∈ U).card = q ^ 5 - 1 := fun U hU => by
    have hsub : (Fnz.filter fun p => p ∈ U) = (Finset.univ.filter fun p : V => p ∈ U).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hp0⟩, hpU⟩ => ⟨hp0, hpU⟩, fun ⟨hp0, hpU⟩ => ⟨⟨hQ U hU p hpU, hp0⟩, hpU⟩⟩
    rw [hsub, card_sub_nz' U, hdim U hU]
  have hsum_m : ∑ p ∈ Fnz, m p = M * (q ^ 5 - 1) := by
    rw [sum_mult_eq', Finset.sum_congr rfl hsheet_nz, Finset.sum_const, smul_eq_mul]
  have hsum_ex : ∑ p ∈ Fnz, (m p - 1) = (c - 1) * (q ^ 5 - 1) := by
    have hadd : ∑ p ∈ Fnz, (m p - 1) + Fnz.card = ∑ p ∈ Fnz, m p := by
      rw [show Fnz.card = ∑ _p ∈ Fnz, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm_bounds p hp).1
    rw [hsum_m, hFnz_card,
      show M * (q ^ 5 - 1) = (q ^ 4 + 1) * (q ^ 5 - 1) + (c - 1) * (q ^ 5 - 1) by
        rw [← add_mul]; congr 1; omega] at hadd
    omega
  -- Upper bound on ∑ m(p)(m(p)-1) via T = {p ∈ Fnz | m p = c}
  let T : Finset V := Fnz.filter fun p => m p = c
  have hpair_ub : ∑ p ∈ Fnz, m p * (m p - 1) ≤ (c - 1) ^ 2 * (q ^ 5 - 1) + (c - 1) * T.card := by
    have hpt : ∀ p ∈ Fnz, m p * (m p - 1) ≤ (c - 1) * (m p - 1) + if m p = c then (c - 1) else 0 := fun p hp => by
      have ⟨h1, hle⟩ := hm_bounds p hp
      split_ifs with hEq
      · rw [hEq]
        have : c * (c - 1) = (c - 1) * (c - 1) + (c - 1) := by
          cases c with | zero => omega | succ x => simp; ring
        omega
      · have hle' : m p ≤ c - 1 := by omega
        exact (Nat.mul_le_mul_right _ hle').trans (Nat.le_add_right _ _)
    calc ∑ p ∈ Fnz, m p * (m p - 1)
        ≤ ∑ p ∈ Fnz, ((c - 1) * (m p - 1) + if m p = c then (c - 1) else 0) := Finset.sum_le_sum hpt
      _ = (c - 1) * (∑ p ∈ Fnz, (m p - 1)) + ∑ p ∈ Fnz, (if m p = c then (c - 1) else 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (c - 1) ^ 2 * (q ^ 5 - 1) + (c - 1) * T.card := by
          rw [hsum_ex, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; ring
  -- Lower bound on 2 * ∑ m(p)(m(p)-1) via parity families against stdW0
  have hpair_lb : M * (M - 2) * (q - 1) ≤ 2 * ∑ p ∈ Fnz, m p * (m p - 1) := by
    let G0 := S.filter fun U => finrank K ↥(U ⊓ stdW0 K 5) % 2 = 0
    let L0 := S.filter fun U => ¬ (finrank K ↥(U ⊓ stdW0 K 5) % 2 = 0)
    have hGL0 : G0.card + L0.card = M := card_filter_add_not' S _
    have hsame : ∀ U₁ ∈ S, ∀ U₂ ∈ S,
        finrank K ↥(U₁ ⊓ stdW0 K 5) % 2 = finrank K ↥(U₂ ⊓ stdW0 K 5) % 2 →
        q - 1 ≤ (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := fun U₁ h1 U₂ h2 hpar => by
      have hodd := hyperbolic_max_ts_inter_parity U₁ U₂ (hdim U₁ h1) (hdim U₂ h2) (hQ U₁ h1) (hQ U₂ h2)
      have hd1 : 1 ≤ finrank K ↥(U₁ ⊓ U₂) := by
        have hodd1 : finrank K ↥(U₁ ⊓ U₂) % 2 = 1 := by omega
        omega
      have hsub : (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂) =
          (Finset.univ.filter fun p : V => p ∈ (U₁ ⊓ U₂ : Submodule K V)).erase 0 := by
        ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]
        exact ⟨fun ⟨⟨_, hp0⟩, a, b⟩ => ⟨hp0, a, b⟩, fun ⟨hp0, a, b⟩ => ⟨⟨hQ U₁ h1 p a, hp0⟩, a, b⟩⟩
      rw [hsub, card_sub_nz' (U₁ ⊓ U₂)]
      have hqle : q ^ 1 ≤ q ^ finrank K ↥(U₁ ⊓ U₂) := Nat.pow_le_pow_right hq_pos hd1
      rw [pow_one] at hqle; change q - 1 ≤ q ^ finrank K ↥(U₁ ⊓ U₂) - 1; omega
    have hfam : ∀ A : Finset (Submodule K V), A ⊆ S →
        (∀ U₁ ∈ A, ∀ U₂ ∈ A, finrank K ↥(U₁ ⊓ stdW0 K 5) % 2 = finrank K ↥(U₂ ⊓ stdW0 K 5) % 2) →
        A.card * (A.card - 1) * (q - 1) ≤
          ∑ U₁ ∈ A, ∑ U₂ ∈ S.erase U₁, (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := fun A hAS hpar => by
      calc A.card * (A.card - 1) * (q - 1)
          = ∑ U₁ ∈ A, ∑ _U₂ ∈ A.erase U₁, (q - 1) := by
              rw [Finset.sum_congr rfl fun U₁ hU₁ => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hU₁]]
              simp [mul_assoc]
        _ ≤ ∑ U₁ ∈ A, ∑ U₂ ∈ A.erase U₁, (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card :=
            Finset.sum_le_sum fun U₁ h1 => Finset.sum_le_sum fun U₂ h2 =>
              hsame U₁ (hAS h1) U₂ (hAS (Finset.mem_of_mem_erase h2)) (hpar U₁ h1 U₂ (Finset.mem_of_mem_erase h2))
        _ ≤ ∑ U₁ ∈ A, ∑ U₂ ∈ S.erase U₁, (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ hAS)
    have hlb : (G0.card * (G0.card - 1) + L0.card * (L0.card - 1)) * (q - 1) ≤ ∑ p ∈ Fnz, m p * (m p - 1) := by
      rw [sum_mult_pair_eq']
      have hsplit : ∑ U₁ ∈ S, ∑ U₂ ∈ S.erase U₁, (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card =
          ∑ U₁ ∈ G0, ∑ U₂ ∈ S.erase U₁, (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card +
          ∑ U₁ ∈ L0, ∑ U₂ ∈ S.erase U₁, (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext U; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hsplit, add_mul]
      exact Nat.add_le_add
        (hfam G0 (Finset.filter_subset _ _) fun U₁ h1 U₂ h2 =>
          (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        (hfam L0 (Finset.filter_subset _ _) fun U₁ h1 U₂ h2 => by
          have h1ne : finrank K ↥(U₁ ⊓ stdW0 K 5) % 2 ≠ 0 := (Finset.mem_filter.mp h1).2
          have h2ne : finrank K ↥(U₂ ⊓ stdW0 K 5) % 2 ≠ 0 := (Finset.mem_filter.mp h2).2
          have h1' : finrank K ↥(U₁ ⊓ stdW0 K 5) % 2 = 1 := by omega
          have h2' : finrank K ↥(U₂ ⊓ stdW0 K 5) % 2 = 1 := by omega
          exact h1'.trans h2'.symm)
    have hcs : M * (M - 2) ≤ 2 * (G0.card * (G0.card - 1) + L0.card * (L0.card - 1)) := by
      have hZ : ((M * (M - 2) : ℕ) : ℤ) ≤ ((2 * (G0.card * (G0.card - 1) + L0.card * (L0.card - 1)) : ℕ) : ℤ) := by
        have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
          cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
        have hGLZ : (G0.card : ℤ) + (L0.card : ℤ) = (M : ℤ) := by exact_mod_cast hGL0
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_mul, Nat.cast_add, hcase G0.card, hcase L0.card]
        push_cast; nlinarith [sq_nonneg ((G0.card : ℤ) - (L0.card : ℤ))]
      exact_mod_cast hZ
    have h1 := Nat.mul_le_mul_right (q - 1) hcs
    have h2 := Nat.mul_le_mul_left 2 hlb
    nlinarith
  have hT_ge : q ^ 4 ≤ T.card := by
    by_contra hlt; push Not at hlt
    have hle : T.card ≤ q ^ 4 - 1 := by omega
    have hmul : (c - 1) * T.card ≤ (c - 1) * (q ^ 4 - 1) := Nat.mul_le_mul_left _ hle
    have htr : 2 * ((c - 1) ^ 2 * (q ^ 5 - 1) + (c - 1) * (q ^ 4 - 1)) < M * (M - 2) * (q - 1) := htrig
    omega
  -- Step A: For every p ∈ T and every z ∈ Q_5⁻¹(0) with ω(p, z) ≠ 0, m(z) = 1!
  have hm_eq1_of_polar_ne : ∀ p ∈ T, ∀ z : V, hyperbolicQ K 5 z = 0 →
      hyperbolicPolar K 5 p z ≠ 0 → m z = 1 := fun p hp z hzQ hpol => by
    have hpF := (Finset.mem_filter.mp hp).1
    have hp' := (Finset.mem_filter.mp hpF).2
    have hmp : m p = c := (Finset.mem_filter.mp hp).2
    let Sout := S.filter fun U => p ∉ U
    have hSout_card : Sout.card = q ^ 4 := by
      have hpart := card_filter_add_not' S (fun U => p ∈ U)
      change m p + Sout.card = M at hpart; omega
    let Ep : Finset V := Finset.univ.filter fun y => hyperbolicQ K 5 y = 0 ∧ hyperbolicPolar K 5 p y ≠ 0
    have hEp_card : Ep.card = q ^ 4 * ((q - 1) * q ^ 4) := by
      rw [hyperbolic_outside_perp_card' (by omega) p hp'.1 hp'.2]
      change (q - 1) * q ^ 8 = q ^ 4 * ((q - 1) * q ^ 4)
      rw [show q ^ 8 = q ^ 4 * q ^ 4 by rw [← pow_add]]
      ring
    have hsum_Ep : ∑ y ∈ Ep, m y = Ep.card := by
      have hm_out : ∀ y ∈ Ep, m y = (Sout.filter fun U => y ∈ U).card := fun y hy => by
        have hy' := (Finset.mem_filter.mp hy).2
        show (S.filter fun U => y ∈ U).card = (Sout.filter fun U => y ∈ U).card
        congr 1; ext U; simp only [Sout, Finset.mem_filter]
        refine ⟨fun ⟨hUS, hyU⟩ => ⟨⟨hUS, fun hpU => hy'.2
          ((hyperbolic_const_sheet_totally_isotropic 0 U 0 (by simpa using hQ U hUS)).1 hpU y hyU)⟩, hyU⟩,
          fun ⟨⟨hUS, _⟩, hyU⟩ => ⟨hUS, hyU⟩⟩
      rw [Finset.sum_congr rfl hm_out, sum_mult_eq']
      have heach : ∀ U ∈ Sout, (Ep.filter fun y => y ∈ U).card = (q - 1) * q ^ 4 := fun U hU => by
        have hU' := Finset.mem_filter.mp hU
        have hEq : Ep.filter (fun y => y ∈ U) =
            Finset.univ.filter (fun y : V => y ∈ U ∧ hyperbolicPolar K 5 p y ≠ 0) := by
          ext y; simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨hQ U hU'.1 y h3, h2⟩, h3⟩⟩
        rw [hEq, hyperbolic_sheet_outside_perp_card' (by omega) U (hdim U hU'.1) (hQ U hU'.1) p]
        simp only [hU'.2, ↓reduceIte]; rfl
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hSout_card, hEp_card]
    have hge1 : ∀ y ∈ Ep, 1 ≤ m y := fun y hy => by
      have hy' := (Finset.mem_filter.mp hy).2
      have hy0 : y ≠ 0 := fun h0 => hy'.2 (by rw [h0, map_zero])
      exact (hm_bounds y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.1, hy0⟩)).1
    have hsum_zero : ∑ y ∈ Ep, (m y - 1) = 0 := by
      have hadd : ∑ y ∈ Ep, (m y - 1) + Ep.card = ∑ y ∈ Ep, m y := by
        rw [show Ep.card = ∑ _y ∈ Ep, 1 by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y hy => Nat.sub_add_cancel (hge1 y hy)
      omega
    have hzEp : z ∈ Ep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzQ, hpol⟩
    have h0 := (Finset.sum_eq_zero_iff.mp hsum_zero) z hzEp
    have h1 := hge1 z hzEp; omega
  -- Step B: W* := span(T) is 5-dimensional totally singular, m = 1 outside W*, m = c on W* \ {0}
  let Wstar : Submodule K V := Submodule.span K (T : Set V)
  have hT_orth : ∀ p₁ ∈ T, ∀ p₂ ∈ T, hyperbolicPolar K 5 p₁ p₂ = 0 := fun p₁ h1 p₂ h2 => by
    by_contra hne
    have hQ2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
    have hm1 := hm_eq1_of_polar_ne p₁ h1 p₂ hQ2 hne
    have hmc := (Finset.mem_filter.mp h2).2
    omega
  have hWstar_iso : ∀ u ∈ Wstar, ∀ v ∈ Wstar, hyperbolicPolar K 5 u v = 0 := by
    have hT_ker : ∀ p₁ ∈ T, Wstar ≤ LinearMap.ker (hyperbolicPolar K 5 p₁) := fun p₁ h1 =>
      Submodule.span_le.mpr fun p₂ h2 => hT_orth p₁ h1 p₂ h2
    intro u hu
    have hu_ker : Wstar ≤ LinearMap.ker (hyperbolicPolar K 5 u) :=
      Submodule.span_le.mpr fun p₁ h1 => by
        change hyperbolicPolar K 5 u p₁ = 0
        rw [hyperbolicPolar_symm]; exact hT_ker p₁ h1 hu
    exact fun v hv => hu_ker hv
  have hWstar_Q : ∀ w ∈ Wstar, hyperbolicQ K 5 w = 0 := fun w hw => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro p hp; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    · simp [hyperbolicQ, dotProduct]
    · intro x y hx hy hQx hQy
      rw [hyperbolicQ_add, hQx, hQy, hWstar_iso x hx y hy]; ring
    · intro a x _ hQx; rw [hyperbolicQ_smul, hQx, mul_zero]
  have hWstar_dim : finrank K Wstar = 5 := by
    have hle5 : finrank K Wstar ≤ 5 :=
      (hyperbolic_const_sheet_totally_isotropic 0 Wstar 0 (fun w hw => by simpa using hWstar_Q w hw)).2
    have hsub : T ⊆ (Finset.univ.filter fun p : V => p ∈ Wstar).erase 0 := fun p hp =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span hp⟩⟩
    have hcard_le : q ^ 4 ≤ q ^ finrank K Wstar - 1 := by
      calc q ^ 4 ≤ T.card := hT_ge
        _ ≤ ((Finset.univ.filter fun p : V => p ∈ Wstar).erase 0).card := Finset.card_le_card hsub
        _ = q ^ finrank K Wstar - 1 := card_sub_nz' Wstar
    have hlt : q ^ 4 < q ^ finrank K Wstar := by omega
    have h4lt : 4 < finrank K Wstar := (Nat.pow_lt_pow_iff_right (by omega : 1 < q)).mp hlt
    omega
  have hWstar_perp : hypPerp Wstar = Wstar := by
    have hsum := finrank_add_finrank_hypPerp Wstar
    exact (Submodule.eq_of_le_of_finrank_eq hWstar_iso (by rw [hWstar_dim] at hsum ⊢; omega)).symm
  have hm_out_Wstar : ∀ z ∈ Fnz, z ∉ Wstar → m z = 1 := fun z hz hznot => by
    have hnot_perp : z ∉ hypPerp Wstar := by rwa [hWstar_perp]
    have hnot_le : ¬ (Wstar ≤ LinearMap.ker (hyperbolicPolar K 5 z)) := fun hle =>
      hnot_perp fun w hw => LinearMap.mem_ker.mp (hle hw)
    have hex : ∃ p ∈ T, hyperbolicPolar K 5 p z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hnot_le (Submodule.span_le.mpr fun p hp => by
        change hyperbolicPolar K 5 z p = 0; rw [hyperbolicPolar_symm]; exact hall p hp)
    obtain ⟨p, hpT, hpol⟩ := hex
    exact hm_eq1_of_polar_ne p hpT z (Finset.mem_filter.mp hz).2.1 hpol
  let Wnz : Finset V := (Finset.univ.filter fun p : V => p ∈ Wstar).erase 0
  have hWnz_card : Wnz.card = q ^ 5 - 1 := by rw [card_sub_nz' Wstar, hWstar_dim]
  have hWnz_sub : Wnz ⊆ Fnz := fun p hp => by
    have ⟨hp0, hpW⟩ := Finset.mem_erase.mp hp
    have hpW' : p ∈ Wstar := (Finset.mem_filter.mp hpW).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWstar_Q p hpW', hp0⟩
  have hm_in_Wnz : ∀ p ∈ Wnz, m p = c := by
    have hsum_Wnz : ∑ p ∈ Wnz, (m p - 1) = (c - 1) * (q ^ 5 - 1) := by
      rw [← hsum_ex, ← Finset.sum_subset hWnz_sub]
      intro p hpF hpnot
      have hpnotW : p ∉ Wstar := fun hpW => hpnot (Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hpF).2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpW⟩⟩)
      rw [hm_out_Wstar p hpF hpnotW]; rfl
    have hdiff_zero : ∑ p ∈ Wnz, ((c - 1) - (m p - 1)) = 0 := by
      have hadd : ∑ p ∈ Wnz, ((c - 1) - (m p - 1)) + ∑ p ∈ Wnz, (m p - 1) = ∑ _p ∈ Wnz, (c - 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (by have := (hm_bounds p (hWnz_sub hp)).2; omega)
      rw [hsum_Wnz, Finset.sum_const, smul_eq_mul, hWnz_card, mul_comm (q ^ 5 - 1)] at hadd
      exact Nat.add_right_cancel (hadd.trans (zero_add _).symm)
    intro p hp
    have h0 := (Finset.sum_eq_zero_iff.mp hdiff_zero) p hp
    have ⟨h1, h2⟩ := hm_bounds p (hWnz_sub hp); omega
  -- Step C: Distinct sheets in S meet ONLY inside W*!
  have hinter_in_Wstar : ∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁ ≠ U₂ → U₁ ⊓ U₂ ≤ Wstar := fun U₁ h1 U₂ h2 hne p ⟨hp1, hp2⟩ => by
    by_cases hp0 : p = 0
    · rw [hp0]; exact Wstar.zero_mem
    · by_contra hpnotW
      have hpF : p ∈ Fnz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ U₁ h1 p hp1, hp0⟩
      have hm1 := hm_out_Wstar p hpF hpnotW
      have hgt1 : 1 < m p := Finset.one_lt_card.mpr
        ⟨U₁, Finset.mem_filter.mpr ⟨h1, hp1⟩, U₂, Finset.mem_filter.mpr ⟨h2, hp2⟩, hne⟩
      omega
  exact ⟨Wstar, hWstar_dim, hWstar_Q, hm_in_Wnz, hinter_in_Wstar⟩

/-- **`[FRONT A.1]` Universal `𝔽_q` `Q_5` Concentration-Subspace `W* + ℓ_4` Obstruction:**
For ANY finite field `K` (`q = |K|`) and ANY deduplicated family `S` of 5-dimensional totally
singular subspaces covering `Q_5⁻¹(0)` with `M = |S|`, `c = M - q⁴ ≥ 2`, satisfying the
concentration trigger `2 ((c - 1)² (q⁵ - 1) + (c - 1) (q⁴ - 1)) < M (M - 2) (q - 1)`,
the maximum-multiplicity locus `T = { p ∈ Q_5⁻¹(0) \ {0} | m(p) = c }` spans a 5-dimensional
totally singular subspace `W*` with `m(p) = c` on `W* \ {0}` and `m(p) = 1` outside `W*`,
forcing the coupled `(g', ℓ', ℓ₄)` incidence system. -/
theorem hyperbolic_b5_fq_wstar_obstruction {K : Type*} [Field K] [Fintype K]
    (S : Finset (Submodule K ((Fin 5 → K) × (Fin 5 → K))))
    (hdim : ∀ U ∈ S, finrank K U = 5)
    (hQ : ∀ U ∈ S, ∀ w ∈ U, hyperbolicQ K 5 w = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 p = 0 → ∃ U ∈ S, p ∈ U)
    (hc2 : 2 ≤ S.card - Fintype.card K ^ 4)
    (htrig : let q := Fintype.card K; let M := S.card; let c := M - q ^ 4
      2 * ((c - 1) ^ 2 * (q ^ 5 - 1) + (c - 1) * (q ^ 4 - 1)) < M * (M - 2) * (q - 1)) :
    let q := Fintype.card K; let M := S.card; let c := M - q ^ 4
    ∃ g' l' l4 : ℕ, g' + l' = M ∧ l4 ≤ l' ∧
      (q - 1) * l' * (l' - 1) ≤ (c - 1) * (l' * (q ^ 2 - 1) + l4 * (q ^ 4 - q ^ 2)) ∧
      (q - 1) * (g' * (g' - 1) + l' * (l' - 1)) + l4 * (l4 - 1) * (q ^ 3 - q) ≤
        c * (c - 1) * (q ^ 5 - 1) := by
  classical
  let V := (Fin 5 → K) × (Fin 5 → K)
  let q := Fintype.card K; let M := S.card; let c := M - q ^ 4
  have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨Wstar, hWstar_dim, hWstar_Q, hm_in_Wnz, hinter_in_Wstar⟩ :=
    fq_q5_extract_wstar S hdim hQ hcov hc2 htrig
  let Wnz : Finset V := (Finset.univ.filter fun p : V => p ∈ Wstar).erase 0
  have hWnz_card : Wnz.card = q ^ 5 - 1 := by rw [card_sub_nz' Wstar, hWstar_dim]
  -- Split S by parity of finrank(U ⊓ W*) into G' (odd), L' (even), L4 (dim 4)
  let G' := S.filter fun U => finrank K ↥(U ⊓ Wstar) % 2 = 1
  let L' := S.filter fun U => ¬ (finrank K ↥(U ⊓ Wstar) % 2 = 1)
  let L4 := L'.filter fun U => finrank K ↥(U ⊓ Wstar) = 4
  have hsame_par : ∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁ ≠ U₂ →
      finrank K ↥(U₁ ⊓ Wstar) % 2 = finrank K ↥(U₂ ⊓ Wstar) % 2 →
      q - 1 ≤ (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := fun U₁ h1 U₂ h2 hne hpar => by
    have hp1 := hyperbolic_max_ts_inter_parity U₁ Wstar (hdim U₁ h1) hWstar_dim (hQ U₁ h1) hWstar_Q
    have hp2 := hyperbolic_max_ts_inter_parity U₂ Wstar (hdim U₂ h2) hWstar_dim (hQ U₂ h2) hWstar_Q
    have hp12 := hyperbolic_max_ts_inter_parity U₁ U₂ (hdim U₁ h1) (hdim U₂ h2) (hQ U₁ h1) (hQ U₂ h2)
    have hd1 : 1 ≤ finrank K ↥(U₁ ⊓ U₂) := by
      have hodd : finrank K ↥(U₁ ⊓ U₂) % 2 = 1 := by omega
      omega
    have hEq : (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂) =
        (Finset.univ.filter fun p : V => p ∈ (U₁ ⊓ U₂ : Submodule K V)).erase 0 := by
      ext p; simp only [Wnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]
      exact ⟨fun ⟨⟨hp0, _⟩, a, b⟩ => ⟨hp0, a, b⟩,
        fun ⟨hp0, a, b⟩ => ⟨⟨hp0, hinter_in_Wstar U₁ h1 U₂ h2 hne ⟨a, b⟩⟩, a, b⟩⟩
    rw [hEq, card_sub_nz' (U₁ ⊓ U₂)]
    have hqle : q ^ 1 ≤ q ^ finrank K ↥(U₁ ⊓ U₂) := Nat.pow_le_pow_right hq_pos hd1
    rw [pow_one] at hqle; change q - 1 ≤ q ^ finrank K ↥(U₁ ⊓ U₂) - 1; omega
  refine ⟨G'.card, L'.card, L4.card, card_filter_add_not' S _,
    Finset.card_le_card (Finset.filter_subset _ _), ?_, ?_⟩
  · -- Inequality 1: (q - 1) * l' * (l' - 1) ≤ (c - 1) * (l' * (q^2 - 1) + l4 * (q^4 - q^2))
    let mL : V → ℕ := fun p => (L'.filter fun U => p ∈ U).card
    have hL_same : ∀ U₁ ∈ L', ∀ U₂ ∈ L'.erase U₁,
        q - 1 ≤ (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := fun U₁ h1 U₂ h2 => by
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)
      have h1ne : finrank K ↥(U₁ ⊓ Wstar) % 2 ≠ 1 := h1'.2
      have h2ne : finrank K ↥(U₂ ⊓ Wstar) % 2 ≠ 1 := h2'.2
      exact hsame_par U₁ h1'.1 U₂ h2'.1 (Finset.ne_of_mem_erase h2).symm (by omega)
    have hL_lb : (q - 1) * L'.card * (L'.card - 1) ≤ ∑ p ∈ Wnz, mL p * (mL p - 1) := by
      rw [sum_mult_pair_eq']
      calc (q - 1) * L'.card * (L'.card - 1)
          = ∑ U₁ ∈ L', ∑ _U₂ ∈ L'.erase U₁, (q - 1) := by
              rw [Finset.sum_congr rfl fun U₁ hU₁ => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hU₁]]
              simp [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ ∑ U₁ ∈ L', ∑ U₂ ∈ L'.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card :=
            Finset.sum_le_sum fun U₁ h1 => Finset.sum_le_sum fun U₂ h2 => hL_same U₁ h1 U₂ h2
    have hL_ub : ∑ p ∈ Wnz, mL p * (mL p - 1) ≤ (c - 1) * ∑ p ∈ Wnz, mL p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hmL_le : mL p ≤ c := by
        rw [show c = (S.filter fun U => p ∈ U).card from (hm_in_Wnz p hp).symm]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have : mL p - 1 ≤ c - 1 := by omega
      calc mL p * (mL p - 1) = (mL p - 1) * mL p := mul_comm _ _
        _ ≤ (c - 1) * mL p := Nat.mul_le_mul_right _ this
    have hsum_mL : ∑ p ∈ Wnz, mL p ≤ L'.card * (q ^ 2 - 1) + L4.card * (q ^ 4 - q ^ 2) := by
      rw [sum_mult_eq']
      have heach : ∀ U ∈ L', (Wnz.filter fun p => p ∈ U).card ≤
          (q ^ 2 - 1) + if finrank K ↥(U ⊓ Wstar) = 4 then (q ^ 4 - q ^ 2) else 0 := fun U hU => by
        have hU' := Finset.mem_filter.mp hU
        have hEq : Wnz.filter (fun p => p ∈ U) =
            (Finset.univ.filter fun p : V => p ∈ (U ⊓ Wstar : Submodule K V)).erase 0 := by
          ext p; simp only [Wnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]
          tauto
        rw [hEq, card_sub_nz' (U ⊓ Wstar)]
        have hle5 : finrank K ↥(U ⊓ Wstar) ≤ 5 := by
          have hle := Submodule.finrank_mono (show U ⊓ Wstar ≤ Wstar from inf_le_right)
          omega
        have hne1 : finrank K ↥(U ⊓ Wstar) % 2 ≠ 1 := hU'.2
        have heven : finrank K ↥(U ⊓ Wstar) % 2 = 0 := by omega
        split_ifs with hd4
        · rw [hd4]
          have hq24 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq_pos (by omega)
          have hq2_1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
          change q ^ 4 - 1 ≤ (q ^ 2 - 1) + (q ^ 4 - q ^ 2); omega
        · have hd2 : finrank K ↥(U ⊓ Wstar) ≤ 2 := by omega
          have hqle : q ^ finrank K ↥(U ⊓ Wstar) ≤ q ^ 2 := Nat.pow_le_pow_right hq_pos hd2
          change q ^ finrank K ↥(U ⊓ Wstar) - 1 ≤ (q ^ 2 - 1) + 0; omega
      calc ∑ U ∈ L', (Wnz.filter fun p => p ∈ U).card
          ≤ ∑ U ∈ L', ((q ^ 2 - 1) + if finrank K ↥(U ⊓ Wstar) = 4 then (q ^ 4 - q ^ 2) else 0) :=
            Finset.sum_le_sum heach
        _ = L'.card * (q ^ 2 - 1) + L4.card * (q ^ 4 - q ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter,
              Finset.sum_const, smul_eq_mul]
    exact (hL_lb.trans hL_ub).trans (Nat.mul_le_mul_left _ hsum_mL)
  · -- Inequality 2: (q - 1)*(g'*(g'-1) + l'*(l'-1)) + l4*(l4-1)*(q^3 - q) ≤ c*(c - 1)*(q^5 - 1)
    have htot : ∑ U₁ ∈ S, ∑ U₂ ∈ S.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card =
        c * (c - 1) * (q ^ 5 - 1) := by
      rw [← sum_mult_pair_eq']
      rw [Finset.sum_congr rfl fun p hp => by rw [hm_in_Wnz p hp], Finset.sum_const, smul_eq_mul, hWnz_card]
      ring
    rw [← htot]
    have hsplit : ∑ U₁ ∈ S, ∑ U₂ ∈ S.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card =
        ∑ U₁ ∈ G', ∑ U₂ ∈ S.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card +
        ∑ U₁ ∈ L', ∑ U₂ ∈ S.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext U; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hsplit]
    have hG_lb : (q - 1) * (G'.card * (G'.card - 1)) ≤
        ∑ U₁ ∈ G', ∑ U₂ ∈ S.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := by
      calc (q - 1) * (G'.card * (G'.card - 1))
          = ∑ U₁ ∈ G', ∑ _U₂ ∈ G'.erase U₁, (q - 1) := by
              rw [Finset.sum_congr rfl fun U₁ hU₁ => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hU₁]]
              simp [mul_comm, mul_left_comm]
        _ ≤ ∑ U₁ ∈ G', ∑ U₂ ∈ G'.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card :=
            Finset.sum_le_sum fun U₁ h1 => Finset.sum_le_sum fun U₂ h2 => by
              have h1' := Finset.mem_filter.mp h1
              have h2' := Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)
              exact hsame_par U₁ h1'.1 U₂ h2'.1 (Finset.ne_of_mem_erase h2).symm (h1'.2.trans h2'.2.symm)
        _ ≤ ∑ U₁ ∈ G', ∑ U₂ ∈ S.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.filter_subset _ _))
    have hL_lb2 : (q - 1) * (L'.card * (L'.card - 1)) + L4.card * (L4.card - 1) * (q ^ 3 - q) ≤
        ∑ U₁ ∈ L', ∑ U₂ ∈ S.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := by
      have hpair_ge : ∀ U₁ ∈ L', ∀ U₂ ∈ L'.erase U₁,
          (q - 1) + (if U₁ ∈ L4 ∧ U₂ ∈ L4 then (q ^ 3 - q) else 0) ≤
          (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := fun U₁ h1 U₂ h2 => by
        have h1' := Finset.mem_filter.mp h1
        have h2' := Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)
        have hne : U₁ ≠ U₂ := (Finset.ne_of_mem_erase h2).symm
        split_ifs with h44
        · have hEq : (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂) =
              (Finset.univ.filter fun p : V => p ∈ (U₁ ⊓ U₂ : Submodule K V)).erase 0 := by
            ext p; simp only [Wnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]
            exact ⟨fun ⟨⟨hp0, _⟩, a, b⟩ => ⟨hp0, a, b⟩,
              fun ⟨hp0, a, b⟩ => ⟨⟨hp0, hinter_in_Wstar U₁ h1'.1 U₂ h2'.1 hne ⟨a, b⟩⟩, a, b⟩⟩
          rw [hEq, card_sub_nz' (U₁ ⊓ U₂)]
          have hd1 : finrank K ↥(U₁ ⊓ Wstar) = 4 := (Finset.mem_filter.mp h44.1).2
          have hd2 : finrank K ↥(U₂ ⊓ Wstar) = 4 := (Finset.mem_filter.mp h44.2).2
          have hsup_le : finrank K ↥((U₁ ⊓ Wstar) ⊔ (U₂ ⊓ Wstar)) ≤ 5 := by
            have := Submodule.finrank_mono (sup_le (inf_le_right : U₁ ⊓ Wstar ≤ Wstar) (inf_le_right : U₂ ⊓ Wstar ≤ Wstar))
            omega
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊓ Wstar) (U₂ ⊓ Wstar)
          have hinf_le : finrank K ↥((U₁ ⊓ Wstar) ⊓ (U₂ ⊓ Wstar)) ≤ finrank K ↥(U₁ ⊓ U₂) :=
            Submodule.finrank_mono (inf_le_inf inf_le_left inf_le_left)
          have hd3 : 3 ≤ finrank K ↥(U₁ ⊓ U₂) := by omega
          have hq3le : q ^ 3 ≤ q ^ finrank K ↥(U₁ ⊓ U₂) := Nat.pow_le_pow_right hq_pos hd3
          have hqq3 : q ≤ q ^ 3 := by
            calc q = q ^ 1 := (pow_one q).symm
              _ ≤ q ^ 3 := Nat.pow_le_pow_right hq_pos (by omega)
          change (q - 1) + (q ^ 3 - q) ≤ q ^ finrank K ↥(U₁ ⊓ U₂) - 1; omega
        · have h1ne : finrank K ↥(U₁ ⊓ Wstar) % 2 ≠ 1 := h1'.2
          have h2ne : finrank K ↥(U₂ ⊓ Wstar) % 2 ≠ 1 := h2'.2
          simpa using hsame_par U₁ h1'.1 U₂ h2'.1 hne (by omega)
      have hsum_L4 : ∑ U₁ ∈ L', ∑ U₂ ∈ L'.erase U₁, (if U₁ ∈ L4 ∧ U₂ ∈ L4 then (q ^ 3 - q) else 0) =
          L4.card * (L4.card - 1) * (q ^ 3 - q) := by
        have hstep1 : ∀ U₁ ∈ L',
            ∑ U₂ ∈ L'.erase U₁, (if U₁ ∈ L4 ∧ U₂ ∈ L4 then (q ^ 3 - q) else 0) =
            if U₁ ∈ L4 then (L4.card - 1) * (q ^ 3 - q) else 0 := fun U₁ _ => by
          split_ifs with h14
          · have hfil : (L'.erase U₁).filter (fun U₂ => U₁ ∈ L4 ∧ U₂ ∈ L4) = L4.erase U₁ := by
              ext U₂; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨hne, _⟩, _, h24⟩ => ⟨hne, h24⟩,
                fun ⟨hne, h24⟩ => ⟨⟨hne, (Finset.mem_filter.mp h24).1⟩, h14, h24⟩⟩
            rw [← Finset.sum_filter, hfil, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h14]
          · exact Finset.sum_eq_zero fun U₂ _ => by simp [h14]
        rw [Finset.sum_congr rfl hstep1, ← Finset.sum_filter,
          show L'.filter (fun U₁ => U₁ ∈ L4) = L4 from by
            ext U; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩,
          Finset.sum_const, smul_eq_mul, mul_assoc]
      calc (q - 1) * (L'.card * (L'.card - 1)) + L4.card * (L4.card - 1) * (q ^ 3 - q)
          = (∑ U₁ ∈ L', ∑ _U₂ ∈ L'.erase U₁, (q - 1)) +
            ∑ U₁ ∈ L', ∑ U₂ ∈ L'.erase U₁, (if U₁ ∈ L4 ∧ U₂ ∈ L4 then (q ^ 3 - q) else 0) := by
              rw [hsum_L4, Finset.sum_congr rfl fun U₁ hU₁ => by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hU₁]]
              simp [mul_comm, mul_left_comm]
        _ = ∑ U₁ ∈ L', ∑ U₂ ∈ L'.erase U₁, ((q - 1) + if U₁ ∈ L4 ∧ U₂ ∈ L4 then (q ^ 3 - q) else 0) := by
              simp only [Finset.sum_add_distrib]
        _ ≤ ∑ U₁ ∈ L', ∑ U₂ ∈ L'.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card :=
              Finset.sum_le_sum fun U₁ h1 => Finset.sum_le_sum fun U₂ h2 => hpair_ge U₁ h1 U₂ h2
        _ ≤ ∑ U₁ ∈ L', ∑ U₂ ∈ S.erase U₁, (Wnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.filter_subset _ _))
    rw [mul_add, add_assoc]; exact Nat.add_le_add hG_lb hL_lb2

/-- Lift & deduplicate any affine cover of `Q_5⁻¹(0)` over `K` (`|K| ≥ 3`) to a `Finset` of
distinct 5-dim totally singular subspaces `S` with `S.card ≤ I.card`. -/
private lemma fq_q5_affine_lift_dedup {K : Type*} [Field K] [Fintype K]
    (hq3 : 3 ≤ Fintype.card K) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    ∃ S : Finset (Submodule K ((Fin 5 → K) × (Fin 5 → K))),
      S.card ≤ I.card ∧
      (∀ U ∈ S, finrank K U = 5) ∧
      (∀ U ∈ S, ∀ w ∈ U, hyperbolicQ K 5 w = 0) ∧
      (∀ p : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 p = 0 → ∃ U ∈ S, p ∈ U) := by
  classical
  have hK3 := exists_ne_zero_ne_one_of_card_ge_3 hq3
  have hext : ∀ α : ι, ∃ U : Submodule K ((Fin 5 → K) × (Fin 5 → K)),
      α ∈ I → finrank K U = 5 ∧ (∀ p ∈ affineSheetSet (z α) (W α), p ∈ U) ∧
        ∀ w ∈ U, hyperbolicQ K 5 w = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W₁, _, hsub, hQ1⟩ := hyperbolic_affine_sheet_lifts_to_linear hK3 (z α) (W α) (hin α hα)
      obtain ⟨U, hd, hle, hQU⟩ := hyperbolic_linear_extends_to_max' W₁ hQ1
      exact ⟨U, fun _ => ⟨hd, fun p hp => hle (hsub p hp), hQU⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose f hf using hext
  refine ⟨I.image f, Finset.card_image_le, ?_, ?_, ?_⟩
  · intro U hU; rcases Finset.mem_image.mp hU with ⟨α, hα, rfl⟩; exact (hf α hα).1
  · intro U hU; rcases Finset.mem_image.mp hU with ⟨α, hα, rfl⟩; exact (hf α hα).2.2
  · intro p hp; obtain ⟨α, hα, hpS⟩ := hcov p hp
    exact ⟨f α, Finset.mem_image_of_mem f hα, (hf α hα).2.1 p hpS⟩

/-- Pure-`ℤ` convexity lemma: a quadratic `f(x) = L x² + B x + C` with `L > 0` that is negative
at both endpoints `lo ≤ x ≤ hi` is strictly negative at `x`! -/
private lemma quad_convex_neg_on_interval (L B C lo hi x : ℤ)
    (hL : 0 < L) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hflo : L * lo ^ 2 + B * lo + C < 0) (hfhi : L * hi ^ 2 + B * hi + C < 0) :
    L * x ^ 2 + B * x + C < 0 := by
  by_cases hEq : lo = hi
  · have : x = hi := by linarith
    rwa [this]
  · have hd : 0 < hi - lo := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hEq)))
    have hprod : 0 ≤ (hi - lo) * (x - lo) * (hi - x) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h1 : (hi - x) * (L * lo ^ 2 + B * lo + C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hflo)
    have h2 : (x - lo) * (L * hi ^ 2 + B * hi + C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hfhi)
    have hstrict : (hi - x) * (L * lo ^ 2 + B * lo + C) + (x - lo) * (L * hi ^ 2 + B * hi + C) < 0 := by
      by_cases hxhi : x = hi
      · rw [hxhi]; nlinarith
      · have : 0 < hi - x := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hxhi)))
        nlinarith
    have hid : (hi - lo) * (L * x ^ 2 + B * x + C) + L * ((hi - lo) * (x - lo) * (hi - x)) =
        (hi - x) * (L * lo ^ 2 + B * lo + C) + (x - lo) * (L * hi ^ 2 + B * hi + C) := by ring
    nlinarith

/-- Pure-`ℤ` tangent-discriminant contradiction for the `W* + ℓ_4` obstruction system. -/
private lemma fq_q5_wstar_disc_contra (q1 q21 q3q q42 q51 M c c1 a g' l' l4 : ℤ)
    (hden_pos : 0 < c1 * q42) (hq3_pos : 0 < q3q) (ha1 : 1 ≤ a) (hgl : g' + l' = M)
    (hi1 : q1 * (l' * (l' - 1)) ≤ c1 * (l' * q21 + l4 * q42))
    (hi2 : q1 * (g' * (g' - 1) + l' * (l' - 1)) + (l4 * (l4 - 1)) * q3q ≤ c * (c - 1) * q51)
    (hdisc : let den := c1 * q42; let t1 := den * q1; let t2 := q3q * (2 * a - 1)
      let A := 2 * t1 + t2 * q1
      let B := -2 * M * t1 - t2 * (q1 + c1 * q21)
      let C := t1 * M * (M - 1) - den * q3q * a ^ 2 - den * c * (c - 1) * q51
      0 < A ∧ B ^ 2 < 4 * A * C) : False := by
  let den := c1 * q42; let t1 := den * q1; let t2 := q3q * (2 * a - 1)
  let A := 2 * t1 + t2 * q1
  let B := -2 * M * t1 - t2 * (q1 + c1 * q21)
  let C := t1 * M * (M - 1) - den * q3q * a ^ 2 - den * c * (c - 1) * q51
  have htan : (2 * a - 1) * l4 - a ^ 2 ≤ l4 * (l4 - 1) := by
    have : l4 * (l4 - 1) - ((2 * a - 1) * l4 - a ^ 2) = (l4 - a) ^ 2 := by ring
    linarith [sq_nonneg (l4 - a)]
  have htan_mul := mul_le_mul_of_nonneg_right htan (le_of_lt hq3_pos)
  have hg_eq : g' = M - l' := by linarith
  have hstep : q1 * ((M - l') * (M - l' - 1) + l' * (l' - 1)) + ((2 * a - 1) * l4 - a ^ 2) * q3q ≤
      c * (c - 1) * q51 := by rw [← hg_eq]; linarith
  have h2_mul := mul_le_mul_of_nonneg_left hstep (le_of_lt hden_pos)
  have h1_scaled : q1 * (l' * (l' - 1)) - c1 * q21 * l' ≤ den * l4 := by
    have : c1 * (l' * q21 + l4 * q42) = c1 * q21 * l' + den * l4 := by dsimp only [den]; ring
    linarith
  have ht2_nn : 0 ≤ t2 := mul_nonneg (le_of_lt hq3_pos) (by linarith)
  have hsub := mul_le_mul_of_nonneg_left h1_scaled ht2_nn
  have hquad_le : A * l' ^ 2 + B * l' + C ≤ 0 := by
    have hid : A * l' ^ 2 + B * l' + C =
        (den * (q1 * ((M - l') * (M - l' - 1) + l' * (l' - 1)) + ((2 * a - 1) * l4 - a ^ 2) * q3q) -
          den * (c * (c - 1) * q51)) +
        (t2 * (q1 * (l' * (l' - 1)) - c1 * q21 * l') - t2 * (den * l4)) := by
      dsimp only [A, B, C, t1, t2]; ring
    linarith
  have ⟨hA_pos, hdisc_lt⟩ := hdisc
  have h4A_le : 4 * A * (A * l' ^ 2 + B * l' + C) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hquad_le
  have hdisc_id : 4 * A * (A * l' ^ 2 + B * l' + C) = (2 * A * l' + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
  linarith [sq_nonneg (2 * A * l' + B)]

/-- Reusable zero-`interval_cases` certificate eliminating `S.card ≤ M` for `Q_5⁻¹(0)` over `𝔽_q`
(`q ≥ 3`): Track 31's convex quadratic rules out `q⁴ + 1 ≤ N ≤ M - 1`, and `W* + ℓ_4` with tangent
pivot `a` gives a negative-discriminant quadratic contradiction at `N = M`! -/
private lemma hyperbolic_b5_fq_cover_ge_of_cert {K : Type*} [Field K] [Fintype K]
    (q M a : ℕ) (hq : Fintype.card K = q) (hq3 : 3 ≤ q) (ha1 : 1 ≤ a) (hM_ge : q ^ 4 + 2 ≤ M)
    (hT31_below : (M - 1) * (M - 3) * (q - 1) >
      2 * (M - 1 - q ^ 4) * (M - 2 - q ^ 4) * (q ^ 5 - 1))
    (htrig : let c := M - q ^ 4
      2 * ((c - 1) ^ 2 * (q ^ 5 - 1) + (c - 1) * (q ^ 4 - 1)) < M * (M - 2) * (q - 1))
    (hdisc : let c := M - q ^ 4; let den : ℤ := ((c - 1 : ℕ) : ℤ) * ((q ^ 4 - q ^ 2 : ℕ) : ℤ)
      let t1 : ℤ := den * ((q - 1 : ℕ) : ℤ); let t2 : ℤ := ((q ^ 3 - q : ℕ) : ℤ) * (2 * (a : ℤ) - 1)
      let A : ℤ := 2 * t1 + t2 * ((q - 1 : ℕ) : ℤ)
      let B : ℤ := -2 * (M : ℤ) * t1 - t2 * (((q - 1 : ℕ) : ℤ) + ((c - 1 : ℕ) : ℤ) * ((q ^ 2 - 1 : ℕ) : ℤ))
      let C : ℤ := t1 * (M : ℤ) * ((M : ℤ) - 1) - den * ((q ^ 3 - q : ℕ) : ℤ) * (a : ℤ) ^ 2 -
        den * (c : ℤ) * ((c : ℤ) - 1) * ((q ^ 5 - 1 : ℕ) : ℤ)
      0 < A ∧ B ^ 2 < 4 * A * C)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    M + 1 ≤ I.card := by
  classical
  obtain ⟨S, hS_le, hdim, hQ, hcovS⟩ := fq_q5_affine_lift_dedup (hq.symm ▸ hq3) I z W hin hcov
  have hS_geM : M ≤ S.card := by
    obtain ⟨hge1, hineq⟩ := hyperbolic_odd_fq_linear_cover_ineq (K := K) (k := 2) (by omega)
      S id hQ hcovS
    rw [hq] at hge1 hineq; norm_num at hge1 hineq
    by_contra hlt; push Not at hlt
    have hq4_ge81 : 81 ≤ q ^ 4 := (by norm_num : 81 = 3 ^ 4) ▸ Nat.pow_le_pow_left hq3 4
    have hqZ3 : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
    have hq4Z_ge : (81 : ℤ) ≤ (q : ℤ) ^ 4 := by exact_mod_cast hq4_ge81
    have hq5_eq : (q : ℤ) ^ 5 = (q : ℤ) ^ 4 * (q : ℤ) := by ring
    let L : ℤ := 2 * ((q : ℤ) ^ 5 - 1) - ((q : ℤ) - 1)
    let B0 : ℤ := 2 * ((q : ℤ) - 1) - 2 * (2 * (q : ℤ) ^ 4 + 1) * ((q : ℤ) ^ 5 - 1)
    let C0 : ℤ := 2 * (q : ℤ) ^ 4 * ((q : ℤ) ^ 4 + 1) * ((q : ℤ) ^ 5 - 1)
    have hpoly : ∀ t : ℤ,
        2 * (t - (q : ℤ) ^ 4) * (t - (q : ℤ) ^ 4 - 1) * ((q : ℤ) ^ 5 - 1) -
          t * (t - 2) * ((q : ℤ) - 1) = L * t ^ 2 + B0 * t + C0 := fun t => by
      dsimp only [L, B0, C0]; ring
    have hf_x : 0 ≤ L * (S.card : ℤ) ^ 2 + B0 * (S.card : ℤ) + C0 := by
      rw [← hpoly]
      have h1 : ((S.card * (S.card - 2) * (q - 1) : ℕ) : ℤ) ≤
          ((2 * (S.card - q ^ 4) * (S.card - q ^ 4 - 1) * (q ^ 5 - 1) : ℕ) : ℤ) := by exact_mod_cast hineq
      have hS2 : 2 ≤ S.card := by omega
      have hq51 : 1 ≤ q ^ 5 := Nat.one_le_pow 5 q (by omega)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hS2, Nat.cast_sub (by omega : 1 ≤ q),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : q ^ 4 ≤ S.card),
        Nat.cast_sub (by omega : 1 ≤ S.card - q ^ 4), Nat.cast_sub (by omega : q ^ 4 ≤ S.card),
        Nat.cast_sub hq51] at h1
      push_cast at h1; linarith
    have hf_hi : L * ((M : ℤ) - 1) ^ 2 + B0 * ((M : ℤ) - 1) + C0 < 0 := by
      rw [← hpoly]
      have h1 : ((2 * (M - 1 - q ^ 4) * (M - 2 - q ^ 4) * (q ^ 5 - 1) : ℕ) : ℤ) <
          (((M - 1) * (M - 3) * (q - 1) : ℕ) : ℤ) := by exact_mod_cast hT31_below
      have hM3 : 3 ≤ M := by omega
      have hq51 : 1 ≤ q ^ 5 := Nat.one_le_pow 5 q (by omega)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : q ^ 4 ≤ M - 1),
        Nat.cast_sub (by omega : q ^ 4 ≤ M - 2), Nat.cast_sub (by omega : 1 ≤ M),
        Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_sub hq51,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M),
        Nat.cast_sub hM3, Nat.cast_sub (by omega : 1 ≤ q)] at h1
      push_cast at h1; linarith
    have hf_lo : L * ((q : ℤ) ^ 4 + 1) ^ 2 + B0 * ((q : ℤ) ^ 4 + 1) + C0 < 0 := by
      rw [← hpoly]
      have hsim : 2 * (((q : ℤ) ^ 4 + 1) - (q : ℤ) ^ 4) * (((q : ℤ) ^ 4 + 1) - (q : ℤ) ^ 4 - 1) * ((q : ℤ) ^ 5 - 1) -
          ((q : ℤ) ^ 4 + 1) * (((q : ℤ) ^ 4 + 1) - 2) * ((q : ℤ) - 1) =
          -(((q : ℤ) ^ 4 + 1) * ((q : ℤ) ^ 4 - 1) * ((q : ℤ) - 1)) := by ring
      rw [hsim]
      have hpos : 0 < ((q : ℤ) ^ 4 + 1) * ((q : ℤ) ^ 4 - 1) * ((q : ℤ) - 1) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
    have hL_pos : 0 < L := by dsimp only [L]; nlinarith
    have hlo_le : (q : ℤ) ^ 4 + 1 ≤ (S.card : ℤ) := by
      have : q ^ 4 + 1 ≤ S.card := hge1; exact_mod_cast this
    have hx_le : (S.card : ℤ) ≤ (M : ℤ) - 1 := by
      have : S.card + 1 ≤ M := by omega
      have hZ : (S.card : ℤ) + 1 ≤ (M : ℤ) := by exact_mod_cast this
      linarith
    exact absurd hf_x (not_le.mpr (quad_convex_neg_on_interval L B0 C0 _ _ _ hL_pos hlo_le hx_le hf_lo hf_hi))
  by_contra hlt; push Not at hlt
  have hS_eq : S.card = M := by omega
  obtain ⟨g', l', l4, hgl, _, hineq1, hineq2⟩ :=
    hyperbolic_b5_fq_wstar_obstruction S hdim hQ hcovS (by rw [hS_eq, hq]; omega) (by simpa [hS_eq, hq] using htrig)
  rw [hS_eq] at hgl; rw [hS_eq, hq] at hineq1 hineq2
  let c := M - q ^ 4
  have hden_pos : (0 : ℤ) < ((c - 1 : ℕ) : ℤ) * ((q ^ 4 - q ^ 2 : ℕ) : ℤ) := by
    have h1 : 1 ≤ c - 1 := by omega
    have h2 : 1 ≤ q ^ 4 - q ^ 2 := by
      have hq2_1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
      have : q ^ 2 * 9 ≤ q ^ 4 := by
        calc q ^ 2 * 9 = q ^ 2 * 3 ^ 2 := by norm_num
          _ ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq3 2)
          _ = q ^ 4 := by rw [← pow_add]
      omega
    exact mul_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hq3_pos : (0 : ℤ) < ((q ^ 3 - q : ℕ) : ℤ) := by
    have : 24 ≤ q ^ 3 - q := by
      have h1 : 27 ≤ q ^ 3 := (by norm_num : 27 = 3 ^ 3) ▸ Nat.pow_le_pow_left hq3 3
      have h2 : q * 9 ≤ q ^ 3 := by
        calc q * 9 = q * 3 ^ 2 := by norm_num
          _ ≤ q * q ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq3 2)
          _ = q ^ 3 := by ring
      omega
    exact_mod_cast (by omega : 0 < q ^ 3 - q)
  have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := fun n => by
    cases n with
    | zero => simp
    | succ x => simp [Nat.cast_add]
  have hi1Z : ((q - 1 : ℕ) : ℤ) * ((l' : ℤ) * ((l' : ℤ) - 1)) ≤
      ((c - 1 : ℕ) : ℤ) * ((l' : ℤ) * ((q ^ 2 - 1 : ℕ) : ℤ) + (l4 : ℤ) * ((q ^ 4 - q ^ 2 : ℕ) : ℤ)) := by
    have h : (((q - 1) * l' * (l' - 1) : ℕ) : ℤ) ≤
        (((c - 1) * (l' * (q ^ 2 - 1) + l4 * (q ^ 4 - q ^ 2)) : ℕ) : ℤ) := by exact_mod_cast hineq1
    rw [mul_assoc, Nat.cast_mul, hcase l'] at h
    simpa [Nat.cast_mul, Nat.cast_add] using h
  have hi2Z : ((q - 1 : ℕ) : ℤ) * ((g' : ℤ) * ((g' : ℤ) - 1) + (l' : ℤ) * ((l' : ℤ) - 1)) +
      ((l4 : ℤ) * ((l4 : ℤ) - 1)) * ((q ^ 3 - q : ℕ) : ℤ) ≤
      (c : ℤ) * ((c : ℤ) - 1) * ((q ^ 5 - 1 : ℕ) : ℤ) := by
    have h : (((q - 1) * (g' * (g' - 1) + l' * (l' - 1)) + l4 * (l4 - 1) * (q ^ 3 - q) : ℕ) : ℤ) ≤
        ((c * (c - 1) * (q ^ 5 - 1) : ℕ) : ℤ) := by exact_mod_cast hineq2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, hcase g', hcase l', Nat.cast_mul, hcase l4,
      Nat.cast_mul, hcase c] at h
    exact h
  exact fq_q5_wstar_disc_contra ((q - 1 : ℕ) : ℤ) ((q ^ 2 - 1 : ℕ) : ℤ) ((q ^ 3 - q : ℕ) : ℤ)
    ((q ^ 4 - q ^ 2 : ℕ) : ℤ) ((q ^ 5 - 1 : ℕ) : ℤ) (M : ℤ) (c : ℤ) ((c - 1 : ℕ) : ℤ) (a : ℤ)
    (g' : ℤ) (l' : ℤ) (l4 : ℤ) hden_pos hq3_pos (by exact_mod_cast ha1) (by exact_mod_cast hgl)
    hi1Z hi2Z hdisc

/-- **`[FRONT A.2]` Upgraded `Q_5⁻¹(0)` All-Affine Cover Over `𝔽₄`: `≥ 268` (`[268, 274]`, Beating Track 31's `267`):** -/
theorem hyperbolic_b5_f4_cover_ge_268 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → F4) × (Fin 5 → F4))
    (W : ι → Submodule F4 ((Fin 5 → F4) × (Fin 5 → F4)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → F4) × (Fin 5 → F4),
      hyperbolicQ F4 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    268 ≤ I.card :=
  hyperbolic_b5_fq_cover_ge_of_cert 4 267 9 F4.card_eq_four (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) I z W hin hcov

/-- **`[FRONT A.3]` Upgraded `Q_5⁻¹(0)` All-Affine Cover Over Every `𝔽₅` (`|K| = 5`, e.g. `ZMod 5`): `≥ 643` (`[643, 653]`, Beating Track 31's `642`):** -/
theorem hyperbolic_b5_f5_cover_ge_643 {K : Type*} [Field K] [Fintype K]
    (hK5 : Fintype.card K = 5) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K),
      hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    643 ≤ I.card :=
  hyperbolic_b5_fq_cover_ge_of_cert 5 642 19 hK5 (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) I z W hin hcov

/-- **`[FRONT A.4]` Upgraded `Q_5⁻¹(0)` All-Affine Cover Over Every `𝔽₉` (`|K| = 9`): `≥ 6617` (Beating Track 31's `6616`):** -/
theorem hyperbolic_b5_f9_cover_ge_6617 {K : Type*} [Field K] [Fintype K]
    (hK9 : Fintype.card K = 9) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K),
      hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    6617 ≤ I.card :=
  hyperbolic_b5_fq_cover_ge_of_cert 9 6616 130 hK9 (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) I z W hin hcov

/-- **`[FRONT A.5]` Upgraded `Q_5⁻¹(0)` All-Affine Cover Over Every `𝔽₁₃` (`|K| = 13`): `≥ 28678` (Beating Track 31's `28677`):** -/
theorem hyperbolic_b5_f13_cover_ge_28678 {K : Type*} [Field K] [Fintype K]
    (hK13 : Fintype.card K = 13) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K),
      hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    28678 ≤ I.card :=
  hyperbolic_b5_fq_cover_ge_of_cert 13 28677 100 hK13 (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) I z W hin hcov

/-! ### 2.2 `𝔽₂` Affine Maximal Extension, Corrádi Incidence Engine, & Universal `2^{2k} < 10 s³` -/

/-- Over `𝔽₂`, any `b`-dim affine sheet `p + Wref ⊆ Q_b⁻¹(0)` induces a linear automorphism
`Φ : V ≃ₗ V` with `Q_b(p + Φ w) = Q_b(w)`. -/
private lemma exists_shift_equiv_f2 {b : ℕ}
    (p : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (Wref : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hd : finrank (ZMod 2) Wref = b)
    (hQ : ∀ w ∈ Wref, hyperbolicQ (ZMod 2) b (p + w) = 0) :
    ∃ Φ : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) ≃ₗ[ZMod 2] ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      ∀ w, hyperbolicQ (ZMod 2) b (p + Φ w) = hyperbolicQ (ZMod 2) b w := by
  classical
  have hQp : hyperbolicQ (ZMod 2) b p = 0 := by simpa using hQ 0 Wref.zero_mem
  have hiso : Wref ≤ hypPerp Wref := (hyperbolic_const_sheet_totally_isotropic p Wref 0 hQ).1
  have hperp : hypPerp Wref = Wref :=
    (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp Wref; omega)).symm
  let eBas := Module.finBasisOfFinrankEq (ZMod 2) Wref hd
  let e : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun i => (eBas i).1
  have he_mem : ∀ i, e i ∈ Wref := fun i => (eBas i).2
  let Ψ : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    { toFun := fun v i => hyperbolicPolar (ZMod 2) b (e i) v
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => by simp [map_smul] }
  have hkerΨ : LinearMap.ker Ψ = Wref := by
    rw [← hperp]; ext v; simp only [LinearMap.mem_ker, Ψ, funext_iff, Pi.zero_apply]; constructor
    · intro h w hw
      have hw_val : w = ∑ i : Fin b, eBas.repr ⟨w, hw⟩ i • e i := by
        have h' := congrArg Subtype.val (eBas.sum_repr ⟨w, hw⟩); rw [Submodule.coe_sum] at h'; exact h'.symm
      rw [hw_val, hyperbolicPolar_symm, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by
        have hi : hyperbolicPolar (ZMod 2) b (e i) v = 0 := h i
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hi, mul_zero]
    · intro hv i; change hyperbolicPolar (ZMod 2) b (e i) v = 0; rw [hyperbolicPolar_symm]; exact hv (e i) (he_mem i)
  have hΨ_surj : Function.Surjective Ψ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have hV : finrank (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) = 2 * b := by simp; ring
    rw [hkerΨ, hd] at hrn
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  choose g hg using fun j : Fin b => hΨ_surj (Pi.single j 1)
  have heg : ∀ i j : Fin b, hyperbolicPolar (ZMod 2) b (e i) (g j) = if i = j then 1 else 0 := fun i j => by
    simpa [Ψ, Pi.single_apply, eq_comm] using congrFun (hg j) i
  let f : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun j =>
    g j + ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j), hyperbolicPolar (ZMod 2) b (g i) (g j) • e i
  have hef : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (e k) (f j) = if k = j then 1 else 0 := fun k j => by
    simp only [f, map_add, map_sum, map_smul, smul_eq_mul, heg]
    rw [Finset.sum_eq_zero fun i _ => by rw [hiso (he_mem k) (e i) (he_mem i), mul_zero], add_zero]
  have hpol_self0 : ∀ v : (Fin b → ZMod 2) × (Fin b → ZMod 2), hyperbolicPolar (ZMod 2) b v v = 0 := fun v => by
    rw [hyperbolicPolar_self, two_mul]; exact f2_add_self _
  have hff : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (f k) (f j) = 0 := by
    have hlt : ∀ k j : Fin b, k < j → hyperbolicPolar (ZMod 2) b (f k) (f j) = 0 := fun k j hkj => by
      have hzero : ∀ x : Fin b, ∑ x1 ∈ Finset.univ.filter (fun i : Fin b => i < k),
          hyperbolicPolar (ZMod 2) b (g x1) (g k) * hyperbolicPolar (ZMod 2) b (e x1) (e x) = 0 := fun x =>
        Finset.sum_eq_zero fun x1 _ => by rw [hiso (he_mem x1) (e x) (he_mem x), mul_zero]
      have h1 : hyperbolicPolar (ZMod 2) b (f k) (f j) =
          hyperbolicPolar (ZMod 2) b (g k) (g j) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j), hyperbolicPolar (ZMod 2) b (g i) (g j) * hyperbolicPolar (ZMod 2) b (g k) (e i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < k), hyperbolicPolar (ZMod 2) b (g i) (g k) * hyperbolicPolar (ZMod 2) b (e i) (g j) := by
        simp only [f, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, hzero, add_zero]; ring
      rw [h1]
      have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j),
          hyperbolicPolar (ZMod 2) b (g i) (g j) * hyperbolicPolar (ZMod 2) b (g k) (e i) =
          hyperbolicPolar (ZMod 2) b (g k) (g j) := by
        rw [Finset.sum_eq_single k]
        · rw [hyperbolicPolar_symm (g k) (e k), heg k k]; simp
        · intro i _ hik; rw [hyperbolicPolar_symm (g k) (e i), heg i k]; simp [hik]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩) h
      have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < k),
          hyperbolicPolar (ZMod 2) b (g i) (g k) * hyperbolicPolar (ZMod 2) b (e i) (g j) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hij : i ≠ j := ne_of_lt (lt_trans (Finset.mem_filter.mp hi).2 hkj); rw [heg i j]; simp [hij]
      rw [hs1, hs2, add_zero]; exact f2_add_self _
    intro k j; rcases lt_trichotomy k j with h | rfl | h
    · exact hlt k j h
    · exact hpol_self0 (f k)
    · rw [hyperbolicPolar_symm]; exact hlt j k h
  let f' : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun j => f j + hyperbolicQ (ZMod 2) b (p + f j) • e j
  have hef' : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (e k) (f' j) = if k = j then 1 else 0 := fun k j => by
    simp only [f', map_add, map_smul, smul_eq_mul, hef, hiso (he_mem k) (e j) (he_mem j), mul_zero, add_zero]
  have hff' : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (f' k) (f' j) = 0 := fun k j => by
    by_cases hkj : k = j
    · subst hkj; exact hpol_self0 (f' k)
    · simp only [f', map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hff k j, hiso (he_mem k) (e j) (he_mem j), hef k j, hkj, ↓reduceIte, mul_zero, add_zero, zero_add]
      rw [hyperbolicPolar_symm, hef j k]; simp [Ne.symm hkj]
  have hQf' : ∀ j : Fin b, hyperbolicQ (ZMod 2) b (p + f' j) = 0 := fun j => by
    let c := hyperbolicQ (ZMod 2) b (p + f j)
    have hpe : hyperbolicPolar (ZMod 2) b p (e j) + hyperbolicQ (ZMod 2) b (e j) = 0 := by
      have h := hQ (e j) (he_mem j); rw [hyperbolicQ_add, hQp, zero_add] at h; exact h
    have hc2 : c * c = c := by rcases zmod2_cases c with h | h <;> rw [h] <;> decide
    rw [show p + f' j = (p + f j) + c • e j by simp only [f', c]; abel,
      hyperbolicQ_add, hyperbolicQ_smul, map_add, LinearMap.add_apply, map_smul, smul_eq_mul,
      map_smul, smul_eq_mul, hyperbolicPolar_symm (f j) (e j), hef j j]
    simp only [↓reduceIte, mul_one, hc2]
    have h1 : c * hyperbolicPolar (ZMod 2) b p (e j) + c * hyperbolicQ (ZMod 2) b (e j) = 0 := by
      rw [← mul_add, hpe, mul_zero]
    linear_combination h1 + f2_add_self c
  let Φlin : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    { toFun := fun w => ∑ i : Fin b, w.1 i • e i + ∑ j : Fin b, w.2 j • f' j
      map_add' := fun a c => by
        change ∑ i : Fin b, (a.1 i + c.1 i) • e i + ∑ j : Fin b, (a.2 j + c.2 j) • f' j = _
        simp only [add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c w => by
        change ∑ i : Fin b, (c * w.1 i) • e i + ∑ j : Fin b, (c * w.2 j) • f' j =
          c • (∑ i : Fin b, w.1 i • e i + ∑ j : Fin b, w.2 j • f' j)
        simp only [mul_smul, ← Finset.smul_sum, smul_add] }
  have hΦ_inj : Function.Injective Φlin := by
    rw [injective_iff_map_eq_zero]; intro w hw; apply Prod.ext <;> funext k
    · have h := congrArg (hyperbolicPolar (ZMod 2) b (f' k)) hw
      simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
        map_zero, hff', mul_zero, Finset.sum_const_zero, add_zero] at h
      have hs : ∑ i : Fin b, w.1 i * hyperbolicPolar (ZMod 2) b (f' k) (e i) = w.1 k := by
        rw [Finset.sum_eq_single k]
        · rw [hyperbolicPolar_symm, hef' k k]; simp
        · intro i _ hik; rw [hyperbolicPolar_symm, hef' i k]; simp [hik]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      rwa [hs] at h
    · have h := congrArg (hyperbolicPolar (ZMod 2) b (e k)) hw
      simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
        map_zero, hiso (he_mem k) (e _) (he_mem _), mul_zero, Finset.sum_const_zero, zero_add] at h
      have hs : ∑ j : Fin b, w.2 j * hyperbolicPolar (ZMod 2) b (e k) (f' j) = w.2 k := by
        rw [Finset.sum_eq_single k]
        · rw [hef' k k]; simp
        · intro j _ hjk; rw [hef' k j]; simp [Ne.symm hjk]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      rwa [hs] at h
  let Φ := LinearEquiv.ofBijective Φlin ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
  refine ⟨Φ, fun w => ?_⟩
  have hQ_sum_f' : ∀ (S : Finset (Fin b)) (y : Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b (p + ∑ j ∈ S, y j • f' j) = 0 := fun S y => by
    induction S using Finset.induction_on with
    | empty => simpa using hQp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, show p + (y a • f' a + ∑ j ∈ s, y j • f' j) =
        (p + ∑ j ∈ s, y j • f' j) + y a • f' a by abel, hyperbolicQ_add, ih, zero_add]
      have hpol_s : hyperbolicPolar (ZMod 2) b (p + ∑ j ∈ s, y j • f' j) (y a • f' a) =
          y a * hyperbolicPolar (ZMod 2) b p (f' a) := by
        simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hff', mul_zero, Finset.sum_const_zero, add_zero]
      rw [hpol_s, hyperbolicQ_smul]; rcases zmod2_cases (y a) with hy | hy
      · simp [hy]
      · rw [hy, one_mul, one_mul, one_mul]; have h := hQf' a; rw [hyperbolicQ_add, hQp, zero_add] at h; exact h
  let u := ∑ i : Fin b, w.1 i • e i; let v := ∑ j : Fin b, w.2 j • f' j
  have hQu : hyperbolicQ (ZMod 2) b (p + u) = 0 := hQ u (Submodule.sum_mem Wref fun i _ => Wref.smul_mem _ (he_mem i))
  have hQv : hyperbolicQ (ZMod 2) b (p + v) = 0 := hQ_sum_f' Finset.univ w.2
  have hQadd_p : hyperbolicQ (ZMod 2) b (p + (u + v)) =
      hyperbolicQ (ZMod 2) b (p + u) + hyperbolicQ (ZMod 2) b (p + v) +
      hyperbolicQ (ZMod 2) b p + hyperbolicPolar (ZMod 2) b u v := by
    have h1 := hyperbolicQ_add (p + u) v; have h2 := hyperbolicQ_add p v
    rw [show p + (u + v) = (p + u) + v by abel, h1, map_add, LinearMap.add_apply, h2]
    linear_combination -f2_add_self (hyperbolicQ (ZMod 2) b p)
  change hyperbolicQ (ZMod 2) b (p + (u + v)) = dotProduct w.1 w.2
  rw [hQadd_p, hQu, hQv, hQp, zero_add, zero_add, zero_add]
  simp only [u, v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hef', dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji; simp [hji]
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- **`[FRONT A.6]` Universal `𝔽₂` Affine Sheet Maximal Extension (All `b ≥ 1`):**
EVERY affine sheet `z + W ⊆ Q_b⁻¹(0)` over `𝔽₂` extends to a `b`-dimensional maximal affine sheet
`z + W' ⊆ Q_b⁻¹(0)` with `W ≤ W'`! (Eliminates sub-dimensional sheets from all `𝔽₂` cover proofs!) -/
theorem hyperbolic_f2_affine_sheet_extends_to_dim_b {b : ℕ}
    (z : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hQ : ∀ w ∈ W, hyperbolicQ (ZMod 2) b (z + w) = 0) :
    ∃ W' : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      finrank (ZMod 2) W' = b ∧ W ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) b (z + w) = 0 := by
  have hQz : hyperbolicQ (ZMod 2) b z = 0 := by simpa using hQ 0 W.zero_mem
  let U0 := Submodule.span (ZMod 2) ({z} : Set ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
  have hU0 : ∀ u ∈ U0, hyperbolicQ (ZMod 2) b u = 0 := fun u hu => by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [hyperbolicQ_smul, hQz, mul_zero]
  obtain ⟨Wref, hdref, hle_ref, hQref⟩ := hyperbolic_linear_extends_to_max' U0 hU0
  have hz_ref : z ∈ Wref := hle_ref (Submodule.subset_span (Set.mem_singleton z))
  obtain ⟨Φ, hΦ⟩ := exists_shift_equiv_f2 z Wref hdref fun w hw => hQref (z + w) (Wref.add_mem hz_ref hw)
  let W1 := W.map Φ.symm.toLinearMap
  have hQW1 : ∀ w ∈ W1, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0
    rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ u hu
  obtain ⟨W2, hd2, hle2, hQW2⟩ := hyperbolic_linear_extends_to_max' W1 hQW1
  refine ⟨W2.map Φ.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hd2], ?_, ?_⟩
  · intro u hu
    have hu1 : Φ.symm u ∈ W2 := hle2 (Submodule.mem_map_of_mem hu)
    exact Submodule.mem_map.mpr ⟨Φ.symm u, hu1, Φ.apply_symm_apply u⟩
  · intro w hw
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change hyperbolicQ (ZMod 2) b (z + Φ u) = 0
    rw [hΦ u]; exact hQW2 u hu

private lemma exists_shift_parity_f2' {b : ℕ}
    (p : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (Wref : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hd : finrank (ZMod 2) Wref = b)
    (hQ : ∀ w ∈ Wref, hyperbolicQ (ZMod 2) b (p + w) = 0) :
    ∃ fam : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) → ℕ,
      ∀ W₁ W₂ : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
        finrank (ZMod 2) W₁ = b → finrank (ZMod 2) W₂ = b →
        (∀ w ∈ W₁, hyperbolicQ (ZMod 2) b (p + w) = 0) →
        (∀ w ∈ W₂, hyperbolicQ (ZMod 2) b (p + w) = 0) →
        finrank (ZMod 2) ↥(W₁ ⊓ W₂) % 2 = (b + fam W₁ + fam W₂) % 2 ∧ fam W₁ < 2 ∧ fam W₂ < 2 := by
  obtain ⟨Φ, hΦ⟩ := exists_shift_equiv_f2 p Wref hd hQ
  refine ⟨fun W => finrank (ZMod 2) ↥(W.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) % 2, fun W₁ W₂ hd₁ hd₂ hQ₁ hQ₂ => ?_⟩
  have hQ1' : ∀ w ∈ W₁.map Φ.symm.toLinearMap, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0; rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ₁ u hu
  have hQ2' : ∀ w ∈ W₂.map Φ.symm.toLinearMap, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0; rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ₂ u hu
  have hpar := hyperbolic_max_ts_inter_parity (W₁.map Φ.symm.toLinearMap) (W₂.map Φ.symm.toLinearMap)
    (by rw [LinearEquiv.finrank_map_eq, hd₁]) (by rw [LinearEquiv.finrank_map_eq, hd₂]) hQ1' hQ2'
  have hinf_eq : finrank (ZMod 2) ↥(W₁.map Φ.symm.toLinearMap ⊓ W₂.map Φ.symm.toLinearMap) = finrank (ZMod 2) ↥(W₁ ⊓ W₂) := by
    have hmap : (W₁ ⊓ W₂).map Φ.symm.toLinearMap = W₁.map Φ.symm.toLinearMap ⊓ W₂.map Φ.symm.toLinearMap := by
      ext x; simp only [Submodule.mem_map, Submodule.mem_inf]; constructor
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨u, h1, rfl⟩, ⟨u, h2, rfl⟩⟩
      · rintro ⟨⟨u1, h1, hu1⟩, ⟨u2, h2, hu2⟩⟩
        exact ⟨u1, ⟨h1, by rw [Φ.symm.injective (hu1.trans hu2.symm)]; exact h2⟩, hu1⟩
    rw [← hmap, LinearEquiv.finrank_map_eq]
  rw [hinf_eq] at hpar
  refine ⟨?_, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
  dsimp only; omega

open Classical in
private lemma hyperbolic_f2_dir_mult_le' {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hdim : ∀ α ∈ I, finrank (ZMod 2) (W α) = b)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 0)
    (hcov : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α))
    (v : (Fin b → ZMod 2) × (Fin b → ZMod 2)) (hv0 : v ≠ 0) :
    2 ^ (b - 1) + (I.filter fun α => v ∈ W α).card ≤ I.card := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let Ev : Finset V := Finset.univ.filter fun x =>
    hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1
  have hEv_card : Ev.card = 2 ^ (2 * b - 2) := by
    rcases zmod2_cases (hyperbolicQ (ZMod 2) b v) with hQv | hQv
    · have heq : Ev = Finset.univ.filter fun x => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x ≠ 0 := by
        ext x; simp only [Ev, hQv, zero_add, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (hyperbolicPolar (ZMod 2) b v x) with h | h <;> simp [h]
      rw [heq]; have h := hyperbolic_outside_perp_card' (K := ZMod 2) hb v hQv hv0; rw [ZMod.card] at h; simpa using h
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have heq : Ev = Finset.univ.filter fun x => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0 := by
        ext x; simp only [Ev, hQv, h11, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]; let H := Finset.univ.filter fun x : V => hyperbolicPolar (ZMod 2) b v x = 0
      let H1 := Finset.univ.filter fun x : V => hyperbolicQ (ZMod 2) b x = 1 ∧ hyperbolicPolar (ZMod 2) b v x = 0
      have hpol_vv : hyperbolicPolar (ZMod 2) b v v = 0 := by rw [hyperbolicPolar_self, two_mul]; exact f2_add_self _
      have hbij : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card = H1.card :=
        Finset.card_bij (fun x _ => x + v)
          (fun x hx => by
            have hx' := (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [hyperbolicQ_add, hx'.1, hQv, hyperbolicPolar_symm, hx'.2]; simp,
              by rw [map_add, hx'.2, hpol_vv, add_zero]⟩)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun y hy => by
            have hy' := (Finset.mem_filter.mp hy).2
            exact ⟨y + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [hyperbolicQ_add, hy'.1, hQv, hyperbolicPolar_symm, hy'.2, add_zero]; exact h11,
              by rw [map_add, hy'.2, hpol_vv, add_zero]⟩, by rw [add_assoc, f2_add_self v, add_zero]⟩)
      have hpart : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card + H1.card = H.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ h1 h2 => by
          rw [h1.1] at h2; exact absurd h2.1 (by decide))]
        congr 1; ext x; simp only [H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (hyperbolicQ (ZMod 2) b x) with h | h <;> simp [h]
      have hH_card : H.card = 2 ^ (2 * b - 1) := by
        let L : V →ₗ[ZMod 2] ZMod 2 := hyperbolicPolar (ZMod 2) b v
        have hL_ne : L ≠ 0 := fun h0 => hv0 (hyperbolicPolar_nondegen v fun x => congrArg (fun f => f x) h0)
        have hL_surj : Function.Surjective L := by
          have hex : ∃ w, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
          obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
        have hker : finrank (ZMod 2) (LinearMap.ker L) = 2 * b - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker L
          have hV : finrank (ZMod 2) V = 2 * b := by simp [V]; ring
          rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self] at hrn; omega
        have h1 : H.card = Fintype.card (LinearMap.ker L) := by
          rw [Fintype.card_subtype]; refine congrArg Finset.card (Finset.ext fun x => ?_)
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, L]
        rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hker, ZMod.card]
      have hpow : 2 ^ (2 * b - 1) = 2 * 2 ^ (2 * b - 2) := by
        conv_lhs => rw [show 2 * b - 1 = (2 * b - 2) + 1 by omega, pow_succ']
      rw [← hbij, hH_card, hpow] at hpart
      have hcard_eq : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card = 2 ^ (2 * b - 2) := by
        omega
      exact hcard_eq
  let Iout : Finset ι := I.filter fun α => v ∉ W α
  have hEv_cov : Ev ⊆ Iout.biUnion fun α => Ev.filter fun x => x ∈ affineSheetSet (z α) (W α) := fun x hx => by
    have hx' := (Finset.mem_filter.mp hx).2; obtain ⟨α, hαI, hxS⟩ := hcov x hx'.1
    have hnot : v ∉ W α := fun hvW => by
      have hxv : (x + v) - z α ∈ W α := by rw [show (x + v) - z α = (x - z α) + v by abel]; exact (W α).add_mem hxS hvW
      have hQxv : hyperbolicQ (ZMod 2) b (x + v) = 0 := by have h := hin α hαI _ hxv; rwa [add_sub_cancel] at h
      rw [hyperbolicQ_add, hx'.1, zero_add, hyperbolicPolar_symm, hx'.2] at hQxv
      exact absurd (show (1 : ZMod 2) = 0 by linear_combination hQxv - f2_add_self (hyperbolicQ (ZMod 2) b v)) (by decide)
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hnot⟩, Finset.mem_filter.mpr ⟨hx, hxS⟩⟩
  have hhit_le : ∀ α ∈ Iout, (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card ≤ 2 ^ (b - 1) := fun α hα => by
    have hα' := Finset.mem_filter.mp hα
    have hiso := (hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hα'.1)).1
    have hdb : finrank (ZMod 2) (W α) = b := hdim α hα'.1
    have hperp : hypPerp (W α) = W α :=
      (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp (W α); omega)).symm
    let L : W α →ₗ[ZMod 2] ZMod 2 := (hyperbolicPolar (ZMod 2) b v).comp (W α).subtype
    have hL_ne : L ≠ 0 := fun h0 => hα'.2 (hperp ▸ fun w hw => congrArg (fun f => f ⟨w, hw⟩) h0)
    have hL_surj : Function.Surjective L := by
      have hex : ∃ w : W α, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
    have hker : finrank (ZMod 2) (LinearMap.ker L) = b - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self, hdb] at hrn; omega
    let c0 : ZMod 2 := hyperbolicQ (ZMod 2) b v + 1 - hyperbolicPolar (ZMod 2) b v (z α)
    obtain ⟨w₀, hw₀⟩ := hL_surj c0
    have hsub : (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card ≤
        (Finset.univ.filter fun w : W α => L w = c0).card :=
      Finset.card_le_card_of_injOn (fun x => if h : x ∈ affineSheetSet (z α) (W α) then ⟨x - z α, h⟩ else (0 : W α))
        (fun x hx => by
          have hx' := Finset.mem_filter.mp hx; have hxE := (Finset.mem_filter.mp hx'.1).2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hx'.2, ↓reduceDIte]
          change hyperbolicPolar (ZMod 2) b v (x - z α) = c0; rw [map_sub, hxE.2])
        (fun x₁ hx₁ x₂ hx₂ hEq => by
          have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
          simp only [h1, h2, ↓reduceDIte] at hEq; exact sub_left_inj.mp (congrArg Subtype.val hEq))
    have hfib : (Finset.univ.filter fun w : W α => L w = c0).card = 2 ^ (b - 1) := by
      have hbij : (Finset.univ.filter fun w : W α => L w = c0) =
          (Finset.univ.filter fun w : W α => L w = 0).image (fun u => u + w₀) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hw => ⟨w - w₀, by rw [map_sub, hw, hw₀, sub_self], sub_add_cancel w w₀⟩,
          fun ⟨u, hu, hEq⟩ => by rw [← hEq, map_add, hu, zero_add, hw₀]⟩
      have hker_card : (Finset.univ.filter fun w : W α => L w = 0).card = Fintype.card (LinearMap.ker L) := by
        rw [Fintype.card_subtype]; refine congrArg Finset.card (Finset.ext fun w => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
      rw [hbij, Finset.card_image_of_injective _ (add_left_injective w₀), hker_card,
        Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hker, ZMod.card]
    omega
  have hmul : 2 ^ (2 * b - 2) ≤ Iout.card * 2 ^ (b - 1) := calc
    2 ^ (2 * b - 2) = Ev.card := hEv_card.symm
    _ ≤ (Iout.biUnion fun α => Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hEv_cov
    _ ≤ ∑ α ∈ Iout, (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
    _ ≤ ∑ _α ∈ Iout, 2 ^ (b - 1) := Finset.sum_le_sum hhit_le
    _ = Iout.card * 2 ^ (b - 1) := by simp
  rw [show 2 ^ (2 * b - 2) = 2 ^ (b - 1) * 2 ^ (b - 1) by rw [← pow_add]; congr 1; omega] at hmul
  have hIout_ge := Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hpart := card_filter_add_not' I (fun α => v ∈ W α)
  change (I.filter fun α => v ∈ W α).card + Iout.card = I.card at hpart; omega

private def phiW (m : ℕ) : ℕ :=
  2 * m * (m - 1) - (m / 2) * (m / 2 - 1) - ((m + 1) / 2) * ((m + 1) / 2 - 1)

private def epM (m : ℕ) : ℕ :=
  (m / 2) * (m / 2 - 1) / 2 + ((m + 1) / 2) * ((m + 1) / 2 - 1) / 2

private lemma two_mul_phiW (m : ℕ) : 2 * phiW m = 3 * m * m - 2 * m - m % 2 := by
  unfold phiW; rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t) / 2 = t := by omega
    have h2 : (t + t + 1) / 2 = t := by omega
    have h3 : (t + t) % 2 = 0 := by omega
    rw [h1, h2, h3]; cases t with | zero => simp | succ x =>
      have hx1 : x + 1 + (x + 1) - 1 = 2 * x + 1 := by omega
      have hZ : ((2 * (2 * (x + 1 + (x + 1)) * (x + 1 + (x + 1) - 1) - (x + 1) * x - (x + 1) * x) : ℕ) : ℤ) =
          ((3 * (x + 1 + (x + 1)) * (x + 1 + (x + 1)) - 2 * (x + 1 + (x + 1)) - 0 : ℕ) : ℤ) := by
        rw [hx1]
        have ha : (x + 1) * x + (x + 1) * x ≤ 2 * (x + 1 + (x + 1)) * (2 * x + 1) := by nlinarith
        have hb : 2 * (x + 1 + (x + 1)) ≤ 3 * (x + 1 + (x + 1)) * (x + 1 + (x + 1)) := by nlinarith
        rw [Nat.sub_sub, Nat.cast_mul, Nat.cast_sub ha, Nat.sub_zero, Nat.cast_sub hb]
        push_cast; ring
      exact_mod_cast hZ
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have h3 : (2 * t + 1) % 2 = 1 := by omega
    rw [h1, h2, h3]; cases t with | zero => simp | succ x =>
      have hx1 : 2 * (x + 1) + 1 - 1 = 2 * x + 2 := by omega
      have hZ : ((2 * (2 * (2 * (x + 1) + 1) * (2 * (x + 1) + 1 - 1) - (x + 1) * x - (x + 2) * (x + 1)) : ℕ) : ℤ) =
          ((3 * (2 * (x + 1) + 1) * (2 * (x + 1) + 1) - 2 * (2 * (x + 1) + 1) - 1 : ℕ) : ℤ) := by
        rw [hx1]
        have ha : (x + 1) * x + (x + 2) * (x + 1) ≤ 2 * (2 * (x + 1) + 1) * (2 * x + 2) := by nlinarith
        have hb : 2 * (2 * (x + 1) + 1) + 1 ≤ 3 * (2 * (x + 1) + 1) * (2 * (x + 1) + 1) := by nlinarith
        rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb]
        push_cast; ring
      exact_mod_cast hZ

private lemma phiW_ge_same_opp (g l : ℕ) :
    g * (g - 1) + l * (l - 1) + 2 * (2 * g * l) ≤ phiW (g + l) := by
  have h1 : 2 * (g * (g - 1) + l * (l - 1) + 2 * (2 * g * l)) ≤ 2 * phiW (g + l) := by
    rw [two_mul_phiW]
    have hsub : 2 * (g + l) + (g + l) % 2 ≤ 3 * (g + l) * (g + l) := by
      cases hgl : g + l with | zero => simp | succ x => nlinarith [Nat.mod_lt (x + 1) (by omega : 0 < 2)]
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * (n : ℤ) - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
    have hmod : (((g + l) % 2 : ℕ) : ℤ) ≤ ((g : ℤ) - (l : ℤ)) ^ 2 := by
      by_cases heq : g = l
      · subst heq; simp [show (g + g) % 2 = 0 by omega]
      · have h1 : (1 : ℤ) ≤ ((g : ℤ) - (l : ℤ)) ^ 2 := by
          have : (g : ℤ) - (l : ℤ) ≠ 0 := by omega
          rcases lt_or_gt_of_ne this with h | h <;> nlinarith
        have h2 : (((g + l) % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (by omega : (g + l) % 2 ≤ 1)
        linarith
    have hZ : ((2 * (g * (g - 1) + l * (l - 1) + 2 * (2 * g * l)) : ℕ) : ℤ) ≤
        ((3 * (g + l) * (g + l) - 2 * (g + l) - (g + l) % 2 : ℕ) : ℤ) := by
      rw [Nat.sub_sub, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_add, Nat.cast_add, hcase g, hcase l, Nat.cast_add]
      have hid : ((3 * (g + l) * (g + l) : ℕ) : ℤ) - ((2 * (g + l) : ℕ) : ℤ) -
          ((2 : ℕ) : ℤ) * (((g : ℤ) * (g : ℤ) - (g : ℤ)) + ((l : ℤ) * (l : ℤ) - (l : ℤ)) +
          ((2 * (2 * g * l) : ℕ) : ℤ)) = ((g : ℤ) - (l : ℤ)) ^ 2 := by push_cast; ring
      linarith
    exact_mod_cast hZ
  omega

private lemma epM_le_same_pairs (g l : ℕ) :
    2 * epM (g + l) ≤ g * (g - 1) + l * (l - 1) := by
  have heven : ∀ t : ℕ, 2 * (t * (t - 1) / 2) = t * (t - 1) := fun t =>
    Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
  unfold epM; rw [mul_add, heven, heven]
  have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * (n : ℤ) - (n : ℤ) := fun n => by
    cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
  have hZ : ((((g + l) / 2) * ((g + l) / 2 - 1) + ((g + l + 1) / 2) * ((g + l + 1) / 2 - 1) : ℕ) : ℤ) ≤
      ((g * (g - 1) + l * (l - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, hcase, hcase, hcase g, hcase l]
    have hsum : (((g + l) / 2 : ℕ) : ℤ) + (((g + l + 1) / 2 : ℕ) : ℤ) = (g : ℤ) + (l : ℤ) := by
      exact_mod_cast (by omega : (g + l) / 2 + (g + l + 1) / 2 = g + l)
    have hd1 : (((g + l + 1) / 2 : ℕ) : ℤ) ≤ (((g + l) / 2 : ℕ) : ℤ) + 1 := by
      exact_mod_cast (by omega : (g + l + 1) / 2 ≤ (g + l) / 2 + 1)
    have hd0 : (((g + l) / 2 : ℕ) : ℤ) ≤ (((g + l + 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : (g + l) / 2 ≤ (g + l + 1) / 2)
    by_cases hgl : g = l
    · subst hgl
      have h1 : (g + g) / 2 = g := by omega
      have h2 : (g + g + 1) / 2 = g := by omega
      rw [h1, h2]
    · have hge1 : (1 : ℤ) ≤ ((g : ℤ) - (l : ℤ)) ^ 2 := by
        have : (g : ℤ) - (l : ℤ) ≠ 0 := by omega
        rcases lt_or_gt_of_ne this with h | h <;> nlinarith
      nlinarith
  exact_mod_cast hZ

private lemma four_mul_epM_ge (M : ℕ) : M * (M - 2) ≤ 4 * epM M := by
  have heven : ∀ t : ℕ, 2 * (t * (t - 1) / 2) = t * (t - 1) := fun t =>
    Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
  have h4 : 4 * epM M = 2 * ((M / 2) * (M / 2 - 1) + ((M + 1) / 2) * ((M + 1) / 2 - 1)) := by
    rw [show 4 * epM M = 2 * (2 * epM M) by ring]; unfold epM; rw [mul_add, heven, heven]
  rw [h4]
  rcases Nat.even_or_odd M with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t) / 2 = t := by omega
    have h2 : (t + t + 1) / 2 = t := by omega
    rw [h1, h2]; cases t with | zero => simp | succ x =>
      have : (x + 1 + (x + 1)) * (x + 1 + (x + 1) - 2) = 4 * (x + 1) * x := by
        rw [show x + 1 + (x + 1) - 2 = 2 * x by omega]; ring
      rw [this, show x + 1 - 1 = x by omega]; nlinarith
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [h1, h2]; cases t with | zero => simp | succ x =>
      have : (2 * (x + 1) + 1) * (2 * (x + 1) + 1 - 2) = (2 * x + 3) * (2 * x + 1) := by
        rw [show 2 * (x + 1) + 1 - 2 = 2 * x + 1 by omega]; ring
      rw [this, show x + 1 - 1 = x by omega, show x + 1 + 1 - 1 = x + 1 by omega]; nlinarith

open Classical in
/-- Canonical extended dim-`b` cover invariants for ANY dim-`b` affine cover of `Q_{2k+1}⁻¹(0)` over `𝔽₂`.
Returns `F0` and `m` existentially so downstream callers treat `F0` as an opaque `Finset` (zero
`Finset.univ` unfolding at concrete `k = 2, 3, 4`). -/
private lemma f2_odd_cover_core {k : ℕ} (hk : 1 ≤ k) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
    (hdim : ∀ α ∈ I, finrank (ZMod 2) (W α) = 2 * k + 1)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
      hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    let K2 := 2 ^ (2 * k); let n := I.card; let s := n - K2
    ∃ (F0 : Finset ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
      (m : ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)) → ℕ),
      (∀ p, p ∈ F0 ↔ hyperbolicQ (ZMod 2) (2 * k + 1) p = 0) ∧
      (∀ p, m p = (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card) ∧
      K2 + 1 ≤ n ∧
      F0.card = K2 * (2 * K2 + 1) ∧
      (∀ p ∈ F0, 1 ≤ m p) ∧
      (∑ p ∈ F0, m p = n * (2 * K2)) ∧
      (∑ p ∈ F0, (m p - 1) = (2 * s - 1) * K2) ∧
      (2 * n * (n - 1) ≤ ∑ p ∈ F0, phiW (m p)) ∧
      (∀ p₀ ∈ F0, 2 * epM (m p₀) ≤ s * ((2 * s - 1) * K2 - (m p₀ - 1))) ∧
      (∀ p ∈ F0, ∀ q ∈ F0.erase p,
        (I.filter fun α => p ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z α) (W α)).card ≤ s) := by
  classical
  let b := 2 * k + 1; let K2 := 2 ^ (2 * k); let n := I.card; let s := n - K2
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let F0 : Finset V := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) b p = 0
  have hF0_mem : ∀ p : V, p ∈ F0 ↔ hyperbolicQ (ZMod 2) b p = 0 := fun p => by
    simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]
  let m : V → ℕ := fun p => (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card
  have hF0_card : F0.card = K2 * (2 * K2 + 1) := by
    have h := hyperbolic_fiber0_card_general (K := ZMod 2) (b := b) (by omega)
    rw [ZMod.card, show b - 1 = 2 * k by omega, show 2 ^ b = 2 * K2 by rw [show b = 2 * k + 1 by rfl, pow_succ'],
      show 2 * K2 + 2 - 1 = 2 * K2 + 1 by omega] at h
    rw [← h]; refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hF0_mem p
  have hm_ge1 : ∀ p ∈ F0, 1 ≤ m p := fun p hp => by
    obtain ⟨α, hα, hpα⟩ := hcov p ((hF0_mem p).mp hp)
    exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpα⟩⟩
  have hsum_m : ∑ p ∈ F0, m p = n * (2 * K2) := by
    rw [sum_mult_eq']
    have heach : ∀ α ∈ I, (F0.filter fun p => p ∈ affineSheetSet (z α) (W α)).card = 2 * K2 := fun α hα => by
      have heq : F0.filter (fun p => p ∈ affineSheetSet (z α) (W α)) =
          Finset.univ.filter (fun p => p ∈ affineSheetSet (z α) (W α)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF0_mem]
        exact ⟨fun h => h.2, fun hp => ⟨by have := hin α hα (p - z α) hp; rwa [add_sub_cancel] at this, hp⟩⟩
      rw [heq, card_affineSheet', ZMod.card, hdim α hα, pow_succ']
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hK2_pos : 0 < K2 := Nat.pow_pos (by omega)
  have hn_ge : K2 + 1 ≤ n := by
    have h1 : F0.card ≤ ∑ p ∈ F0, m p := by
      rw [show F0.card = ∑ _p ∈ F0, 1 by simp]; exact Finset.sum_le_sum hm_ge1
    rw [hF0_card, hsum_m] at h1
    have h2 : (2 * K2 + 1) * K2 ≤ (2 * n) * K2 := by nlinarith
    have h3 := Nat.le_of_mul_le_mul_right h2 hK2_pos; omega
  have hsum_ex : ∑ p ∈ F0, (m p - 1) = (2 * s - 1) * K2 := by
    have hadd : ∑ p ∈ F0, (m p - 1) + F0.card = ∑ p ∈ F0, m p := by
      rw [show F0.card = ∑ _p ∈ F0, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm_ge1 p hp)
    rw [hF0_card, hsum_m] at hadd
    have hEq : n * (2 * K2) = (2 * s - 1) * K2 + K2 * (2 * K2 + 1) := by
      have hns : n = K2 + s := by omega
      have hs1 : 1 ≤ s := by omega
      have hZ : (((K2 + s) * (2 * K2) : ℕ) : ℤ) = (((2 * s - 1) * K2 + K2 * (2 * K2 + 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * s)]; ring
      rw [hns]; exact_mod_cast hZ
    omega
  have hpair_dir : ∀ p ∈ F0, ∀ q ∈ F0.erase p,
      (I.filter fun α => p ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z α) (W α)).card ≤ s := fun p _ q hq => by
    have hne : q - p ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hq)
    have hdir := hyperbolic_f2_dir_mult_le' (by omega) I z W hdim hin hcov (q - p) hne
    rw [show b - 1 = 2 * k by omega] at hdir
    have hsub : (I.filter fun α => p ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z α) (W α)) ⊆
        (I.filter fun α => q - p ∈ W α) := fun α hα => by
      have hα' := Finset.mem_filter.mp hα
      refine Finset.mem_filter.mpr ⟨hα'.1, ?_⟩
      rw [show q - p = (q - z α) - (p - z α) by abel]
      exact (W α).sub_mem hα'.2.2 hα'.2.1
    have hle := Finset.card_le_card hsub; change K2 + (I.filter fun α => q - p ∈ W α).card ≤ n at hdir; omega
  have hphi_lb : 2 * n * (n - 1) ≤ ∑ p ∈ F0, phiW (m p) := by
    let wt : ι → ι → ℕ := fun α β => if finrank (ZMod 2) ↥(W α ⊓ W β) % 2 = 1 then 1 else 2
    have hpair_ge2 : ∀ α ∈ I, ∀ β ∈ I.erase α,
        2 ≤ wt α β * (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card := fun α hα β hβ => by
      have hβI := Finset.mem_of_mem_erase hβ
      obtain ⟨p₀, hp₀α, hp₀β⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general (z α) (z β) (W α) (W β)
        (hdim α hα) (hdim β hβI) (hin α hα) (hin β hβI)
      have hinter : (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card =
          2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := by
        have hEq : (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)) =
            Finset.univ.filter fun p => p ∈ affineSheetSet p₀ (W α ⊓ W β) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF0_mem]
          change (hyperbolicQ (ZMod 2) b p = 0 ∧ p - z α ∈ W α ∧ p - z β ∈ W β) ↔
            (p - p₀ ∈ W α ∧ p - p₀ ∈ W β)
          constructor
          · rintro ⟨_, h1, h2⟩
            exact ⟨by rw [show p - p₀ = (p - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem h1 hp₀α,
              by rw [show p - p₀ = (p - z β) - (p₀ - z β) by abel]; exact (W β).sub_mem h2 hp₀β⟩
          · rintro ⟨h1, h2⟩
            have hpα : p - z α ∈ W α := by rw [show p - z α = (p - p₀) + (p₀ - z α) by abel]; exact (W α).add_mem h1 hp₀α
            have hpβ : p - z β ∈ W β := by rw [show p - z β = (p - p₀) + (p₀ - z β) by abel]; exact (W β).add_mem h2 hp₀β
            exact ⟨by have h := hin α hα (p - z α) hpα; rwa [add_sub_cancel] at h, hpα, hpβ⟩
        rw [hEq, card_affineSheet', ZMod.card]
      rw [hinter]; dsimp only [wt]; split_ifs with hodd
      · have h1 : 1 ≤ finrank (ZMod 2) ↥(W α ⊓ W β) := by omega
        have hpow : 2 ^ 1 ≤ 2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := Nat.pow_le_pow_right (by omega) h1
        omega
      · have hpow : 1 ≤ 2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := Nat.one_le_pow _ 2 (by omega)
        omega
    have hsum_swap : ∑ α ∈ I, ∑ β ∈ I.erase α,
        wt α β * (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card =
        ∑ p ∈ F0, ∑ α ∈ I.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
          ∑ β ∈ (I.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β := by
      have h1 : ∀ α ∈ I, ∀ β ∈ I.erase α,
          wt α β * (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card =
          ∑ p ∈ F0, if p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β) then wt α β else 0 := fun α _ β _ => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => h1 α hα β hβ]
      rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      let Ip := I.filter fun α => p ∈ affineSheetSet (z α) (W α)
      have hstep : ∀ α ∈ Ip, ∑ β ∈ I.erase α, (if p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β) then wt α β else 0) =
          ∑ β ∈ Ip.erase α, wt α β := fun α hα => by
        have hαp := (Finset.mem_filter.mp hα).2
        have hfil : (I.erase α).filter (fun β => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)) = Ip.erase α := by
          ext β; simp only [Ip, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨hne, hβI⟩, _, hβp⟩ => ⟨hne, hβI, hβp⟩, fun ⟨hne, hβI, hβp⟩ => ⟨⟨hne, hβI⟩, hαp, hβp⟩⟩
        rw [← Finset.sum_filter, hfil]
      symm; rw [← Finset.sum_congr rfl hstep]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun α hαI hαnot => ?_
      have hnotp : p ∉ affineSheetSet (z α) (W α) := fun hpα => hαnot (Finset.mem_filter.mpr ⟨hαI, hpα⟩)
      exact Finset.sum_eq_zero fun _ _ => by simp [hnotp]
    have hpt_le : ∀ p ∈ F0,
        ∑ α ∈ I.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
          ∑ β ∈ (I.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β ≤ phiW (m p) := fun p hp => by
      let Ip := I.filter fun α => p ∈ affineSheetSet (z α) (W α)
      obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (hm_ge1 p hp)
      have hα₀' := Finset.mem_filter.mp hα₀
      have hQpW : ∀ α ∈ Ip, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (p + w) = 0 := fun α hα w hw => by
        have hα' := Finset.mem_filter.mp hα
        have h1 : (p - z α) + w ∈ W α := (W α).add_mem hα'.2 hw
        have h2 := hin α hα'.1 _ h1; rwa [show z α + (p - z α + w) = p + w by abel] at h2
      obtain ⟨fam, hfam⟩ := exists_shift_parity_f2' p (W α₀) (hdim α₀ hα₀'.1) (hQpW α₀ hα₀)
      let G := Ip.filter fun α => fam (W α) = 0; let L := Ip.filter fun α => ¬ (fam (W α) = 0)
      have hGL : G.card + L.card = m p := card_filter_add_not' Ip _
      have hwt_val : ∀ α ∈ Ip, ∀ β ∈ Ip.erase α,
          wt α β = if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2 := fun α hα β hβ => by
        have hβ' := Finset.mem_of_mem_erase hβ
        have ⟨hmod, hlt1, hlt2⟩ := hfam (W α) (W β) (hdim α (Finset.mem_filter.mp hα).1)
          (hdim β (Finset.mem_filter.mp hβ').1) (hQpW α hα) (hQpW β hβ')
        dsimp only [b] at hmod
        dsimp only [wt]; rw [hmod]; split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; simp only [G, L, Finset.mem_filter]
          by_cases h0 : fam (W α) = 0
          · exact Or.inl ⟨⟨hα, h0⟩, ⟨hβ', by omega⟩⟩
          · exact Or.inr ⟨⟨hα, h0⟩, ⟨hβ', by omega⟩⟩
        · exfalso; apply h1; simp only [G, L, Finset.mem_filter] at h2
          rcases h2 with ⟨⟨_, ha0⟩, ⟨_, hb0⟩⟩ | ⟨⟨_, ha1⟩, ⟨_, hb1⟩⟩ <;> omega
        · rfl
      have hsum_GL : ∑ α ∈ Ip, ∑ β ∈ Ip.erase α, wt α β =
          G.card * (G.card - 1) + L.card * (L.card - 1) + 2 * (2 * G.card * L.card) := by
        rw [Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => hwt_val α hα β hβ]
        have hsplit : ∑ α ∈ Ip, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) =
            ∑ α ∈ G, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) +
            ∑ α ∈ L, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hG_part : ∀ α ∈ G, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) =
            (G.card - 1) + 2 * L.card := fun α hα => by
          have hαnotL : α ∉ L := fun hL => (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hα).2
          have hdisj : Disjoint (G.erase α) L := Finset.disjoint_left.mpr fun x hxG hxL =>
            (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxG)).2
          have hunion : Ip.erase α = (G.erase α) ∪ L := by
            ext β; simp only [G, L, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hne, hβI⟩; by_cases h0 : fam (W β) = 0; exact Or.inl ⟨hne, hβI, h0⟩; exact Or.inr ⟨hβI, h0⟩
            · rintro (⟨hne, hβI, _⟩ | ⟨hβI, hne0⟩)
              · exact ⟨hne, hβI⟩
              · exact ⟨fun hEq => hne0 (hEq ▸ (Finset.mem_filter.mp hα).2), hβI⟩
          have h1 : ∀ β ∈ G.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then (1 : ℕ) else 2) = 1 := fun β hβ => by
            have hβG : β ∈ G := Finset.mem_of_mem_erase hβ
            simp only [hα, hβG, and_self, true_or, ↓reduceIte]
          have h2 : ∀ β ∈ L, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then (1 : ℕ) else 2) = 2 := fun β hβ => by
            have hβnotG : β ∉ G := fun hG => (Finset.mem_filter.mp hβ).2 (Finset.mem_filter.mp hG).2
            simp only [hαnotL, hβnotG, and_false, false_and, or_self, ↓reduceIte]
          rw [hunion, Finset.sum_union hdisj, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
            Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.card_erase_of_mem hα]; ring
        have hL_part : ∀ α ∈ L, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) =
            (L.card - 1) + 2 * G.card := fun α hα => by
          have hαnotG : α ∉ G := fun hG => (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mp hG).2
          have hdisj : Disjoint (L.erase α) G := Finset.disjoint_left.mpr fun x hxL hxG =>
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxL)).2 (Finset.mem_filter.mp hxG).2
          have hunion : Ip.erase α = (L.erase α) ∪ G := by
            ext β; simp only [G, L, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hne, hβI⟩; by_cases h0 : fam (W β) = 0; exact Or.inr ⟨hβI, h0⟩; exact Or.inl ⟨hne, hβI, h0⟩
            · rintro (⟨hne, hβI, _⟩ | ⟨hβI, h0⟩)
              · exact ⟨hne, hβI⟩
              · exact ⟨fun hEq => (Finset.mem_filter.mp hα).2 (hEq ▸ h0), hβI⟩
          have h1 : ∀ β ∈ L.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then (1 : ℕ) else 2) = 1 := fun β hβ => by
            have hβL : β ∈ L := Finset.mem_of_mem_erase hβ
            simp only [hα, hβL, and_self, or_true, ↓reduceIte]
          have h2 : ∀ β ∈ G, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then (1 : ℕ) else 2) = 2 := fun β hβ => by
            have hβnotL : β ∉ L := fun hL => (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hβ).2
            simp only [hαnotG, hβnotL, and_false, false_and, or_self, ↓reduceIte]
          rw [hunion, Finset.sum_union hdisj, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
            Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.card_erase_of_mem hα]; ring
        rw [hsplit, Finset.sum_congr rfl hG_part, Finset.sum_congr rfl hL_part,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]; ring
      rw [hsum_GL, ← hGL]; exact phiW_ge_same_opp G.card L.card
    calc 2 * n * (n - 1)
        = ∑ α ∈ I, ∑ _β ∈ I.erase α, (2 : ℕ) := by
            rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hα],
              Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ α ∈ I, ∑ β ∈ I.erase α,
            wt α β * (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card :=
            Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => hpair_ge2 α hα β hβ
      _ = ∑ p ∈ F0, ∑ α ∈ I.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
            ∑ β ∈ (I.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β := hsum_swap
      _ ≤ ∑ p ∈ F0, phiW (m p) := Finset.sum_le_sum hpt_le
  have hep_ub : ∀ p₀ ∈ F0, 2 * epM (m p₀) ≤ s * ((2 * s - 1) * K2 - (m p₀ - 1)) := fun p₀ hp₀ => by
    let Ip0 := I.filter fun α => p₀ ∈ affineSheetSet (z α) (W α)
    obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (hm_ge1 p₀ hp₀)
    have hα₀' := Finset.mem_filter.mp hα₀
    have hQpW : ∀ α ∈ Ip0, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (p₀ + w) = 0 := fun α hα w hw => by
      have hα' := Finset.mem_filter.mp hα
      have h1 : (p₀ - z α) + w ∈ W α := (W α).add_mem hα'.2 hw
      have h2 := hin α hα'.1 _ h1; rwa [show z α + (p₀ - z α + w) = p₀ + w by abel] at h2
    obtain ⟨fam, hfam⟩ := exists_shift_parity_f2' p₀ (W α₀) (hdim α₀ hα₀'.1) (hQpW α₀ hα₀)
    let G := Ip0.filter fun α => fam (W α) = 0; let L := Ip0.filter fun α => ¬ (fam (W α) = 0)
    have hGL : G.card + L.card = m p₀ := card_filter_add_not' Ip0 _
    let F0' := F0.erase p₀
    have hsame_ge1 : ∀ α ∈ Ip0, ∀ β ∈ Ip0.erase α,
        (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) →
        1 ≤ (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card := fun α hα β hβ hsame => by
      have hβ' := Finset.mem_of_mem_erase hβ
      have ⟨hmod, hlt1, hlt2⟩ := hfam (W α) (W β) (hdim α (Finset.mem_filter.mp hα).1)
        (hdim β (Finset.mem_filter.mp hβ').1) (hQpW α hα) (hQpW β hβ')
      dsimp only [b] at hmod
      have hd1 : 1 ≤ finrank (ZMod 2) ↥(W α ⊓ W β) := by
        have hodd : finrank (ZMod 2) ↥(W α ⊓ W β) % 2 = 1 := by
          rw [hmod]; simp only [G, L, Finset.mem_filter] at hsame
          rcases hsame with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ <;> omega
        omega
      have hEq : (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)) =
          (Finset.univ.filter fun q => q ∈ affineSheetSet p₀ (W α ⊓ W β)).erase p₀ := by
        ext q; simp only [F0', Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, hF0_mem]
        change ((q ≠ p₀ ∧ hyperbolicQ (ZMod 2) b q = 0) ∧ q - z α ∈ W α ∧ q - z β ∈ W β) ↔
          (q ≠ p₀ ∧ q - p₀ ∈ W α ∧ q - p₀ ∈ W β)
        constructor
        · rintro ⟨⟨hne, _⟩, h1, h2⟩
          exact ⟨hne, by rw [show q - p₀ = (q - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem h1 (Finset.mem_filter.mp hα).2,
            by rw [show q - p₀ = (q - z β) - (p₀ - z β) by abel]; exact (W β).sub_mem h2 (Finset.mem_filter.mp hβ').2⟩
        · rintro ⟨hne, h1, h2⟩
          have hqα : q - z α ∈ W α := by rw [show q - z α = (q - p₀) + (p₀ - z α) by abel]; exact (W α).add_mem h1 (Finset.mem_filter.mp hα).2
          have hqβ : q - z β ∈ W β := by rw [show q - z β = (q - p₀) + (p₀ - z β) by abel]; exact (W β).add_mem h2 (Finset.mem_filter.mp hβ').2
          exact ⟨⟨hne, by have h := hin α (Finset.mem_filter.mp hα).1 (q - z α) hqα; rwa [add_sub_cancel] at h⟩, hqα, hqβ⟩
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [affineSheetSet]⟩),
        card_affineSheet', ZMod.card]
      have hpow : 2 ^ 1 ≤ 2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := Nat.pow_le_pow_right (by omega) hd1
      omega
    have hGL_lb : G.card * (G.card - 1) + L.card * (L.card - 1) ≤
        ∑ q ∈ F0', (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card *
          ((Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card - 1) := by
      rw [sum_mult_pair_eq']
      have hsplit : ∑ α ∈ Ip0, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card =
          ∑ α ∈ G, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card +
          ∑ α ∈ L, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hsplit]
      refine Nat.add_le_add ?_ ?_
      · calc G.card * (G.card - 1) = ∑ α ∈ G, ∑ _β ∈ G.erase α, (1 : ℕ) := by
              rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα]]; simp
          _ ≤ ∑ α ∈ G, ∑ β ∈ G.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card :=
              Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ =>
                hsame_ge1 α (Finset.mem_filter.mp hα).1 β (Finset.erase_subset_erase α (Finset.filter_subset _ _) hβ)
                  (Or.inl ⟨hα, Finset.mem_of_mem_erase hβ⟩)
          _ ≤ ∑ α ∈ G, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.filter_subset _ _))
      · calc L.card * (L.card - 1) = ∑ α ∈ L, ∑ _β ∈ L.erase α, (1 : ℕ) := by
              rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα]]; simp
          _ ≤ ∑ α ∈ L, ∑ β ∈ L.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card :=
              Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ =>
                hsame_ge1 α (Finset.mem_filter.mp hα).1 β (Finset.erase_subset_erase α (Finset.filter_subset _ _) hβ)
                  (Or.inr ⟨hα, Finset.mem_of_mem_erase hβ⟩)
          _ ≤ ∑ α ∈ L, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.filter_subset _ _))
    have hq_ub : ∑ q ∈ F0', (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card *
        ((Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card - 1) ≤
        s * ((2 * s - 1) * K2 - (m p₀ - 1)) := by
      have hsum_er : ∑ q ∈ F0', (m q - 1) = (2 * s - 1) * K2 - (m p₀ - 1) := by
        have h1 := Finset.add_sum_erase F0 (fun q => m q - 1) hp₀
        rw [hsum_ex] at h1; change (m p₀ - 1) + ∑ q ∈ F0', (m q - 1) = (2 * s - 1) * K2 at h1; omega
      rw [← hsum_er, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have ht_le_s : (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card ≤ s := by
        have hEq : (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)) =
            I.filter fun α => p₀ ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z α) (W α) := by
          ext α; simp only [Ip0, Finset.mem_filter]; tauto
        rw [hEq]; exact hpair_dir p₀ hp₀ q hq
      have ht_le_m : (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card ≤ m q :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      exact Nat.mul_le_mul ht_le_s (Nat.sub_le_sub_right ht_le_m 1)
    have h1 := epM_le_same_pairs G.card L.card
    rw [hGL] at h1; exact (h1.trans hGL_lb).trans hq_ub
  exact ⟨F0, m, hF0_mem, fun _ => rfl, hn_ge, hF0_card, hm_ge1, hsum_m, hsum_ex, hphi_lb, hep_ub, hpair_dir⟩

/-- **`[FRONT A.7]` Corrádi Incidence Inequalities (Quadratic & Linear) for Bounded-Codegree Families:**
Given any incidence relation `R ⊆ H × I` where every pair of distinct points `p ≠ q ∈ H` lies in at
most `s` sheets of `I`, setting `S_H = ∑_{p ∈ H} m(p)`, `h = |H|`, `n = |I|`:
1. **(Quadratic Corrádi):** `S_H² - n S_H ≤ s n h (h - 1)` (over `ℤ`),
2. **(Linear Corrádi):** `2 (S_H - n) ≤ s h (h - 1)` (over `ℤ`). -/
theorem corradi_subset_bounds {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (s : ℕ) (hpair : ∀ p ∈ H, ∀ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card ≤ s) :
    let S_H : ℤ := ∑ p ∈ H, ((I.filter fun γ => R p γ).card : ℤ)
    let n : ℤ := I.card; let h : ℤ := H.card
    S_H ^ 2 - n * S_H ≤ (s : ℤ) * n * h * (h - 1) ∧
    2 * (S_H - n) ≤ (s : ℤ) * h * (h - 1) := by
  let d : β → ℕ := fun γ => (H.filter fun p => R p γ).card
  have hsum_d : ∑ γ ∈ I, d γ = ∑ p ∈ H, (I.filter fun γ => R p γ).card := (sum_mult_eq' H I R).symm
  have hsum_pair : ∑ γ ∈ I, d γ * (d γ - 1) ≤ s * (H.card * (H.card - 1)) := by
    have hsw : ∑ γ ∈ I, d γ * (d γ - 1) =
        ∑ p ∈ H, ∑ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card := by
      simpa only [d, and_comm] using sum_mult_pair_eq' I H (fun γ p => R p γ)
    rw [hsw]
    calc ∑ p ∈ H, ∑ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card
        ≤ ∑ p ∈ H, ∑ _q ∈ H.erase p, s := Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
      _ = s * (H.card * (H.card - 1)) := by
          rw [Finset.sum_congr rfl fun p hp => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hp],
            Finset.sum_const, smul_eq_mul]; ring
  have hcase : ∀ t : ℕ, ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := fun t => by
    cases t with | zero => simp | succ x => simp [Nat.cast_add]
  have hsum_dZ : (∑ γ ∈ I, (d γ : ℤ)) = ∑ p ∈ H, ((I.filter fun γ => R p γ).card : ℤ) := by
    exact_mod_cast hsum_d
  have hpairZ : (∑ γ ∈ I, (d γ : ℤ) * ((d γ : ℤ) - 1)) ≤ (s : ℤ) * ((H.card : ℤ) * ((H.card : ℤ) - 1)) := by
    have h : ((∑ γ ∈ I, d γ * (d γ - 1) : ℕ) : ℤ) ≤ ((s * (H.card * (H.card - 1)) : ℕ) : ℤ) := by
      exact_mod_cast hsum_pair
    simp only [Nat.cast_sum, Nat.cast_mul, hcase] at h; exact h
  constructor
  · have hcs : (∑ γ ∈ I, (d γ : ℤ)) ^ 2 ≤ (I.card : ℤ) * ∑ γ ∈ I, (d γ : ℤ) ^ 2 := by
      have hnn : (0 : ℤ) ≤ ∑ γ ∈ I, ∑ δ ∈ I, ((d γ : ℤ) - (d δ : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ γ ∈ I, ∑ δ ∈ I, ((d γ : ℤ) - (d δ : ℤ)) ^ 2 =
          2 * (I.card : ℤ) * (∑ γ ∈ I, (d γ : ℤ) ^ 2) - 2 * (∑ γ ∈ I, (d γ : ℤ)) ^ 2 := by
        have h1 : ∀ γ ∈ I, ∑ δ ∈ I, ((d γ : ℤ) - (d δ : ℤ)) ^ 2 =
            (I.card : ℤ) * (d γ : ℤ) ^ 2 - 2 * (d γ : ℤ) * (∑ δ ∈ I, (d δ : ℤ)) + ∑ δ ∈ I, (d δ : ℤ) ^ 2 := fun γ _ => by
          calc ∑ δ ∈ I, ((d γ : ℤ) - (d δ : ℤ)) ^ 2
              = ∑ δ ∈ I, ((d γ : ℤ) ^ 2 - 2 * (d γ : ℤ) * (d δ : ℤ) + (d δ : ℤ) ^ 2) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = (∑ _δ ∈ I, (d γ : ℤ) ^ 2) - (∑ δ ∈ I, 2 * (d γ : ℤ) * (d δ : ℤ)) + ∑ δ ∈ I, (d δ : ℤ) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = (I.card : ℤ) * (d γ : ℤ) ^ 2 - 2 * (d γ : ℤ) * (∑ δ ∈ I, (d δ : ℤ)) + ∑ δ ∈ I, (d δ : ℤ) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ γ ∈ I, 2 * (d γ : ℤ) = 2 * ∑ γ ∈ I, (d γ : ℤ) := (Finset.mul_sum _ _ _).symm
        rw [h2]; ring
      linarith
    have hsq_eq : ∑ γ ∈ I, (d γ : ℤ) ^ 2 = (∑ γ ∈ I, (d γ : ℤ) * ((d γ : ℤ) - 1)) + ∑ γ ∈ I, (d γ : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsq_eq, hsum_dZ] at hcs
    have hmul := mul_le_mul_of_nonneg_left hpairZ (Nat.cast_nonneg I.card)
    linarith
  · have hpt : ∀ γ ∈ I, 2 * ((d γ : ℤ) - 1) ≤ (d γ : ℤ) * ((d γ : ℤ) - 1) := fun γ _ => by
      cases d γ with
      | zero => norm_num
      | succ x =>
        have hx : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
        cases x with
        | zero => norm_num
        | succ y =>
          have hy : (0 : ℤ) ≤ (y : ℤ) := Nat.cast_nonneg y
          push_cast; nlinarith
    have hsum2 : ∑ γ ∈ I, 2 * ((d γ : ℤ) - 1) ≤ ∑ γ ∈ I, (d γ : ℤ) * ((d γ : ℤ) - 1) :=
      Finset.sum_le_sum hpt
    have hlhs : ∑ γ ∈ I, 2 * ((d γ : ℤ) - 1) = 2 * ((∑ γ ∈ I, (d γ : ℤ)) - (I.card : ℤ)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hlhs, hsum_dZ] at hsum2; linarith

/-- Heavy-point Corrádi threshold: if every `p ∈ H` has `m(p) ≥ B + 1` with `2 s n ≤ (B + 1)²`,
then `∑_{p ∈ H} m(p) ≤ 2 n`! -/
private lemma corradi_heavy_sum_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (s B : ℕ) (hpair : ∀ p ∈ H, ∀ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card ≤ s)
    (hheavy : ∀ p ∈ H, B + 1 ≤ (I.filter fun γ => R p γ).card)
    (hB : 2 * s * I.card ≤ (B + 1) ^ 2) :
    ∑ p ∈ H, (I.filter fun γ => R p γ).card ≤ 2 * I.card := by
  have hcor := (corradi_subset_bounds H I R s hpair).1
  let S_H := ∑ p ∈ H, (I.filter fun γ => R p γ).card
  have hBh : (B + 1) * H.card ≤ S_H := by
    calc (B + 1) * H.card = ∑ _p ∈ H, (B + 1) := by simp [mul_comm]
      _ ≤ ∑ p ∈ H, (I.filter fun γ => R p γ).card := Finset.sum_le_sum hheavy
  have hBhZ : ((B + 1 : ℕ) : ℤ) * (H.card : ℤ) ≤ (S_H : ℤ) := by exact_mod_cast hBh
  have hBZ : 2 * (s : ℤ) * (I.card : ℤ) ≤ ((B + 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hB
  have hSZ : (S_H : ℤ) ^ 2 - (I.card : ℤ) * (S_H : ℤ) ≤ (s : ℤ) * (I.card : ℤ) * (H.card : ℤ) ^ 2 := by
    have hcor' : (S_H : ℤ) ^ 2 - (I.card : ℤ) * (S_H : ℤ) ≤
        (s : ℤ) * (I.card : ℤ) * (H.card : ℤ) * ((H.card : ℤ) - 1) := by
      simpa only [S_H, Nat.cast_sum] using hcor
    have hnn : 0 ≤ (s : ℤ) * (I.card : ℤ) * (H.card : ℤ) := by positivity
    nlinarith
  have hsq : 2 * ((B + 1 : ℕ) : ℤ) ^ 2 * ((S_H : ℤ) ^ 2 - (I.card : ℤ) * (S_H : ℤ)) ≤
      ((B + 1 : ℕ) : ℤ) ^ 2 * (S_H : ℤ) ^ 2 := by
    have h1 : 2 * ((B + 1 : ℕ) : ℤ) ^ 2 * ((S_H : ℤ) ^ 2 - (I.card : ℤ) * (S_H : ℤ)) ≤
        (2 * (s : ℤ) * (I.card : ℤ)) * (((B + 1 : ℕ) : ℤ) * (H.card : ℤ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hSZ (show (0 : ℤ) ≤ 2 * ((B + 1 : ℕ) : ℤ) ^ 2 by positivity)
      linarith
    have h2 : (((B + 1 : ℕ) : ℤ) * (H.card : ℤ)) ^ 2 ≤ (S_H : ℤ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hBhZ 2
    have h3 : (2 * (s : ℤ) * (I.card : ℤ)) * (((B + 1 : ℕ) : ℤ) * (H.card : ℤ)) ^ 2 ≤
        ((B + 1 : ℕ) : ℤ) ^ 2 * (S_H : ℤ) ^ 2 :=
      mul_le_mul hBZ h2 (by positivity) (by positivity)
    exact h1.trans h3
  have hBpos : (0 : ℤ) < ((B + 1 : ℕ) : ℤ) ^ 2 := by positivity
  have hfin : (S_H : ℤ) ^ 2 ≤ 2 * (I.card : ℤ) * (S_H : ℤ) := by nlinarith
  have hleZ : (S_H : ℤ) ≤ 2 * (I.card : ℤ) := by
    by_cases h0 : S_H = 0
    · simp [h0]
    · have hSpos : (0 : ℤ) < (S_H : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      nlinarith
  exact_mod_cast hleZ

/-- Pure-`ℤ` core polynomial contradiction for `2^{2k} < 10 s³`. -/
private lemma f2_cube_lb_poly_contra (t sZ BZ : ℤ) (hs3 : 3 ≤ sZ) (ht32 : 32 ≤ t)
    (h10 : 10 * sZ ^ 3 ≤ t ^ 2) (hBZ : BZ ^ 2 ≤ 2 * sZ * (t ^ 2 + sZ))
    (hmainZ : 4 * (t ^ 2 + sZ) * (t ^ 2 + sZ - 1) ≤
      12 * sZ * t * (t ^ 2 + sZ) + (3 * BZ + 2) * ((2 * sZ - 1) * t ^ 2))
    (ht64 : 5 ≤ sZ → 64 ≤ t) (ht128 : 8 ≤ sZ → 128 ≤ t) : False := by
  have hpoly_and_pos :
      18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 < 16 * (t - 3 * sZ) ^ 2 * t ^ 2 ∧
      0 < 4 * t ^ 4 - 12 * sZ * t ^ 3 := by
    by_cases hs10 : 10 ≤ sZ
    · have ht2_ge100 : (10 * sZ) ^ 2 ≤ t ^ 2 := by
        have h1 : 10 * sZ ^ 2 ≤ sZ ^ 3 := by
          have := mul_le_mul_of_nonneg_right hs10 (sq_nonneg sZ)
          linarith [show sZ * sZ ^ 2 = sZ ^ 3 by ring]
        linarith [show (10 * sZ) ^ 2 = 100 * sZ ^ 2 by ring]
      have ht10s : 10 * sZ ≤ t := by nlinarith
      have h7t : 7 * t ≤ 10 * (t - 3 * sZ) := by linarith
      have hsq : 49 * t ^ 2 ≤ 100 * (t - 3 * sZ) ^ 2 := by
        have h := pow_le_pow_left₀ (by linarith) h7t 2
        linarith [show (7 * t) ^ 2 = 49 * t ^ 2 by ring, show (10 * (t - 3 * sZ)) ^ 2 = 100 * (t - 3 * sZ) ^ 2 by ring]
      have h1600 : 784 * t ^ 4 ≤ 1600 * (t - 3 * sZ) ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 16 * t ^ 2 by positivity)
        linarith [show 49 * t ^ 2 * (16 * t ^ 2) = 784 * t ^ 4 by ring,
          show 100 * (t - 3 * sZ) ^ 2 * (16 * t ^ 2) = 1600 * (t - 3 * sZ) ^ 2 * t ^ 2 by ring]
      have h1000s : 1000 * sZ ≤ t ^ 2 := by
        have h1 : 100 ≤ sZ ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ sZ)
        linarith [show sZ ^ 2 * sZ = sZ ^ 3 by ring]
      have h1 : (2 * sZ - 1) ^ 2 ≤ 4 * sZ ^ 2 := by nlinarith
      have h2 : 1800 * sZ * (2 * sZ - 1) ^ 2 ≤ 7200 * sZ ^ 3 := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1800 * sZ by linarith)
        linarith [show 1800 * sZ * (4 * sZ ^ 2) = 7200 * sZ ^ 3 by ring]
      have h3 : 7200 * sZ ^ 3 ≤ 720 * t ^ 2 := by linarith
      have h4 : 1800 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) ≤ 720 * t ^ 2 * (t ^ 2 + sZ) :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
      have h5 : 720 * t ^ 2 * (t ^ 2 + sZ) < 784 * t ^ 4 := by
        have hts1 := mul_le_mul_of_nonneg_left h1000s (show 0 ≤ t ^ 2 by positivity)
        have hts2 : 720 * t ^ 2 * sZ ≤ t ^ 2 * (1000 * sZ) := by
          have : 0 ≤ t ^ 2 * sZ := by positivity
          linarith [show t ^ 2 * (1000 * sZ) - 720 * t ^ 2 * sZ = 280 * (t ^ 2 * sZ) by ring]
        have hts : 720 * t ^ 2 * sZ ≤ t ^ 4 := by linarith [show t ^ 2 * t ^ 2 = t ^ 4 by ring]
        have ht4_pos : 0 < t ^ 4 := by positivity
        linarith [show 720 * t ^ 2 * (t ^ 2 + sZ) = 720 * t ^ 4 + 720 * t ^ 2 * sZ by ring]
      have h6 : 100 * (18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2) < 784 * t ^ 4 := by
        linarith [show 100 * (18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2) = 1800 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) by ring]
      have hpos : 0 < 4 * t ^ 4 - 12 * sZ * t ^ 3 := by
        have ht3_pos : 0 < t ^ 3 := by positivity
        have : 0 < 4 * t - 12 * sZ := by linarith
        linarith [mul_pos this ht3_pos, show (4 * t - 12 * sZ) * t ^ 3 = 4 * t ^ 4 - 12 * sZ * t ^ 3 by ring]
      exact ⟨by linarith, hpos⟩
    · have hcase_small : ∀ (T0 : ℤ), T0 ≤ t → 3 * sZ + 1 ≤ T0 →
          18 * sZ * (2 * sZ - 1) ^ 2 * (T0 ^ 2 + sZ) < 16 * (T0 - 3 * sZ) ^ 2 * T0 ^ 2 →
          18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 < 16 * (t - 3 * sZ) ^ 2 * t ^ 2 ∧
          0 < 4 * t ^ 4 - 12 * sZ * t ^ 3 := fun T0 hT0 h3 hnum => by
        have hpos : 0 < 4 * t ^ 4 - 12 * sZ * t ^ 3 := by
          have ht3 : 0 < t ^ 3 := by positivity
          have : 0 < 4 * t - 12 * sZ := by linarith
          linarith [mul_pos this ht3, show (4 * t - 12 * sZ) * t ^ 3 = 4 * t ^ 4 - 12 * sZ * t ^ 3 by ring]
        refine ⟨?_, hpos⟩
        have hT0_pos : 0 < T0 := by linarith
        have h1 : (T0 - 3 * sZ) ^ 2 ≤ (t - 3 * sZ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h2 : 16 * (T0 - 3 * sZ) ^ 2 * t ^ 2 ≤ 16 * (t - 3 * sZ) ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (sq_nonneg t)
        have h3' : 18 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) * T0 ^ 2 ≤
            18 * sZ * (2 * sZ - 1) ^ 2 * (T0 ^ 2 + sZ) * t ^ 2 := by
          have hc1_nn : 0 ≤ 18 * sZ * (2 * sZ - 1) ^ 2 := by positivity
          have ht2_ge_T : T0 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt hT0_pos) hT0 2
          have hnn : 0 ≤ sZ * (t ^ 2 - T0 ^ 2) := mul_nonneg (by linarith) (by linarith)
          have := mul_le_mul_of_nonneg_left hnn hc1_nn
          linarith [show 18 * sZ * (2 * sZ - 1) ^ 2 * (T0 ^ 2 + sZ) * t ^ 2 -
            18 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) * T0 ^ 2 =
            18 * sZ * (2 * sZ - 1) ^ 2 * (sZ * (t ^ 2 - T0 ^ 2)) by ring]
        have h4 : 18 * sZ * (2 * sZ - 1) ^ 2 * (T0 ^ 2 + sZ) * t ^ 2 <
            16 * (T0 - 3 * sZ) ^ 2 * T0 ^ 2 * t ^ 2 :=
          mul_lt_mul_of_pos_right hnum (by positivity)
        have hT02_pos : 0 < T0 ^ 2 := by positivity
        have h2' := mul_le_mul_of_nonneg_right h2 (le_of_lt hT02_pos)
        have h5 : 18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 * T0 ^ 2 <
            16 * (t - 3 * sZ) ^ 2 * t ^ 2 * T0 ^ 2 := by
          linarith [show 18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 = 18 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) by ring,
            show 16 * (T0 - 3 * sZ) ^ 2 * T0 ^ 2 * t ^ 2 = 16 * (T0 - 3 * sZ) ^ 2 * t ^ 2 * T0 ^ 2 by ring]
        exact lt_of_mul_lt_mul_right h5 (le_of_lt hT02_pos)
      have hs9 : sZ ≤ 9 := by linarith
      interval_cases sZ
      · exact hcase_small 32 ht32 (by norm_num) (by norm_num)
      · exact hcase_small 32 ht32 (by norm_num) (by norm_num)
      · exact hcase_small 64 (ht64 (by norm_num)) (by norm_num) (by norm_num)
      · exact hcase_small 64 (ht64 (by norm_num)) (by norm_num) (by norm_num)
      · exact hcase_small 64 (ht64 (by norm_num)) (by norm_num) (by norm_num)
      · exact hcase_small 128 (ht128 (by norm_num)) (by norm_num) (by norm_num)
      · exact hcase_small 128 (ht128 (by norm_num)) (by norm_num) (by norm_num)
  have ht5s : 5 * sZ ≤ t := by
    have h1 : (5 * sZ) ^ 2 ≤ t ^ 2 := by
      have : 3 * sZ ^ 2 ≤ sZ ^ 3 := by
        have := mul_le_mul_of_nonneg_right hs3 (sq_nonneg sZ)
        linarith [show sZ * sZ ^ 2 = sZ ^ 3 by ring]
      linarith [sq_nonneg sZ, show (5 * sZ) ^ 2 = 25 * sZ ^ 2 by ring]
    nlinarith
  have htail : 0 ≤ (4 * sZ - 2) * t ^ 2 - 12 * sZ ^ 2 * t + 4 * sZ ^ 2 - 4 * sZ := by
    have h1 : 12 * sZ ^ 2 ≤ (4 * sZ - 2) * t := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ t)
    nlinarith [show (4 * sZ - 2) * t * t = (4 * sZ - 2) * t ^ 2 by ring]
  have hid : 4 * (t ^ 2 + sZ) * (t ^ 2 + sZ - 1) - 12 * sZ * t * (t ^ 2 + sZ) - 2 * (2 * sZ - 1) * t ^ 2 =
      (4 * t ^ 4 - 12 * sZ * t ^ 3) + ((4 * sZ - 2) * t ^ 2 - 12 * sZ ^ 2 * t + 4 * sZ ^ 2 - 4 * sZ) := by ring
  have hrem_le : 4 * t ^ 4 - 12 * sZ * t ^ 3 ≤ 3 * BZ * (2 * sZ - 1) * t ^ 2 := by linarith
  have hsq_ge : (4 * t ^ 4 - 12 * sZ * t ^ 3) ^ 2 ≤ 9 * BZ ^ 2 * (2 * sZ - 1) ^ 2 * t ^ 4 := by
    have h := pow_le_pow_left₀ (le_of_lt hpoly_and_pos.2) hrem_le 2
    linarith [show (3 * BZ * (2 * sZ - 1) * t ^ 2) ^ 2 = 9 * BZ ^ 2 * (2 * sZ - 1) ^ 2 * t ^ 4 by ring]
  have hsq_ub : 9 * BZ ^ 2 * (2 * sZ - 1) ^ 2 * t ^ 4 ≤ 18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 * t ^ 4 := by
    have := mul_le_mul_of_nonneg_right hBZ (show 0 ≤ 9 * (2 * sZ - 1) ^ 2 * t ^ 4 by positivity)
    linarith
  have hpoly_mul := mul_lt_mul_of_pos_right hpoly_and_pos.1 (show (0 : ℤ) < t ^ 4 by positivity)
  have hid2 : (4 * t ^ 4 - 12 * sZ * t ^ 3) ^ 2 = 16 * (t - 3 * sZ) ^ 2 * t ^ 2 * t ^ 4 := by ring
  linarith

/-- Pure-`ℕ` wrapper calling `f2_cube_lb_poly_contra` for `2^{2k} < 10 s³`. -/
private lemma f2_cube_lb_arith_contra (k s B : ℕ) (_hk : 2 ≤ k) (hs3 : 3 ≤ s)
    (h10 : 10 * s ^ 3 ≤ 2 ^ (2 * k))
    (hB_sq : B ^ 2 ≤ 2 * s * (2 ^ (2 * k) + s))
    (hmain : 4 * (2 ^ (2 * k) + s) * (2 ^ (2 * k) + s - 1) ≤
      12 * s * 2 ^ k * (2 ^ (2 * k) + s) + (3 * B + 2) * ((2 * s - 1) * 2 ^ (2 * k))) : False := by
  have h2k_eq : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [sq, ← pow_add, two_mul]
  have hk5 : 5 ≤ k := by
    by_contra hlt; push Not at hlt
    have h1 : 2 ^ (2 * k) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 27 ≤ s ^ 3 := (by norm_num : 27 = 3 ^ 3) ▸ Nat.pow_le_pow_left hs3 3
    omega
  have ht32_nat : 32 ≤ 2 ^ k := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_right (by omega) hk5
  have ht2Z : (10 : ℤ) * (s : ℤ) ^ 3 ≤ ((2 ^ k : ℕ) : ℤ) ^ 2 := by
    have : 10 * s ^ 3 ≤ (2 ^ k) ^ 2 := h2k_eq ▸ h10
    exact_mod_cast this
  have hBZ : ((B : ℤ)) ^ 2 ≤ 2 * (s : ℤ) * (((2 ^ k : ℕ) : ℤ) ^ 2 + (s : ℤ)) := by
    have : B ^ 2 ≤ 2 * s * ((2 ^ k) ^ 2 + s) := h2k_eq ▸ hB_sq
    exact_mod_cast this
  have hmainZ : 4 * (((2 ^ k : ℕ) : ℤ) ^ 2 + (s : ℤ)) * (((2 ^ k : ℕ) : ℤ) ^ 2 + (s : ℤ) - 1) ≤
      12 * (s : ℤ) * ((2 ^ k : ℕ) : ℤ) * (((2 ^ k : ℕ) : ℤ) ^ 2 + (s : ℤ)) +
      (3 * (B : ℤ) + 2) * ((2 * (s : ℤ) - 1) * ((2 ^ k : ℕ) : ℤ) ^ 2) := by
    have h1 : ((4 * ((2 ^ k) ^ 2 + s) * ((2 ^ k) ^ 2 + s - 1) : ℕ) : ℤ) ≤
        ((12 * s * 2 ^ k * ((2 ^ k) ^ 2 + s) + (3 * B + 2) * ((2 * s - 1) * (2 ^ k) ^ 2) : ℕ) : ℤ) := by
      exact_mod_cast (h2k_eq ▸ hmain)
    push_cast [Nat.cast_sub (by omega : 1 ≤ (2 ^ k) ^ 2 + s), Nat.cast_sub (by omega : 1 ≤ 2 * s)] at h1
    exact h1
  refine f2_cube_lb_poly_contra ((2 ^ k : ℕ) : ℤ) (s : ℤ) (B : ℤ)
    (by exact_mod_cast hs3) (by exact_mod_cast ht32_nat) ht2Z hBZ hmainZ ?_ ?_
  · intro h5Z
    have h5 : 5 ≤ s := by exact_mod_cast h5Z
    have hk6 : 6 ≤ k := by
      by_contra hlt; push Not at hlt
      have h1 : 2 ^ (2 * k) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 125 ≤ s ^ 3 := (by norm_num : 125 = 5 ^ 3) ▸ Nat.pow_le_pow_left h5 3
      omega
    have : 64 ≤ 2 ^ k := (by norm_num : 64 = 2 ^ 6) ▸ Nat.pow_le_pow_right (by omega) hk6
    exact_mod_cast this
  · intro h8Z
    have h8 : 8 ≤ s := by exact_mod_cast h8Z
    have hk7 : 7 ≤ k := by
      by_contra hlt; push Not at hlt
      have h1 : 2 ^ (2 * k) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 512 ≤ s ^ 3 := (by norm_num : 512 = 8 ^ 3) ▸ Nat.pow_le_pow_left h8 3
      omega
    have : 128 ≤ 2 ^ k := (by norm_num : 128 = 2 ^ 7) ▸ Nat.pow_le_pow_right (by omega) hk7
    exact_mod_cast this

/-- **`[FRONT A.8]` Super-Constant All-Affine `𝔽₂` Odd-`b` Cover Lower Bound (`2^{2k} < 10 s³`, ALL `k ≥ 2`):**
Every affine sheet cover of `Q_{2k+1}⁻¹(0)` over `𝔽₂` (`k ≥ 2`) satisfies
`2 ^ (2 * k) < 10 * (I.card - 2 ^ (2 * k)) ^ 3`, giving the unconditional asymptotic growth
`cover_affine(Q_{2k+1}⁻¹(0), 𝔽₂) ≥ 2^{2k} + Ω(2^{(2/3) k})` (beating Track 31's `2^{2k} + 3` for all `k ≥ 5`!). -/
theorem ip_f2_odd_affine_cover_cube_lb {k : ℕ} (hk : 2 ≤ k)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
      hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    2 ^ (2 * k) < 10 * (I.card - 2 ^ (2 * k)) ^ 3 := by
  classical
  have hge3 := ip_f2_odd_affine_cover_ge_2pow2k_add_3 hk I z W hin hcov
  let b := 2 * k + 1; let K2 := 2 ^ (2 * k); let n := I.card; let s := n - K2
  have hs3 : 3 ≤ s := by omega
  -- Extend every affine sheet to exact dimension b = 2k + 1
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      α ∈ I → finrank (ZMod 2) W' = b ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) b (z α + w) = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_f2_affine_sheet_extends_to_dim_b (z α) (W α) (hin α hα)
      exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext
  have hcov' : ∀ p, hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W' α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p hp; exact ⟨α, hα, (hW' α hα).2.1 hpS⟩
  obtain ⟨F0, m, _, hm_def, _, _, hm_ge1, _, hsum_ex, hphi_lb, hep_ub, hpair_dir⟩ :=
    f2_odd_cover_core (by omega : 1 ≤ k) I z W' (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hcov'
  let t := 2 ^ k
  have hK2_eq : K2 = t * t := by dsimp only [K2, t]; rw [← pow_add, two_mul]
  have ht4 : 4 ≤ t := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by omega) hk
  -- Uniform maximum multiplicity bound: ∀ p ∈ F0, m p ≤ 2 * s * t
  have hm_le_2st : ∀ p ∈ F0, m p ≤ 2 * s * t := fun p hp => by
    have h1 := four_mul_epM_ge (m p)
    have h2 := hep_ub p hp
    have h3 : m p * (m p - 2) ≤ 2 * s * ((2 * s - 1) * K2) := by
      have : (2 * s - 1) * K2 - (m p - 1) ≤ (2 * s - 1) * K2 := Nat.sub_le _ _
      nlinarith
    by_contra hgt; push Not at hgt
    have hge1 : 2 * s * t + 1 ≤ m p := hgt
    have hge2 : 2 * s * t - 1 ≤ m p - 2 := by omega
    have hmul : (2 * s * t + 1) * (2 * s * t - 1) ≤ m p * (m p - 2) := Nat.mul_le_mul hge1 hge2
    have hZ : (((2 * s * t + 1) * (2 * s * t - 1) : ℕ) : ℤ) ≤ ((2 * s * ((2 * s - 1) * (t * t)) : ℕ) : ℤ) := by
      exact_mod_cast (hmul.trans (hK2_eq ▸ h3))
    push_cast [Nat.cast_sub (by nlinarith : 1 ≤ 2 * s * t), Nat.cast_sub (by omega : 1 ≤ 2 * s)] at hZ
    have htZ : (4 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht4
    have hsZ : (3 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs3
    nlinarith
  -- Heavy / light split at B = Nat.sqrt (2 * s * n)
  let B := Nat.sqrt (2 * s * n)
  have hB_sq_le : B ^ 2 ≤ 2 * s * n := by rw [sq]; exact Nat.sqrt_le (2 * s * n)
  have hB_succ_sq : 2 * s * n ≤ (B + 1) ^ 2 := by rw [sq]; exact le_of_lt (Nat.lt_succ_sqrt (2 * s * n))
  let H := F0.filter fun p => B + 1 ≤ m p
  let L := F0.filter fun p => ¬ (B + 1 ≤ m p)
  have hSH_le : ∑ p ∈ H, m p ≤ 2 * n := by
    have hEq : ∑ p ∈ H, m p = ∑ p ∈ H, (I.filter fun α => p ∈ affineSheetSet (z α) (W' α)).card :=
      Finset.sum_congr rfl fun p _ => hm_def p
    rw [hEq]
    exact corradi_heavy_sum_le H I (fun p α => p ∈ affineSheetSet (z α) (W' α)) s B
      (fun p hp q hq => hpair_dir p (Finset.mem_filter.mp hp).1 q
        (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hq, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1⟩))
      (fun p hp => by rw [← hm_def p]; exact (Finset.mem_filter.mp hp).2)
      hB_succ_sq
  have hheavy_ub : ∑ p ∈ H, 2 * phiW (m p) ≤ 12 * s * t * n := by
    calc ∑ p ∈ H, 2 * phiW (m p)
        ≤ ∑ p ∈ H, 3 * (2 * s * t) * m p := Finset.sum_le_sum fun p hp => by
          rw [two_mul_phiW]
          have hmle := hm_le_2st p (Finset.mem_filter.mp hp).1
          have h1 : 3 * m p * m p - 2 * m p - m p % 2 ≤ 3 * m p * m p := Nat.sub_le _ _ |>.trans (Nat.sub_le _ _)
          calc 3 * m p * m p - 2 * m p - m p % 2 ≤ 3 * m p * m p := h1
            _ = 3 * m p * m p := rfl
            _ ≤ 3 * (2 * s * t) * m p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hmle)
      _ = 6 * s * t * ∑ p ∈ H, m p := by rw [← Finset.mul_sum]; ring
      _ ≤ 6 * s * t * (2 * n) := Nat.mul_le_mul_left _ hSH_le
      _ = 12 * s * t * n := by ring
  have hlight_ub : ∑ p ∈ L, 2 * phiW (m p) ≤ (3 * B + 2) * ((2 * s - 1) * K2) := by
    have hpt : ∀ p ∈ L, 2 * phiW (m p) ≤ (3 * B + 2) * (m p - 1) := fun p hp => by
      have hm1 : 1 ≤ m p := hm_ge1 p (Finset.mem_filter.mp hp).1
      have hmB : m p ≤ B := by have := (Finset.mem_filter.mp hp).2; omega
      rw [two_mul_phiW]
      rcases eq_or_lt_of_le hm1 with h1 | h2
      · rw [← h1]; norm_num
      · have hZ : ((3 * m p * m p - 2 * m p - m p % 2 : ℕ) : ℤ) ≤ (((3 * B + 2) * (m p - 1) : ℕ) : ℤ) := by
          have hsub : 2 * m p + m p % 2 ≤ 3 * m p * m p := by nlinarith [Nat.mod_lt (m p) (by omega : 0 < 2)]
          rw [Nat.sub_sub, Nat.cast_sub hsub, Nat.cast_mul (3 * B + 2), Nat.cast_sub hm1]
          have hmBZ : (m p : ℤ) ≤ (B : ℤ) := by exact_mod_cast hmB
          have hm2Z : (2 : ℤ) ≤ (m p : ℤ) := by exact_mod_cast h2
          push_cast; nlinarith [Nat.zero_le (m p % 2)]
        exact_mod_cast hZ
    calc ∑ p ∈ L, 2 * phiW (m p)
        ≤ ∑ p ∈ L, (3 * B + 2) * (m p - 1) := Finset.sum_le_sum hpt
      _ = (3 * B + 2) * ∑ p ∈ L, (m p - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * B + 2) * ∑ p ∈ F0, (m p - 1) := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      _ = (3 * B + 2) * ((2 * s - 1) * K2) := by rw [hsum_ex]
  have hmain : 4 * n * (n - 1) ≤ 12 * s * t * n + (3 * B + 2) * ((2 * s - 1) * K2) := by
    have hsplit : ∑ p ∈ F0, 2 * phiW (m p) = (∑ p ∈ H, 2 * phiW (m p)) + ∑ p ∈ L, 2 * phiW (m p) :=
      (Finset.sum_filter_add_sum_filter_not F0 (fun p => B + 1 ≤ m p) (fun p => 2 * phiW (m p))).symm
    have h4 : 4 * n * (n - 1) ≤ ∑ p ∈ F0, 2 * phiW (m p) := by
      rw [← Finset.mul_sum]; linarith
    omega
  by_contra hle; push Not at hle
  have hn_eq : n = 2 ^ (2 * k) + s := by omega
  rw [hn_eq] at hB_sq_le hmain
  exact f2_cube_lb_arith_contra k s B hk hs3 hle hB_sq_le hmain

/-! ### 2.3 Pure-`ℤ` Discrete Karamata, Exact `b = 7` / `b = 9` Upgrades, `Q_5` `19`-Window, & `Q_3` `[WALL]` -/

private def phiDiff (m : ℕ) : ℕ := 3 * m + m % 2

private lemma phiW_succ (m : ℕ) : phiW (m + 1) = phiW m + phiDiff m := by
  have h1 := two_mul_phiW (m + 1)
  have h2 := two_mul_phiW m
  have hsub1 : 2 * (m + 1) + (m + 1) % 2 ≤ 3 * (m + 1) * (m + 1) := by nlinarith [Nat.mod_lt (m + 1) (by omega : 0 < 2)]
  have hsub2 : 2 * m + m % 2 ≤ 3 * m * m := by
    cases m with | zero => simp | succ x => nlinarith [Nat.mod_lt (x + 1) (by omega : 0 < 2)]
  have hZ : ((2 * phiW (m + 1) : ℕ) : ℤ) = ((2 * (phiW m + phiDiff m) : ℕ) : ℤ) := by
    rw [h1, mul_add 2 (phiW m) (phiDiff m), h2, Nat.sub_sub, Nat.sub_sub]
    push_cast [Nat.cast_sub hsub1, Nat.cast_sub hsub2]
    dsimp only [phiDiff]
    have hmod : (((m + 1) % 2 : ℕ) : ℤ) + ((m % 2 : ℕ) : ℤ) = 1 := by exact_mod_cast (by omega : (m + 1) % 2 + m % 2 = 1)
    push_cast at hmod ⊢; linarith
  have hN : 2 * phiW (m + 1) = 2 * (phiW m + phiDiff m) := by exact_mod_cast hZ
  omega

private lemma phiDiff_mono {a b : ℕ} (h : a ≤ b) : phiDiff a ≤ phiDiff b := by
  dsimp only [phiDiff]; omega

private lemma phiW_subgrad (x u : ℕ) :
    (phiDiff x : ℤ) * ((u : ℤ) - (x : ℤ)) ≤ (phiW u : ℤ) - (phiW x : ℤ) := by
  by_cases hxu : x ≤ u
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxu
    clear hxu
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc : (phiW (x + (d + 1)) : ℤ) = (phiW (x + d) : ℤ) + (phiDiff (x + d) : ℤ) := by
        rw [show x + (d + 1) = (x + d) + 1 by omega, phiW_succ]; push_cast; rfl
      have hmono : (phiDiff x : ℤ) ≤ (phiDiff (x + d) : ℤ) := by exact_mod_cast phiDiff_mono (by omega : x ≤ x + d)
      push_cast at ih ⊢; linarith
  · have hux : u ≤ x := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hux
    clear hxu hux
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc : (phiW (u + (d + 1)) : ℤ) = (phiW (u + d) : ℤ) + (phiDiff (u + d) : ℤ) := by
        rw [show u + (d + 1) = (u + d) + 1 by omega, phiW_succ]; push_cast; rfl
      have hmono : (phiDiff (u + d) : ℤ) ≤ (phiDiff (u + (d + 1)) : ℤ) := by
        exact_mod_cast phiDiff_mono (by omega : u + d ≤ u + (d + 1))
      have hd_nn : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
      have hmonomul : (phiDiff (u + (d + 1)) : ℤ) * (-(d : ℤ)) ≤ (phiDiff (u + d) : ℤ) * (-(d : ℤ)) := by nlinarith
      push_cast at ih hmonomul hsucc ⊢; linarith

/-- Pure-`ℤ` Abel summation on `Fin N`: non-increasing nonnegative weights `c` and nonnegative
prefix sums `P` imply `0 ≤ ∑ i, c i * d i`. -/
private lemma abel_sum_nonneg : ∀ (N : ℕ) (c d : Fin N → ℤ),
    (∀ i : Fin N, 0 ≤ c i) →
    (∀ i j : Fin N, i ≤ j → c j ≤ c i) →
    (∀ k : Fin N, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), d i) →
    0 ≤ ∑ i : Fin N, c i * d i := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _; simp
  | succ N ih =>
    intro c d hc_nn hc_dec hP
    by_cases hN0 : N = 0
    · subst hN0
      have h0 := hP ⟨0, by omega⟩
      have hfil : Finset.univ.filter (fun i : Fin 1 => i.1 ≤ 0) = Finset.univ := by
        ext i; simp [Fin.eq_zero i]
      rw [hfil, Fin.sum_univ_one] at h0
      rw [Fin.sum_univ_one]; exact mul_nonneg (hc_nn 0) h0
    · let cN := c (Fin.last N)
      let c' : Fin N → ℤ := fun i => c i.castSucc - cN
      let d' : Fin N → ℤ := fun i => d i.castSucc
      have hc'_nn : ∀ i : Fin N, 0 ≤ c' i := fun i => by
        have := hc_dec i.castSucc (Fin.last N) (Fin.le_last _)
        dsimp only [c', cN]; linarith
      have hc'_dec : ∀ i j : Fin N, i ≤ j → c' j ≤ c' i := fun i j hij => by
        have := hc_dec i.castSucc j.castSucc hij
        dsimp only [c']; linarith
      have hP' : ∀ k : Fin N, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), d' i := fun k => by
        have hk := hP k.castSucc
        have hEq : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.1 ≤ k.castSucc.1), d i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), d' i := by
          refine (Finset.sum_nbij Fin.castSucc (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
            (fun _ _ _ _ h => Fin.castSucc_injective N h)
            (fun j hj => by
              have hjk : j.1 ≤ k.1 := (Finset.mem_filter.mp hj).2
              refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)).symm
        rwa [← hEq]
      have hih := ih c' d' hc'_nn hc'_dec hP'
      have hP_last : 0 ≤ ∑ i : Fin (N + 1), d i := by
        have h := hP (Fin.last N)
        have hfil : Finset.univ.filter (fun i : Fin (N + 1) => i.1 ≤ (Fin.last N).1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.val_last]; omega
        rwa [hfil] at h
      have hdecomp : ∑ i : Fin (N + 1), c i * d i =
          (∑ i : Fin N, c' i * d' i) + cN * (∑ i : Fin (N + 1), d i) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
        have hsum : (∑ i : Fin N, c' i * d' i) + ∑ i : Fin N, cN * d i.castSucc =
            ∑ i : Fin N, c i.castSucc * d i.castSucc := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [c', d']; ring
        linarith
      rw [hdecomp]
      exact add_nonneg hih (mul_nonneg (hc_nn (Fin.last N)) hP_last)

/-- **Pure-`ℤ` Discrete Weak Karamata Inequality for `phiW`:**
For any non-increasing `x : Fin N → ℕ` and any `u : Fin N → ℕ` whose prefix sums dominate `x`,
`∑ i, phiW (x i) ≤ ∑ i, phiW (u i)`! (Zero `ℚ`, zero division, ~15 lines via subgradient + Abel!) -/
private lemma karamata_phiW_le {N : ℕ} (x u : Fin N → ℕ)
    (hx_dec : ∀ i j : Fin N, i ≤ j → x j ≤ x i)
    (hpref : ∀ k : Fin N,
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), x i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), u i) :
    ∑ i : Fin N, phiW (x i) ≤ ∑ i : Fin N, phiW (u i) := by
  have habel : 0 ≤ ∑ i : Fin N, (phiDiff (x i) : ℤ) * ((u i : ℤ) - (x i : ℤ)) :=
    abel_sum_nonneg N (fun i => (phiDiff (x i) : ℤ)) (fun i => (u i : ℤ) - (x i : ℤ))
      (fun _ => Nat.cast_nonneg _)
      (fun i j hij => by exact_mod_cast phiDiff_mono (hx_dec i j hij))
      (fun k => by
        rw [Finset.sum_sub_distrib]
        have hk : ((∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), x i : ℕ) : ℤ) ≤
            ((∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), u i : ℕ) : ℤ) := by
          exact_mod_cast hpref k
        push_cast at hk; linarith)
  have hsub : ∑ i : Fin N, (phiDiff (x i) : ℤ) * ((u i : ℤ) - (x i : ℤ)) ≤
      ∑ i : Fin N, ((phiW (u i) : ℤ) - (phiW (x i) : ℤ)) :=
    Finset.sum_le_sum fun i _ => phiW_subgrad (x i) (u i)
  rw [Finset.sum_sub_distrib] at hsub
  have hZ : ((∑ i : Fin N, phiW (x i) : ℕ) : ℤ) ≤ ((∑ i : Fin N, phiW (u i) : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast hZ

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm; exact Fin.sum_univ_succ (fun i : Fin (a :: t).length => f (a :: t)[i])

/-- Sort any `Finset` `F` by `m : α → ℕ` in non-increasing order, preserving sums and giving exact
cardinality-`h` prefix subsets `H_h ⊆ F` for Corrádi bounds! -/
private lemma exists_sorted_fin_enum {α : Type*} [DecidableEq α] (F : Finset α) (m : α → ℕ) :
    ∃ pts : Fin F.card → α,
      (∀ i, pts i ∈ F) ∧
      Function.Injective pts ∧
      (∀ i j : Fin F.card, i ≤ j → m (pts j) ≤ m (pts i)) ∧
      (∀ f : α → ℕ, ∑ i : Fin F.card, f (pts i) = ∑ p ∈ F, f p) := by
  let L := F.toList.mergeSort (fun p q => decide (m q ≤ m p))
  have hperm : L.Perm F.toList := List.mergeSort_perm F.toList _
  have hlen : L.length = F.card := by rw [hperm.length_eq, Finset.length_toList]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr F.nodup_toList
  have hpair : L.Pairwise (fun p q => decide (m q ≤ m p) = true) :=
    List.pairwise_mergeSort (le := fun p q => decide (m q ≤ m p))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        by_cases h : m b ≤ m a
        · simp [h]
        · simp [show m a ≤ m b by omega]) F.toList
  let pts : Fin F.card → α := fun i => L[i.1]'(by omega)
  refine ⟨pts, ?_, ?_, ?_, ?_⟩
  · intro i; exact Finset.mem_toList.mp (hperm.subset (List.getElem_mem _))
  · intro i j hEq
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hEq
    exact Fin.ext h
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h := List.pairwise_iff_getElem.mp hpair i.1 j.1 (by omega) (by omega) hlt
      simpa only [decide_eq_true_eq] using h
  · intro f
    have h1 : ∑ i : Fin F.card, f (pts i) = (L.map f).sum := by
      rw [list_map_sum_eq_fin_sum]
      refine Finset.sum_nbij (fun i : Fin F.card => (⟨i.1, by omega⟩ : Fin L.length))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [h1, (hperm.map f).sum_eq]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Decidable Corrádi prefix cap check: if `B + 1` violates either quadratic or linear Corrádi,
then `S ≤ B`! -/
private lemma corradi_cap_le (S n s h B : ℕ)
    (hQ : (S : ℤ) ^ 2 - (n : ℤ) * (S : ℤ) ≤ (s : ℤ) * (n : ℤ) * (h : ℤ) * ((h : ℤ) - 1))
    (hL : 2 * ((S : ℤ) - (n : ℤ)) ≤ (s : ℤ) * (h : ℤ) * ((h : ℤ) - 1))
    (hcheck : ((B + 1 : ℕ) : ℤ) * ((B + 1 : ℕ) : ℤ) - (n : ℤ) * ((B + 1 : ℕ) : ℤ) >
        (s : ℤ) * (n : ℤ) * (h : ℤ) * ((h : ℤ) - 1) ∨
      2 * (((B + 1 : ℕ) : ℤ) - (n : ℤ)) > (s : ℤ) * (h : ℤ) * ((h : ℤ) - 1))
    (hBn : n ≤ 2 * (B + 1)) : S ≤ B := by
  by_contra hgt; push Not at hgt
  have hge : ((B + 1 : ℕ) : ℤ) ≤ (S : ℤ) := by exact_mod_cast hgt
  rcases hcheck with hq | hl
  · have hBnZ : (n : ℤ) ≤ 2 * ((B + 1 : ℕ) : ℤ) := by exact_mod_cast hBn
    have hdiff : ((S : ℤ) ^ 2 - (n : ℤ) * (S : ℤ)) - (((B + 1 : ℕ) : ℤ) * ((B + 1 : ℕ) : ℤ) - (n : ℤ) * ((B + 1 : ℕ) : ℤ)) =
        ((S : ℤ) - ((B + 1 : ℕ) : ℤ)) * ((S : ℤ) + ((B + 1 : ℕ) : ℤ) - (n : ℤ)) := by ring
    have hnn : 0 ≤ ((S : ℤ) - ((B + 1 : ℕ) : ℤ)) * ((S : ℤ) + ((B + 1 : ℕ) : ℤ) - (n : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · linarith

/-- Reusable Karamata-Corrádi contradiction engine for a padded list majorizer `uL : List ℕ`! -/
private lemma karamata_list_contra {N : ℕ} (x : Fin N → ℕ) (n D : ℕ) (uL : List ℕ)
    (hLN : uL.length ≤ N)
    (hx_ge1 : ∀ i, 1 ≤ x i) (hx_dec : ∀ i j : Fin N, i ≤ j → x j ≤ x i)
    (hsum_ex : ∑ i : Fin N, (x i - 1) = D)
    (hphi_lb : 2 * n * (n - 1) ≤ ∑ i : Fin N, phiW (x i))
    (hpref_x : ∀ k : Fin uL.length, k.1 + 1 < uL.length →
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), x i ≤ (uL.take (k.1 + 1)).sum)
    (hu_ge1 : ∀ v ∈ uL, 1 ≤ v)
    (hu_ex : (uL.map (· - 1)).sum = D)
    (hu_phi : (uL.map phiW).sum < 2 * n * (n - 1)) : False := by
  let u : Fin N → ℕ := fun i => if h : i.1 < uL.length then uL[i.1]'h else 1
  have hu_pref_lt : ∀ k : Fin uL.length,
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), u i = (uL.take (k.1 + 1)).sum := fun k => by
    have hlen : (uL.take (k.1 + 1)).length = k.1 + 1 := by rw [List.length_take]; omega
    have hsum_take : (uL.take (k.1 + 1)).sum = ∑ j : Fin (uL.take (k.1 + 1)).length, (uL.take (k.1 + 1))[j] := by
      simpa [List.map_id] using list_map_sum_eq_fin_sum (uL.take (k.1 + 1)) id
    rw [hsum_take]
    symm
    refine Finset.sum_nbij (fun j => (⟨j.1, by omega⟩ : Fin N))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by
        have hj : j.1 < uL.length := by omega
        simp only [u, hj, ↓reduceDIte]; exact List.getElem_take)
  have hsum_u_ex : ∑ i : Fin N, (u i - 1) = D := by
    rw [← hu_ex, list_map_sum_eq_fin_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.1 < uL.length)]
    have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.1 < uL.length), (u i - 1) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot : ¬ i.1 < uL.length := (Finset.mem_filter.mp hi).2
        simp [u, hnot]
    rw [htail, add_zero]
    refine (Finset.sum_nbij (fun j : Fin uL.length => (⟨j.1, by omega⟩ : Fin N))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp only [u, j.2, ↓reduceDIte]; rfl)).symm
  have hpref_all : ∀ k : Fin N,
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), x i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), u i := fun k => by
    by_cases hk : k.1 + 1 < uL.length
    · rw [hu_pref_lt ⟨k.1, by omega⟩]; exact hpref_x ⟨k.1, by omega⟩ hk
    · let S := Finset.univ.filter fun i : Fin N => i.1 ≤ k.1
      have hx_eq : ∑ i ∈ S, x i = (∑ i ∈ S, (x i - 1)) + S.card := by
        rw [show S.card = ∑ _i ∈ S, 1 by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (hx_ge1 i)).symm
      have hu_eq : ∑ i ∈ S, u i = (∑ i ∈ S, (u i - 1)) + S.card := by
        rw [show S.card = ∑ _i ∈ S, 1 by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          dsimp only [u]; split_ifs with h
          · exact (Nat.sub_add_cancel (hu_ge1 _ (List.getElem_mem h))).symm
          · omega
      have hu_all : ∑ i ∈ S, (u i - 1) = D := by
        rw [← hsum_u_ex]
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          have hgt : k.1 < i.1 := by
            have : ¬ i.1 ≤ k.1 := fun hle => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
            omega
          have hnot : ¬ i.1 < uL.length := by omega
          simp [u, hnot]
      have hx_le : ∑ i ∈ S, (x i - 1) ≤ D := by
        rw [← hsum_ex]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      change ∑ i ∈ S, x i ≤ ∑ i ∈ S, u i; omega
  have hphi_u : ∑ i : Fin N, phiW (u i) = (uL.map phiW).sum := by
    rw [list_map_sum_eq_fin_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.1 < uL.length)]
    have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.1 < uL.length), phiW (u i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot : ¬ i.1 < uL.length := (Finset.mem_filter.mp hi).2
        simp [u, hnot, phiW]
    rw [htail, add_zero]
    refine (Finset.sum_nbij (fun j : Fin uL.length => (⟨j.1, by omega⟩ : Fin N))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp only [u, j.2, ↓reduceDIte]; rfl)).symm
  have hkar := karamata_phiW_le x u hx_dec hpref_all
  rw [hphi_u] at hkar; omega

private lemma pair_phiW_le_3712 (a b : ℕ) (ha : a ≤ 41) (hb : b ≤ a) (hs : a + b ≤ 70) :
    phiW a + phiW b ≤ 3712 := by
  have h1 := two_mul_phiW a; have h2 := two_mul_phiW b
  have hsub0 : 2 * a + a % 2 ≤ 3 * a * a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp
    · nlinarith [Nat.mod_lt a (by omega : 0 < 2)]
  have hsub1 : 2 * b + b % 2 ≤ 3 * b * b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp
    · nlinarith [Nat.mod_lt b (by omega : 0 < 2)]
  have hZ : ((2 * phiW a + 2 * phiW b : ℕ) : ℤ) ≤ 7424 := by
    rw [Nat.cast_add, h1, h2, Nat.sub_sub, Nat.sub_sub, Nat.cast_sub hsub0, Nat.cast_sub hsub1]
    by_cases h41 : a = 41 ∧ b = 29
    · rw [h41.1, h41.2]; norm_num
    · have haZ : (a : ℤ) ≤ 41 := by exact_mod_cast ha
      have hbZ : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hb
      have hsZ : (a : ℤ) + (b : ℤ) ≤ 70 := by exact_mod_cast hs
      have h0b : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg _
      have hmod0 : (0 : ℤ) ≤ ((a % 2 : ℕ) : ℤ) := Nat.cast_nonneg _
      have hmod1 : (0 : ℤ) ≤ ((b % 2 : ℕ) : ℤ) := Nat.cast_nonneg _
      push_cast at hmod0 hmod1 ⊢
      by_cases he : a = 41
      · have hb28 : (b : ℤ) ≤ 28 := by exact_mod_cast (show b ≤ 28 by omega)
        have ha41 : (a : ℤ) = 41 := by exact_mod_cast he
        nlinarith
      · have ha40 : (a : ℤ) ≤ 40 := by exact_mod_cast (show a ≤ 40 by omega)
        by_cases h40 : a + b ≤ 40
        · have hs40 : (a : ℤ) + (b : ℤ) ≤ 40 := by exact_mod_cast h40
          nlinarith
        · have hs40 : (40 : ℤ) ≤ (a : ℤ) + (b : ℤ) := by exact_mod_cast (show 40 ≤ a + b by omega)
          have hprod1 : (0 : ℤ) ≤ (40 - (a : ℤ)) * (40 - (b : ℤ)) := mul_nonneg (by linarith) (by linarith)
          have hprod2 : (0 : ℤ) ≤ (70 - ((a : ℤ) + (b : ℤ))) * ((a : ℤ) + (b : ℤ) - 40) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
  have hN : 2 * phiW a + 2 * phiW b ≤ 7424 := by exact_mod_cast hZ
  omega

/-- **`[FRONT A.9]` Upgraded `Q_7⁻¹(0)` All-Affine Cover Over `𝔽₂`: `≥ 68` (`[68, 82]`, Beating Track 31's `67`):** -/
theorem ip_f2_b7_affine_cover_ge_68 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 7 (z α + w) = 0)
    (hcov : ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
      hyperbolicQ (ZMod 2) 7 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    68 ≤ I.card := by
  classical
  have hge67 := ip_f2_odd_affine_cover_ge_2pow2k_add_3 (k := 3) (by omega) I z W hin hcov
  norm_num at hge67
  by_contra hlt; push Not at hlt
  have hI67 : I.card = 67 := by omega
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)),
      α ∈ I → finrank (ZMod 2) W' = 7 ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) 7 (z α + w) = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_f2_affine_sheet_extends_to_dim_b (z α) (W α) (hin α hα)
      exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext
  have hcov' : ∀ p, hyperbolicQ (ZMod 2) 7 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W' α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p hp; exact ⟨α, hα, (hW' α hα).2.1 hpS⟩
  obtain ⟨F0, m, _, hm_def, _, hF0_card, hm_ge1, _, hsum_ex, hphi_lb, hep_ub, hpair_dir⟩ :=
    f2_odd_cover_core (k := 3) (by omega) I z W' (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hcov'
  rw [hI67] at hsum_ex hphi_lb hep_ub hpair_dir
  norm_num at hF0_card hsum_ex hphi_lb
  have h64 : 2 ^ (2 * 3) = 64 := by norm_num
  rw [h64] at hep_ub hpair_dir
  obtain ⟨pts, hpts_mem, hpts_inj, hpts_dec, hpts_sum⟩ := exists_sorted_fin_enum F0 m
  let x : Fin F0.card → ℕ := fun i => m (pts i)
  have hx_ge1 : ∀ i, 1 ≤ x i := fun i => hm_ge1 (pts i) (hpts_mem i)
  have hsum_ex_x : ∑ i : Fin F0.card, (x i - 1) = 320 := by rw [hpts_sum (fun p => m p - 1)]; exact hsum_ex
  have hphi_lb_x : 8844 ≤ ∑ i : Fin F0.card, phiW (x i) := by rw [hpts_sum (fun p => phiW (m p))]; exact hphi_lb
  -- Every point has m(p) ≤ 41 (since 2 * epM 42 = 840 > 837 = 3 * (320 - 41))
  have hm_le41 : ∀ i : Fin F0.card, x i ≤ 41 := fun i => by
    have hep := hep_ub (pts i) (hpts_mem i)
    change 2 * epM (x i) ≤ (67 - 64) * ((2 * (67 - 64) - 1) * 64 - (x i - 1)) at hep
    by_contra hgt; push Not at hgt
    have h4 := four_mul_epM_ge (x i)
    have h42 : 42 * 40 ≤ x i * (x i - 2) := Nat.mul_le_mul hgt (by omega)
    omega
  -- Prefix Corrádi helper
  have hpref_cor : ∀ (h : ℕ) (hh : h ≤ F0.card),
      let S := ∑ i ∈ Finset.univ.filter (fun i : Fin F0.card => i.1 < h), x i
      (S : ℤ) ^ 2 - 67 * (S : ℤ) ≤ 3 * 67 * (h : ℤ) * ((h : ℤ) - 1) ∧
      2 * ((S : ℤ) - 67) ≤ 3 * (h : ℤ) * ((h : ℤ) - 1) := fun h hh => by
    let idx := Finset.univ.filter fun i : Fin F0.card => i.1 < h
    let H := idx.image pts
    have hH_card : H.card = h := by
      rw [Finset.card_image_of_injective _ hpts_inj]
      have hbij : idx.card = (Finset.univ : Finset (Fin h)).card :=
        Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hEq => Fin.ext (by injection hEq))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hSH : ∑ p ∈ H, ((I.filter fun α => p ∈ affineSheetSet (z α) (W' α)).card : ℤ) = ∑ i ∈ idx, (x i : ℤ) := by
      rw [Finset.sum_congr rfl fun p _ => by rw [← hm_def p],
        Finset.sum_image (fun a _ b _ hab => hpts_inj hab)]
    have hcor := corradi_subset_bounds H I (fun p α => p ∈ affineSheetSet (z α) (W' α)) 3
      (fun p hp q hq => by
        rcases Finset.mem_image.mp hp with ⟨ip, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hq) with ⟨iq, _, rfl⟩
        exact hpair_dir (pts ip) (hpts_mem ip) (pts iq)
          (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hq, hpts_mem iq⟩))
    rw [hI67, hH_card] at hcor
    simpa only [idx, hSH, Nat.cast_sum, Nat.cast_ofNat] using hcor
  have hF0_ge3 : 3 ≤ F0.card := by omega
  let i0 : Fin F0.card := ⟨0, by omega⟩
  let i1 : Fin F0.card := ⟨1, by omega⟩
  let i2 : Fin F0.card := ⟨2, by omega⟩
  by_cases hcase : x i0 + x i1 ≤ 63
  · -- Case 1: x 0 + x 1 ≤ 63 → single Karamata majorizer u7_c1!
    let u7 : List ℕ := [41, 22, 18] ++ List.replicate 12 14 ++ List.replicate 7 13 ++ [3]
    have hulen : u7.length = 23 := by decide
    have hcheck_all : ∀ k : Fin u7.length, 2 ≤ k.1 → k.1 + 1 < u7.length →
        let B := (u7.take (k.1 + 1)).sum
        let h := k.1 + 1
        (((B + 1 : ℕ) : ℤ) * ((B + 1 : ℕ) : ℤ) - 67 * ((B + 1 : ℕ) : ℤ) > 3 * 67 * (h : ℤ) * ((h : ℤ) - 1) ∨
         2 * (((B + 1 : ℕ) : ℤ) - 67) > 3 * (h : ℤ) * ((h : ℤ) - 1)) ∧ 67 ≤ 2 * (B + 1) := by decide
    refine karamata_list_contra x 67 320 u7 (by rw [hF0_card]; decide) hx_ge1 hpts_dec hsum_ex_x
      (by simpa using hphi_lb_x) ?_ (by decide) (by decide) (by decide)
    intro k hklt
    have hfil_eq : Finset.univ.filter (fun i : Fin F0.card => i.1 ≤ k.1) =
        Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfil_eq]
    by_cases hk0 : k.1 = 0
    · have hfil0 : Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) = {i0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i0]; omega
      rw [hfil0, Finset.sum_singleton, hk0]; exact hm_le41 i0
    · by_cases hk1 : k.1 = 1
      · have hfil1 : Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) = {i0, i1} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, i0, i1]; omega
        rw [hfil1, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this), hk1]
        exact hcase
      · have hk2 : 2 ≤ k.1 := by omega
        have ⟨hQ, hL⟩ := hpref_cor (k.1 + 1) (by have := k.2; omega)
        have ⟨hchk, hBn⟩ := hcheck_all k hk2 hklt
        exact corradi_cap_le _ 67 3 (k.1 + 1) (u7.take (k.1 + 1)).sum hQ hL hchk hBn
  · -- Case 2: 64 ≤ x 0 + x 1 → linear Corrádi forces x 0 + x 1 ≤ 70 and x 2 ≤ 12!
    have h64 : 64 ≤ x i0 + x i1 := by omega
    have hfil2 : Finset.univ.filter (fun i : Fin F0.card => i.1 < 2) = {i0, i1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i0, i1]; omega
    have hfil3 : Finset.univ.filter (fun i : Fin F0.card => i.1 < 3) = {i0, i1, i2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i0, i1, i2]; omega
    have hcor2 := (hpref_cor 2 (by omega)).2
    have hcor3 := (hpref_cor 3 (by omega)).2
    rw [hfil2, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)] at hcor2
    have hi01 : i0 ∉ ({i1, i2} : Finset (Fin F0.card)) := by simp [i0, i1, i2, Fin.ext_iff]
    have hi12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    rw [hfil3, Finset.sum_insert hi01, Finset.sum_pair hi12] at hcor3
    have hsum12_le70 : x i0 + x i1 ≤ 70 := by omega
    have hsum123_le76 : x i0 + x i1 + x i2 ≤ 76 := by omega
    have hx2_le12 : x i2 ≤ 12 := by omega
    have hpair_phi : phiW (x i0) + phiW (x i1) ≤ 3712 :=
      pair_phiW_le_3712 (x i0) (x i1) (hm_le41 i0) (hpts_dec i0 i1 (by simp [Fin.le_def, i0, i1])) hsum12_le70
    have htail_pt : ∀ i : Fin F0.card, 2 ≤ i.1 → 11 * phiW (x i) ≤ 204 * (x i - 1) := fun i hi => by
      have hle12 : x i ≤ 12 := (hpts_dec i2 i (by simp [Fin.le_def, i2]; exact hi)).trans hx2_le12
      have hge1 := hx_ge1 i
      interval_cases h : x i <;> decide
    let S2 : Finset (Fin F0.card) := Finset.univ.filter fun i => 2 ≤ i.1
    have hpart_sum : ∀ f : Fin F0.card → ℕ, ∑ i : Fin F0.card, f i = f i0 + f i1 + ∑ i ∈ S2, f i := fun f => by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin F0.card => i.1 < 2) f]
      have hcomp : Finset.univ.filter (fun i : Fin F0.card => ¬ i.1 < 2) = S2 := by
        ext i; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfil2, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this), hcomp]
    have htail_ex : ∑ i ∈ S2, (x i - 1) ≤ 258 := by
      have h := hpart_sum (fun i => x i - 1)
      rw [hsum_ex_x] at h
      have h1 := hx_ge1 i0; have h2 := hx_ge1 i1; omega
    have htail_phi : 11 * ∑ i ∈ S2, phiW (x i) ≤ 204 * 258 := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ S2, 11 * phiW (x i) ≤ ∑ i ∈ S2, 204 * (x i - 1) :=
            Finset.sum_le_sum fun i hi => htail_pt i (Finset.mem_filter.mp hi).2
        _ = 204 * ∑ i ∈ S2, (x i - 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ 204 * 258 := Nat.mul_le_mul_left _ htail_ex
    have htot := hpart_sum (fun i => phiW (x i))
    omega

/-- Symbolic-`b` full-cube monochromatic cover lifting lemma: ANY zero-fiber cover lower bound `L`
on `Q_b⁻¹(0)` over `𝔽₂` lifts unconditionally to `L + (2^b - 1)` on the full `2b`-bit cube! -/
private lemma ip_f2_full_cube_cover_ge_of_zero_fiber {b L : ℕ} {ι : Type*} (hb : 1 ≤ b)
    (hL : ∀ (I0 : Finset ι)
      (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2))),
      (∀ α ∈ I0, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 0) →
      (∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2),
        hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I0, p ∈ affineSheetSet (z α) (W α)) →
      L ≤ I0.card)
    (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = val)
    (hcov : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    L + (2 ^ b - 1) ≤ I.card := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let I0 := I.filter fun α => hyperbolicQ (ZMod 2) b (z α) = 0
  let I1 := I.filter fun α => ¬ (hyperbolicQ (ZMod 2) b (z α) = 0)
  have hpart := card_filter_add_not' I (fun α => hyperbolicQ (ZMod 2) b (z α) = 0)
  have hconst_z : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = hyperbolicQ (ZMod 2) b (z α) := fun α hα w hw => by
    obtain ⟨val, hval⟩ := hmono α hα
    have h0 : hyperbolicQ (ZMod 2) b (z α) = val := by simpa using hval 0 (W α).zero_mem
    rw [hval w hw, h0]
  have hI0_ge : L ≤ I0.card :=
    hL I0 z W
      (fun α hα w hw => by have hα' := Finset.mem_filter.mp hα; rw [hconst_z α hα'.1 w hw, hα'.2])
      (fun p hp => by
        obtain ⟨α, hα, hpS⟩ := hcov p
        have hQα : hyperbolicQ (ZMod 2) b (z α) = 0 := by
          have h := hconst_z α hα (p - z α) hpS; rw [add_sub_cancel] at h; rw [← h, hp]
        exact ⟨α, Finset.mem_filter.mpr ⟨hα, hQα⟩, hpS⟩)
  let F1 : Finset V := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) b p = 1
  have hF1_card : F1.card = 2 ^ (b - 1) * (2 ^ b - 1) := by
    have hF0 := hyperbolic_fiber0_card_general (K := ZMod 2) hb
    rw [ZMod.card] at hF0
    have hF0_eq : (Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) b p = 0).card =
        2 ^ (b - 1) * (2 ^ b + 2 - 1) := by
      rw [← hF0]; refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htot := card_filter_add_not' (Finset.univ : Finset V) (fun p => hyperbolicQ (ZMod 2) b p = 0)
    have hF1_eq : Finset.univ.filter (fun p : V => ¬ (hyperbolicQ (ZMod 2) b p = 0)) = F1 := by
      ext p; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (hyperbolicQ (ZMod 2) b p) with h | h <;> simp [h]
    have hV : (Finset.univ : Finset V).card = 2 ^ (b - 1) * (2 * 2 ^ b) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ZMod.card, ← pow_add,
        show 2 * 2 ^ b = 2 ^ (b + 1) by rw [pow_succ'], ← pow_add]
      congr 1; omega
    rw [hF1_eq, hF0_eq, hV] at htot
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
    have hZ : ((F1.card : ℕ) : ℤ) = ((2 ^ (b - 1) * (2 ^ b - 1) : ℕ) : ℤ) := by
      have htotZ : ((2 ^ (b - 1) * (2 ^ b + 2 - 1) + F1.card : ℕ) : ℤ) =
          ((2 ^ (b - 1) * (2 * 2 ^ b) : ℕ) : ℤ) := by exact_mod_cast htot
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ b + 2), Nat.cast_sub h1] at htotZ ⊢
      linarith
    exact_mod_cast hZ
  have hF1_cov : F1 ⊆ I1.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p
    have hp1 : hyperbolicQ (ZMod 2) b p = 1 := by simp only [F1, Finset.mem_filter] at hp; exact hp.2
    have hQα : hyperbolicQ (ZMod 2) b (z α) ≠ 0 := by
      have h := hconst_z α hα (p - z α) hpS; rw [add_sub_cancel] at h
      rw [← h, hp1]; exact one_ne_zero
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hQα⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpS⟩⟩
  have hmul : 2 ^ (b - 1) * (2 ^ b - 1) ≤ I1.card * 2 ^ (b - 1) := calc
    2 ^ (b - 1) * (2 ^ b - 1) = F1.card := hF1_card.symm
    _ ≤ (I1.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hF1_cov
    _ ≤ ∑ α ∈ I1, (Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
    _ ≤ ∑ _α ∈ I1, 2 ^ (b - 1) := Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_filter.mp hα
        have hlt := hyperbolic_no_dim_b_sheet_in_nonzero_fiber (z α) (W α)
          (hyperbolicQ (ZMod 2) b (z α)) hα'.2 (hconst_z α hα'.1)
        rw [card_affineSheet', ZMod.card]
        exact Nat.pow_le_pow_right (by omega) (by omega)
    _ = I1.card * 2 ^ (b - 1) := by simp
  rw [mul_comm (2 ^ (b - 1))] at hmul
  have hI1_ge : 2 ^ b - 1 ≤ I1.card := Nat.le_of_mul_le_mul_right hmul (by positivity)
  change I0.card + I1.card = I.card at hpart; omega

/-- **`[FRONT A.10]` Upgraded Full 14-Bit Cube `Q_7` Monochromatic Cover Over `𝔽₂`: `≥ 195` (`[195, 209]`):** -/
theorem ip_f2_b7_full_cube_cover_ge_195 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 7 (z α + w) = val)
    (hcov : ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    195 ≤ I.card := by
  have h := ip_f2_full_cube_cover_ge_of_zero_fiber (b := 7) (L := 68) (by omega)
    (fun I0 z0 W0 hin0 hcov0 => ip_f2_b7_affine_cover_ge_68 I0 z0 W0 hin0 hcov0) I z W hmono hcov
  norm_num at h; exact h

/-- **`[FRONT A.11]` Upgraded `Q_9⁻¹(0)` All-Affine Cover Over `𝔽₂`: `≥ 261` (`[261, 274]`, Beating Track 31's `259`):** -/
theorem ip_f2_b9_affine_cover_ge_261 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 9 (z α + w) = 0)
    (hcov : ∀ p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2),
      hyperbolicQ (ZMod 2) 9 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    261 ≤ I.card := by
  classical
  have hge259 := ip_f2_odd_affine_cover_ge_2pow2k_add_3 (k := 4) (by omega) I z W hin hcov
  norm_num at hge259
  by_contra hlt; push Not at hlt
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)),
      α ∈ I → finrank (ZMod 2) W' = 9 ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) 9 (z α + w) = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_f2_affine_sheet_extends_to_dim_b (z α) (W α) (hin α hα)
      exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext
  have hcov' : ∀ p, hyperbolicQ (ZMod 2) 9 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W' α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p hp; exact ⟨α, hα, (hW' α hα).2.1 hpS⟩
  obtain ⟨F0, m, _, hm_def, _, hF0_card, hm_ge1, _, hsum_ex, hphi_lb, hep_ub, hpair_dir⟩ :=
    f2_odd_cover_core (k := 4) (by omega) I z W' (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hcov'
  norm_num at hF0_card
  have h256 : 2 ^ (2 * 4) = 256 := by norm_num
  rw [h256] at hsum_ex hep_ub hpair_dir
  obtain ⟨pts, hpts_mem, hpts_inj, hpts_dec, hpts_sum⟩ := exists_sorted_fin_enum F0 m
  let x : Fin F0.card → ℕ := fun i => m (pts i)
  have hx_ge1 : ∀ i, 1 ≤ x i := fun i => hm_ge1 (pts i) (hpts_mem i)
  have hcase_elim : ∀ (n s D : ℕ) (uL : List ℕ),
      I.card = n → s = n - 256 → D = (2 * s - 1) * 256 → uL.length ≤ 131328 →
      (∀ i : Fin F0.card, x i ≤ uL.headD 0) →
      (∀ k : Fin uL.length, 1 ≤ k.1 → k.1 + 1 < uL.length →
        let B := (uL.take (k.1 + 1)).sum
        let h := k.1 + 1
        (((B + 1 : ℕ) : ℤ) * ((B + 1 : ℕ) : ℤ) - (n : ℤ) * ((B + 1 : ℕ) : ℤ) >
          (s : ℤ) * (n : ℤ) * (h : ℤ) * ((h : ℤ) - 1) ∨
         2 * (((B + 1 : ℕ) : ℤ) - (n : ℤ)) > (s : ℤ) * (h : ℤ) * ((h : ℤ) - 1)) ∧ n ≤ 2 * (B + 1)) →
      (∀ v ∈ uL, 1 ≤ v) → (uL.map (· - 1)).sum = D → (uL.map phiW).sum < 2 * n * (n - 1) → False := by
    intro n s D uL hIn hs hD hulen hhead hchk hu1 huex huphi
    have hsum_ex_x : ∑ i : Fin F0.card, (x i - 1) = D := by
      rw [hpts_sum (fun p => m p - 1)]; rw [hIn, ← hs, ← hD] at hsum_ex; exact hsum_ex
    have hphi_lb_x : 2 * n * (n - 1) ≤ ∑ i : Fin F0.card, phiW (x i) := by
      rw [hpts_sum (fun p => phiW (m p))]; rw [hIn] at hphi_lb; exact hphi_lb
    refine karamata_list_contra x n D uL (by omega) hx_ge1 hpts_dec hsum_ex_x hphi_lb_x ?_ hu1 huex huphi
    intro k hklt
    have hfil_eq : Finset.univ.filter (fun i : Fin F0.card => i.1 ≤ k.1) =
        Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfil_eq]
    by_cases hk0 : k.1 = 0
    · have hfil0 : Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hfil0, Finset.sum_singleton, hk0]
      cases uL with
      | nil => exact absurd k.2 (by simp)
      | cons a tl => simpa using hhead ⟨0, by omega⟩
    · have hk1 : 1 ≤ k.1 := by omega
      let h := k.1 + 1
      let idx := Finset.univ.filter fun i : Fin F0.card => i.1 < h
      let H := idx.image pts
      have hH_card : H.card = h := by
        rw [Finset.card_image_of_injective _ hpts_inj]
        have hbij : idx.card = (Finset.univ : Finset (Fin h)).card :=
          Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ hEq => Fin.ext (by injection hEq))
            (fun j _ => ⟨⟨j.1, by have := k.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hSH : ∑ p ∈ H, ((I.filter fun α => p ∈ affineSheetSet (z α) (W' α)).card : ℤ) = ∑ i ∈ idx, (x i : ℤ) := by
        rw [Finset.sum_congr rfl fun p _ => by rw [← hm_def p],
          Finset.sum_image (fun a _ b _ hab => hpts_inj hab)]
      have hcor := corradi_subset_bounds H I (fun p α => p ∈ affineSheetSet (z α) (W' α)) s
        (fun p hp q hq => by
          rcases Finset.mem_image.mp hp with ⟨ip, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hq) with ⟨iq, _, rfl⟩
          have hd := hpair_dir (pts ip) (hpts_mem ip) (pts iq)
            (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hq, hpts_mem iq⟩)
          rw [hIn, ← hs] at hd; exact hd)
      rw [hIn, hH_card] at hcor
      have hcor' : (∑ i ∈ idx, (x i : ℤ)) ^ 2 - (n : ℤ) * (∑ i ∈ idx, (x i : ℤ)) ≤
          (s : ℤ) * (n : ℤ) * (h : ℤ) * ((h : ℤ) - 1) ∧
          2 * ((∑ i ∈ idx, (x i : ℤ)) - (n : ℤ)) ≤ (s : ℤ) * (h : ℤ) * ((h : ℤ) - 1) := by
        simpa only [hSH] using hcor
      have ⟨hc, hBn⟩ := hchk k hk1 hklt
      exact corradi_cap_le (∑ i ∈ idx, x i) n s h (uL.take (k.1 + 1)).sum
        (by simpa [Nat.cast_sum] using hcor'.1) (by simpa [Nat.cast_sum] using hcor'.2) hc hBn
  have hcases : I.card = 259 ∨ I.card = 260 := by omega
  rcases hcases with h259 | h260
  · let u259 : List ℕ := [132, 132] ++ List.replicate 32 26 ++ List.replicate 9 25 ++ [3]
    refine hcase_elim 259 3 1280 u259 h259 rfl rfl (by decide) ?_ (by decide) (by decide) (by decide) (by decide)
    intro i; change x i ≤ 132
    have hep := hep_ub (pts i) (hpts_mem i); rw [h259] at hep
    change 2 * epM (x i) ≤ (259 - 256) * ((2 * (259 - 256) - 1) * 256 - (x i - 1)) at hep
    by_contra hgt; push Not at hgt
    have h4 := four_mul_epM_ge (x i)
    have h133 : 133 * 131 ≤ x i * (x i - 2) := Nat.mul_le_mul hgt (by omega)
    omega
  · let u260 : List ℕ := [134, 133] ++ List.replicate 30 31 ++ List.replicate 21 30 ++ [19]
    refine hcase_elim 260 4 1792 u260 h260 rfl rfl (by decide) ?_ (by decide) (by decide) (by decide) (by decide)
    intro i; change x i ≤ 134
    have hep := hep_ub (pts i) (hpts_mem i); rw [h260] at hep
    change 2 * epM (x i) ≤ (260 - 256) * ((2 * (260 - 256) - 1) * 256 - (x i - 1)) at hep
    by_contra hgt; push Not at hgt
    have h4 := four_mul_epM_ge (x i)
    have h135 : 135 * 133 ≤ x i * (x i - 2) := Nat.mul_le_mul hgt (by omega)
    omega

/-- **`[FRONT A.12]` Upgraded Full 18-Bit Cube `Q_9` Monochromatic Cover Over `𝔽₂`: `≥ 772` (`[772, 785]`):** -/
theorem ip_f2_b9_full_cube_cover_ge_772 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 9 (z α + w) = val)
    (hcov : ∀ p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    772 ≤ I.card := by
  have h := ip_f2_full_cube_cover_ge_of_zero_fiber (b := 9) (L := 261) (by omega)
    (fun I0 z0 W0 hin0 hcov0 => ip_f2_b9_affine_cover_ge_261 I0 z0 W0 hin0 hcov0) I z W hmono hcov
  norm_num at h; exact h

open Classical in
/-- **`[FRONT A.13]` Hypothetical 19-Sheet `Q_5⁻¹(0)` Affine Cover Multiplicity Window (`6 ≤ max_p m(p) ≤ 18`):**
1. **Unconditional upper ceiling (`≤ 18`):** In ANY 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂`,
   NO point lies in all 19 sheets (else a shift-automorphism reduces it to a 19-sheet linear cover,
   contradicting `Track31.ip_f2_b5_linear_cover_exact_20`).
2. **Lower ceiling (`≥ 6`):** In ANY 19-sheet dim-5 affine cover of `Q_5⁻¹(0)` over `𝔽₂` (and every
   affine cover extends to dim 5 by `hyperbolic_f2_affine_sheet_extends_to_dim_b`), SOME point in
   `Q_5⁻¹(0)` has multiplicity `≥ 6` (since `∀ m ≤ 5, phiW m ≤ 8 (m - 1)` yields `684 ≤ 640`). -/
theorem ip_f2_b5_affine19_mult_window {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hcard : I.card = 19)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
      hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 →
      (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card ≤ 18) ∧
    ((∀ α ∈ I, finrank (ZMod 2) (W α) = 5) →
      ∃ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 ∧
        6 ≤ (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card) := by
  classical
  constructor
  · intro p hpQ
    by_contra hgt; push Not at hgt
    have hall : ∀ α ∈ I, p ∈ affineSheetSet (z α) (W α) := by
      have hEq : I.filter (fun α => p ∈ affineSheetSet (z α) (W α)) = I :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      intro α hα; rw [← hEq] at hα; exact (Finset.mem_filter.mp hα).2
    let U0 := Submodule.span (ZMod 2) ({p} : Set ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    have hU0 : ∀ u ∈ U0, hyperbolicQ (ZMod 2) 5 u = 0 := fun u hu => by
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩; rw [hyperbolicQ_smul, hpQ, mul_zero]
    obtain ⟨Wref, hdref, hle_ref, hQref⟩ := hyperbolic_linear_extends_to_max' U0 hU0
    have hp_ref : p ∈ Wref := hle_ref (Submodule.subset_span (Set.mem_singleton p))
    obtain ⟨Φ, hΦ⟩ := exists_shift_equiv_f2 p Wref hdref fun w hw => hQref (p + w) (Wref.add_mem hp_ref hw)
    have hge20 := ip_f2_b5_linear_cover_exact_20.1 I (fun α => (W α).map Φ.symm.toLinearMap)
      (fun α hα w hw => by
        rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
        change hyperbolicQ (ZMod 2) 5 (Φ.symm u) = 0
        rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]
        have h1 : (p - z α) + u ∈ W α := (W α).add_mem (hall α hα) hu
        have h2 := hin α hα _ h1; rwa [show z α + (p - z α + u) = p + u by abel] at h2)
      (fun q hq => by
        have hQp : hyperbolicQ (ZMod 2) 5 (p + Φ q) = 0 := by rw [hΦ q, hq]
        obtain ⟨α, hα, hmem⟩ := hcov (p + Φ q) hQp
        refine ⟨α, hα, Submodule.mem_map.mpr ⟨Φ q, ?_, Φ.symm_apply_apply q⟩⟩
        have h1 : Φ q = ((p + Φ q) - z α) - (p - z α) := by abel
        rw [h1]; exact (W α).sub_mem hmem (hall α hα))
    omega
  · intro hdim
    obtain ⟨F0, m, hF0_mem, hm_def, _, _, hm_ge1, _, hsum_ex, hphi_lb, _, _⟩ :=
      f2_odd_cover_core (k := 2) (by omega) I z W hdim hin hcov
    rw [hcard] at hsum_ex hphi_lb; norm_num at hsum_ex hphi_lb
    by_contra hall; push Not at hall
    have hle5 : ∀ p ∈ F0, m p ≤ 5 := fun p hp => by
      rw [hm_def p]
      have := hall p ((hF0_mem p).mp hp); omega
    have hpt : ∀ p ∈ F0, phiW (m p) ≤ 8 * (m p - 1) := fun p hp => by
      have h1 := hm_ge1 p hp; have h5 := hle5 p hp
      interval_cases h : m p <;> decide
    have hub : ∑ p ∈ F0, phiW (m p) ≤ 640 := calc
      ∑ p ∈ F0, phiW (m p) ≤ ∑ p ∈ F0, 8 * (m p - 1) := Finset.sum_le_sum hpt
      _ = 8 * ∑ p ∈ F0, (m p - 1) := (Finset.mul_sum _ _ _).symm
      _ = 8 * 80 := by rw [hsum_ex]
      _ = 640 := by norm_num
    omega

/-! #### Explicit Kernel-Verified 6-Sheet Genuinely Non-Linear Affine Cover of `Q_3⁻¹(0)` Over `𝔽₂` (`[WALL]`) -/

private def mkQ3Pt (x0 x1 x2 y0 y1 y2 : ZMod 2) : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  (![x0, x1, x2], ![y0, y1, y2])

private def q3WallZ : Fin 6 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)
  | 0 => mkQ3Pt 0 0 0 0 0 0
  | 1 => mkQ3Pt 1 0 1 0 0 0
  | 2 => mkQ3Pt 1 1 1 0 0 0
  | 3 => mkQ3Pt 1 1 0 0 0 0
  | 4 => mkQ3Pt 1 1 0 0 0 0
  | 5 => mkQ3Pt 1 0 1 0 0 0

private def q3WallB : Fin 6 → Fin 3 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)
  | 0, 0 => mkQ3Pt 1 0 0 0 0 0 | 0, 1 => mkQ3Pt 0 1 0 0 0 0 | 0, 2 => mkQ3Pt 0 0 1 0 0 0
  | 1, 0 => mkQ3Pt 1 0 1 0 1 0 | 1, 1 => mkQ3Pt 0 1 0 0 1 1 | 1, 2 => mkQ3Pt 0 0 0 1 0 1
  | 2, 0 => mkQ3Pt 1 1 0 0 1 0 | 2, 1 => mkQ3Pt 0 0 1 0 0 1 | 2, 2 => mkQ3Pt 0 0 0 1 1 0
  | 3, 0 => mkQ3Pt 1 0 0 1 0 0 | 3, 1 => mkQ3Pt 0 1 0 0 1 0 | 3, 2 => mkQ3Pt 0 0 1 0 0 0
  | 4, 0 => mkQ3Pt 1 0 0 1 0 1 | 4, 1 => mkQ3Pt 0 1 0 0 0 1 | 4, 2 => mkQ3Pt 0 0 1 1 1 0
  | 5, 0 => mkQ3Pt 1 0 0 0 1 0 | 5, 1 => mkQ3Pt 0 1 0 1 0 1 | 5, 2 => mkQ3Pt 0 0 1 0 1 1

private def q3WallLin (i : Fin 6) :
    ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun v j := hyperbolicPolar (ZMod 2) 3 (q3WallB i j) v
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => by simp [map_smul]

private def q3WallW (i : Fin 6) : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :=
  LinearMap.ker (q3WallLin i)

private def q3Decode (n : Fin 64) : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  (fun i => if (n.1 / 2 ^ i.1) % 2 = 1 then 1 else 0,
   fun i => if (n.1 / 2 ^ (3 + i.1)) % 2 = 1 then 1 else 0)

private def q3Encode (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Fin 64 :=
  ⟨(p.1 0).val + 2 * (p.1 1).val + 4 * (p.1 2).val +
   8 * (p.2 0).val + 16 * (p.2 1).val + 32 * (p.2 2).val, by
    have h0 := (p.1 0).val_lt; have h1 := (p.1 1).val_lt; have h2 := (p.1 2).val_lt
    have h3 := (p.2 0).val_lt; have h4 := (p.2 1).val_lt; have h5 := (p.2 2).val_lt
    omega⟩

private lemma q3Decode_encode (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    q3Decode (q3Encode p) = p := by
  have hall : ∀ (a0 a1 a2 b0 b1 b2 : ZMod 2),
      q3Decode (q3Encode (mkQ3Pt a0 a1 a2 b0 b1 b2)) = mkQ3Pt a0 a1 a2 b0 b1 b2 := by decide
  have hp : p = mkQ3Pt (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  conv_lhs => rw [hp]
  conv_rhs => rw [hp]
  exact hall (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2)

private def q3WallCheckBool : Bool :=
  (List.finRange 6).all (fun i =>
    ((List.finRange 64).filter fun n =>
      (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (q3Decode n) = 0)).length == 8 &&
    (List.finRange 64).all fun n =>
      let w := q3Decode n
      !((List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) w = 0)) ||
      decide (hyperbolicQ (ZMod 2) 3 (q3WallZ i + w) = 0)) &&
  (List.finRange 64).all (fun n =>
    let p := q3Decode n
    !(decide (hyperbolicQ (ZMod 2) 3 p = 0)) ||
    (let cnt := ((List.finRange 6).filter fun i =>
        (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (p - q3WallZ i) = 0)).length;
      decide (1 ≤ cnt ∧ cnt ≤ 3)))

private lemma q3WallCheckBool_eq_true : q3WallCheckBool = true := by decide

open Classical in
/-- **`[FRONT A.14 / WALL]` Explicit Kernel-Verified 6-Sheet Genuinely Non-Linear Affine Cover of `Q_3⁻¹(0)` Over `𝔽₂`:**
There exist 6 maximal (3-dimensional) affine sheets `z_i + W_i ⊆ Q_3⁻¹(0)` covering all 36 points
of `Q_3⁻¹(0)` over `𝔽₂` such that **EVERY point has multiplicity `≤ 3 < 6`** (so NO point lies in all
6 sheets — ruling out any generic "tight `φ(m)` cover must concentrate at a common point" argument!). -/
theorem q3_f2_nonlinear_cover_6_wall :
    ∃ (z : Fin 6 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
      (W : Fin 6 → Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 3) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 3 (z i + w) = 0) ∧
      (∀ p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), hyperbolicQ (ZMod 2) 3 p = 0 →
        ∃ i, p ∈ affineSheetSet (z i) (W i)) ∧
      (∀ p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), hyperbolicQ (ZMod 2) 3 p = 0 →
        (Finset.univ.filter fun i : Fin 6 => p ∈ affineSheetSet (z i) (W i)).card ≤ 3) := by
  classical
  have hchk := q3WallCheckBool_eq_true
  simp only [q3WallCheckBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not] at hchk
  have hmem_iff : ∀ (i : Fin 6) (v : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)),
      v ∈ q3WallW i ↔ ((List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) v = 0)) = true := fun i v => by
    simp only [q3WallW, LinearMap.mem_ker, q3WallLin, LinearMap.coe_mk, AddHom.coe_mk,
      funext_iff, Pi.zero_apply, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  have hdec_inj : Function.Injective q3Decode := fun a b hEq => by
    have h1 : ∀ n : Fin 64, q3Encode (q3Decode n) = n := by decide
    rw [← h1 a, ← h1 b, hEq]
  refine ⟨q3WallZ, q3WallW, ?_, ?_, ?_, ?_⟩
  · intro i
    have h8 : ((List.finRange 64).filter fun n =>
        (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (q3Decode n) = 0)).length = 8 :=
      (hchk.1 i).1
    have hcard_W : (Finset.univ.filter fun v : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) => v ∈ q3WallW i).card = 8 := by
      have hbij : (Finset.univ.filter fun v => v ∈ q3WallW i).card =
          (Finset.univ.filter fun n : Fin 64 =>
            ((List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (q3Decode n) = 0)) = true).card :=
        Finset.card_bij (fun v _ => q3Encode v)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [q3Decode_encode]; exact (hmem_iff i v).mp (Finset.mem_filter.mp hv).2⟩)
          (fun a _ b _ h => by rw [← q3Decode_encode a, ← q3Decode_encode b, h])
          (fun n hn => ⟨q3Decode n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff i _).mpr (Finset.mem_filter.mp hn).2⟩, by
            have h1 : ∀ m : Fin 64, q3Encode (q3Decode m) = m := by decide
            exact h1 n⟩)
      rw [hbij, ← h8, ← List.toFinset_card_of_nodup ((List.nodup_finRange 64).filter _)]
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, List.mem_finRange]
    have hpow : 2 ^ finrank (ZMod 2) (q3WallW i) = 8 := by
      have h1 : (Finset.univ.filter fun v => v ∈ q3WallW i).card = Fintype.card (q3WallW i) :=
        (Fintype.card_subtype (· ∈ q3WallW i)).symm
      rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := q3WallW i), ZMod.card] at hcard_W
      exact hcard_W
    have h23 : 2 ^ finrank (ZMod 2) (q3WallW i) = 2 ^ 3 := by norm_num; exact hpow
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) h23
  · intro i w hw
    have hn := (hchk.1 i).2 (q3Encode w)
    rw [q3Decode_encode] at hn
    rcases hn with hfalse | hQ
    · exact absurd ((hmem_iff i w).mp hw) (by simp [hfalse])
    · exact hQ
  · intro p hpQ
    have hn := hchk.2 (q3Encode p)
    rw [q3Decode_encode] at hn
    rcases hn with hne | hcnt
    · exact absurd hpQ hne
    · have hpos : 0 < ((List.finRange 6).filter fun i =>
          (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (p - q3WallZ i) = 0)).length := by omega
      rcases List.length_pos_iff_exists_mem.mp hpos with ⟨i, hi⟩
      rw [List.mem_filter] at hi
      exact ⟨i, (hmem_iff i (p - q3WallZ i)).mpr hi.2⟩
  · intro p hpQ
    have hn := hchk.2 (q3Encode p)
    rw [q3Decode_encode] at hn
    rcases hn with hne | hcnt
    · exact absurd hpQ hne
    · have hcard_eq : (Finset.univ.filter fun i : Fin 6 => p ∈ affineSheetSet (q3WallZ i) (q3WallW i)).card =
          ((List.finRange 6).filter fun i =>
            (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (p - q3WallZ i) = 0)).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter _)]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
          List.mem_finRange]
        exact hmem_iff i (p - q3WallZ i)
      rw [hcard_eq]; exact hcnt.2

end Section2FrontAOddCovers

/-!
================================================================================
SECTION 3: FRONT C — UPGRADED `𝔽₄`-SOUND `Res(⊕)` SEAM CONSERVATION
& RECTANGULAR WIDTH / BOOLEAN-LINE / `𝔽₄`-COVER LOWER BOUNDS
================================================================================
-/

section Section3FrontCResXorUpgrades

open Classical in
/-- **`[FRONT C.1]` Upgraded `t`-Block `Q_5` `𝔽₄`-Sound `Res(⊕)` First-Capture Seam Cover (`≥ 268 · 257^{t - 1}`),
Paired With Kernel Non-Vacuity Witness:**
Upgrades `Track31.res_xor_f4_tblock_q5_seam_cover_ge` (`267 · 257^{t - 1}`) using
`hyperbolic_b5_f4_cover_ge_268`, and invokes `Track31.exists_satisfiable_confined_tblock_seam_refutation`
at `b = 5` to certify 100% non-vacuity inside the Lean kernel! -/
theorem res_xor_f4_tblock_q5_seam_cover_ge_268 {t : ℕ} (ht : 1 ≤ t) :
    (∀ {n : ℕ} (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
      (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4))),
      (∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
        (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) →
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0) →
      268 * 257 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card) ∧
    (let n := 4 * (t * 5) + 1
     ∃ (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
       (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
       (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4))),
       variety (ZMod 2) F = ∅ ∧
       (∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
         (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) ∧
       (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
         ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0)) := by
  classical
  refine ⟨fun F Clauses hsound pf π hsurj_var hconf => ?_,
    exists_satisfiable_confined_tblock_seam_refutation ht (by omega : 1 ≤ 5)⟩
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin _ → F4, u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick
  have hlb := hyperbolic_prod_cover_lb_general (K := F4) ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
    (b := 5) (by omega) (L := 268) hyperbolic_b5_f4_cover_ge_268 t ht I
    (fun u => π (z₀ u)) (fun u => (clauseDir F4 pf.lines[u.1]).map π)
    (fun u hu w hw i => by
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
      have hzv : z₀ u + v ∈ sheet F4 pf.lines[u.1] := by
        rw [(sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).1 (z₀ u) (hz₀ u hu)]; simpa using hv
      rw [show π (z₀ u) i + π v i = π (z₀ u + v) i by simp [map_add]]
      exact hconf u (Finset.mem_filter.mp hu).2 (z₀ u + v) hzv i)
    (fun f hf => by
      obtain ⟨z, hzV, rfl⟩ := hsurj_var f hf
      obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z hzV
      let uFin : Fin pf.lines.length := ⟨u, hu⟩
      have huI : uFin ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p₀, q₀, hbin⟩, hu, z, hzV, hleak.1.2, hmin⟩⟩
      refine ⟨uFin, huI, ?_⟩
      have hdiff : z - z₀ uFin ∈ clauseDir F4 pf.lines[uFin.1] :=
        ((sheet_eq_affine_and_codim_invariance F4 pf.lines[uFin.1]).1 (z₀ uFin) (hz₀ uFin huI) z).mp hleak.1.2
      rw [← map_sub]; exact Submodule.mem_map_of_mem hdiff)
  have h257 : Fintype.card F4 ^ (5 - 1) + 1 = 257 := by rw [F4.card_eq_four]; norm_num
  rwa [h257] at hlb

open Classical in
/-- **`[FRONT C.2]` Upgraded General-`(m, b)` (`3 ≤ m < b`) `𝔽₄`-Sound `Res(⊕)` Rectangular Lower Bounds:**
Upgrades `Track31.res_xor_f4_rect_matmul_unconditional_width_and_count` and
`Track31.res_xor_f4_rect_matmul_f4_cover_ge_four_pow` by `+1` codimension across EVERY `3 ≤ m < b`:
1. Every `𝔽₄`-sound input clause `C ∈ Clauses` with `(sheet F4 C).Nonempty` has **codimension
   `≥ b - m + 3`** and **width `C.length ≥ b - m + 3`**;
2. Every `Res(⊕)` refutation `pf` has **at least `2^{b - m + 3}` input-clause line indices**;
3. Every `𝔽₄`-domain cover by sheets avoiding clause-dependent targets `T_α` has **at least
   `4^{b - m + 3}` sheets**! -/
theorem res_xor_f4_rect_matmul_m3_upgraded_width_and_count {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b) :
    (∀ (Clauses : Set (List (LinLit (2 * m * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * m * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b - m + 3 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 3 ≤ C.length) ∧
        2 ^ (b - m + 3) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
          pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * m * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * m * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ (b - m + 3) ≤ I.card) := by
  classical
  let e := vecToMatPairEquiv F4 m b
  refine ⟨fun Clauses hsound pf => ?_, fun I C havoid hcover => ?_⟩
  · let T₀ : Matrix (Fin m) (Fin m) F4 := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ F4.omega
    have hT00 : T₀ ⟨0, by omega⟩ ⟨0, by omega⟩ = F4.omega := by simp [T₀, Matrix.single]
    have hcod_ge : ∀ C ∈ Clauses, (sheet F4 C).Nonempty →
        b - m + 3 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 3 ≤ C.length := fun C hC ⟨z₀, hz₀⟩ => by
      have hcod_ub : 2 * m * b - finrank F4 (clauseDir F4 C) ≤ C.length :=
        (sheet_eq_affine_and_codim_invariance F4 C).2.1
      have hdim_le : finrank F4 (clauseDir F4 C) + (b - m + 3) ≤ 2 * m * b := by
        by_contra hgt; push Not at hgt
        have hcod_le : 2 * m * b - (b - m + 2) ≤ finrank F4 ((clauseDir F4 C).map e.toLinearMap) := by
          rw [LinearEquiv.finrank_map_eq]; omega
        obtain ⟨w, hw, hEq⟩ := matmul_surjective_of_codim_le_b_sub_m_add_2 hm hmb
          (e z₀) ((clauseDir F4 C).map e.toLinearMap) hcod_le T₀
        rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
        have hz_mem : z₀ + v ∈ sheet F4 C := by
          rw [(sheet_eq_affine_and_codim_invariance F4 C).1 z₀ hz₀]; simpa using hv
        have hz_var : z₀ + v ∈ variety F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} :=
          rectMatmulUnsatPoly_f4_contains_fiber (m := m) (b := b) (by omega) T₀ hT00 (z₀ + v)
            (by simpa [e, map_add] using hEq)
        have hdisj := hsound C hC
        have : z₀ + v ∈ sheet F4 C ∩ variety F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} := ⟨hz_mem, hz_var⟩
        rw [hdisj] at this; exact this
      have hcod : b - m + 3 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) := by omega
      exact ⟨hcod, hcod.trans hcod_ub⟩
    refine ⟨hcod_ge, ?_⟩
    let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u => pf.lines[u.1] ∈ Clauses
    let S : Fin pf.lines.length → Finset (Fin (2 * m * b) → ZMod 2) := fun u =>
      Finset.univ.filter fun x => x ∈ sheet (ZMod 2) pf.lines[u.1]
    have hcov : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)) ⊆ I.biUnion S := fun x _ => by
      obtain ⟨u, huC, hxu⟩ := refutation_inputClauses_cover_bool pf x
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
    have hcard_le : ∀ u ∈ I, (S u).card * 2 ^ (b - m + 3) ≤ 2 ^ (2 * m * b) := fun u hu => by
      have huC : pf.lines[u.1] ∈ Clauses := (Finset.mem_filter.mp hu).2
      by_cases hne2 : (S u).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne2
        have hx₀S : x₀ ∈ sheet (ZMod 2) pf.lines[u.1] := (Finset.mem_filter.mp hx₀).2
        have hne4 : (sheet F4 pf.lines[u.1]).Nonempty := ⟨fun i => algebraMap (ZMod 2) F4 (x₀ i), fun l hl => by
          have h0 : ∑ i, l.coeff i * x₀ i = l.rhs + 1 := by simpa [isFalsified, evalLin] using hx₀S l hl
          change ∑ i, algebraMap (ZMod 2) F4 (l.coeff i) * algebraMap (ZMod 2) F4 (x₀ i) =
            algebraMap (ZMod 2) F4 (l.rhs + 1)
          rw [← h0, map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm⟩
        have hcod := (hcod_ge _ huC hne4).1
        have hinv := (sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).2.2
        have hcardS : (S u).card = 2 ^ finrank (ZMod 2) (clauseDir (ZMod 2) pf.lines[u.1]) := by
          have hbij : S u = Finset.univ.image (fun w : clauseDir (ZMod 2) pf.lines[u.1] => x₀ + w.1) := by
            ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            rw [(sheet_eq_affine_and_codim_invariance (ZMod 2) pf.lines[u.1]).1 x₀ hx₀S]
            exact ⟨fun h => ⟨⟨x - x₀, h⟩, add_sub_cancel x₀ x⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
          rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h)), Finset.card_univ]
          simpa [Nat.card_eq_fintype_card, ZMod.card] using
            Module.card_eq_pow_finrank (K := ZMod 2) (V := clauseDir (ZMod 2) pf.lines[u.1])
        have hle : finrank F4 (clauseDir F4 pf.lines[u.1]) ≤ 2 * m * b := (Submodule.finrank_le _).trans (by simp)
        rw [hcardS, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne2]; simp
    have hunion : 2 ^ (2 * m * b) ≤ ∑ u ∈ I, (S u).card := by
      have htot : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)).card = 2 ^ (2 * m * b) := by
        rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
      rw [← htot]; exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hmul : 2 ^ (2 * m * b) * 2 ^ (b - m + 3) ≤ I.card * 2 ^ (2 * m * b) := calc
      2 ^ (2 * m * b) * 2 ^ (b - m + 3) ≤ (∑ u ∈ I, (S u).card) * 2 ^ (b - m + 3) := Nat.mul_le_mul_right _ hunion
      _ = ∑ u ∈ I, (S u).card * 2 ^ (b - m + 3) := Finset.sum_mul _ _ _
      _ ≤ ∑ _u ∈ I, 2 ^ (2 * m * b) := Finset.sum_le_sum hcard_le
      _ = I.card * 2 ^ (2 * m * b) := by simp
    rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · let I' := I.filter fun α => (sheet F4 (C α)).Nonempty
    have hpick : ∀ α, ∃ z₀ : Fin (2 * m * b) → F4, α ∈ I' → z₀ ∈ sheet F4 (C α) := fun α => by
      by_cases h : α ∈ I'
      · obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp h).2; exact ⟨z₀, fun _ => hz₀⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose z₀ hz₀ using hpick
    have hlb := matmul_rect_sheet_cover_lb_m3 (K := F4) hm hmb I' (fun α => e (z₀ α))
      (fun α => (clauseDir F4 (C α)).map e.toLinearMap)
      (fun α hα => by
        obtain ⟨T, hT⟩ := havoid α (Finset.mem_filter.mp hα).1; refine ⟨T, fun w hw => ?_⟩
        rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
        have hz_mem : z₀ α + v ∈ sheet F4 (C α) := by
          rw [(sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα)]; simpa using hv
        simpa [e, map_add] using hT (z₀ α + v) hz_mem)
      (fun p => by
        obtain ⟨α, hα, hz⟩ := hcover (e.symm p)
        have hα' : α ∈ I' := Finset.mem_filter.mpr ⟨hα, ⟨e.symm p, hz⟩⟩
        refine ⟨α, hα', ?_⟩
        have hdiff : e.symm p - z₀ α ∈ clauseDir F4 (C α) :=
          ((sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα') (e.symm p)).mp hz
        rw [show p - e (z₀ α) = e (e.symm p - z₀ α) by rw [map_sub, e.apply_symm_apply]]
        exact Submodule.mem_map_of_mem hdiff)
    rw [F4.card_eq_four] at hlb
    exact hlb.trans (Finset.card_le_card (Finset.filter_subset _ I))

open Classical in
/-- **`[FRONT C.3]` Exact `m = 3` (`b ≥ 4`) `𝔽₄`-Sound `Res(⊕)` Threshold (`minAvoidCodim(3, b, F4) = b`,
Width `≥ b`, Boolean Input Lines `≥ 2^b`, `𝔽₄`-Domain Cover `≥ 4^b`):** -/
theorem res_xor_f4_matmul_m3_exact_threshold {b : ℕ} (hb : 4 ≤ b) :
    (∃ (z₀ : Matrix (Fin 3) (Fin b) F4 × Matrix (Fin 3) (Fin b) F4)
       (W : Submodule F4 (Matrix (Fin 3) (Fin b) F4 × Matrix (Fin 3) (Fin b) F4))
       (T : Matrix (Fin 3) (Fin 3) F4),
       finrank F4 W + b = 6 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) ∧
    (∀ (Clauses : Set (List (LinLit (2 * 3 * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * 3 * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b ≤ 2 * 3 * b - finrank F4 (clauseDir F4 C) ∧ b ≤ C.length) ∧
        2 ^ b ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * 3 * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 b z).1 * (vecToMatPairEquiv F4 3 b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * 3 * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ b ≤ I.card) := by
  have hbm : b - 3 + 3 = b := by omega
  have h1 := (matmul_m3_rect_exact_min_avoid_codim (K := F4) hb).2
  have h2 := res_xor_f4_rect_matmul_m3_upgraded_width_and_count (m := 3) (b := b) (by omega) (by omega)
  rw [hbm] at h2
  exact ⟨h1, h2.1, h2.2⟩

open Classical in
/-- **`[FRONT C.4]` Concrete `(3, 5)` Exact `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`5 / 32 / 1024`, Closing Open Fence #5):** -/
theorem res_xor_f4_matmul_35_exact_lb :
    (∀ (Clauses : Set (List (LinLit 30))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := 5) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 30 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 5 ≤ 30 - finrank F4 (clauseDir F4 C) ∧ 5 ≤ C.length) ∧
        32 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 30)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 5 z).1 * (vecToMatPairEquiv F4 3 5 z).2ᵀ ≠ T) →
      (∀ z : Fin 30 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      1024 ≤ I.card) := by
  have h := (res_xor_f4_matmul_m3_exact_threshold (b := 5) (by omega)).2
  norm_num at h; exact h

open Classical in
/-- **`[FRONT C.5]` Concrete `(4, 5)` Upgraded `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`4 / 16 / 256`, Was `3 / 8 / 64`):** -/
theorem res_xor_f4_matmul_45_upgraded_lb :
    (∀ (Clauses : Set (List (LinLit 40))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 4) (b := 5) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 40 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 4 ≤ 40 - finrank F4 (clauseDir F4 C) ∧ 4 ≤ C.length) ∧
        16 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 40)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 4) (Fin 4) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 4 5 z).1 * (vecToMatPairEquiv F4 4 5 z).2ᵀ ≠ T) →
      (∀ z : Fin 40 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      256 ≤ I.card) := by
  have h := res_xor_f4_rect_matmul_m3_upgraded_width_and_count (m := 4) (b := 5) (by omega) (by omega)
  norm_num at h; exact h

end Section3FrontCResXorUpgrades

end RhoFloor.Frontier.Track37
