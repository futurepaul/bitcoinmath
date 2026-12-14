module

public import RectAvoidAndHyperbolicGrowth.OddHyperbolicCovers

/-!
# Universal `𝔽_q` `Q_5` Concentration-Subspace `W* + ℓ_4` Obstruction & Lower-Bound Jumps

Self-contained pure-Mathlib4 proofs of:
- `hyperbolic_b5_fq_wstar_obstruction` (universal `𝔽_q` `Q_5` `W* + ℓ_4` coupled incidence inequalities)
- `hyperbolic_b5_f4_cover_ge_268` (`𝔽₄` `Q_5⁻¹(0)` affine cover `≥ 268`, bracket `[268, 274]`)
- `hyperbolic_b5_f5_cover_ge_643` (`𝔽₅` `Q_5⁻¹(0)` affine cover `≥ 643`, bracket `[643, 653]`)
- `hyperbolic_b5_f9_cover_ge_6617` (`𝔽₉` `Q_5⁻¹(0)` affine cover `≥ 6617`)
- `hyperbolic_b5_f13_cover_ge_28678` (`𝔽₁₃` `Q_5⁻¹(0)` affine cover `≥ 28678`)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth.Proofs

open scoped BigOperators Matrix
open Module Submodule


section Section2FqWStar

/-! ### 2.0 Compact Finite-Counting & Hyperbolic Geometry Primitives -/

lemma card_filter_add_not' {α : Type*} [DecidableEq α] (s : Finset α)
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

lemma card_affineSheet' {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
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

lemma sum_mult_eq' {α β : Type*} (S : Finset α) (I : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ p ∈ S, (I.filter fun α => R p α).card = ∑ α ∈ I, (S.filter fun p => R p α).card := by
  simp only [Finset.card_filter]; exact Finset.sum_comm

lemma sum_mult_pair_eq' {α β : Type*} [DecidableEq β]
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

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma f2_add_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) : x + x = 0 := by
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

lemma hyperbolic_linear_extends_to_max' {K : Type*} [Field K] {b : ℕ}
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
lemma hyperbolic_outside_perp_card' {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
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


end Section2FqWStar

end RectAvoidAndHyperbolicGrowth.Proofs
