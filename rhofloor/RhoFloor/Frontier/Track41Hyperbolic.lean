module

public import RhoFloor.Frontier.Track20
public import RhoFloor.Frontier.Track31
public import RhoFloor.Frontier.Track37

/-!
# Track 41 — Part II (`Front B / Open Problem #7`):
# Universal All-Odd-`b` `𝔽_q` `W*` 4-Case Parity Elimination,
# Universal `𝔽₂` Symplectic Excess-Slice & Saturated-Direction Isotropy,
# and `Q_5⁻¹(0)` 19-Sheet Multiplicity Ceiling `≤ 17`

Imports ONLY `Track20`, `Track31`, `Track37`.
Re-exported by `RhoFloor.Frontier.Track41` under `namespace RhoFloor.Frontier.Track41`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track41

open scoped BigOperators
open Module Submodule
open RhoFloor.Frontier.Track20
open RhoFloor.Frontier.Track31
open RhoFloor.Frontier.Track37

section Section2FrontBHyperbolic

/-! ### 2.0 Shared Hyperbolic Counting Helpers -/

private lemma card_filter_add_not_h {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

open Classical in
private lemma card_sub_nz_h {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [DecidableEq V] [Fintype V] (U : Submodule K V) :
    ((Finset.univ.filter fun p : V => p ∈ U).erase 0).card =
      Fintype.card K ^ finrank K U - 1 := by
  have h0 : (0 : V) ∈ Finset.univ.filter fun p : V => p ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.zero_mem⟩
  rw [Finset.card_erase_of_mem h0]
  have hcard : (Finset.univ.filter fun p : V => p ∈ U).card = Fintype.card U :=
    (Fintype.card_subtype (· ∈ U)).symm
  rw [hcard, Module.card_eq_pow_finrank (K := K) (V := U)]

open Classical in
private lemma card_affineSheet_h {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [DecidableEq V] [Fintype V] (z : V) (W : Submodule K V) :
    (Finset.univ.filter fun p : V => p ∈ affineSheetSet z W).card =
      Fintype.card K ^ finrank K W := by
  have hbij : (Finset.univ.filter fun p : V => p ∈ affineSheetSet z W).card = Fintype.card W :=
    Finset.card_bij (fun p hp => ⟨p - z, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun w _ => ⟨z + w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (z + w.1) - z ∈ W; simp [w.2]⟩, Subtype.ext (add_sub_cancel_left z w.1)⟩)
  rw [hbij, Module.card_eq_pow_finrank (K := K) (V := W)]

private lemma sum_mult_eq_h {α β : Type*} (S : Finset α) (I : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ S, (I.filter fun b => R a b).card = ∑ b ∈ I, (S.filter fun a => R a b).card := by
  simp_rw [Finset.card_filter]; exact Finset.sum_comm

private lemma sum_mult_pair_eq_h {α β : Type*} [DecidableEq β]
    (S : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    ∑ a ∈ S, (I.filter fun b => R a b).card * ((I.filter fun b => R a b).card - 1) =
      ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, (S.filter fun a => R a b₁ ∧ R a b₂).card := by
  classical
  have hpt : ∀ a ∈ S,
      (I.filter fun b => R a b).card * ((I.filter fun b => R a b).card - 1) =
        ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, if R a b₁ ∧ R a b₂ then 1 else 0 := fun a _ => by
    let Ia := I.filter fun b => R a b
    calc Ia.card * (Ia.card - 1)
        = ∑ b₁ ∈ Ia, (Ia.erase b₁).card := by
            rw [Finset.sum_congr rfl fun b₁ hb₁ => Finset.card_erase_of_mem hb₁]; simp
      _ = ∑ b₁ ∈ Ia, ∑ b₂ ∈ I.erase b₁, if R a b₂ then 1 else 0 := Finset.sum_congr rfl fun b₁ _ => by
            rw [← Finset.card_filter]; congr 1; ext b₂
            simp only [Ia, Finset.mem_erase, Finset.mem_filter]; tauto
      _ = ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, if R a b₁ ∧ R a b₂ then 1 else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            by_cases h1 : R a b₁
            · simp [h1]
            · simp [h1]
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b₂ _ => (Finset.card_filter _ _).symm

private lemma zmod2_cases_h (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma mod2_odd_of_same_parity_h {u v w s1 s2 s3 b : ℕ} (hb : b % 2 = 1)
    (h1 : u % 2 = (b + s1 + s3) % 2) (h2 : v % 2 = (b + s2 + s3) % 2)
    (h12 : w % 2 = (b + s1 + s2) % 2) (hsame : u % 2 = v % 2) : 1 ≤ w := by omega

private lemma sum_mul_pred_ge_144_h {g l : ℕ} (h : g + l = 18) :
    144 ≤ g * (g - 1) + l * (l - 1) := by
  have hl : l = 18 - g := by omega
  subst hl
  have hg : g ≤ 18 := by omega
  interval_cases g <;> decide

private lemma f2_add_self_h {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) : x + x = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = (2 : ZMod 2) • x := by norm_num
    _ = 0 := by rw [h, zero_smul]

private lemma stdW0_sing_h (K : Type*) [Field K] (b : ℕ) :
    ∀ w ∈ stdW0 K b, hyperbolicQ K b w = 0 := fun w hw => by
  have hw2 : w.2 = 0 := hw
  simp only [hyperbolicQ, dotProduct, hw2, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma stdW0_dim_h (K : Type*) [Field K] (b : ℕ) : finrank K (stdW0 K b) = b := by
  let e : (Fin b → K) ≃ₗ[K] stdW0 K b :=
    { toFun := fun x => ⟨(x, 0), rfl⟩, invFun := fun w => w.1.1
      left_inv := fun _ => rfl, right_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl h.symm)
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

private lemma stdW0_perp_h (K : Type*) [Field K] (b : ℕ) : hypPerp (stdW0 K b) = stdW0 K b := by
  have hiso : stdW0 K b ≤ hypPerp (stdW0 K b) :=
    (hyperbolic_const_sheet_totally_isotropic 0 (stdW0 K b) 0 (by simpa using stdW0_sing_h K b)).1
  have hsum := finrank_add_finrank_hypPerp (stdW0 K b)
  exact (Submodule.eq_of_le_of_finrank_eq hiso (by rw [stdW0_dim_h] at hsum ⊢; omega)).symm

private lemma hyperbolic_linear_extends_to_max_h {K : Type*} [Field K] {b : ℕ}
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
      rw [hypPerp_inf_eq_sup, stdW0_perp_h]
    rw [h3] at h2
    have h4 := finrank_add_finrank_hypPerp U
    have h5 := finrank_add_finrank_hypPerp (U ⊓ stdW0 K b)
    have h6 := stdW0_dim_h K b
    change finrank K ↥(U ⊔ (hypPerp U ⊓ stdW0 K b)) = b; omega
  · intro z hz
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, ⟨hv_perp, hv0⟩, rfl⟩
    rw [hyperbolicQ_add, hU u hu, stdW0_sing_h K b v hv0, hyperbolicPolar_symm, hv_perp u hu]; ring

open Classical in
private lemma hyperbolic_outside_perp_card_h {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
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
    have hcomp := card_filter_add_not_h (Finset.univ : Finset V) (fun w => hyperbolicPolar K b p w = 0)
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
private lemma hyperbolic_sheet_outside_perp_card_h {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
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
    have hcomp := card_filter_add_not_h (Finset.univ : Finset W) (fun w => L w = 0)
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
private lemma hyperbolic_linear_cover_mult_le_h {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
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
        rw [hyperbolic_sheet_outside_perp_card_h hb (W α) (hdim α hα'.1) (hQ α hα'.1) p]
        simp only [hα'.2, ↓reduceIte]; rfl
    _ = Iout.card * ((q - 1) * q ^ (b - 1)) := by simp
  rw [hyperbolic_outside_perp_card_h hb p hpQ hp0] at hcard_le
  have hpow : q ^ (2 * b - 2) = q ^ (b - 1) * q ^ (b - 1) := by rw [← pow_add]; congr 1; omega
  change (q - 1) * q ^ (2 * b - 2) ≤ _ at hcard_le; rw [hpow] at hcard_le
  have hIout_ge : q ^ (b - 1) ≤ Iout.card := Nat.le_of_mul_le_mul_right
    (by have heq : q ^ (b - 1) * ((q - 1) * q ^ (b - 1)) = (q - 1) * (q ^ (b - 1) * q ^ (b - 1)) := by ring
        rw [heq]; exact hcard_le)
    (Nat.mul_pos (by omega) (Nat.pow_pos Fintype.card_pos))
  have hpart := card_filter_add_not_h I (fun α => p ∈ W α)
  change (I.filter fun α => p ∈ W α).card + Iout.card = I.card at hpart
  change q ^ (b - 1) + (I.filter fun α => p ∈ W α).card ≤ I.card; omega

/-! ### 2.1 Universal All-Odd-`b` (`k ≥ 2`), All-`𝔽_q` `W*` 4-Case Parity Elimination -/

/-- Exact geometric sum `1 + q + … + q^{r - 1}` (avoids integer division in `W*` family caps). -/
def geomSum (q r : ℕ) : ℕ := ∑ i ∈ Finset.range r, q ^ i

private lemma geomSum_mul_sub_one (q r : ℕ) (hq : 1 ≤ q) :
    (q - 1) * geomSum q r = q ^ r - 1 := by
  induction r with
  | zero => simp [geomSum]
  | succ r ih =>
    have h1 : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    have h2 : 1 ≤ q ^ (r + 1) := Nat.one_le_pow (r + 1) q (by omega)
    simp only [geomSum, Finset.sum_range_succ, mul_add]
    change (q - 1) * geomSum q r + (q - 1) * q ^ r = q ^ (r + 1) - 1
    rw [ih]
    have hZ : (((q ^ r - 1) + (q - 1) * q ^ r : ℕ) : ℤ) = ((q ^ (r + 1) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_sub h2, pow_succ']
      push_cast; ring
    exact_mod_cast hZ

open Classical in
/-- Generalized `W*` concentration extraction for ANY `k ≥ 2` (`b = 2k + 1`) and ANY finite field `𝔽_q`:
every point of `W* \ {0}` has exact multiplicity `c = M - q^{2k}` and all distinct pairs meet inside `W*`. -/
private lemma fq_odd_extract_wstar {K : Type*} [Field K] [Fintype K] {k : ℕ} (hk : 2 ≤ k)
    (S : Finset (Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K))))
    (hdim : ∀ U ∈ S, finrank K U = 2 * k + 1)
    (hQ : ∀ U ∈ S, ∀ w ∈ U, hyperbolicQ K (2 * k + 1) w = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) p = 0 → ∃ U ∈ S, p ∈ U)
    (hc2 : 2 ≤ S.card - Fintype.card K ^ (2 * k))
    (htrig : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      2 * ((c - 1) ^ 2 * (q ^ (2 * k + 1) - 1) + (c - 1) * (q ^ (2 * k) - 1)) < M * (M - 2) * (q - 1)) :
    ∃ Wstar : Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)),
      finrank K Wstar = 2 * k + 1 ∧
      (∀ w ∈ Wstar, hyperbolicQ K (2 * k + 1) w = 0) ∧
      (∀ p ∈ (Finset.univ.filter fun p : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K) => p ∈ Wstar).erase 0,
        (S.filter fun U => p ∈ U).card = S.card - Fintype.card K ^ (2 * k)) ∧
      (∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁ ≠ U₂ → U₁ ⊓ U₂ ≤ Wstar) := by
  classical
  let b := 2 * k + 1
  let V := (Fin b → K) × (Fin b → K)
  let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : 0 < q := Fintype.card_pos
  have hq2k_ge1 : 1 ≤ q ^ (2 * k) := Nat.one_le_pow (2 * k) q hq_pos
  have hqb_ge1 : 1 ≤ q ^ b := Nat.one_le_pow b q hq_pos
  have hM_ge : q ^ (2 * k) + 2 ≤ M := by
    have hc2' : 2 ≤ M - q ^ (2 * k) := hc2; omega
  let Fnz : Finset V := Finset.univ.filter fun p => hyperbolicQ K b p = 0 ∧ p ≠ 0
  let m : V → ℕ := fun p => (S.filter fun U => p ∈ U).card
  have hFnz_card : Fnz.card = (q ^ (2 * k) + 1) * (q ^ b - 1) := by
    have hF0 := hyperbolic_fiber0_card_general (K := K) (b := b) (by omega)
    have h0_mem : (0 : V) ∈ Finset.univ.filter fun p : V => hyperbolicQ K b p = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : Fnz = (Finset.univ.filter fun p : V => hyperbolicQ K b p = 0).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0]
    have hb1 : b - 1 = 2 * k := by omega
    rw [hb1]
    have hqb_eq : q ^ b = q ^ (2 * k) * q := by rw [show b = 2 * k + 1 from rfl, pow_succ]
    have h1 : 1 ≤ q ^ (2 * k) * (q ^ b + q - 1) := Nat.mul_pos hq2k_ge1 (by omega)
    have hZ : ((q ^ (2 * k) * (q ^ b + q - 1) - 1 : ℕ) : ℤ) = (((q ^ (2 * k) + 1) * (q ^ b - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q ^ b + q),
        Nat.cast_mul, Nat.cast_add, Nat.cast_sub hqb_ge1]
      have hqbZ : ((q ^ b : ℕ) : ℤ) = ((q ^ (2 * k) : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hqb_eq
      push_cast at hqbZ ⊢; nlinarith
    exact_mod_cast hZ
  have hm_bounds : ∀ p ∈ Fnz, 1 ≤ m p ∧ m p ≤ c := fun p hp => by
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨U, hUS, hpU⟩ := hcov p hp'.1
    have h1 : 1 ≤ m p := Finset.card_pos.mpr ⟨U, Finset.mem_filter.mpr ⟨hUS, hpU⟩⟩
    have hle := hyperbolic_linear_cover_mult_le_h (b := b) (by omega) S id hdim hQ hcov p hp'.1 hp'.2
    have hb1 : b - 1 = 2 * k := by omega
    rw [hb1] at hle; change q ^ (2 * k) + m p ≤ M at hle
    exact ⟨h1, by omega⟩
  have hsheet_nz : ∀ U ∈ S, (Fnz.filter fun p => p ∈ U).card = q ^ b - 1 := fun U hU => by
    have hsub : (Fnz.filter fun p => p ∈ U) = (Finset.univ.filter fun p : V => p ∈ U).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hp0⟩, hpU⟩ => ⟨hp0, hpU⟩, fun ⟨hp0, hpU⟩ => ⟨⟨hQ U hU p hpU, hp0⟩, hpU⟩⟩
    rw [hsub, card_sub_nz_h U, hdim U hU]
  have hsum_m : ∑ p ∈ Fnz, m p = M * (q ^ b - 1) := by
    rw [sum_mult_eq_h, Finset.sum_congr rfl hsheet_nz, Finset.sum_const, smul_eq_mul]
  have hsum_ex : ∑ p ∈ Fnz, (m p - 1) = (c - 1) * (q ^ b - 1) := by
    have hadd : ∑ p ∈ Fnz, (m p - 1) + Fnz.card = ∑ p ∈ Fnz, m p := by
      rw [show Fnz.card = ∑ _p ∈ Fnz, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm_bounds p hp).1
    rw [hsum_m, hFnz_card,
      show M * (q ^ b - 1) = (q ^ (2 * k) + 1) * (q ^ b - 1) + (c - 1) * (q ^ b - 1) by
        rw [← add_mul]; congr 1; omega] at hadd
    omega
  let T : Finset V := Fnz.filter fun p => m p = c
  have hpair_ub : ∑ p ∈ Fnz, m p * (m p - 1) ≤ (c - 1) ^ 2 * (q ^ b - 1) + (c - 1) * T.card := by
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
      _ = (c - 1) ^ 2 * (q ^ b - 1) + (c - 1) * T.card := by
          rw [hsum_ex, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; ring
  have hpair_lb : M * (M - 2) * (q - 1) ≤ 2 * ∑ p ∈ Fnz, m p * (m p - 1) := by
    let G0 := S.filter fun U => finrank K ↥(U ⊓ stdW0 K b) % 2 = 0
    let L0 := S.filter fun U => ¬ (finrank K ↥(U ⊓ stdW0 K b) % 2 = 0)
    have hGL0 : G0.card + L0.card = M := card_filter_add_not_h S _
    have hsame : ∀ U₁ ∈ S, ∀ U₂ ∈ S,
        finrank K ↥(U₁ ⊓ stdW0 K b) % 2 = finrank K ↥(U₂ ⊓ stdW0 K b) % 2 →
        q - 1 ≤ (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂).card := fun U₁ h1 U₂ h2 hpar => by
      have hodd := hyperbolic_max_ts_inter_parity U₁ U₂ (hdim U₁ h1) (hdim U₂ h2) (hQ U₁ h1) (hQ U₂ h2)
      have hpar' : finrank K ↥(U₁ ⊓ stdW0 K (2 * k + 1)) % 2 = finrank K ↥(U₂ ⊓ stdW0 K (2 * k + 1)) % 2 := hpar
      have hd1 : 1 ≤ finrank K ↥(U₁ ⊓ U₂) := by
        have hodd1 : finrank K ↥(U₁ ⊓ U₂) % 2 = 1 := by omega
        omega
      have hsub : (Fnz.filter fun p => p ∈ U₁ ∧ p ∈ U₂) =
          (Finset.univ.filter fun p : V => p ∈ (U₁ ⊓ U₂ : Submodule K V)).erase 0 := by
        ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]
        exact ⟨fun ⟨⟨_, hp0⟩, a, c⟩ => ⟨hp0, a, c⟩, fun ⟨hp0, a, c⟩ => ⟨⟨hQ U₁ h1 p a, hp0⟩, a, c⟩⟩
      rw [hsub, card_sub_nz_h (U₁ ⊓ U₂)]
      have hqle : q ^ 1 ≤ q ^ finrank K ↥(U₁ ⊓ U₂) := Nat.pow_le_pow_right hq_pos hd1
      rw [pow_one] at hqle; change q - 1 ≤ q ^ finrank K ↥(U₁ ⊓ U₂) - 1; omega
    have hfam : ∀ A : Finset (Submodule K V), A ⊆ S →
        (∀ U₁ ∈ A, ∀ U₂ ∈ A, finrank K ↥(U₁ ⊓ stdW0 K b) % 2 = finrank K ↥(U₂ ⊓ stdW0 K b) % 2) →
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
      rw [sum_mult_pair_eq_h]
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
          have h1ne : finrank K ↥(U₁ ⊓ stdW0 K b) % 2 ≠ 0 := (Finset.mem_filter.mp h1).2
          have h2ne : finrank K ↥(U₂ ⊓ stdW0 K b) % 2 ≠ 0 := (Finset.mem_filter.mp h2).2
          have h1' : finrank K ↥(U₁ ⊓ stdW0 K b) % 2 = 1 := by omega
          have h2' : finrank K ↥(U₂ ⊓ stdW0 K b) % 2 = 1 := by omega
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
  have hT_ge : q ^ (2 * k) ≤ T.card := by
    by_contra hlt; push Not at hlt
    have hle : T.card ≤ q ^ (2 * k) - 1 := by omega
    have hmul : (c - 1) * T.card ≤ (c - 1) * (q ^ (2 * k) - 1) := Nat.mul_le_mul_left _ hle
    have htr : 2 * ((c - 1) ^ 2 * (q ^ b - 1) + (c - 1) * (q ^ (2 * k) - 1)) < M * (M - 2) * (q - 1) := htrig
    omega
  have hm_eq1_of_polar_ne : ∀ p ∈ T, ∀ z : V, hyperbolicQ K b z = 0 →
      hyperbolicPolar K b p z ≠ 0 → m z = 1 := fun p hp z hzQ hpol => by
    have hpF := (Finset.mem_filter.mp hp).1
    have hp' := (Finset.mem_filter.mp hpF).2
    have hmp : m p = c := (Finset.mem_filter.mp hp).2
    let Sout := S.filter fun U => p ∉ U
    have hSout_card : Sout.card = q ^ (2 * k) := by
      have hpart := card_filter_add_not_h S (fun U => p ∈ U)
      change m p + Sout.card = M at hpart; omega
    let Ep : Finset V := Finset.univ.filter fun y => hyperbolicQ K b y = 0 ∧ hyperbolicPolar K b p y ≠ 0
    have hEp_card : Ep.card = q ^ (2 * k) * ((q - 1) * q ^ (2 * k)) := by
      rw [hyperbolic_outside_perp_card_h (b := b) (by omega) p hp'.1 hp'.2]
      change (q - 1) * q ^ (2 * b - 2) = q ^ (2 * k) * ((q - 1) * q ^ (2 * k))
      rw [show 2 * b - 2 = 2 * k + 2 * k by omega, pow_add]; ring
    have hsum_Ep : ∑ y ∈ Ep, m y = Ep.card := by
      have hm_out : ∀ y ∈ Ep, m y = (Sout.filter fun U => y ∈ U).card := fun y hy => by
        have hy' := (Finset.mem_filter.mp hy).2
        show (S.filter fun U => y ∈ U).card = (Sout.filter fun U => y ∈ U).card
        congr 1; ext U; simp only [Sout, Finset.mem_filter]
        refine ⟨fun ⟨hUS, hyU⟩ => ⟨⟨hUS, fun hpU => hy'.2
          ((hyperbolic_const_sheet_totally_isotropic 0 U 0 (by simpa using hQ U hUS)).1 hpU y hyU)⟩, hyU⟩,
          fun ⟨⟨hUS, _⟩, hyU⟩ => ⟨hUS, hyU⟩⟩
      rw [Finset.sum_congr rfl hm_out, sum_mult_eq_h]
      have heach : ∀ U ∈ Sout, (Ep.filter fun y => y ∈ U).card = (q - 1) * q ^ (2 * k) := fun U hU => by
        have hU' := Finset.mem_filter.mp hU
        have hEq : Ep.filter (fun y => y ∈ U) =
            Finset.univ.filter (fun y : V => y ∈ U ∧ hyperbolicPolar K b p y ≠ 0) := by
          ext y; simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨hQ U hU'.1 y h3, h2⟩, h3⟩⟩
        rw [hEq, hyperbolic_sheet_outside_perp_card_h (b := b) (by omega) U (hdim U hU'.1) (hQ U hU'.1) p]
        simp only [hU'.2, ↓reduceIte]
        change (q - 1) * q ^ (b - 1) = (q - 1) * q ^ (2 * k)
        rw [show b - 1 = 2 * k by omega]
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
  let Wstar : Submodule K V := Submodule.span K (T : Set V)
  have hT_orth : ∀ p₁ ∈ T, ∀ p₂ ∈ T, hyperbolicPolar K b p₁ p₂ = 0 := fun p₁ h1 p₂ h2 => by
    by_contra hne
    have hQ2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
    have hm1 := hm_eq1_of_polar_ne p₁ h1 p₂ hQ2 hne
    have hmc := (Finset.mem_filter.mp h2).2; omega
  have hWstar_iso : ∀ u ∈ Wstar, ∀ v ∈ Wstar, hyperbolicPolar K b u v = 0 := by
    have hT_ker : ∀ p₁ ∈ T, Wstar ≤ LinearMap.ker (hyperbolicPolar K b p₁) := fun p₁ h1 =>
      Submodule.span_le.mpr fun p₂ h2 => hT_orth p₁ h1 p₂ h2
    intro u hu
    have hu_ker : Wstar ≤ LinearMap.ker (hyperbolicPolar K b u) :=
      Submodule.span_le.mpr fun p₁ h1 => by
        change hyperbolicPolar K b u p₁ = 0; rw [hyperbolicPolar_symm]; exact hT_ker p₁ h1 hu
    exact fun v hv => hu_ker hv
  have hWstar_Q : ∀ w ∈ Wstar, hyperbolicQ K b w = 0 := fun w hw => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro p hp; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    · simp [hyperbolicQ, dotProduct]
    · intro x y hx hy hQx hQy; rw [hyperbolicQ_add, hQx, hQy, hWstar_iso x hx y hy]; ring
    · intro a x _ hQx; rw [hyperbolicQ_smul, hQx, mul_zero]
  have hWstar_dim : finrank K Wstar = b := by
    have hleb : finrank K Wstar ≤ b :=
      (hyperbolic_const_sheet_totally_isotropic 0 Wstar 0 (fun w hw => by simpa using hWstar_Q w hw)).2
    have hsub : T ⊆ (Finset.univ.filter fun p : V => p ∈ Wstar).erase 0 := fun p hp =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span hp⟩⟩
    have hcard_le : q ^ (2 * k) ≤ q ^ finrank K Wstar - 1 := calc
      q ^ (2 * k) ≤ T.card := hT_ge
      _ ≤ ((Finset.univ.filter fun p : V => p ∈ Wstar).erase 0).card := Finset.card_le_card hsub
      _ = q ^ finrank K Wstar - 1 := card_sub_nz_h Wstar
    have hlt : q ^ (2 * k) < q ^ finrank K Wstar := by omega
    have h2klt : 2 * k < finrank K Wstar := (Nat.pow_lt_pow_iff_right (by omega : 1 < q)).mp hlt
    omega
  have hWstar_perp : hypPerp Wstar = Wstar := by
    have hsum := finrank_add_finrank_hypPerp Wstar
    exact (Submodule.eq_of_le_of_finrank_eq hWstar_iso (by rw [hWstar_dim] at hsum ⊢; omega)).symm
  have hm_out_Wstar : ∀ z ∈ Fnz, z ∉ Wstar → m z = 1 := fun z hz hznot => by
    have hnot_perp : z ∉ hypPerp Wstar := by rwa [hWstar_perp]
    have hnot_le : ¬ (Wstar ≤ LinearMap.ker (hyperbolicPolar K b z)) := fun hle =>
      hnot_perp fun w hw => LinearMap.mem_ker.mp (hle hw)
    have hex : ∃ p ∈ T, hyperbolicPolar K b p z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hnot_le (Submodule.span_le.mpr fun p hp => by
        change hyperbolicPolar K b z p = 0; rw [hyperbolicPolar_symm]; exact hall p hp)
    obtain ⟨p, hpT, hpol⟩ := hex
    exact hm_eq1_of_polar_ne p hpT z (Finset.mem_filter.mp hz).2.1 hpol
  let Wnz : Finset V := (Finset.univ.filter fun p : V => p ∈ Wstar).erase 0
  have hWnz_card : Wnz.card = q ^ b - 1 := by rw [card_sub_nz_h Wstar, hWstar_dim]
  have hWnz_sub : Wnz ⊆ Fnz := fun p hp => by
    have ⟨hp0, hpW⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWstar_Q p (Finset.mem_filter.mp hpW).2, hp0⟩
  have hm_in_Wnz : ∀ p ∈ Wnz, m p = c := by
    have hsum_Wnz : ∑ p ∈ Wnz, (m p - 1) = (c - 1) * (q ^ b - 1) := by
      rw [← hsum_ex, ← Finset.sum_subset hWnz_sub]
      intro p hpF hpnot
      have hpnotW : p ∉ Wstar := fun hpW => hpnot (Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hpF).2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpW⟩⟩)
      rw [hm_out_Wstar p hpF hpnotW]; rfl
    have hdiff_zero : ∑ p ∈ Wnz, ((c - 1) - (m p - 1)) = 0 := by
      have hadd : ∑ p ∈ Wnz, ((c - 1) - (m p - 1)) + ∑ p ∈ Wnz, (m p - 1) = ∑ _p ∈ Wnz, (c - 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (by have := (hm_bounds p (hWnz_sub hp)).2; omega)
      rw [hsum_Wnz, Finset.sum_const, smul_eq_mul, hWnz_card, mul_comm (q ^ b - 1)] at hadd
      exact Nat.add_right_cancel (hadd.trans (zero_add _).symm)
    intro p hp
    have h0 := (Finset.sum_eq_zero_iff.mp hdiff_zero) p hp
    have ⟨h1, h2⟩ := hm_bounds p (hWnz_sub hp); omega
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

/-- **Universal All-Odd-`b` (`k ≥ 2`), All-`𝔽_q` `W*` 4-Case Parity Elimination (Linear Covers):**
If a deduplicated cover `S` of `(2k+1)`-dim totally singular subspaces of `Q_{2k+1}⁻¹(0)` over `𝔽_q`
(`M = |S| = q^{2k} + c`, `c ≥ 2`) satisfies the concentration trigger AND the 3 parity-cap inequalities
against `B_r = geomSum(q, r)·(c - 1) + 1`, then `False`! -/
theorem hyperbolic_odd_fq_wstar_universal_ineq {K : Type*} [Field K] [Fintype K] {k : ℕ} (hk : 2 ≤ k)
    (S : Finset (Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K))))
    (hdim : ∀ U ∈ S, finrank K U = 2 * k + 1)
    (hQ : ∀ U ∈ S, ∀ w ∈ U, hyperbolicQ K (2 * k + 1) w = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) p = 0 → ∃ U ∈ S, p ∈ U)
    (hc2 : 2 ≤ S.card - Fintype.card K ^ (2 * k))
    (htrig : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      2 * ((c - 1) ^ 2 * (q ^ (2 * k + 1) - 1) + (c - 1) * (q ^ (2 * k) - 1)) < M * (M - 2) * (q - 1))
    (hsumB : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      (geomSum q k * (c - 1) + 1) + (geomSum q (k - 1) * (c - 1) + 1) < M)
    (hcase1 : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      let Bk1 := geomSum q (k - 1) * (c - 1) + 1
      c * (q ^ (2 * k + 1) - 1) < (M - Bk1) * (q ^ (k + 2) - 1))
    (hcase3 : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      let Bk := geomSum q k * (c - 1) + 1
      c * (q ^ (2 * k + 1) - 1) < (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1))
    (hcase4 : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      let Bk2 := geomSum q (k - 2) * (c - 1) + 1
      c * (q ^ (2 * k + 1) - 1) < (M - Bk2) * (q ^ (k + 1) - 1)) :
    False := by
  classical
  let b := 2 * k + 1
  let V := (Fin b → K) × (Fin b → K)
  let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨Wstar, hWstar_dim, hWstar_Q, hm_Wnz, hinter_W⟩ :=
    fq_odd_extract_wstar hk S hdim hQ hcov hc2 htrig
  let Wnz : Finset V := (Finset.univ.filter fun p : V => p ∈ Wstar).erase 0
  have hWnz_card : Wnz.card = q ^ b - 1 := by rw [card_sub_nz_h Wstar, hWstar_dim]
  -- Exact incidence sum on `W* \ {0}`: `∑_{U ∈ S} (q^{dim(U ⊓ W*)} - 1) = c * (q^b - 1)`.
  have hinc_eq : ∑ U ∈ S, (q ^ finrank K ↥(U ⊓ Wstar) - 1) = c * (q ^ b - 1) := by
    have hlhs : ∑ p ∈ Wnz, (S.filter fun U => p ∈ U).card = ∑ U ∈ S, (q ^ finrank K ↥(U ⊓ Wstar) - 1) := by
      rw [sum_mult_eq_h]
      refine Finset.sum_congr rfl fun U _ => ?_
      have hEq : Wnz.filter (fun p => p ∈ U) =
          (Finset.univ.filter fun p : V => p ∈ (U ⊓ Wstar : Submodule K V)).erase 0 := by
        ext p; simp only [Wnz, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, Submodule.mem_inf]
        tauto
      rw [hEq, card_sub_nz_h (U ⊓ Wstar)]
    rw [← hlhs, Finset.sum_congr rfl hm_Wnz, Finset.sum_const, smul_eq_mul, hWnz_card, mul_comm]
  -- Parity partition of `S` by `dim(U ⊓ W*) % 2`: `Fk` (`≡ k mod 2`) and `Fk1` (`≡ k + 1 mod 2`).
  let Fk := S.filter fun U => finrank K ↥(U ⊓ Wstar) % 2 = k % 2
  let Fk1 := S.filter fun U => ¬ (finrank K ↥(U ⊓ Wstar) % 2 = k % 2)
  have hpart : Fk.card + Fk1.card = M := card_filter_add_not_h S _
  -- Universal family cap: if `F ⊆ S` has constant `dim(· ⊓ W*) % 2`, then any `U ∈ F` with `dim(U ⊓ W*) ≤ r`
  -- forces `F.card ≤ geomSum q r * (c - 1) + 1`!
  have hfam_cap : ∀ (F : Finset (Submodule K V)), F ⊆ S →
      (∀ U₁ ∈ F, ∀ U₂ ∈ F, finrank K ↥(U₁ ⊓ Wstar) % 2 = finrank K ↥(U₂ ⊓ Wstar) % 2) →
      ∀ (r : ℕ), geomSum q r * (c - 1) + 1 < F.card →
      ∀ U ∈ F, r < finrank K ↥(U ⊓ Wstar) := fun F hFS hpar r hbig U hUF => by
    by_contra hle; push Not at hle
    let UWnz : Finset V := (Finset.univ.filter fun p : V => p ∈ (U ⊓ Wstar : Submodule K V)).erase 0
    have hUWnz_card : UWnz.card = q ^ finrank K ↥(U ⊓ Wstar) - 1 := card_sub_nz_h (U ⊓ Wstar)
    have hUWnz_sub : UWnz ⊆ Wnz := fun p hp => by
      have ⟨hp0, hpUW⟩ := Finset.mem_erase.mp hp
      exact Finset.mem_erase.mpr ⟨hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpUW).2.2⟩⟩
    have hlb : (F.card - 1) * (q - 1) ≤ ∑ V' ∈ F.erase U, (UWnz.filter fun p => p ∈ V').card := by
      have heach : ∀ V' ∈ F.erase U, q - 1 ≤ (UWnz.filter fun p => p ∈ V').card := fun V' hV' => by
        have ⟨hne, hV'F⟩ := Finset.mem_erase.mp hV'
        have hparU := hyperbolic_max_ts_inter_parity U Wstar (hdim U (hFS hUF)) hWstar_dim (hQ U (hFS hUF)) hWstar_Q
        have hparV := hyperbolic_max_ts_inter_parity V' Wstar (hdim V' (hFS hV'F)) hWstar_dim (hQ V' (hFS hV'F)) hWstar_Q
        have hparUV := hyperbolic_max_ts_inter_parity U V' (hdim U (hFS hUF)) (hdim V' (hFS hV'F)) (hQ U (hFS hUF)) (hQ V' (hFS hV'F))
        have hsame_par := hpar U hUF V' hV'F
        have hdim_ge1 : 1 ≤ finrank K ↥(U ⊓ V') :=
          mod2_odd_of_same_parity_h (b := 2 * k + 1) (by omega) hparU hparV hparUV hsame_par
        have hsub : (Finset.univ.filter fun p : V => p ∈ (U ⊓ V' : Submodule K V)).erase 0 ⊆
            UWnz.filter (fun p => p ∈ V') := fun p hp => by
          have ⟨hp0, hpUV⟩ := Finset.mem_erase.mp hp
          have ⟨hpU, hpV'⟩ : p ∈ U ∧ p ∈ V' := (Finset.mem_filter.mp hpUV).2
          have hpW : p ∈ Wstar := hinter_W U (hFS hUF) V' (hFS hV'F) hne.symm ⟨hpU, hpV'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpU, hpW⟩⟩, hpV'⟩
        have h1 : q - 1 ≤ ((Finset.univ.filter fun p : V => p ∈ (U ⊓ V' : Submodule K V)).erase 0).card := by
          rw [card_sub_nz_h (U ⊓ V')]
          have hqle : q ^ 1 ≤ q ^ finrank K ↥(U ⊓ V') := Nat.pow_le_pow_right hq_pos hdim_ge1
          rw [pow_one] at hqle; change q - 1 ≤ q ^ finrank K ↥(U ⊓ V') - 1; omega
        exact h1.trans (Finset.card_le_card hsub)
      calc (F.card - 1) * (q - 1) = (F.erase U).card * (q - 1) := by rw [Finset.card_erase_of_mem hUF]
        _ = ∑ _V' ∈ F.erase U, (q - 1) := by simp
        _ ≤ ∑ V' ∈ F.erase U, (UWnz.filter fun p => p ∈ V').card := Finset.sum_le_sum heach
    have hub : ∑ V' ∈ F.erase U, (UWnz.filter fun p => p ∈ V').card ≤ (q ^ r - 1) * (c - 1) := by
      rw [← sum_mult_eq_h]
      have hpt : ∀ p ∈ UWnz, ((F.erase U).filter fun V' => p ∈ V').card ≤ c - 1 := fun p hp => by
        have hsub : (F.erase U).filter (fun V' => p ∈ V') ⊆ (S.filter fun V' => p ∈ V').erase U := fun V' hV' => by
          have ⟨hV'e, hpV'⟩ := Finset.mem_filter.mp hV'
          have ⟨hne, hV'F⟩ := Finset.mem_erase.mp hV'e
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hFS hV'F, hpV'⟩⟩
        have hpU : U ∈ S.filter (fun V' => p ∈ V') :=
          Finset.mem_filter.mpr ⟨hFS hUF, (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.1⟩
        calc ((F.erase U).filter fun V' => p ∈ V').card
            ≤ ((S.filter fun V' => p ∈ V').erase U).card := Finset.card_le_card hsub
          _ = (S.filter fun V' => p ∈ V').card - 1 := Finset.card_erase_of_mem hpU
          _ = c - 1 := by rw [hm_Wnz p (hUWnz_sub hp)]
      have hcard_le : UWnz.card ≤ q ^ r - 1 := by
        rw [hUWnz_card]; exact Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos hle) 1
      calc ∑ p ∈ UWnz, ((F.erase U).filter fun V' => p ∈ V').card
          ≤ ∑ _p ∈ UWnz, (c - 1) := Finset.sum_le_sum hpt
        _ = UWnz.card * (c - 1) := by simp
        _ ≤ (q ^ r - 1) * (c - 1) := Nat.mul_le_mul_right _ hcard_le
    have hmul : (q - 1) * (F.card - 1) ≤ (q - 1) * (geomSum q r * (c - 1)) := by
      have h1 : (q - 1) * (F.card - 1) ≤ (q ^ r - 1) * (c - 1) := by rw [mul_comm]; exact hlb.trans hub
      rw [← geomSum_mul_sub_one q r (by omega), mul_assoc] at h1; exact h1
    have hdiv := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < q - 1)
    omega
  have hFk_par : ∀ U₁ ∈ Fk, ∀ U₂ ∈ Fk, finrank K ↥(U₁ ⊓ Wstar) % 2 = finrank K ↥(U₂ ⊓ Wstar) % 2 :=
    fun U₁ h1 U₂ h2 => (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
  have hFk1_par : ∀ U₁ ∈ Fk1, ∀ U₂ ∈ Fk1, finrank K ↥(U₁ ⊓ Wstar) % 2 = finrank K ↥(U₂ ⊓ Wstar) % 2 :=
    fun U₁ h1 U₂ h2 => by
      have h1ne := (Finset.mem_filter.mp h1).2; have h2ne := (Finset.mem_filter.mp h2).2; omega
  let Bk2 := geomSum q (k - 2) * (c - 1) + 1
  let Bk1 := geomSum q (k - 1) * (c - 1) + 1
  let Bk := geomSum q k * (c - 1) + 1
  have hsumB' : Bk + Bk1 < M := hsumB
  have hcase1' : c * (q ^ b - 1) < (M - Bk1) * (q ^ (k + 2) - 1) := hcase1
  have hcase3' : c * (q ^ b - 1) < (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1) := hcase3
  have hcase4' : c * (q ^ b - 1) < (M - Bk2) * (q ^ (k + 1) - 1) := hcase4
  have hinc_split : ∑ U ∈ Fk, (q ^ finrank K ↥(U ⊓ Wstar) - 1) +
      ∑ U ∈ Fk1, (q ^ finrank K ↥(U ⊓ Wstar) - 1) = c * (q ^ b - 1) := by
    rw [← hinc_eq, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext U; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  -- 4-case arithmetic contradiction!
  by_cases h1 : Fk1.card ≤ Bk1
  · -- Case 1: `Fk1.card ≤ Bk1` ⇒ `Fk.card ≥ M - Bk1 > Bk` ⇒ all `Fk` have `dim ≥ k + 2`!
    have hFk_big : Bk < Fk.card := by omega
    have hdim_k2 : ∀ U ∈ Fk, k + 2 ≤ finrank K ↥(U ⊓ Wstar) := fun U hU => by
      have hgt : k < finrank K ↥(U ⊓ Wstar) := hfam_cap Fk (Finset.filter_subset _ _) hFk_par k hFk_big U hU
      have hpar : finrank K ↥(U ⊓ Wstar) % 2 = k % 2 := (Finset.mem_filter.mp hU).2
      omega
    have hlb : (M - Bk1) * (q ^ (k + 2) - 1) ≤ c * (q ^ b - 1) := calc
      (M - Bk1) * (q ^ (k + 2) - 1) ≤ Fk.card * (q ^ (k + 2) - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _U ∈ Fk, (q ^ (k + 2) - 1) := by simp
      _ ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(U ⊓ Wstar) - 1) :=
          Finset.sum_le_sum fun U hU => Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (hdim_k2 U hU)) 1
      _ ≤ c * (q ^ b - 1) := by omega
    exact absurd hlb (not_le_of_gt hcase1')
  · -- Now `Bk1 < Fk1.card`, so every `U ∈ Fk1` has `dim(U ⊓ W*) ≥ k + 1`!
    push Not at h1
    have hdim_k1 : ∀ U ∈ Fk1, k + 1 ≤ finrank K ↥(U ⊓ Wstar) := fun U hU => by
      have hgt : k - 1 < finrank K ↥(U ⊓ Wstar) := hfam_cap Fk1 (Finset.filter_subset _ _) hFk1_par (k - 1) h1 U hU
      have hpar : finrank K ↥(U ⊓ Wstar) % 2 ≠ k % 2 := (Finset.mem_filter.mp hU).2
      omega
    have hFk1_sum : Fk1.card * (q ^ (k + 1) - 1) ≤ ∑ U ∈ Fk1, (q ^ finrank K ↥(U ⊓ Wstar) - 1) := calc
      Fk1.card * (q ^ (k + 1) - 1) = ∑ _U ∈ Fk1, (q ^ (k + 1) - 1) := by simp
      _ ≤ ∑ U ∈ Fk1, (q ^ finrank K ↥(U ⊓ Wstar) - 1) :=
          Finset.sum_le_sum fun U hU => Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (hdim_k1 U hU)) 1
    by_cases h2 : Bk < Fk.card
    · -- Case 2: `Bk < Fk.card` ⇒ all `Fk` have `dim ≥ k + 2 ≥ k + 1`!
      have hdim_k2 : ∀ U ∈ Fk, k + 1 ≤ finrank K ↥(U ⊓ Wstar) := fun U hU => by
        have hgt : k < finrank K ↥(U ⊓ Wstar) := hfam_cap Fk (Finset.filter_subset _ _) hFk_par k h2 U hU
        omega
      have hFk_sum : Fk.card * (q ^ (k + 1) - 1) ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(U ⊓ Wstar) - 1) := calc
        Fk.card * (q ^ (k + 1) - 1) = ∑ _U ∈ Fk, (q ^ (k + 1) - 1) := by simp
        _ ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(U ⊓ Wstar) - 1) :=
            Finset.sum_le_sum fun U hU => Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (hdim_k2 U hU)) 1
      have hM_le : M * (q ^ (k + 1) - 1) ≤ c * (q ^ b - 1) := by
        rw [← hpart, add_mul]; omega
      have hcase2 : (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1) ≤ M * (q ^ (k + 1) - 1) := by
        have hmono : q ^ k - 1 ≤ q ^ (k + 1) - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (by omega)) 1
        have hBk_le : Bk ≤ M := by omega
        calc (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1)
            ≤ (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ (k + 1) - 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hmono) _
          _ = ((M - Bk) + Bk) * (q ^ (k + 1) - 1) := (add_mul ..).symm
          _ = M * (q ^ (k + 1) - 1) := by rw [Nat.sub_add_cancel hBk_le]
      exact absurd (hcase2.trans hM_le) (not_le_of_gt hcase3')
    · push Not at h2
      by_cases h3 : Bk2 < Fk.card
      · -- Case 3: `Bk2 < Fk.card ≤ Bk` ⇒ all `Fk` have `dim ≥ k`!
        have hdim_k : ∀ U ∈ Fk, k ≤ finrank K ↥(U ⊓ Wstar) := fun U hU => by
          have hgt : k - 2 < finrank K ↥(U ⊓ Wstar) := hfam_cap Fk (Finset.filter_subset _ _) hFk_par (k - 2) h3 U hU
          have hpar : finrank K ↥(U ⊓ Wstar) % 2 = k % 2 := (Finset.mem_filter.mp hU).2
          omega
        have hFk_sum : Fk.card * (q ^ k - 1) ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(U ⊓ Wstar) - 1) := calc
          Fk.card * (q ^ k - 1) = ∑ _U ∈ Fk, (q ^ k - 1) := by simp
          _ ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(U ⊓ Wstar) - 1) :=
              Finset.sum_le_sum fun U hU => Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (hdim_k U hU)) 1
        have hmono : q ^ k - 1 ≤ q ^ (k + 1) - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (by omega)) 1
        have hBk_le : Bk ≤ M := by omega
        have hshift : (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1) ≤
            Fk1.card * (q ^ (k + 1) - 1) + Fk.card * (q ^ k - 1) := by
          have hFk1_eq : Fk1.card = (M - Bk) + (Bk - Fk.card) := by omega
          have hBk_eq : Bk = Fk.card + (Bk - Fk.card) := by omega
          have hA : Fk1.card * (q ^ (k + 1) - 1) = (M - Bk) * (q ^ (k + 1) - 1) + (Bk - Fk.card) * (q ^ (k + 1) - 1) := by
            rw [hFk1_eq, add_mul]
          have hB : Bk * (q ^ k - 1) = Fk.card * (q ^ k - 1) + (Bk - Fk.card) * (q ^ k - 1) := by
            conv_lhs => rw [hBk_eq, add_mul]
          have hdiff := Nat.mul_le_mul_left (Bk - Fk.card) hmono
          omega
        have htot : Fk1.card * (q ^ (k + 1) - 1) + Fk.card * (q ^ k - 1) ≤ c * (q ^ b - 1) := by omega
        exact absurd (hshift.trans htot) (not_le_of_gt hcase3')
      · -- Case 4: `Fk.card ≤ Bk2` ⇒ `Fk1.card ≥ M - Bk2`!
        push Not at h3
        have hlb : (M - Bk2) * (q ^ (k + 1) - 1) ≤ c * (q ^ b - 1) := calc
          (M - Bk2) * (q ^ (k + 1) - 1) ≤ Fk1.card * (q ^ (k + 1) - 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ ∑ U ∈ Fk1, (q ^ finrank K ↥(U ⊓ Wstar) - 1) := hFk1_sum
          _ ≤ c * (q ^ b - 1) := by omega
        exact absurd hlb (not_le_of_gt hcase4')

/-- **Universal All-Odd-`b` (`k ≥ 2`), All-`𝔽_q` (`q ≥ 3`) All-Affine `W*` 4-Case Elimination:**
lifts any affine cover `(I, z, W)` of `Q_{2k+1}⁻¹(0)` over `𝔽_q` (`q ≥ 3`) to a deduplicated maximal
linear cover `S` (`|S| ≤ |I|`) and applies `hyperbolic_odd_fq_wstar_universal_ineq`! -/
theorem hyperbolic_odd_fq_affine_wstar_universal_ineq {K : Type*} [Field K] [Fintype K]
    (hK3 : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1) {k : ℕ} (hk : 2 ≤ k)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K))
    (W : ι → Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α))
    (hcert : ∀ M : ℕ, M ≤ I.card →
      let q := Fintype.card K
      q ^ (2 * k) + 1 ≤ M →
      M * (M - 2) * (q - 1) ≤ 2 * (M - q ^ (2 * k)) * (M - q ^ (2 * k) - 1) * (q ^ (2 * k + 1) - 1) →
      let c := M - q ^ (2 * k)
      2 ≤ c ∧
      2 * ((c - 1) ^ 2 * (q ^ (2 * k + 1) - 1) + (c - 1) * (q ^ (2 * k) - 1)) < M * (M - 2) * (q - 1) ∧
      (geomSum q k * (c - 1) + 1) + (geomSum q (k - 1) * (c - 1) + 1) < M ∧
      c * (q ^ (2 * k + 1) - 1) < (M - (geomSum q (k - 1) * (c - 1) + 1)) * (q ^ (k + 2) - 1) ∧
      c * (q ^ (2 * k + 1) - 1) < (M - (geomSum q k * (c - 1) + 1)) * (q ^ (k + 1) - 1) +
        (geomSum q k * (c - 1) + 1) * (q ^ k - 1) ∧
      c * (q ^ (2 * k + 1) - 1) < (M - (geomSum q (k - 2) * (c - 1) + 1)) * (q ^ (k + 1) - 1)) :
    False := by
  classical
  have hlift : ∀ α : ι, ∃ W' : Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)),
      α ∈ I → finrank K W' = 2 * k + 1 ∧ (∀ p ∈ affineSheetSet (z α) (W α), p ∈ W') ∧
        ∀ w ∈ W', hyperbolicQ K (2 * k + 1) w = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W1, _, hsub1, hQ1⟩ := hyperbolic_affine_sheet_lifts_to_linear hK3 (z α) (W α) (hin α hα)
      obtain ⟨W2, hd2, hle2, hQ2⟩ := hyperbolic_linear_extends_to_max_h W1 hQ1
      exact ⟨W2, fun _ => ⟨hd2, fun p hp => hle2 (hsub1 p hp), hQ2⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hlift
  let S := I.image W'
  have hS_le : S.card ≤ I.card := Finset.card_image_le
  have hS_dim : ∀ U ∈ S, finrank K U = 2 * k + 1 := fun U hU => by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hU; exact (hW' α hα).1
  have hS_Q : ∀ U ∈ S, ∀ w ∈ U, hyperbolicQ K (2 * k + 1) w = 0 := fun U hU => by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hU; exact (hW' α hα).2.2
  have hS_cov : ∀ p : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) p = 0 → ∃ U ∈ S, p ∈ U := fun p hp => by
    obtain ⟨α, hα, hpA⟩ := hcov p hp
    exact ⟨W' α, Finset.mem_image_of_mem W' hα, (hW' α hα).2.1 p hpA⟩
  have ⟨hM_lo, hM_t31⟩ := hyperbolic_odd_fq_linear_cover_ineq (by omega : 1 ≤ k) S id hS_Q hS_cov
  obtain ⟨hc2, htrig, hsumB, h1, h3, h4⟩ := hcert S.card hS_le hM_lo hM_t31
  exact hyperbolic_odd_fq_wstar_universal_ineq hk S hS_dim hS_Q hS_cov hc2 htrig hsumB h1 h3 h4

private lemma f2_odd_wstar_arith_cert (t x : ℕ) (ht2 : 2 ≤ t) (hx1 : 1 ≤ x) (hxt : x ≤ t) :
    let M := 4 * t ^ 2 + x + 1
    let c := x + 1
    2 * (x ^ 2 * (8 * t ^ 2 - 1) + x * (4 * t ^ 2 - 1)) < M * (M - 2) * 1 ∧
    ((2 * t - 1) * x + 1) + ((t - 1) * x + 1) < M ∧
    c * (8 * t ^ 2 - 1) < (M - ((t - 1) * x + 1)) * (8 * t - 1) ∧
    c * (8 * t ^ 2 - 1) < (M - ((2 * t - 1) * x + 1)) * (4 * t - 1) + ((2 * t - 1) * x + 1) * (2 * t - 1) ∧
    ∀ Bk2 : ℕ, 2 * Bk2 = (t - 2) * x + 2 → c * (8 * t ^ 2 - 1) < (M - Bk2) * (4 * t - 1) := by
  dsimp only
  have htZ : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht2
  have hxZ : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx1
  have htxZ : (x : ℤ) ≤ (t : ℤ) := by exact_mod_cast hxt
  have h8t2 : 1 ≤ 8 * t ^ 2 := by nlinarith
  have h4t2 : 1 ≤ 4 * t ^ 2 := by nlinarith
  have hM2 : 2 ≤ 4 * t ^ 2 + x + 1 := by nlinarith
  have h8t : 1 ≤ 8 * t := by omega
  have h4t : 1 ≤ 4 * t := by omega
  have h2t : 1 ≤ 2 * t := by omega
  have ht1 : 1 ≤ t := by omega
  have hle_t1 : (t - 1) * x + 1 ≤ 4 * t ^ 2 + x + 1 := by
    have : (t - 1) * x ≤ t * t := Nat.mul_le_mul (by omega) hxt; nlinarith
  have hle_2t1 : (2 * t - 1) * x + 1 ≤ 4 * t ^ 2 + x + 1 := by
    have : (2 * t - 1) * x ≤ (2 * t) * t := Nat.mul_le_mul (by omega) hxt; nlinarith
  refine ⟨?_, ?_, ?_, ?_, fun Bk2 hBk2_mul => ?_⟩
  · zify [h8t2, h4t2, hM2]
    have hdiff : (4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) * (4 * (t : ℤ) ^ 2 + (x : ℤ) + 1 - 2) * 1 -
        2 * ((x : ℤ) ^ 2 * (8 * (t : ℤ) ^ 2 - 1) + (x : ℤ) * (4 * (t : ℤ) ^ 2 - 1)) =
        16 * (t : ℤ) ^ 2 * ((t : ℤ) - (x : ℤ)) * ((t : ℤ) + (x : ℤ)) + 3 * (x : ℤ) ^ 2 + 2 * (x : ℤ) - 1 := by ring
    have hnonneg : 0 ≤ 16 * (t : ℤ) ^ 2 * ((t : ℤ) - (x : ℤ)) * ((t : ℤ) + (x : ℤ)) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    nlinarith
  · zify [h2t, ht1]; nlinarith
  · zify [h8t2, h8t, ht1, hle_t1]
    have hdiff : ((4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) - (((t : ℤ) - 1) * (x : ℤ) + 1)) * (8 * (t : ℤ) - 1) -
        ((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1) =
        (16 * (t : ℤ) ^ 2 - 17 * (t : ℤ) + 1) * ((t : ℤ) - (x : ℤ)) +
        (16 * (t : ℤ) ^ 3 + 5 * (t : ℤ) ^ 2 - (t : ℤ) + 1) := by ring
    have hpos1 : 0 ≤ (16 * (t : ℤ) ^ 2 - 17 * (t : ℤ) + 1) * ((t : ℤ) - (x : ℤ)) :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  · zify [h8t2, h4t, h2t, hle_2t1]
    have hdiff : ((4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) - ((2 * (t : ℤ) - 1) * (x : ℤ) + 1)) * (4 * (t : ℤ) - 1) +
        ((2 * (t : ℤ) - 1) * (x : ℤ) + 1) * (2 * (t : ℤ) - 1) - ((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1) =
        (12 * (t : ℤ) ^ 2 - 6 * (t : ℤ)) * ((t : ℤ) - (x : ℤ)) + 2 * (t : ℤ) * (2 * (t : ℤ) - 1) * ((t : ℤ) - 1) := by ring
    have hpos1 : 0 ≤ (12 * (t : ℤ) ^ 2 - 6 * (t : ℤ)) * ((t : ℤ) - (x : ℤ)) :=
      mul_nonneg (by nlinarith) (by linarith)
    have hpos2 : 0 < 2 * (t : ℤ) * (2 * (t : ℤ) - 1) * ((t : ℤ) - 1) := by nlinarith
    linarith
  · have hBk2_le : Bk2 ≤ 4 * t ^ 2 + x + 1 := by
      have : (t - 2) * x ≤ t * t := Nat.mul_le_mul (by omega) hxt; nlinarith
    suffices h2 : 2 * ((x + 1) * (8 * t ^ 2 - 1)) < 2 * ((4 * t ^ 2 + x + 1 - Bk2) * (4 * t - 1)) by omega
    have hBk2Z : (2 : ℤ) * (Bk2 : ℤ) = ((t : ℤ) - 2) * (x : ℤ) + 2 := by
      have h : ((2 * Bk2 : ℕ) : ℤ) = (((t - 2) * x + 2 : ℕ) : ℤ) := by exact_mod_cast hBk2_mul
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht2] at h; push_cast at h; exact h
    zify [h8t2, h4t, hBk2_le]
    have hdiff : 2 * ((4 * (t : ℤ) ^ 2 + (x : ℤ) + 1 - (Bk2 : ℤ)) * (4 * (t : ℤ) - 1)) -
        2 * (((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1)) =
        (20 * (t : ℤ) ^ 2 - 17 * (t : ℤ) + 2) * ((t : ℤ) - (x : ℤ)) +
        (12 * (t : ℤ) ^ 3 - 7 * (t : ℤ) ^ 2 - 2 * (t : ℤ) + 2) := by
      calc 2 * ((4 * (t : ℤ) ^ 2 + (x : ℤ) + 1 - (Bk2 : ℤ)) * (4 * (t : ℤ) - 1)) -
            2 * (((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1))
          = (2 * (4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) - 2 * (Bk2 : ℤ)) * (4 * (t : ℤ) - 1) -
            2 * (((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1)) := by ring
        _ = (2 * (4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) - (((t : ℤ) - 2) * (x : ℤ) + 2)) * (4 * (t : ℤ) - 1) -
            2 * (((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1)) := by rw [hBk2Z]
        _ = _ := by ring
    have hpos1 : 0 ≤ (20 * (t : ℤ) ^ 2 - 17 * (t : ℤ) + 2) * ((t : ℤ) - (x : ℤ)) :=
      mul_nonneg (by nlinarith) (by linarith)
    have hpos2 : 0 < 12 * (t : ℤ) ^ 3 - 7 * (t : ℤ) ^ 2 - 2 * (t : ℤ) + 2 := by nlinarith
    linarith

/-- **Track 41 Front B Flagship (All-`k ≥ 2` `𝔽₂` Linear Cover Upgrade):**
For EVERY `k ≥ 2`, every linear cover of `Q_{2k+1}⁻¹(0)` over `𝔽₂` has size at least
`2^{2k} + 2^{k-1} + 2` (strictly improving Track 31's `2^{2k} + 2^{k-1} + 1` for EVERY `k ≥ 2`,
matching exact `20` at `k = 2` and lifting `Q_7 ≥ 70`, `Q_9 ≥ 266`, `Q_11 ≥ 1042`)! -/
theorem ip_f2_odd_linear_cover_ge_2pow2k_add_half_add_2 {k : ℕ} (hk : 2 ≤ k)
    {ι : Type*} (I : Finset ι)
    (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) w = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
      hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ W α) :
    2 ^ (2 * k) + 2 ^ (k - 1) + 2 ≤ I.card := by
  classical
  by_contra hlt; push Not at hlt
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)),
      α ∈ I → finrank (ZMod 2) W' = 2 * k + 1 ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) (2 * k + 1) w = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_linear_extends_to_max_h (W α) (hQ α hα); exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext
  let S := I.image W'
  have hS_le : S.card ≤ I.card := Finset.card_image_le
  have hS_dim : ∀ U ∈ S, finrank (ZMod 2) U = 2 * k + 1 := fun U hU => by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hU; exact (hW' α hα).1
  have hS_Q : ∀ U ∈ S, ∀ w ∈ U, hyperbolicQ (ZMod 2) (2 * k + 1) w = 0 := fun U hU => by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hU; exact (hW' α hα).2.2
  have hS_cov : ∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
      hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ U ∈ S, p ∈ U := fun p hp => by
    obtain ⟨α, hα, hpW⟩ := hcov p hp
    exact ⟨W' α, Finset.mem_image_of_mem W' hα, (hW' α hα).2.1 hpW⟩
  have ⟨hM_lo, hM_t31⟩ := hyperbolic_odd_fq_linear_cover_ineq (K := ZMod 2) (by omega : 1 ≤ k) S id hS_Q hS_cov
  rw [ZMod.card] at hM_lo hM_t31
  set M := S.card
  set t := 2 ^ (k - 1)
  have ht2 : 2 ≤ t := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega); simpa [t] using this
  have h2k_eq : 2 ^ k = 2 * t := by rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h2k1_eq : 2 ^ (k + 1) = 4 * t := by rw [pow_succ', h2k_eq]; ring
  have h2k2_eq : 2 ^ (k + 2) = 8 * t := by rw [pow_succ', h2k1_eq]; ring
  have h22k_eq : 2 ^ (2 * k) = 4 * t ^ 2 := by
    rw [show 2 * k = k + k by omega, pow_add, h2k_eq]; ring
  have h22k1_eq : 2 ^ (2 * k + 1) = 8 * t ^ 2 := by rw [pow_succ', h22k_eq]; ring
  have hgeom2 : ∀ r : ℕ, geomSum 2 r = 2 ^ r - 1 := fun r => by
    have h := geomSum_mul_sub_one 2 r (by omega); simpa using h
  have hc2 : 2 ≤ M - 2 ^ (2 * k) := by
    by_contra hle; push Not at hle
    have hM_eq : M = 2 ^ (2 * k) + 1 := by omega
    rw [hM_eq] at hM_t31
    have hz : (2 ^ (2 * k) + 1 - 2 ^ (2 * k) - 1) = 0 := by omega
    rw [hz, mul_zero, zero_mul] at hM_t31
    have h4 : 4 ≤ 2 ^ (2 * k) := by rw [h22k_eq]; nlinarith
    have hpos : 0 < (2 ^ (2 * k) + 1) * (2 ^ (2 * k) + 1 - 2) * (2 - 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  set c := M - 2 ^ (2 * k)
  set x := c - 1
  have hx1 : 1 ≤ x := by omega
  have hxt : x ≤ t := by omega
  have hM_eq : M = 4 * t ^ 2 + x + 1 := by omega
  have hc_eq : c = x + 1 := by omega
  have hBk2_mul : 2 * (geomSum 2 (k - 2) * x + 1) = (t - 2) * x + 2 := by
    rw [hgeom2 (k - 2)]
    have hpow : 2 * 2 ^ (k - 2) = t := by
      rw [← pow_succ', show (k - 2) + 1 = k - 1 by omega]
    have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ 2 (by omega)
    have hZ : ((2 * ((2 ^ (k - 2) - 1) * x + 1) : ℕ) : ℤ) = (((t - 2) * x + 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht2]
      have hpZ : (2 : ℤ) * (2 ^ (k - 2) : ℤ) = (t : ℤ) := by exact_mod_cast hpow
      push_cast; nlinarith
    exact_mod_cast hZ
  have ⟨htrig', hsumB', hcase1', hcase3', hcase4'⟩ := f2_odd_wstar_arith_cert t x ht2 hx1 hxt
  have hcase4'' := hcase4' (geomSum 2 (k - 2) * x + 1) hBk2_mul
  refine hyperbolic_odd_fq_wstar_universal_ineq hk S hS_dim hS_Q hS_cov ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ZMod.card]; exact hc2
  · dsimp only; rw [ZMod.card]
    change 2 * (x ^ 2 * (2 ^ (2 * k + 1) - 1) + x * (2 ^ (2 * k) - 1)) < M * (M - 2) * (2 - 1)
    rw [h22k1_eq, h22k_eq, hM_eq]; exact htrig'
  · dsimp only; rw [ZMod.card, hgeom2 k, hgeom2 (k - 1), h2k_eq]; change ((2 * t - 1) * x + 1) + ((t - 1) * x + 1) < M
    rw [hM_eq]; exact hsumB'
  · dsimp only; rw [ZMod.card, hgeom2 (k - 1), h22k1_eq, h2k2_eq]
    change c * (8 * t ^ 2 - 1) < (M - ((t - 1) * x + 1)) * (8 * t - 1)
    rw [hM_eq, hc_eq]; exact hcase1'
  · dsimp only; rw [ZMod.card, hgeom2 k, h22k1_eq, h2k1_eq, h2k_eq]
    change c * (8 * t ^ 2 - 1) < (M - ((2 * t - 1) * x + 1)) * (4 * t - 1) + ((2 * t - 1) * x + 1) * (2 * t - 1)
    rw [hM_eq, hc_eq]; exact hcase3'
  · dsimp only; rw [ZMod.card, h22k1_eq, h2k1_eq]
    change c * (8 * t ^ 2 - 1) < (M - (geomSum 2 (k - 2) * x + 1)) * (4 * t - 1)
    rw [hM_eq, hc_eq]; exact hcase4''

/-- Concrete `𝔽₂` linear cover upgrade at `Q_7⁻¹(0)`: `≥ 70` (up from Track 31's `69`). -/
theorem ip_f2_b7_linear_cover_ge_70 {ι : Type*} (I : Finset ι)
    (W : ι → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 7 w = 0)
    (hcov : ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2), hyperbolicQ (ZMod 2) 7 p = 0 → ∃ α ∈ I, p ∈ W α) :
    70 ≤ I.card :=
  ip_f2_odd_linear_cover_ge_2pow2k_add_half_add_2 (k := 3) (by omega) I W hQ hcov

/-- Concrete `𝔽₂` linear cover upgrade at `Q_9⁻¹(0)`: `≥ 266` (up from Track 31's `265`). -/
theorem ip_f2_b9_linear_cover_ge_266 {ι : Type*} (I : Finset ι)
    (W : ι → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)))
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 9 w = 0)
    (hcov : ∀ p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2), hyperbolicQ (ZMod 2) 9 p = 0 → ∃ α ∈ I, p ∈ W α) :
    266 ≤ I.card :=
  ip_f2_odd_linear_cover_ge_2pow2k_add_half_add_2 (k := 4) (by omega) I W hQ hcov

/-- Concrete `𝔽₂` linear cover upgrade at `Q_11⁻¹(0)`: `≥ 1042` (up from Track 31's `1041`). -/
theorem ip_f2_b11_linear_cover_ge_1042 {ι : Type*} (I : Finset ι)
    (W : ι → Submodule (ZMod 2) ((Fin 11 → ZMod 2) × (Fin 11 → ZMod 2)))
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 11 w = 0)
    (hcov : ∀ p : (Fin 11 → ZMod 2) × (Fin 11 → ZMod 2), hyperbolicQ (ZMod 2) 11 p = 0 → ∃ α ∈ I, p ∈ W α) :
    1042 ≤ I.card :=
  ip_f2_odd_linear_cover_ge_2pow2k_add_half_add_2 (k := 5) (by omega) I W hQ hcov

private lemma exists_ne_zero_ne_one_of_card_ge_3_h {K : Type*} [Field K] [Fintype K]
    (h3 : 3 ≤ Fintype.card K) : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 := by
  classical
  have hlt : ({(0 : K), (1 : K)} : Finset K).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]; exact (Finset.card_le_two).trans_lt (by omega)
  obtain ⟨lam, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨lam, hnot.1, hnot.2⟩

/-- Helper: concrete all-affine lower bound `target ≤ I.card` over `𝔽_q` (`q ≥ 3`) when Track 31 rules out
`< target - 1` and our `W*` 4-case theorem kills the exact boundary `M = target - 1`! -/
private lemma hyperbolic_odd_fq_concrete_upgrade {K : Type*} [Field K] [Fintype K] {k q0 target : ℕ}
    (hk : 2 ≤ k) (hq : Fintype.card K = q0) (hq3 : 3 ≤ q0)
    (ht31_kills : ∀ M : ℕ, q0 ^ (2 * k) + 1 ≤ M → M < target - 1 →
      ¬ (M * (M - 2) * (q0 - 1) ≤ 2 * (M - q0 ^ (2 * k)) * (M - q0 ^ (2 * k) - 1) * (q0 ^ (2 * k + 1) - 1)))
    (hwstar_kills : let M := target - 1; let c := M - q0 ^ (2 * k)
      2 ≤ c ∧
      2 * ((c - 1) ^ 2 * (q0 ^ (2 * k + 1) - 1) + (c - 1) * (q0 ^ (2 * k) - 1)) < M * (M - 2) * (q0 - 1) ∧
      (geomSum q0 k * (c - 1) + 1) + (geomSum q0 (k - 1) * (c - 1) + 1) < M ∧
      c * (q0 ^ (2 * k + 1) - 1) < (M - (geomSum q0 (k - 1) * (c - 1) + 1)) * (q0 ^ (k + 2) - 1) ∧
      c * (q0 ^ (2 * k + 1) - 1) < (M - (geomSum q0 k * (c - 1) + 1)) * (q0 ^ (k + 1) - 1) +
        (geomSum q0 k * (c - 1) + 1) * (q0 ^ k - 1) ∧
      c * (q0 ^ (2 * k + 1) - 1) < (M - (geomSum q0 (k - 2) * (c - 1) + 1)) * (q0 ^ (k + 1) - 1))
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K))
    (W : ι → Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    target ≤ I.card := by
  by_contra hlt; push Not at hlt
  have hK3 := exists_ne_zero_ne_one_of_card_ge_3_h (by omega : 3 ≤ Fintype.card K)
  refine hyperbolic_odd_fq_affine_wstar_universal_ineq hK3 hk I z W hin hcov ?_
  intro M hM_le; dsimp only; intro hM_lo hM_t31
  rw [hq] at hM_lo hM_t31 ⊢
  have hM_eq : M = target - 1 := by
    by_contra hne
    exact ht31_kills M hM_lo (by omega) hM_t31
  rw [hM_eq]; exact hwstar_kills

/-- **New All-Affine Upgrade over `𝔽₂₃` at `Q_5`:** `≥ 280209` (up from Track 31's `280208`). -/
theorem hyperbolic_b5_f23_cover_ge_280209 {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 23)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    280209 ≤ I.card :=
  hyperbolic_odd_fq_concrete_upgrade (k := 2) (q0 := 23) (target := 280209) (by omega) hK (by omega)
    (fun M hlo hlt h => by
      have hZ : (M : ℤ) * ((M : ℤ) - 2) * 22 ≤
          2 * ((M : ℤ) - 23 ^ 4) * ((M : ℤ) - 23 ^ 4 - 1) * (23 ^ 5 - 1) := by
        zify [show 2 ≤ M by omega, show 23 ^ 4 ≤ M by omega, show 1 ≤ M - 23 ^ 4 by omega] at h; exact h
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (M : ℤ) - (23 ^ 4 + 1) by omega)
        (show (0 : ℤ) ≤ 280207 - (M : ℤ) by omega)])
    (by unfold geomSum; norm_num)
    I z W hin hcov

/-- **New All-Affine Upgrade over `𝔽₅` at `Q_7`:** `≥ 15706` (up from Track 31's `15705`). -/
theorem hyperbolic_b7_f5_cover_ge_15706 {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 5)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 7 → K) × (Fin 7 → K))
    (W : ι → Submodule K ((Fin 7 → K) × (Fin 7 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 7 (z α + w) = 0)
    (hcov : ∀ p : (Fin 7 → K) × (Fin 7 → K), hyperbolicQ K 7 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    15706 ≤ I.card :=
  hyperbolic_odd_fq_concrete_upgrade (k := 3) (q0 := 5) (target := 15706) (by omega) hK (by omega)
    (fun M hlo hlt h => by
      have hZ : (M : ℤ) * ((M : ℤ) - 2) * 4 ≤
          2 * ((M : ℤ) - 5 ^ 6) * ((M : ℤ) - 5 ^ 6 - 1) * (5 ^ 7 - 1) := by
        zify [show 2 ≤ M by omega, show 5 ^ 6 ≤ M by omega, show 1 ≤ M - 5 ^ 6 by omega] at h; exact h
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (M : ℤ) - (5 ^ 6 + 1) by omega)
        (show (0 : ℤ) ≤ 15704 - (M : ℤ) by omega)])
    (by unfold geomSum; norm_num)
    I z W hin hcov

/-- **New All-Affine Upgrade over `𝔽₄` at `Q_9`:** `≥ 65695` (up from Track 31's `65694`;
plugs directly into non-vacuous `𝔽₄`-sound `Res(⊕)` `t`-block `Q_9` seam covers!). -/
theorem hyperbolic_b9_f4_cover_ge_65695 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 9 → F4) × (Fin 9 → F4))
    (W : ι → Submodule F4 ((Fin 9 → F4) × (Fin 9 → F4)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 9 (z α + w) = 0)
    (hcov : ∀ p : (Fin 9 → F4) × (Fin 9 → F4), hyperbolicQ F4 9 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    65695 ≤ I.card :=
  hyperbolic_odd_fq_concrete_upgrade (k := 4) (q0 := 4) (target := 65695) (by omega) F4.card_eq_four (by omega)
    (fun M hlo hlt h => by
      have hZ : (M : ℤ) * ((M : ℤ) - 2) * 3 ≤
          2 * ((M : ℤ) - 4 ^ 8) * ((M : ℤ) - 4 ^ 8 - 1) * (4 ^ 9 - 1) := by
        zify [show 2 ≤ M by omega, show 4 ^ 8 ≤ M by omega, show 1 ≤ M - 4 ^ 8 by omega] at h; exact h
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (M : ℤ) - (4 ^ 8 + 1) by omega)
        (show (0 : ℤ) ≤ 65693 - (M : ℤ) by omega)])
    (by unfold geomSum; norm_num)
    I z W hin hcov

/-- **New All-Affine Upgrade over `𝔽₄` at `Q_11`:** `≥ 1049205` (up from Track 31's `1049204`). -/
theorem hyperbolic_b11_f4_cover_ge_1049205 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 11 → F4) × (Fin 11 → F4))
    (W : ι → Submodule F4 ((Fin 11 → F4) × (Fin 11 → F4)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 11 (z α + w) = 0)
    (hcov : ∀ p : (Fin 11 → F4) × (Fin 11 → F4), hyperbolicQ F4 11 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    1049205 ≤ I.card :=
  hyperbolic_odd_fq_concrete_upgrade (k := 5) (q0 := 4) (target := 1049205) (by omega) F4.card_eq_four (by omega)
    (fun M hlo hlt h => by
      have hZ : (M : ℤ) * ((M : ℤ) - 2) * 3 ≤
          2 * ((M : ℤ) - 4 ^ 10) * ((M : ℤ) - 4 ^ 10 - 1) * (4 ^ 11 - 1) := by
        zify [show 2 ≤ M by omega, show 4 ^ 10 ≤ M by omega, show 1 ≤ M - 4 ^ 10 by omega] at h; exact h
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (M : ℤ) - (4 ^ 10 + 1) by omega)
        (show (0 : ℤ) ≤ 1049203 - (M : ℤ) by omega)])
    (by unfold geomSum; norm_num)
    I z W hin hcov

/-! ### 2.2 Universal `𝔽₂` All-Affine Symplectic Excess-Slice Identity, Saturated-Direction Isotropy, & `Q_5` `n = 19` Multiplicity Ceiling `≤ 17` -/

private lemma f2_ev_card_eq {b : ℕ} (hb : 1 ≤ b)
    (v : (Fin b → ZMod 2) × (Fin b → ZMod 2)) (hv0 : v ≠ 0) :
    (Finset.univ.filter fun x : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1).card =
      2 ^ (2 * b - 2) := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  rcases zmod2_cases_h (hyperbolicQ (ZMod 2) b v) with hQv | hQv
  · have heq : (Finset.univ.filter fun x : V =>
        hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1) =
        Finset.univ.filter fun x : V => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x ≠ 0 := by
      ext x; simp only [hQv, zero_add, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases_h (hyperbolicPolar (ZMod 2) b v x) with h | h <;> simp [h]
    rw [heq]; have h := hyperbolic_outside_perp_card_h (K := ZMod 2) hb v hQv hv0; rw [ZMod.card] at h; simpa using h
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have heq : (Finset.univ.filter fun x : V =>
        hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1) =
        Finset.univ.filter fun x : V => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0 := by
      ext x; simp only [hQv, h11, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]
    let H := Finset.univ.filter fun x : V => hyperbolicPolar (ZMod 2) b v x = 0
    let H1 := Finset.univ.filter fun x : V => hyperbolicQ (ZMod 2) b x = 1 ∧ hyperbolicPolar (ZMod 2) b v x = 0
    have hpol_vv : hyperbolicPolar (ZMod 2) b v v = 0 := by rw [hyperbolicPolar_self, two_mul]; exact f2_add_self_h _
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
            by rw [map_add, hy'.2, hpol_vv, add_zero]⟩, by rw [add_assoc, f2_add_self_h v, add_zero]⟩)
    have hpart : (Finset.univ.filter fun x : V =>
        hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card + H1.card = H.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ h1 h2 => by
        rw [h1.1] at h2; exact absurd h2.1 (by decide))]
      congr 1; ext x; simp only [H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases_h (hyperbolicQ (ZMod 2) b x) with h | h <;> simp [h]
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
    omega

open Classical in
/-- Exact intersection cardinality of a `b`-dim affine sheet `z + W ⊆ Q_b⁻¹(0)` with the slice `E_v` over `𝔽₂`:
`0` if `v ∈ W`, and `2^{b - 1}` if `v ∉ W`! -/
private lemma f2_sheet_inter_ev_card {b : ℕ} (hb : 1 ≤ b)
    (z : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hdim : finrank (ZMod 2) W = b)
    (hin : ∀ w ∈ W, hyperbolicQ (ZMod 2) b (z + w) = 0)
    (v : (Fin b → ZMod 2) × (Fin b → ZMod 2)) :
    let Ev := Finset.univ.filter fun x : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1
    (Ev.filter fun x => x ∈ affineSheetSet z W).card = if v ∈ W then 0 else 2 ^ (b - 1) := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let Ev : Finset V := Finset.univ.filter fun x : V =>
    hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1
  split_ifs with hvW
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxS
    have hx' := (Finset.mem_filter.mp hx).2
    have hxv : (x + v) - z ∈ W := by rw [show (x + v) - z = (x - z) + v by abel]; exact W.add_mem hxS hvW
    have hQxv : hyperbolicQ (ZMod 2) b (x + v) = 0 := by have h := hin _ hxv; rwa [add_sub_cancel] at h
    rw [hyperbolicQ_add, hx'.1, zero_add, hyperbolicPolar_symm, hx'.2] at hQxv
    exact absurd (show (1 : ZMod 2) = 0 by linear_combination hQxv - f2_add_self_h (hyperbolicQ (ZMod 2) b v)) (by decide)
  · have hiso := (hyperbolic_const_sheet_totally_isotropic z W 0 hin).1
    have hperp : hypPerp W = W :=
      (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp W; omega)).symm
    let L : W →ₗ[ZMod 2] ZMod 2 := (hyperbolicPolar (ZMod 2) b v).comp W.subtype
    have hL_ne : L ≠ 0 := fun h0 => hvW (hperp ▸ fun w hw => congrArg (fun f => f ⟨w, hw⟩) h0)
    have hL_surj : Function.Surjective L := by
      have hex : ∃ w : W, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
    have hker : finrank (ZMod 2) (LinearMap.ker L) = b - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self, hdim] at hrn; omega
    let c0 : ZMod 2 := hyperbolicQ (ZMod 2) b v + 1 - hyperbolicPolar (ZMod 2) b v z
    obtain ⟨w₀, hw₀⟩ := hL_surj c0
    have hbij : (Ev.filter fun x => x ∈ affineSheetSet z W).card =
        (Finset.univ.filter fun w : W => L w = c0).card :=
      Finset.card_bij (fun x hx => ⟨x - z, (Finset.mem_filter.mp hx).2⟩)
        (fun x hx => by
          have hx' := Finset.mem_filter.mp hx; have hxE := (Finset.mem_filter.mp hx'.1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change hyperbolicPolar (ZMod 2) b v (x - z) = c0; rw [map_sub, hxE.2])
        (fun _ _ _ _ hEq => sub_left_inj.mp (congrArg Subtype.val hEq))
        (fun w hw => by
          have hLw : hyperbolicPolar (ZMod 2) b v w.1 = c0 := (Finset.mem_filter.mp hw).2
          refine ⟨z + w.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin w.1 w.2, ?_⟩, ?_⟩,
            Subtype.ext (add_sub_cancel_left z w.1)⟩
          · rw [map_add, hLw]; simp only [c0]; ring
          · change (z + w.1) - z ∈ W; simp [w.2])
    have hfib : (Finset.univ.filter fun w : W => L w = c0).card = 2 ^ (b - 1) := by
      have hshift : (Finset.univ.filter fun w : W => L w = c0) =
          (Finset.univ.filter fun w : W => L w = 0).image (fun u => u + w₀) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hw => ⟨w - w₀, by rw [map_sub, hw, hw₀, sub_self], sub_add_cancel w w₀⟩,
          fun ⟨u, hu, hEq⟩ => by rw [← hEq, map_add, hu, zero_add, hw₀]⟩
      have hker_card : (Finset.univ.filter fun w : W => L w = 0).card = Fintype.card (LinearMap.ker L) := by
        rw [Fintype.card_subtype]; refine congrArg Finset.card (Finset.ext fun w => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
      rw [hshift, Finset.card_image_of_injective _ (add_left_injective w₀), hker_card,
        Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hker, ZMod.card]
    exact hbij.trans hfib

open Classical in
/-- **Universal `𝔽₂` All-Affine Symplectic Excess-Slice Identity (All `b ≥ 1`):**
For ANY `b`-dim affine cover `(I, z, W)` of `Q_b⁻¹(0)` over `𝔽₂` and ANY nonzero `v ∈ 𝔽₂^{2b}`,
with `E_v = { y ∈ Q_b⁻¹(0) | B(v, y) = Q_b(v) + 1 }` and `c(v) = |{ α ∈ I | v ∈ W α }|`:
  `2^{b - 1} + c(v) ≤ |I|`  AND  `∑_{y ∈ E_v} (m(y) - 1) = (|I| - 2^{b - 1} - c(v)) · 2^{b - 1}`! -/
theorem f2_odd_cover_excess_slice_eq {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hdim : ∀ α ∈ I, finrank (ZMod 2) (W α) = b)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 0)
    (hcov : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α))
    (v : (Fin b → ZMod 2) × (Fin b → ZMod 2)) (hv0 : v ≠ 0) :
    let Ev := Finset.univ.filter fun y : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b y = 0 ∧ hyperbolicPolar (ZMod 2) b v y = hyperbolicQ (ZMod 2) b v + 1
    let cv := (I.filter fun α => v ∈ W α).card
    2 ^ (b - 1) + cv ≤ I.card ∧
    ∑ y ∈ Ev, ((I.filter fun α => y ∈ affineSheetSet (z α) (W α)).card - 1) =
      (I.card - 2 ^ (b - 1) - cv) * 2 ^ (b - 1) := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let Ev : Finset V := Finset.univ.filter fun y : V =>
    hyperbolicQ (ZMod 2) b y = 0 ∧ hyperbolicPolar (ZMod 2) b v y = hyperbolicQ (ZMod 2) b v + 1
  let Iin := I.filter fun α => v ∈ W α
  let Iout := I.filter fun α => v ∉ W α
  have hpart : Iin.card + Iout.card = I.card := card_filter_add_not_h I _
  have hEv_card : Ev.card = 2 ^ (b - 1) * 2 ^ (b - 1) := by
    rw [f2_ev_card_eq hb v hv0, ← pow_add]; congr 1; omega
  have hsum_m : ∑ y ∈ Ev, (I.filter fun α => y ∈ affineSheetSet (z α) (W α)).card =
      Iout.card * 2 ^ (b - 1) := by
    rw [sum_mult_eq_h]
    have hsplit : ∑ α ∈ I, (Ev.filter fun y => y ∈ affineSheetSet (z α) (W α)).card =
        ∑ α ∈ Iin, (Ev.filter fun y => y ∈ affineSheetSet (z α) (W α)).card +
        ∑ α ∈ Iout, (Ev.filter fun y => y ∈ affineSheetSet (z α) (W α)).card := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hsplit]
    have hA : ∑ α ∈ Iin, (Ev.filter fun y => y ∈ affineSheetSet (z α) (W α)).card = 0 :=
      Finset.sum_eq_zero fun α hα => by
        have ⟨hαI, hvW⟩ := Finset.mem_filter.mp hα
        rw [f2_sheet_inter_ev_card hb (z α) (W α) (hdim α hαI) (hin α hαI) v]
        simp only [hvW, ↓reduceIte]
    have hB : ∑ α ∈ Iout, (Ev.filter fun y => y ∈ affineSheetSet (z α) (W α)).card = Iout.card * 2 ^ (b - 1) := by
      have heach : ∀ α ∈ Iout, (Ev.filter fun y => y ∈ affineSheetSet (z α) (W α)).card = 2 ^ (b - 1) := fun α hα => by
        have ⟨hαI, hvW⟩ := Finset.mem_filter.mp hα
        rw [f2_sheet_inter_ev_card hb (z α) (W α) (hdim α hαI) (hin α hαI) v]
        simp only [hvW, ↓reduceIte]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
    rw [hA, zero_add, hB]
  have hge1 : ∀ y ∈ Ev, 1 ≤ (I.filter fun α => y ∈ affineSheetSet (z α) (W α)).card := fun y hy => by
    obtain ⟨α, hαI, hyS⟩ := hcov y (Finset.mem_filter.mp hy).2.1
    exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hyS⟩⟩
  have hadd : ∑ y ∈ Ev, ((I.filter fun α => y ∈ affineSheetSet (z α) (W α)).card - 1) + Ev.card =
      ∑ y ∈ Ev, (I.filter fun α => y ∈ affineSheetSet (z α) (W α)).card := by
    rw [show Ev.card = ∑ _y ∈ Ev, 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y hy => Nat.sub_add_cancel (hge1 y hy)
  rw [hEv_card, hsum_m] at hadd
  have hIout_ge : 2 ^ (b - 1) ≤ Iout.card := by
    have hle : 2 ^ (b - 1) * 2 ^ (b - 1) ≤ Iout.card * 2 ^ (b - 1) := by omega
    exact Nat.le_of_mul_le_mul_right hle (by positivity)
  refine ⟨by change 2 ^ (b - 1) + Iin.card ≤ I.card; omega, ?_⟩
  change ∑ y ∈ Ev, ((I.filter fun α => y ∈ affineSheetSet (z α) (W α)).card - 1) =
    (I.card - 2 ^ (b - 1) - Iin.card) * 2 ^ (b - 1)
  have hsub_mul : (Iout.card - 2 ^ (b - 1)) * 2 ^ (b - 1) + 2 ^ (b - 1) * 2 ^ (b - 1) = Iout.card * 2 ^ (b - 1) := by
    rw [← add_mul, Nat.sub_add_cancel hIout_ge]
  have hEq : Iout.card - 2 ^ (b - 1) = I.card - 2 ^ (b - 1) - Iin.card := by omega
  rw [← hEq]; omega

/-- Exact intersection size of two non-orthogonal slices `E_{v₁} ∩ E_{v₂}` over `𝔽₂` (`2 ≤ b`, `B(v₁, v₂) = 1`):
via the 4-element coset bijection `S × (𝔽₂ × 𝔽₂) ≃ V`, `|E_{v₁} ∩ E_{v₂}| = 2^{2b - 3} - 2^{b - 2}`! -/
private lemma f2_ev_inter_card_of_polar_one {b : ℕ} (hb : 2 ≤ b)
    (v₁ v₂ : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (hpol : hyperbolicPolar (ZMod 2) b v₁ v₂ = 1) :
    (Finset.univ.filter fun y : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b y = 0 ∧
      hyperbolicPolar (ZMod 2) b v₁ y = hyperbolicQ (ZMod 2) b v₁ + 1 ∧
      hyperbolicPolar (ZMod 2) b v₂ y = hyperbolicQ (ZMod 2) b v₂ + 1).card =
      2 ^ (2 * b - 3) - 2 ^ (b - 2) := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  have hv₁_self : hyperbolicPolar (ZMod 2) b v₁ v₁ = 0 := by rw [hyperbolicPolar_self, two_mul]; exact f2_add_self_h _
  have hv₂_self : hyperbolicPolar (ZMod 2) b v₂ v₂ = 0 := by rw [hyperbolicPolar_self, two_mul]; exact f2_add_self_h _
  have hpol21 : hyperbolicPolar (ZMod 2) b v₂ v₁ = 1 := by rw [hyperbolicPolar_symm, hpol]
  let L : V →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun x => (hyperbolicPolar (ZMod 2) b v₁ x, hyperbolicPolar (ZMod 2) b v₂ x)
      map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ => Prod.ext (by simp [map_smul]) (by simp [map_smul]) }
  have hL_surj : Function.Surjective L := fun ⟨a, c⟩ =>
    ⟨c • v₁ + a • v₂, Prod.ext
      (by simp [L, map_add, map_smul, hv₁_self, hpol])
      (by simp [L, map_add, map_smul, hv₂_self, hpol21])⟩
  let tgt : ZMod 2 × ZMod 2 := (hyperbolicQ (ZMod 2) b v₁ + 1, hyperbolicQ (ZMod 2) b v₂ + 1)
  let S : Finset V := Finset.univ.filter fun x : V => L x = tgt
  have hS_card : S.card = 2 ^ (2 * b - 2) := by
    obtain ⟨x₀, hx₀⟩ := hL_surj tgt
    have hshift : S = (Finset.univ.filter fun u : V => L u = 0).image (fun u => u + x₀) := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx => ⟨x - x₀, by rw [map_sub, hx, hx₀, sub_self], sub_add_cancel x x₀⟩,
        fun ⟨u, hu, hEq⟩ => by rw [← hEq, map_add, hu, zero_add, hx₀]⟩
    have hker_dim : finrank (ZMod 2) (LinearMap.ker L) = 2 * b - 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hV : finrank (ZMod 2) V = 2 * b := by simp [V]; ring
      have hcod : finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by simp
      rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, hV, hcod] at hrn; omega
    have hker_card : (Finset.univ.filter fun u : V => L u = 0).card = Fintype.card (LinearMap.ker L) := by
      rw [Fintype.card_subtype]; refine congrArg Finset.card (Finset.ext fun u => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
    rw [hshift, Finset.card_image_of_injective _ (add_left_injective x₀), hker_card,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hker_dim, ZMod.card]
  -- Bijection `(S ×ˢ (univ : Finset (ZMod 2 × ZMod 2)))` onto `V` via `(x, (c₁, c₂)) ↦ x + c₁ • v₁ + c₂ • v₂`!
  let F0 : Finset V := Finset.univ.filter fun y : V => hyperbolicQ (ZMod 2) b y = 0
  let P : Finset (V × (ZMod 2 × ZMod 2)) :=
    (S ×ˢ (Finset.univ : Finset (ZMod 2 × ZMod 2))).filter fun p =>
      hyperbolicQ (ZMod 2) b (p.1 + p.2.1 • v₁ + p.2.2 • v₂) = 0
  have hP_card : P.card = F0.card :=
    Finset.card_bij (fun p _ => p.1 + p.2.1 • v₁ + p.2.2 • v₂)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun ⟨x₁, c₁, d₁⟩ h₁ ⟨x₂, c₂, d₂⟩ h₂ hEq => by
        have hx₁ : L x₁ = tgt := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1).2
        have hx₂ : L x₂ = tgt := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).1).2
        have hL := congrArg L hEq
        have hLd : d₁ = d₂ := by
          have h1 := congrArg Prod.fst hL
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, Prod.fst_add, Prod.smul_fst,
            smul_eq_mul, hv₁_self, hpol, mul_zero, mul_one, add_zero] at h1
          have hx1a : hyperbolicPolar (ZMod 2) b v₁ x₁ = tgt.1 := congrArg Prod.fst hx₁
          have hx2a : hyperbolicPolar (ZMod 2) b v₁ x₂ = tgt.1 := congrArg Prod.fst hx₂
          rw [hx1a, hx2a] at h1; exact add_left_cancel h1
        have hLc : c₁ = c₂ := by
          have h2 := congrArg Prod.snd hL
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, Prod.snd_add, Prod.smul_snd,
            smul_eq_mul, hv₂_self, hpol21, mul_zero, mul_one, add_zero] at h2
          have hx1b : hyperbolicPolar (ZMod 2) b v₂ x₁ = tgt.2 := congrArg Prod.snd hx₁
          have hx2b : hyperbolicPolar (ZMod 2) b v₂ x₂ = tgt.2 := congrArg Prod.snd hx₂
          rw [hx1b, hx2b] at h2; exact add_left_cancel h2
        subst hLc; subst hLd
        have hx : x₁ = x₂ := add_right_cancel (add_right_cancel hEq)
        subst hx; rfl)
      (fun y hy => by
        let d : ZMod 2 := hyperbolicPolar (ZMod 2) b v₁ y + tgt.1
        let c : ZMod 2 := hyperbolicPolar (ZMod 2) b v₂ y + tgt.2
        let x : V := y + c • v₁ + d • v₂
        have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext
          (by simp only [x, L, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, Prod.fst_add, Prod.smul_fst,
                smul_eq_mul, hv₁_self, hpol, mul_zero, mul_one, add_zero, d]
              linear_combination f2_add_self_h (hyperbolicPolar (ZMod 2) b v₁ y))
          (by simp only [x, L, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, Prod.snd_add, Prod.smul_snd,
                smul_eq_mul, hv₂_self, hpol21, mul_zero, mul_one, add_zero, c]
              linear_combination f2_add_self_h (hyperbolicPolar (ZMod 2) b v₂ y))⟩
        have hback : x + c • v₁ + d • v₂ = y := by
          calc x + c • v₁ + d • v₂ = y + (c • v₁ + c • v₁) + (d • v₂ + d • v₂) := by simp only [x]; abel
            _ = y := by rw [f2_add_self_h, f2_add_self_h, add_zero, add_zero]
        exact ⟨(x, (c, d)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, Finset.mem_univ _⟩,
          by rw [hback]; exact (Finset.mem_filter.mp hy).2⟩, hback⟩)
  -- Compute `P.card = N₀ + 3 * (S.card - N₀)` by fiber counting over `x ∈ S`!
  let S0 := S.filter fun x => hyperbolicQ (ZMod 2) b x = 0
  let S1 := S.filter fun x => ¬ (hyperbolicQ (ZMod 2) b x = 0)
  have hS_part : S0.card + S1.card = S.card := card_filter_add_not_h S _
  have hQ_coset : ∀ x ∈ S, ∀ (c d : ZMod 2),
      hyperbolicQ (ZMod 2) b (x + c • v₁ + d • v₂) =
        hyperbolicQ (ZMod 2) b x + c + d + c * d := fun x hx c d => by
    have hLx : L x = tgt := (Finset.mem_filter.mp hx).2
    have h1 : hyperbolicPolar (ZMod 2) b v₁ x = hyperbolicQ (ZMod 2) b v₁ + 1 := congrArg Prod.fst hLx
    have h2 : hyperbolicPolar (ZMod 2) b v₂ x = hyperbolicQ (ZMod 2) b v₂ + 1 := congrArg Prod.snd hLx
    rw [hyperbolicQ_add, hyperbolicQ_add, map_add, LinearMap.add_apply, hyperbolicQ_smul, hyperbolicQ_smul,
      map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hyperbolicPolar_symm x v₁, hyperbolicPolar_symm x v₂, h1, h2, hpol]
    rcases zmod2_cases_h c with hc | hc <;> rcases zmod2_cases_h d with hd | hd <;>
      rcases zmod2_cases_h (hyperbolicQ (ZMod 2) b v₁) with hq1 | hq1 <;>
      rcases zmod2_cases_h (hyperbolicQ (ZMod 2) b v₂) with hq2 | hq2 <;>
      rcases zmod2_cases_h (hyperbolicQ (ZMod 2) b x) with hqx | hqx <;>
      simp [hc, hd, hq1, hq2, hqx] <;> decide
  have hP_sum : P.card = S0.card + 3 * S1.card := by
    have hfiber : P.card = ∑ x ∈ S,
        ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter fun p =>
          hyperbolicQ (ZMod 2) b (x + p.1 • v₁ + p.2 • v₂) = 0).card := by
      have hbi : P = S.biUnion fun x => ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter fun p =>
          hyperbolicQ (ZMod 2) b (x + p.1 • v₁ + p.2 • v₂) = 0).map
          ⟨fun p => (x, p), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨x, p⟩; simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
          Finset.mem_biUnion, Finset.mem_map]
        exact ⟨fun ⟨hx, hQ⟩ => ⟨x, hx, p, hQ, rfl⟩, fun ⟨x', hx', p', hQ', hEq⟩ => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨hx', hQ'⟩⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ⟨x, p⟩ h1 h2
        simp only [Finset.mem_map] at h1 h2
        obtain ⟨_, _, hEq1⟩ := h1; obtain ⟨_, _, hEq2⟩ := h2
        exact hne ((Prod.mk.inj hEq1).1.trans (Prod.mk.inj hEq2).1.symm)
    rw [hfiber, ← Finset.sum_filter_add_sum_filter_not S (fun x => hyperbolicQ (ZMod 2) b x = 0)]
    have h0 : ∑ x ∈ S0, ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter fun p =>
        hyperbolicQ (ZMod 2) b (x + p.1 • v₁ + p.2 • v₂) = 0).card = S0.card := by
      calc ∑ x ∈ S0, _ = ∑ _x ∈ S0, 1 := Finset.sum_congr rfl fun x hx => by
            have ⟨hxS, hxQ⟩ := Finset.mem_filter.mp hx
            have hEq : ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter fun p =>
                hyperbolicQ (ZMod 2) b (x + p.1 • v₁ + p.2 • v₂) = 0) = {(0, 0)} := by
              ext ⟨c, d⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                hQ_coset x hxS c d, hxQ, zero_add]
              fin_cases c <;> fin_cases d <;> decide
            rw [hEq, Finset.card_singleton]
        _ = S0.card := by simp
    have h1 : ∑ x ∈ S1, ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter fun p =>
        hyperbolicQ (ZMod 2) b (x + p.1 • v₁ + p.2 • v₂) = 0).card = 3 * S1.card := by
      calc ∑ x ∈ S1, _ = ∑ _x ∈ S1, 3 := Finset.sum_congr rfl fun x hx => by
            have ⟨hxS, hxne⟩ := Finset.mem_filter.mp hx
            have hxQ : hyperbolicQ (ZMod 2) b x = 1 := (zmod2_cases_h _).resolve_left hxne
            have hEq : ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter fun p =>
                hyperbolicQ (ZMod 2) b (x + p.1 • v₁ + p.2 • v₂) = 0) =
                Finset.univ.erase (0, 0) := by
              ext ⟨c, d⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
                hQ_coset x hxS c d, hxQ]
              fin_cases c <;> fin_cases d <;> decide
            rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; decide
        _ = 3 * S1.card := by simp [mul_comm]
    rw [h0, h1]
  have hF0_card : F0.card = 2 ^ (2 * b - 1) + 2 ^ (b - 1) := by
    have h : F0.card = 2 ^ (b - 1) * (2 ^ b + 2 - 1) := by
      have h0 := hyperbolic_fiber0_card_general (K := ZMod 2) (b := b) (by omega)
      rw [ZMod.card] at h0
      exact (congrArg Finset.card (by ext p; simp [F0])).trans h0
    have hEq : 2 ^ (b - 1) * (2 ^ b + 2 - 1) = 2 ^ (2 * b - 1) + 2 ^ (b - 1) := by
      rw [Nat.add_sub_assoc (by omega : 1 ≤ 2), show 2 - 1 = 1 by rfl, mul_add, mul_one, ← pow_add,
        show (b - 1) + b = 2 * b - 1 by omega]
    exact h.trans hEq
  have hS0_eq : S0 = Finset.univ.filter fun y : V =>
      hyperbolicQ (ZMod 2) b y = 0 ∧
      hyperbolicPolar (ZMod 2) b v₁ y = hyperbolicQ (ZMod 2) b v₁ + 1 ∧
      hyperbolicPolar (ZMod 2) b v₂ y = hyperbolicQ (ZMod 2) b v₂ + 1 := by
    ext y; simp only [S0, S, L, tgt, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq,
      Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [← hS0_eq]
  have hpow1 : 2 ^ (2 * b - 1) = 4 * 2 ^ (2 * b - 3) := by
    rw [show 2 * b - 1 = (2 * b - 3) + 2 by omega, pow_add]; ring
  have hpow2 : 2 ^ (2 * b - 2) = 2 * 2 ^ (2 * b - 3) := by
    rw [show 2 * b - 2 = (2 * b - 3) + 1 by omega, pow_succ']
  have hpow3 : 2 ^ (b - 1) = 2 * 2 ^ (b - 2) := by
    rw [show b - 1 = (b - 2) + 1 by omega, pow_succ']
  omega

open Classical in
/-- **Universal `𝔽₂` All-Affine Saturated-Direction Total Isotropy Theorem (All `b ≥ 2`, `s ≥ 2`):**
In ANY dim-`b` affine cover `(I, z, W)` of `Q_b⁻¹(0)` over `𝔽₂` of size `|I| = 2^{b - 1} + s` (`s ≥ 2`),
the set of saturated directions `C_s = { v ≠ 0 | |{ α ∈ I | v ∈ W α }| = s }` spans a **totally
isotropic** subspace `V_s = span(C_s)` (`V_s ≤ hypPerp V_s`), hence `finrank V_s ≤ b` and
`|C_s| ≤ 2^b - 1`. Moreover, whenever `finrank V_s = b`, EVERY overlap point `{ p | m(p) ≥ 2 }`
lies in a single affine `b`-flat `p₀ + V_s`! -/
theorem f2_odd_cover_saturated_dirs_totally_isotropic {b s : ℕ} (hb : 2 ≤ b) (hs : 2 ≤ s)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hcard : I.card = 2 ^ (b - 1) + s)
    (hdim : ∀ α ∈ I, finrank (ZMod 2) (W α) = b)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 0)
    (hcov : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
    let Cs : Finset V := Finset.univ.filter fun v : V => v ≠ 0 ∧ (I.filter fun α => v ∈ W α).card = s
    let Vs : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Cs : Set V)
    Vs ≤ hypPerp Vs ∧ finrank (ZMod 2) Vs ≤ b ∧ Cs.card ≤ 2 ^ b - 1 ∧
    (finrank (ZMod 2) Vs = b →
      ∀ p₁ p₂ : V, hyperbolicQ (ZMod 2) b p₁ = 0 → hyperbolicQ (ZMod 2) b p₂ = 0 →
        2 ≤ (I.filter fun α => p₁ ∈ affineSheetSet (z α) (W α)).card →
        2 ≤ (I.filter fun α => p₂ ∈ affineSheetSet (z α) (W α)).card →
        p₁ - p₂ ∈ Vs) := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let Cs : Finset V := Finset.univ.filter fun v : V => v ≠ 0 ∧ (I.filter fun α => v ∈ W α).card = s
  let Vs : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Cs : Set V)
  let m : V → ℕ := fun y => (I.filter fun α => y ∈ affineSheetSet (z α) (W α)).card
  have hCs_m1 : ∀ v ∈ Cs, ∀ y : V, hyperbolicQ (ZMod 2) b y = 0 →
      hyperbolicPolar (ZMod 2) b v y = hyperbolicQ (ZMod 2) b v + 1 → m y = 1 := fun v hv y hyQ hpol => by
    have ⟨hv0, hcv⟩ := (Finset.mem_filter.mp hv).2
    have ⟨_, hsum⟩ := f2_odd_cover_excess_slice_eq (by omega) I z W hdim hin hcov v hv0
    rw [hcard, hcv] at hsum
    have hzero : (2 ^ (b - 1) + s - 2 ^ (b - 1) - s) * 2 ^ (b - 1) = 0 := by
      rw [show 2 ^ (b - 1) + s - 2 ^ (b - 1) - s = 0 by omega, zero_mul]
    rw [hzero] at hsum
    have hy_mem : y ∈ Finset.univ.filter fun x : V =>
        hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyQ, hpol⟩
    have hm_sub : m y - 1 = 0 := (Finset.sum_eq_zero_iff.mp hsum) y hy_mem
    obtain ⟨α, hαI, hyS⟩ := hcov y hyQ
    have hm_ge1 : 1 ≤ m y := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hyS⟩⟩
    omega
  -- Key step: ANY two saturated directions `v₁, v₂ ∈ Cs` satisfy `B(v₁, v₂) = 0`!
  have hCs_orth : ∀ v₁ ∈ Cs, ∀ v₂ ∈ Cs, hyperbolicPolar (ZMod 2) b v₁ v₂ = 0 := fun v₁ h1 v₂ h2 => by
    by_contra hne
    have hpol : hyperbolicPolar (ZMod 2) b v₁ v₂ = 1 := (zmod2_cases_h _).resolve_left hne
    have ⟨hv1_ne, hcv1⟩ := (Finset.mem_filter.mp h1).2
    have ⟨hv2_ne, hcv2⟩ := (Finset.mem_filter.mp h2).2
    let E1 : Finset V := Finset.univ.filter fun y : V =>
      hyperbolicQ (ZMod 2) b y = 0 ∧ hyperbolicPolar (ZMod 2) b v₁ y = hyperbolicQ (ZMod 2) b v₁ + 1
    let E2 : Finset V := Finset.univ.filter fun y : V =>
      hyperbolicQ (ZMod 2) b y = 0 ∧ hyperbolicPolar (ZMod 2) b v₂ y = hyperbolicQ (ZMod 2) b v₂ + 1
    let U : Finset V := E1 ∪ E2
    have hU_m1 : ∀ y ∈ U, m y = 1 := fun y hy => by
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · have h := (Finset.mem_filter.mp hy1).2; exact hCs_m1 v₁ h1 y h.1 h.2
      · have h := (Finset.mem_filter.mp hy2).2; exact hCs_m1 v₂ h2 y h.1 h.2
    have hU_card : U.card = 3 * 2 ^ (2 * b - 3) + 2 ^ (b - 2) := by
      have hinc := Finset.card_union_add_card_inter E1 E2
      have hE1 := f2_ev_card_eq (by omega) v₁ hv1_ne
      have hE2 := f2_ev_card_eq (by omega) v₂ hv2_ne
      have hE12 : (E1 ∩ E2).card = 2 ^ (2 * b - 3) - 2 ^ (b - 2) := by
        have hEq : E1 ∩ E2 = Finset.univ.filter fun y : V =>
            hyperbolicQ (ZMod 2) b y = 0 ∧
            hyperbolicPolar (ZMod 2) b v₁ y = hyperbolicQ (ZMod 2) b v₁ + 1 ∧
            hyperbolicPolar (ZMod 2) b v₂ y = hyperbolicQ (ZMod 2) b v₂ + 1 := by
          ext y; simp only [E1, E2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hEq]; exact f2_ev_inter_card_of_polar_one hb v₁ v₂ hpol
      have hpow1 : 2 ^ (2 * b - 2) = 2 * 2 ^ (2 * b - 3) := by
        rw [show 2 * b - 2 = (2 * b - 3) + 1 by omega, pow_succ']
      have hle : 2 ^ (b - 2) ≤ 2 ^ (2 * b - 3) := Nat.pow_le_pow_right (by omega) (by omega)
      change U.card + (E1 ∩ E2).card = E1.card + E2.card at hinc
      change E1.card = _ at hE1; change E2.card = _ at hE2
      rw [hpow1] at hE1 hE2; omega
    -- Partition `I = I1 ⊔ I2 ⊔ Irest`!
    let I1 := I.filter fun α => v₁ ∈ W α
    let I2 := I.filter fun α => v₂ ∈ W α
    let Irest := I.filter fun α => v₁ ∉ W α ∧ v₂ ∉ W α
    have hdisj12 : Disjoint I1 I2 := Finset.disjoint_left.mpr fun α ha1 ha2 => by
      have hv1W := (Finset.mem_filter.mp ha1).2
      have hv2W := (Finset.mem_filter.mp ha2).2
      have hαI := (Finset.mem_filter.mp ha1).1
      have hiso := (hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hαI)).1
      exact hne (hiso hv1W v₂ hv2W)
    have hI_part : I1.card + I2.card + Irest.card = I.card := by
      have hU12 : Disjoint (I1 ∪ I2) Irest := Finset.disjoint_left.mpr fun α h12 hr => by
        have hr' := (Finset.mem_filter.mp hr).2
        rcases Finset.mem_union.mp h12 with ha1 | ha2
        · exact hr'.1 (Finset.mem_filter.mp ha1).2
        · exact hr'.2 (Finset.mem_filter.mp ha2).2
      rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hU12]
      congr 1; ext α; simp only [I1, I2, Irest, Finset.mem_union, Finset.mem_filter]; tauto
    -- Count `∑_{α ∈ I} |U ∩ A_α|` from below on `I1`, `I2`, and `Irest`!
    have hsum_eq : ∑ α ∈ I, (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card = U.card := by
      rw [← sum_mult_eq_h, Finset.sum_congr rfl hU_m1]; simp
    have hI1_each : ∀ α ∈ I1, 2 ^ (b - 1) ≤ (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card := fun α hα => by
      have ⟨hαI, hv1W⟩ := Finset.mem_filter.mp hα
      have hv2_not : v₂ ∉ W α := fun hv2W =>
        hne ((hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hαI)).1 hv1W v₂ hv2W)
      have hsub : E2.filter (fun y => y ∈ affineSheetSet (z α) (W α)) ⊆ U.filter (fun y => y ∈ affineSheetSet (z α) (W α)) :=
        Finset.filter_subset_filter _ Finset.subset_union_right
      have h2 := f2_sheet_inter_ev_card (by omega) (z α) (W α) (hdim α hαI) (hin α hαI) v₂
      simp only [hv2_not, ↓reduceIte] at h2; exact h2.symm.le.trans (Finset.card_le_card hsub)
    have hI2_each : ∀ α ∈ I2, 2 ^ (b - 1) ≤ (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card := fun α hα => by
      have ⟨hαI, hv2W⟩ := Finset.mem_filter.mp hα
      have hv1_not : v₁ ∉ W α := fun hv1W =>
        hne ((hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hαI)).1 hv1W v₂ hv2W)
      have hsub : E1.filter (fun y => y ∈ affineSheetSet (z α) (W α)) ⊆ U.filter (fun y => y ∈ affineSheetSet (z α) (W α)) :=
        Finset.filter_subset_filter _ Finset.subset_union_left
      have h1 := f2_sheet_inter_ev_card (by omega) (z α) (W α) (hdim α hαI) (hin α hαI) v₁
      simp only [hv1_not, ↓reduceIte] at h1; exact h1.symm.le.trans (Finset.card_le_card hsub)
    have hIrest_each : ∀ α ∈ Irest, 3 * 2 ^ (b - 2) ≤ (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card := fun α hα => by
      have ⟨hαI, hv1_not, hv2_not⟩ := Finset.mem_filter.mp hα
      have hA_card : (Finset.univ.filter fun y : V => y ∈ affineSheetSet (z α) (W α)).card = 2 ^ b := by
        rw [card_affineSheet_h, hdim α hαI, ZMod.card]
      have hA_sub : Finset.univ.filter (fun y : V => y ∈ affineSheetSet (z α) (W α)) =
          (U.filter fun y => y ∈ affineSheetSet (z α) (W α)) ∪
          (Finset.univ.filter fun y : V => y ∈ affineSheetSet (z α) (W α) ∧
            hyperbolicPolar (ZMod 2) b v₁ y = hyperbolicQ (ZMod 2) b v₁ ∧
            hyperbolicPolar (ZMod 2) b v₂ y = hyperbolicQ (ZMod 2) b v₂) := by
        ext y; simp only [U, E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hyS
          have hyQ : hyperbolicQ (ZMod 2) b y = 0 := by have h := hin α hαI (y - z α) hyS; rwa [add_sub_cancel] at h
          rcases zmod2_cases_h (hyperbolicPolar (ZMod 2) b v₁ y) with hp1 | hp1 <;>
          rcases zmod2_cases_h (hyperbolicPolar (ZMod 2) b v₂ y) with hp2 | hp2 <;>
          rcases zmod2_cases_h (hyperbolicQ (ZMod 2) b v₁) with hq1 | hq1 <;>
          rcases zmod2_cases_h (hyperbolicQ (ZMod 2) b v₂) with hq2 | hq2 <;>
          simp [hyS, hyQ, hp1, hp2, hq1, hq2] <;> decide
        · rintro (⟨_, hyS⟩ | ⟨hyS, _, _⟩) <;> exact hyS
      -- Bound the complement `{ y ∈ A_α | B(v₁, y) = Q(v₁) ∧ B(v₂, y) = Q(v₂) }` by `≤ 2^{b - 2}`!
      let Comp := Finset.univ.filter fun y : V => y ∈ affineSheetSet (z α) (W α) ∧
        hyperbolicPolar (ZMod 2) b v₁ y = hyperbolicQ (ZMod 2) b v₁ ∧
        hyperbolicPolar (ZMod 2) b v₂ y = hyperbolicQ (ZMod 2) b v₂
      have hComp_le : Comp.card ≤ 2 ^ (b - 2) := by
        by_cases hneC : Comp.Nonempty
        · obtain ⟨y₀, hy₀⟩ := hneC
          have ⟨hy₀S, hy₀1, hy₀2⟩ := (Finset.mem_filter.mp hy₀).2
          have hiso := (hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hαI)).1
          have hperp : hypPerp (W α) = W α :=
            (Submodule.eq_of_le_of_finrank_eq hiso (by
              have hsum := finrank_add_finrank_hypPerp (W α); rw [hdim α hαI] at hsum ⊢; omega)).symm
          let L2 : W α →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
            { toFun := fun w => (hyperbolicPolar (ZMod 2) b v₁ w.1, hyperbolicPolar (ZMod 2) b v₂ w.1)
              map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
              map_smul' := fun _ _ => Prod.ext (by simp [map_smul]) (by simp [map_smul]) }
          -- If `v₁ + v₂ ∈ W α`, then `Comp` is EMPTY (since `B(v₁+v₂, y₀) = Q(v₁+v₂) = Q(v₁)+Q(v₂)+1 ≠ Q(v₁)+Q(v₂)`)!
          have hv12_not : v₁ + v₂ ∉ W α := fun hv12 => by
            have hy₀v : (y₀ + (v₁ + v₂)) - z α ∈ W α := by
              rw [show (y₀ + (v₁ + v₂)) - z α = (y₀ - z α) + (v₁ + v₂) by abel]; exact (W α).add_mem hy₀S hv12
            have hQ0 : hyperbolicQ (ZMod 2) b (y₀ + (v₁ + v₂)) = 0 := by
              have h := hin α hαI _ hy₀v; rwa [add_sub_cancel] at h
            have hy₀Q : hyperbolicQ (ZMod 2) b y₀ = 0 := by
              have h := hin α hαI _ hy₀S; rwa [add_sub_cancel] at h
            rw [hyperbolicQ_add, hy₀Q, zero_add, hyperbolicQ_add, hpol, hyperbolicPolar_symm,
              map_add, LinearMap.add_apply, hy₀1, hy₀2] at hQ0
            exact absurd (show (1 : ZMod 2) = 0 by
              linear_combination hQ0 - f2_add_self_h (hyperbolicQ (ZMod 2) b v₁) - f2_add_self_h (hyperbolicQ (ZMod 2) b v₂))
              (by decide)
          have hL2_surj : Function.Surjective L2 := by
            have h1_ne : ∃ w : W α, hyperbolicPolar (ZMod 2) b v₁ w.1 ≠ 0 := by
              by_contra h; push Not at h; exact hv1_not (hperp ▸ fun w hw => h ⟨w, hw⟩)
            have h2_ne : ∃ w : W α, hyperbolicPolar (ZMod 2) b v₂ w.1 ≠ 0 := by
              by_contra h; push Not at h; exact hv2_not (hperp ▸ fun w hw => h ⟨w, hw⟩)
            have h12_ne : ∃ w : W α, hyperbolicPolar (ZMod 2) b (v₁ + v₂) w.1 ≠ 0 := by
              by_contra h; push Not at h; exact hv12_not (hperp ▸ fun w hw => h ⟨w, hw⟩)
            -- Range of `L2` has dimension `≥ 2` (cannot be contained in any of the 3 proper 1-dim subspaces of `𝔽₂²`)!
            have hrk : finrank (ZMod 2) (LinearMap.range L2) = 2 := by
              have hle : finrank (ZMod 2) (LinearMap.range L2) ≤ 2 := by
                have h := Submodule.finrank_le (LinearMap.range L2); simpa using h
              by_contra hne2
              have hle1 : finrank (ZMod 2) (LinearMap.range L2) ≤ 1 := by omega
              have hcard_rg : Fintype.card (LinearMap.range L2) ≤ 2 := by
                rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
                exact (Nat.pow_le_pow_right (by omega) hle1).trans (by norm_num)
              obtain ⟨w₁, hw₁⟩ := h1_ne; obtain ⟨w₂, hw₂⟩ := h2_ne; obtain ⟨w₃, hw₃⟩ := h12_ne
              have h1v : (L2 w₁).1 = 1 := (zmod2_cases_h _).resolve_left hw₁
              have h2v : (L2 w₂).2 = 1 := (zmod2_cases_h _).resolve_left hw₂
              have h3v : (L2 w₃).1 + (L2 w₃).2 = 1 := by
                have h := (zmod2_cases_h _).resolve_left hw₃
                simpa [L2, map_add, LinearMap.add_apply] using h
              -- `0`, `L2 w₁`, and another nonzero vector (either `L2 w₂` or `L2 w₃`) give 3 distinct points in range!
              have hne10 : (⟨L2 w₁, ⟨w₁, rfl⟩⟩ : LinearMap.range L2) ≠ 0 := fun h => by
                have := congrArg (fun p : LinearMap.range L2 => p.1.1) h; simp [h1v] at this
              have hother : ∃ u : LinearMap.range L2, u ≠ 0 ∧ u ≠ ⟨L2 w₁, ⟨w₁, rfl⟩⟩ := by
                by_cases h12eq : L2 w₁ = L2 w₂
                · refine ⟨⟨L2 w₃, ⟨w₃, rfl⟩⟩, fun h => ?_, fun h => ?_⟩
                  · have := congrArg Subtype.val h; simp only [ZeroMemClass.coe_zero] at this
                    rw [this] at h3v; simp at h3v
                  · have heq : L2 w₃ = L2 w₁ := congrArg Subtype.val h
                    have h1' : (L2 w₁).2 = 1 := by rw [h12eq, h2v]
                    rw [heq, h1v, h1'] at h3v; exact absurd h3v (by decide)
                · exact ⟨⟨L2 w₂, ⟨w₂, rfl⟩⟩, fun h => by
                    have := congrArg (fun p : LinearMap.range L2 => p.1.2) h; simp [h2v] at this,
                    fun h => h12eq (congrArg Subtype.val h).symm⟩
              obtain ⟨u, hu0, hu1⟩ := hother
              have h3le : 3 ≤ Fintype.card (LinearMap.range L2) := by
                have hsub : ({0, ⟨L2 w₁, ⟨w₁, rfl⟩⟩, u} : Finset (LinearMap.range L2)) ⊆ Finset.univ := Finset.subset_univ _
                have hcard3 : ({0, ⟨L2 w₁, ⟨w₁, rfl⟩⟩, u} : Finset (LinearMap.range L2)).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair hu1.symm]
                  simp [hne10.symm, hu0.symm]
                exact hcard3 ▸ (Finset.card_le_card hsub)
              omega
            exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [hrk]; simp))
          have hker_dim : finrank (ZMod 2) (LinearMap.ker L2) = b - 2 := by
            have hrn := LinearMap.finrank_range_add_finrank_ker L2
            have hcod : finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by simp
            rw [LinearMap.range_eq_top.mpr hL2_surj, finrank_top, hcod, hdim α hαI] at hrn; omega
          have hcard_le : Comp.card ≤ Fintype.card (LinearMap.ker L2) :=
            Finset.card_le_card_of_injOn (fun y => if h : y ∈ Comp then
                ⟨⟨y - y₀, by
                  have hyS := (Finset.mem_filter.mp h).2.1
                  rw [show y - y₀ = (y - z α) - (y₀ - z α) by abel]; exact (W α).sub_mem hyS hy₀S⟩,
                  Prod.ext (by
                    have hy1 := (Finset.mem_filter.mp h).2.2.1
                    change hyperbolicPolar (ZMod 2) b v₁ (y - y₀) = 0; rw [map_sub, hy1, hy₀1, sub_self])
                    (by
                    have hy2 := (Finset.mem_filter.mp h).2.2.2
                    change hyperbolicPolar (ZMod 2) b v₂ (y - y₀) = 0; rw [map_sub, hy2, hy₀2, sub_self])⟩
              else 0)
              (fun _ _ => Finset.mem_univ _)
              (fun y₁ hy₁ y₂ hy₂ hEq => by
                simp only [Finset.mem_coe] at hy₁ hy₂
                simp only [hy₁, hy₂, ↓reduceDIte] at hEq
                exact sub_left_inj.mp (congrArg (fun p : LinearMap.ker L2 => p.1.1) hEq))
          rw [Module.card_eq_pow_finrank (K := ZMod 2), hker_dim, ZMod.card] at hcard_le; exact hcard_le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hneC, Finset.card_empty]; exact Nat.zero_le _
      have hun := Finset.card_union_le (U.filter fun y => y ∈ affineSheetSet (z α) (W α)) Comp
      rw [← hA_sub, hA_card] at hun
      have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
        conv_lhs => rw [show b = (b - 2) + 2 by omega, pow_add]
        ring
      omega
    -- Sum over `I = I1 ⊔ I2 ⊔ Irest`!
    have hsum_split : ∑ α ∈ I, (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card =
        ∑ α ∈ I1, (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card +
        ∑ α ∈ I2, (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card +
        ∑ α ∈ Irest, (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card := by
      have hU12 : Disjoint (I1 ∪ I2) Irest := Finset.disjoint_left.mpr fun α h12 hr => by
        have hr' := (Finset.mem_filter.mp hr).2
        rcases Finset.mem_union.mp h12 with ha1 | ha2
        · exact hr'.1 (Finset.mem_filter.mp ha1).2
        · exact hr'.2 (Finset.mem_filter.mp ha2).2
      rw [← Finset.sum_union hdisj12, ← Finset.sum_union hU12]
      congr 1; ext α; simp only [I1, I2, Irest, Finset.mem_union, Finset.mem_filter]; tauto
    have hlb : s * 2 ^ (b - 1) + s * 2 ^ (b - 1) + Irest.card * (3 * 2 ^ (b - 2)) ≤ U.card := by
      rw [← hsum_eq, hsum_split]
      have hA : s * 2 ^ (b - 1) ≤ ∑ α ∈ I1, (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card := by
        calc s * 2 ^ (b - 1) = I1.card * 2 ^ (b - 1) := by rw [hcv1]
          _ = ∑ _α ∈ I1, 2 ^ (b - 1) := by simp
          _ ≤ _ := Finset.sum_le_sum hI1_each
      have hB : s * 2 ^ (b - 1) ≤ ∑ α ∈ I2, (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card := by
        calc s * 2 ^ (b - 1) = I2.card * 2 ^ (b - 1) := by rw [hcv2]
          _ = ∑ _α ∈ I2, 2 ^ (b - 1) := by simp
          _ ≤ _ := Finset.sum_le_sum hI2_each
      have hC : Irest.card * (3 * 2 ^ (b - 2)) ≤ ∑ α ∈ Irest, (U.filter fun y => y ∈ affineSheetSet (z α) (W α)).card := by
        calc Irest.card * (3 * 2 ^ (b - 2)) = ∑ _α ∈ Irest, (3 * 2 ^ (b - 2)) := by simp
          _ ≤ _ := Finset.sum_le_sum hIrest_each
      omega
    rw [hU_card] at hlb
    have hIrest_eq : Irest.card + s = 2 ^ (b - 1) := by
      change I1.card = s at hcv1; change I2.card = s at hcv2; omega
    have hpow1 : 2 ^ (b - 1) = 2 * 2 ^ (b - 2) := by rw [show b - 1 = (b - 2) + 1 by omega, pow_succ']
    have hpow2 : 2 ^ (2 * b - 3) = 2 ^ (b - 1) * 2 ^ (b - 2) := by rw [← pow_add]; congr 1; omega
    have hLHS : s * 2 ^ (b - 1) + s * 2 ^ (b - 1) + Irest.card * (3 * 2 ^ (b - 2)) =
        (3 * 2 ^ (b - 1) + s) * 2 ^ (b - 2) := by
      have h1 : (Irest.card + s) * (3 * 2 ^ (b - 2)) = 2 ^ (b - 1) * (3 * 2 ^ (b - 2)) := by rw [hIrest_eq]
      rw [hpow1] at h1 ⊢; nlinarith
    have hRHS : 3 * 2 ^ (2 * b - 3) + 2 ^ (b - 2) = (3 * 2 ^ (b - 1) + 1) * 2 ^ (b - 2) := by
      rw [hpow2]; ring
    rw [hLHS, hRHS] at hlb
    have hle := Nat.le_of_mul_le_mul_right hlb (by positivity : 0 < 2 ^ (b - 2))
    omega
  have hVs_iso : Vs ≤ hypPerp Vs := by
    have hC_ker : ∀ v₁ ∈ Cs, Vs ≤ LinearMap.ker (hyperbolicPolar (ZMod 2) b v₁) := fun v₁ h1 =>
      Submodule.span_le.mpr fun v₂ h2 => hCs_orth v₁ h1 v₂ h2
    intro u hu
    have hu_ker : Vs ≤ LinearMap.ker (hyperbolicPolar (ZMod 2) b u) :=
      Submodule.span_le.mpr fun v₁ h1 => by
        change hyperbolicPolar (ZMod 2) b u v₁ = 0; rw [hyperbolicPolar_symm]; exact hC_ker v₁ h1 hu
    exact fun v hv => hu_ker hv
  have hVs_dim : finrank (ZMod 2) Vs ≤ b := by
    have hsum : finrank (ZMod 2) Vs + finrank (ZMod 2) (hypPerp Vs) = 2 * b := finrank_add_finrank_hypPerp Vs
    have hmono : finrank (ZMod 2) Vs ≤ finrank (ZMod 2) (hypPerp Vs) := Submodule.finrank_mono hVs_iso
    omega
  have hCs_card : Cs.card ≤ 2 ^ b - 1 := by
    have hsub : Cs ⊆ (Finset.univ.filter fun v : V => v ∈ Vs).erase 0 := fun v hv =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span hv⟩⟩
    calc Cs.card ≤ ((Finset.univ.filter fun v : V => v ∈ Vs).erase 0).card := Finset.card_le_card hsub
      _ = 2 ^ finrank (ZMod 2) Vs - 1 := by rw [card_sub_nz_h Vs, ZMod.card]
      _ ≤ 2 ^ b - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hVs_dim) 1
  refine ⟨hVs_iso, hVs_dim, hCs_card, fun hVs_eq p₁ p₂ hp1Q hp2Q hm1 hm2 => ?_⟩
  change finrank (ZMod 2) Vs = b at hVs_eq
  change p₁ - p₂ ∈ Vs
  have hVs_perp : hypPerp Vs = Vs := by
    have hsum : finrank (ZMod 2) Vs + finrank (ZMod 2) (hypPerp Vs) = 2 * b := finrank_add_finrank_hypPerp Vs
    have hdim_eq : finrank (ZMod 2) Vs = finrank (ZMod 2) (hypPerp Vs) := by omega
    exact (Submodule.eq_of_le_of_finrank_eq hVs_iso hdim_eq).symm
  rw [← hVs_perp]
  have hker : Vs ≤ LinearMap.ker (hyperbolicPolar (ZMod 2) b (p₁ - p₂)) :=
    Submodule.span_le.mpr fun v hv => by
      change hyperbolicPolar (ZMod 2) b (p₁ - p₂) v = 0
      rw [hyperbolicPolar_symm, map_sub]
      have h1 : hyperbolicPolar (ZMod 2) b v p₁ = hyperbolicQ (ZMod 2) b v := by
        by_contra hne
        have hpol : hyperbolicPolar (ZMod 2) b v p₁ = hyperbolicQ (ZMod 2) b v + 1 := by
          rcases zmod2_cases_h (hyperbolicPolar (ZMod 2) b v p₁) with a | a <;>
          rcases zmod2_cases_h (hyperbolicQ (ZMod 2) b v) with c | c <;> simp_all
          decide
        have := hCs_m1 v hv p₁ hp1Q hpol; change m p₁ ≥ 2 at hm1; omega
      have h2 : hyperbolicPolar (ZMod 2) b v p₂ = hyperbolicQ (ZMod 2) b v := by
        by_contra hne
        have hpol : hyperbolicPolar (ZMod 2) b v p₂ = hyperbolicQ (ZMod 2) b v + 1 := by
          rcases zmod2_cases_h (hyperbolicPolar (ZMod 2) b v p₂) with a | a <;>
          rcases zmod2_cases_h (hyperbolicQ (ZMod 2) b v) with c | c <;> simp_all
          decide
        have := hCs_m1 v hv p₂ hp2Q hpol; change m p₂ ≥ 2 at hm2; omega
      rw [h1, h2, sub_self]
  exact fun w hw => hker hw

open Classical in
/-- Universal `𝔽₂` linear-meets-affine theorem: EVERY `b`-dim totally singular linear subspace `U ⊆ Q_b⁻¹(0)`
intersects EVERY `b`-dim affine sheet `A = z + W ⊆ Q_b⁻¹(0)` in a nonempty translate of `U ⊓ W`,
hence `|U ∩ A| = 2 ^ finrank (U ⊓ W) ≥ 1`! -/
private lemma f2_linear_meets_affine_card {b : ℕ}
    (U : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hdU : finrank (ZMod 2) U = b)
    (hQU : ∀ u ∈ U, hyperbolicQ (ZMod 2) b u = 0)
    (z : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hdW : finrank (ZMod 2) W = b)
    (hQW : ∀ w ∈ W, hyperbolicQ (ZMod 2) b (z + w) = 0) :
    (Finset.univ.filter fun p : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      p ∈ U ∧ p ∈ affineSheetSet z W).card = 2 ^ finrank (ZMod 2) ↥(U ⊓ W) := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  have hQz : hyperbolicQ (ZMod 2) b z = 0 := by simpa using hQW 0 W.zero_mem
  have hisoU : U ≤ hypPerp U := (hyperbolic_const_sheet_totally_isotropic 0 U 0 (by simpa using hQU)).1
  have hisoW : W ≤ hypPerp W := (hyperbolic_const_sheet_totally_isotropic z W 0 hQW).1
  have hperpW : hypPerp W = W :=
    (Submodule.eq_of_le_of_finrank_eq hisoW (by have := finrank_add_finrank_hypPerp W; omega)).symm
  -- Consider `φ : U →ₗ (W →ₗ 𝔽₂)` (`u ↦ (w ↦ B(u, w))`): `ker φ = U ⊓ W`, so `range φ = { f | ∀ w ∈ U ⊓ W, f w = 0 }`!
  let φ : U →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun u => (hyperbolicPolar (ZMod 2) b u.1).comp W.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [map_add]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [map_smul] }
  let Ann : Submodule (ZMod 2) (W →ₗ[ZMod 2] ZMod 2) :=
    { carrier := { f | ∀ w : W, w.1 ∈ U → f w = 0 }
      zero_mem' := fun _ _ => rfl
      add_mem' := fun h1 h2 w hw => by simp [h1 w hw, h2 w hw]
      smul_mem' := fun c _ h1 w hw => by simp [h1 w hw] }
  have hrg_le : LinearMap.range φ ≤ Ann := by
    rintro _ ⟨u, rfl⟩ w hwU
    exact hisoU u.2 w.1 hwU
  have hker_dim : finrank (ZMod 2) (LinearMap.ker φ) = finrank (ZMod 2) ↥(U ⊓ W) := by
    let e : LinearMap.ker φ ≃ₗ[ZMod 2] ↥(U ⊓ W) :=
      { toFun := fun u => ⟨u.1.1, u.1.2, by
          suffices hmem : u.1.1 ∈ hypPerp W by rwa [hperpW] at hmem
          intro w hw
          have h : hyperbolicPolar (ZMod 2) b u.1.1 w = 0 := LinearMap.congr_fun u.2 ⟨w, hw⟩
          exact h⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, LinearMap.ext fun w => by
          change hyperbolicPolar (ZMod 2) b x.1 w.1 = 0; exact hisoW x.2.2 w.1 w.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact LinearEquiv.finrank_eq e
  have hrg_dim : finrank (ZMod 2) (LinearMap.range φ) = b - finrank (ZMod 2) ↥(U ⊓ W) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hdU, hker_dim] at hrn; omega
  have hAnn_dim : finrank (ZMod 2) Ann = b - finrank (ZMod 2) ↥(U ⊓ W) := by
    let incl : ↥(U ⊓ W) →ₗ[ZMod 2] ↥W := Submodule.inclusion inf_le_right
    let rest : (W →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (↥(U ⊓ W) →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun f => f.comp incl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrest_ker : LinearMap.ker rest = Ann := by
      ext f; simp only [LinearMap.mem_ker, LinearMap.ext_iff, rest, incl, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearMap.zero_apply, Submodule.inclusion_apply, Subtype.forall, Ann,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      exact ⟨fun h w hwW hwU => h w ⟨hwU, hwW⟩, fun h w ⟨hwU, hwW⟩ => h w hwW hwU⟩
    have hrest_surj : Function.Surjective rest := fun g => by
      have hker_incl : LinearMap.ker incl = ⊥ :=
        LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective inf_le_right)
      obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective incl hker_incl
      exact ⟨g.comp L, LinearMap.ext fun w => by
        have hLw : L (incl w) = w := LinearMap.congr_fun hL w
        change g (L (incl w)) = g w; rw [hLw]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker rest
    rw [LinearMap.range_eq_top.mpr hrest_surj, finrank_top, hrest_ker,
      Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_self, mul_one, mul_one,
      hdW] at hrn; omega
  have hrg_eq : LinearMap.range φ = Ann := Submodule.eq_of_le_of_finrank_eq hrg_le (by omega)
  let f₀ : W →ₗ[ZMod 2] ZMod 2 := (hyperbolicPolar (ZMod 2) b z).comp W.subtype
  have hf₀_mem : f₀ ∈ LinearMap.range φ := by
    rw [hrg_eq]; intro w hwU
    change hyperbolicPolar (ZMod 2) b z w.1 = 0
    have h1 := hQW w.1 w.2
    rw [hyperbolicQ_add, hQz, zero_add, hQU w.1 hwU, add_zero] at h1; exact h1
  obtain ⟨u₀, hu₀⟩ := hf₀_mem
  have hu₀_in : u₀.1 ∈ affineSheetSet z W := by
    change u₀.1 - z ∈ W; rw [← hperpW]
    intro w hw
    have h1 := LinearMap.congr_fun hu₀ ⟨w, hw⟩
    change hyperbolicPolar (ZMod 2) b u₀.1 w = hyperbolicPolar (ZMod 2) b z w at h1
    change hyperbolicPolar (ZMod 2) b (u₀.1 - z) w = 0
    rw [map_sub, LinearMap.sub_apply, h1, sub_self]
  have hbij : (Finset.univ.filter fun p : V => p ∈ U ∧ p ∈ affineSheetSet z W).card =
      Fintype.card ↥(U ⊓ W) :=
    Finset.card_bij (fun p hp => ⟨p - u₀.1,
        U.sub_mem (Finset.mem_filter.mp hp).2.1 u₀.2,
        by rw [show p - u₀.1 = (p - z) - (u₀.1 - z) by abel]
           exact W.sub_mem (Finset.mem_filter.mp hp).2.2 hu₀_in⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun x _ => ⟨u₀.1 + x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        U.add_mem u₀.2 x.2.1,
        by change (u₀.1 + x.1) - z ∈ W; rw [show (u₀.1 + x.1) - z = (u₀.1 - z) + x.1 by abel]
           exact W.add_mem hu₀_in x.2.2⟩, Subtype.ext (add_sub_cancel_left u₀.1 x.1)⟩)
  rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- Shift-automorphism on `Q_b⁻¹(0)` over `𝔽₂`: given `p ∈ Q_b⁻¹(0)`, constructs `Φ : V ≃ₗ V`
preserving `Q_b(p + Φ w) = Q_b(w)`. -/
private lemma exists_shift_equiv_f2_pt {b : ℕ}
    (p : (Fin b → ZMod 2) × (Fin b → ZMod 2)) (hpQ : hyperbolicQ (ZMod 2) b p = 0) :
    ∃ Φ : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) ≃ₗ[ZMod 2] ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      ∀ w, hyperbolicQ (ZMod 2) b (p + Φ w) = hyperbolicQ (ZMod 2) b w := by
  classical
  let U0 : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    Submodule.span (ZMod 2) ({p} : Set _)
  have hU0 : ∀ u ∈ U0, hyperbolicQ (ZMod 2) b u = 0 := fun u hu => by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩; rw [hyperbolicQ_smul, hpQ, mul_zero]
  obtain ⟨Wref, hd, hle, hQref⟩ := hyperbolic_linear_extends_to_max_h U0 hU0
  have hp_ref : p ∈ Wref := hle (Submodule.subset_span (Set.mem_singleton p))
  have hQ : ∀ w ∈ Wref, hyperbolicQ (ZMod 2) b (p + w) = 0 := fun w hw => hQref (p + w) (Wref.add_mem hp_ref hw)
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
    rw [hyperbolicPolar_self, two_mul]; exact f2_add_self_h _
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
      rw [hs1, hs2, add_zero]; exact f2_add_self_h _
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
      have h := hQ (e j) (he_mem j); rw [hyperbolicQ_add, hpQ, zero_add] at h; exact h
    have hc2 : c * c = c := by rcases zmod2_cases_h c with h | h <;> rw [h] <;> decide
    rw [show p + f' j = (p + f j) + c • e j by simp only [f', c]; abel,
      hyperbolicQ_add, hyperbolicQ_smul, map_add, LinearMap.add_apply, map_smul, smul_eq_mul,
      map_smul, smul_eq_mul, hyperbolicPolar_symm (f j) (e j), hef j j]
    simp only [↓reduceIte, mul_one, hc2]
    have h1 : c * hyperbolicPolar (ZMod 2) b p (e j) + c * hyperbolicQ (ZMod 2) b (e j) = 0 := by
      rw [← mul_add, hpe, mul_zero]
    linear_combination h1 + f2_add_self_h c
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
    | empty => simpa using hpQ
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, show p + (y a • f' a + ∑ j ∈ s, y j • f' j) =
        (p + ∑ j ∈ s, y j • f' j) + y a • f' a by abel, hyperbolicQ_add, ih, zero_add]
      have hpol_s : hyperbolicPolar (ZMod 2) b (p + ∑ j ∈ s, y j • f' j) (y a • f' a) =
          y a * hyperbolicPolar (ZMod 2) b p (f' a) := by
        simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hff', mul_zero, Finset.sum_const_zero, add_zero]
      rw [hpol_s, hyperbolicQ_smul]; rcases zmod2_cases_h (y a) with hy | hy
      · simp [hy]
      · rw [hy, one_mul, one_mul, one_mul]; have h := hQf' a; rw [hyperbolicQ_add, hpQ, zero_add] at h; exact h
  let u := ∑ i : Fin b, w.1 i • e i; let v := ∑ j : Fin b, w.2 j • f' j
  have hQu : hyperbolicQ (ZMod 2) b (p + u) = 0 := hQ u (Submodule.sum_mem Wref fun i _ => Wref.smul_mem _ (he_mem i))
  have hQv : hyperbolicQ (ZMod 2) b (p + v) = 0 := hQ_sum_f' Finset.univ w.2
  have hQadd_p : hyperbolicQ (ZMod 2) b (p + (u + v)) =
      hyperbolicQ (ZMod 2) b (p + u) + hyperbolicQ (ZMod 2) b (p + v) +
      hyperbolicQ (ZMod 2) b p + hyperbolicPolar (ZMod 2) b u v := by
    have h1 := hyperbolicQ_add (p + u) v; have h2 := hyperbolicQ_add p v
    rw [show p + (u + v) = (p + u) + v by abel, h1, map_add, LinearMap.add_apply, h2]
    linear_combination -f2_add_self_h (hyperbolicQ (ZMod 2) b p)
  change hyperbolicQ (ZMod 2) b (p + (u + v)) = dotProduct w.1 w.2
  rw [hQadd_p, hQu, hQv, hpQ, zero_add, zero_add, zero_add]
  simp only [u, v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hef', dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji; simp [hji]
  · intro hm; exact absurd (Finset.mem_univ i) hm

open Classical in
/-- **Track 41 Front B Flagship (`Q_5⁻¹(0)` over `𝔽₂` `n = 19` Multiplicity Ceiling `≤ 17`):**
In ANY 19-sheet affine cover `(I, z, W)` of `Q_5⁻¹(0)` over `𝔽₂`, NO point lies in 18 (or 19) sheets:
every point in `Q_5⁻¹(0)` has multiplicity `≤ 17`! Combined with Track 37's lower bound `≥ 6` (on dim-5
sheets, to which every cover extends by `Track37.hyperbolic_f2_affine_sheet_extends_to_dim_b`), this
strictly narrows the hypothetical 19-sheet affine multiplicity window from `[6, 18]` to **`[6, 17]`**! -/
theorem ip_f2_b5_affine19_mult_le_17 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hcard : I.card = 19)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
      hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 →
      (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card ≤ 17 := by
  let V := (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)
  -- First extend every sheet to dim 5 (only increases multiplicities)!
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) V,
      α ∈ I → finrank (ZMod 2) W' = 5 ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) 5 (z α + w) = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ⟩ := hyperbolic_f2_affine_sheet_extends_to_dim_b (z α) (W α) (hin α hα)
      exact ⟨W', fun _ => ⟨hd, hle, hQ⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext
  intro p₀ hp₀Q
  by_contra hgt; push Not at hgt
  have hge18 : 18 ≤ (I.filter fun α => p₀ ∈ affineSheetSet (z α) (W' α)).card := by
    have hsub : I.filter (fun α => p₀ ∈ affineSheetSet (z α) (W α)) ⊆
        I.filter (fun α => p₀ ∈ affineSheetSet (z α) (W' α)) := fun α hα => by
      have ⟨hαI, hpA⟩ := Finset.mem_filter.mp hα
      exact Finset.mem_filter.mpr ⟨hαI, (hW' α hαI).2.1 hpA⟩
    exact (by omega : 18 ≤ (I.filter fun α => p₀ ∈ affineSheetSet (z α) (W α)).card).trans (Finset.card_le_card hsub)
  have hcov' : ∀ p : V, hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W' α) := fun p hp => by
    obtain ⟨α, hαI, hpA⟩ := hcov p hp; exact ⟨α, hαI, (hW' α hαI).2.1 hpA⟩
  have hle18 := (ip_f2_b5_affine19_mult_window I z W' hcard (fun α hα => (hW' α hα).2.2) hcov').1 p₀ hp₀Q
  have heq18 : (I.filter fun α => p₀ ∈ affineSheetSet (z α) (W' α)).card = 18 := by omega
  -- Shift `p₀ ↦ 0` via `Φ : V ≃ₗ V` with `Q_5(p₀ + Φ w) = Q_5(w)`!
  obtain ⟨Φ, hΦ⟩ := exists_shift_equiv_f2_pt p₀ hp₀Q
  let z' : ι → V := fun α => Φ.symm (z α - p₀)
  let W'' : ι → Submodule (ZMod 2) V := fun α => (W' α).map Φ.symm.toLinearMap
  have hdim'' : ∀ α ∈ I, finrank (ZMod 2) (W'' α) = 5 := fun α hα => by
    rw [LinearEquiv.finrank_map_eq, (hW' α hα).1]
  have hmem_iff : ∀ α (w : V), w ∈ affineSheetSet (z' α) (W'' α) ↔ p₀ + Φ w ∈ affineSheetSet (z α) (W' α) := fun α w => by
    change w - Φ.symm (z α - p₀) ∈ (W' α).map Φ.symm.toLinearMap ↔ (p₀ + Φ w) - z α ∈ W' α
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, hEq⟩
      have h1 := congrArg Φ hEq
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_sub] at h1
      have h2 : (p₀ + Φ w) - z α = u := by
        calc (p₀ + Φ w) - z α = Φ w - (z α - p₀) := by abel
          _ = u := h1.symm
      rwa [h2]
    · intro hu; refine ⟨(p₀ + Φ w) - z α, hu, ?_⟩
      apply Φ.injective; simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_sub]; abel
  have hin'' : ∀ α ∈ I, ∀ w ∈ W'' α, hyperbolicQ (ZMod 2) 5 (z' α + w) = 0 := fun α hα w hw => by
    rw [← hΦ (z' α + w)]
    have hmem : z' α + w ∈ affineSheetSet (z' α) (W'' α) := by change (z' α + w) - z' α ∈ W'' α; simpa using hw
    have hmem' := (hmem_iff α (z' α + w)).mp hmem
    have h := (hW' α hα).2.2 _ hmem'; rwa [add_sub_cancel] at h
  have hcov'' : ∀ p : V, hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z' α) (W'' α) := fun p hp => by
    obtain ⟨α, hαI, hmem⟩ := hcov' (p₀ + Φ p) (by rw [hΦ p, hp])
    exact ⟨α, hαI, (hmem_iff α p).mpr hmem⟩
  -- Now 18 sheets contain `0` (`Ilin`) and 1 sheet (`α₁`) avoids `0`!
  let Ilin := I.filter fun α => (0 : V) ∈ affineSheetSet (z' α) (W'' α)
  let Inon := I.filter fun α => (0 : V) ∉ affineSheetSet (z' α) (W'' α)
  have hIlin_card : Ilin.card = 18 := by
    have hEq : Ilin = I.filter fun α => p₀ ∈ affineSheetSet (z α) (W' α) := by
      ext α; simp only [Ilin, Finset.mem_filter, hmem_iff, map_zero, add_zero]
    rw [hEq, heq18]
  have hInon_card : Inon.card = 1 := by
    have hp := card_filter_add_not_h I (fun α => (0 : V) ∈ affineSheetSet (z' α) (W'' α))
    change Ilin.card + Inon.card = I.card at hp; omega
  obtain ⟨α₁, hα₁_eq⟩ := Finset.card_eq_one.mp hInon_card
  have hα₁_in : α₁ ∈ Inon := hα₁_eq ▸ Finset.mem_singleton_self α₁
  have hα₁_I : α₁ ∈ I := (Finset.mem_filter.mp hα₁_in).1
  have hα₁_not0 : (0 : V) ∉ affineSheetSet (z' α₁) (W'' α₁) := (Finset.mem_filter.mp hα₁_in).2
  have hIlin_lin : ∀ α ∈ Ilin, ∀ p : V, p ∈ affineSheetSet (z' α) (W'' α) ↔ p ∈ W'' α := fun α hα p => by
    have h0 : (0 : V) - z' α ∈ W'' α := (Finset.mem_filter.mp hα).2
    have hzW : z' α ∈ W'' α := by simpa using (W'' α).neg_mem h0
    change p - z' α ∈ W'' α ↔ p ∈ W'' α
    exact ⟨fun h => by simpa using (W'' α).add_mem h hzW, fun h => (W'' α).sub_mem h hzW⟩
  have hIlin_Q : ∀ α ∈ Ilin, ∀ w ∈ W'' α, hyperbolicQ (ZMod 2) 5 w = 0 := fun α hα w hw => by
    have hαI := (Finset.mem_filter.mp hα).1
    have hmem : w ∈ affineSheetSet (z' α) (W'' α) := (hIlin_lin α hα w).mpr hw
    have h := hin'' α hαI _ hmem; rwa [add_sub_cancel] at h
  -- Key sets and multiplicity functions on `Fnz = Q_5⁻¹(0) \ {0}` (`|Fnz| = 527`) and `A₁` (`|A₁| = 32`)!
  let Fnz : Finset V := Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) 5 p = 0 ∧ p ≠ 0
  let A₁ : Finset V := Finset.univ.filter fun p : V => p ∈ affineSheetSet (z' α₁) (W'' α₁)
  let m : V → ℕ := fun p => (I.filter fun α => p ∈ affineSheetSet (z' α) (W'' α)).card
  let mlin : V → ℕ := fun p => (Ilin.filter fun α => p ∈ W'' α).card
  have hA₁_card : A₁.card = 32 := by rw [card_affineSheet_h, hdim'' α₁ hα₁_I, ZMod.card]; norm_num
  have hA₁_sub : A₁ ⊆ Fnz := fun p hp => by
    have hpA : p ∈ affineSheetSet (z' α₁) (W'' α₁) := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun h0 => hα₁_not0 (h0 ▸ hpA)⟩
    have h := hin'' α₁ hα₁_I _ hpA; rwa [add_sub_cancel] at h
  have hFnz_card : Fnz.card = 527 := by
    have hF0 : (Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) 5 p = 0).card = 528 := by
      have h0 := hyperbolic_fiber0_card_general (K := ZMod 2) (b := 5) (by omega)
      rw [ZMod.card] at h0; norm_num at h0
      rw [← h0]
      exact Finset.card_bij (fun p _ => p)
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun _ _ _ _ h => h)
        (fun p hp => ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
    have h0_mem : (0 : V) ∈ Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) 5 p = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : Fnz = (Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) 5 p = 0).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0]
  have hm_eq_mlin : ∀ p : V, m p = mlin p + if p ∈ A₁ then 1 else 0 := fun p => by
    have hpartI : I.filter (fun α => p ∈ affineSheetSet (z' α) (W'' α)) =
        (Ilin.filter fun α => p ∈ affineSheetSet (z' α) (W'' α)) ∪
        (Inon.filter fun α => p ∈ affineSheetSet (z' α) (W'' α)) := by
      ext α; simp only [Ilin, Inon, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (Ilin.filter fun α => p ∈ affineSheetSet (z' α) (W'' α))
        (Inon.filter fun α => p ∈ affineSheetSet (z' α) (W'' α)) :=
      Finset.disjoint_left.mpr fun α h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have h1 : (Ilin.filter fun α => p ∈ affineSheetSet (z' α) (W'' α)) = Ilin.filter fun α => p ∈ W'' α := by
      ext α; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hα, hpA⟩ => ⟨hα, (hIlin_lin α hα p).mp hpA⟩, fun ⟨hα, hpW⟩ => ⟨hα, (hIlin_lin α hα p).mpr hpW⟩⟩
    have h2 : (Inon.filter fun α => p ∈ affineSheetSet (z' α) (W'' α)).card = if p ∈ A₁ then 1 else 0 := by
      rw [hα₁_eq]; by_cases hpA : p ∈ A₁
      · have hpA' : p ∈ affineSheetSet (z' α₁) (W'' α₁) := (Finset.mem_filter.mp hpA).2
        simp only [Finset.filter_singleton, hpA, hpA', ↓reduceIte, Finset.card_singleton]
      · have hpA' : p ∉ affineSheetSet (z' α₁) (W'' α₁) := fun h => hpA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [Finset.filter_singleton, hpA, hpA', ↓reduceIte, Finset.card_empty]
    change (I.filter fun α => p ∈ affineSheetSet (z' α) (W'' α)).card = _
    rw [hpartI, Finset.card_union_of_disjoint hdisj, h1, h2]
  -- Every `p ∈ Fnz` has `mlin p ≤ c(p) ≤ 3`!
  have hmlin_le3 : ∀ p ∈ Fnz, mlin p ≤ 3 := fun p hp => by
    have hp0 : p ≠ 0 := (Finset.mem_filter.mp hp).2.2
    have ⟨hc_le, _⟩ := f2_odd_cover_excess_slice_eq (by omega) I z' W'' hdim'' hin'' hcov'' p hp0
    have hsub : Ilin.filter (fun α => p ∈ W'' α) ⊆ I.filter (fun α => p ∈ W'' α) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have h1 : mlin p ≤ (I.filter fun α => p ∈ W'' α).card := Finset.card_le_card hsub
    rw [hcard] at hc_le; norm_num at hc_le; omega
  -- Every linear sheet `α ∈ Ilin` hits `A₁` in `2^{dim(W'' α ⊓ W'' α₁)} ≥ 1` points!
  have hlin_hits_A₁ : ∀ α ∈ Ilin, 1 ≤ (A₁.filter fun p => p ∈ W'' α).card := fun α hα => by
    have hαI := (Finset.mem_filter.mp hα).1
    have hEq : A₁.filter (fun p => p ∈ W'' α) =
        Finset.univ.filter fun p : V => p ∈ W'' α ∧ p ∈ affineSheetSet (z' α₁) (W'' α₁) := by
      ext p; simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hEq, f2_linear_meets_affine_card (W'' α) (hdim'' α hαI) (hIlin_Q α hα) (z' α₁) (W'' α₁) (hdim'' α₁ hα₁_I) (hin'' α₁ hα₁_I)]
    exact Nat.one_le_pow _ 2 (by omega)
  have hsum_A₁_ge18 : 18 ≤ ∑ p ∈ A₁, mlin p := by
    have h1 : ∑ p ∈ A₁, mlin p = ∑ α ∈ Ilin, (A₁.filter fun p => p ∈ W'' α).card := sum_mult_eq_h _ _ _
    rw [h1]
    calc 18 = ∑ _α ∈ Ilin, 1 := by rw [Finset.sum_const, smul_eq_mul, hIlin_card, mul_one]
      _ ≤ ∑ α ∈ Ilin, (A₁.filter fun p => p ∈ W'' α).card := Finset.sum_le_sum hlin_hits_A₁
  -- Bound `u = |{ p ∈ A₁ | mlin p = 0 }| ≤ 26`!
  let U0 := A₁.filter fun p => mlin p = 0
  let Ahit := A₁.filter fun p => ¬ (mlin p = 0)
  have hU0_part : U0.card + Ahit.card = 32 := by rw [← hA₁_card]; exact card_filter_add_not_h A₁ _
  have hu_le26 : U0.card ≤ 26 := by
    have hsum_hit : ∑ p ∈ A₁, mlin p = ∑ p ∈ Ahit, mlin p := by
      rw [← Finset.sum_filter_add_sum_filter_not A₁ (fun p => mlin p = 0)]
      have h0 : ∑ p ∈ U0, mlin p = 0 := Finset.sum_eq_zero fun p hp => (Finset.mem_filter.mp hp).2
      rw [h0, zero_add]
    have hub : ∑ p ∈ Ahit, mlin p ≤ 3 * Ahit.card := calc
      ∑ p ∈ Ahit, mlin p ≤ ∑ _p ∈ Ahit, 3 := Finset.sum_le_sum fun p hp =>
        hmlin_le3 p (hA₁_sub (Finset.mem_filter.mp hp).1)
      _ = 3 * Ahit.card := by simp [mul_comm]
    omega
  -- Define `Tlin = { p ∈ Fnz | mlin p = 3 }`, prove `41 ≤ U0.card + Tlin.card`!
  let Tlin := Fnz.filter fun p => mlin p = 3
  have hmlin_ge1_outside : ∀ p ∈ Fnz, p ∉ U0 → 1 ≤ mlin p := fun p hp hpnot => by
    by_cases hpA : p ∈ A₁
    · by_contra h0; push Not at h0
      exact hpnot (Finset.mem_filter.mpr ⟨hpA, by omega⟩)
    · obtain ⟨α, hαI, hpS⟩ := hcov'' p (Finset.mem_filter.mp hp).2.1
      have hm1 : 1 ≤ m p := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hpS⟩⟩
      have h := hm_eq_mlin p; simp [hpA] at h; omega
  have hsum_mlin : ∑ p ∈ Fnz, mlin p = 558 := by
    rw [sum_mult_eq_h]
    have heach : ∀ α ∈ Ilin, (Fnz.filter fun p => p ∈ W'' α).card = 31 := fun α hα => by
      have hαI := (Finset.mem_filter.mp hα).1
      have hEq : Fnz.filter (fun p => p ∈ W'' α) = (Finset.univ.filter fun p : V => p ∈ W'' α).erase 0 := by
        ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hp0⟩, hpW⟩ => ⟨hp0, hpW⟩, fun ⟨hp0, hpW⟩ => ⟨⟨hIlin_Q α hα p hpW, hp0⟩, hpW⟩⟩
      rw [hEq, card_sub_nz_h (W'' α), hdim'' α hαI, ZMod.card]; norm_num
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hIlin_card]
  have hpair_lb144 : 144 ≤ ∑ p ∈ Fnz, mlin p * (mlin p - 1) := by
    let G0 := Ilin.filter fun α => finrank (ZMod 2) ↥(W'' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0
    let L0 := Ilin.filter fun α => ¬ (finrank (ZMod 2) ↥(W'' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0)
    have hGL : G0.card + L0.card = 18 := by rw [← hIlin_card]; exact card_filter_add_not_h Ilin _
    have hsame : ∀ α₁ ∈ Ilin, ∀ α₂ ∈ Ilin,
        finrank (ZMod 2) ↥(W'' α₁ ⊓ stdW0 (ZMod 2) 5) % 2 = finrank (ZMod 2) ↥(W'' α₂ ⊓ stdW0 (ZMod 2) 5) % 2 →
        1 ≤ (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card := fun α₁ h1 α₂ h2 hpar => by
      have hodd := hyperbolic_max_ts_inter_parity (W'' α₁) (W'' α₂) (hdim'' α₁ (Finset.mem_filter.mp h1).1)
        (hdim'' α₂ (Finset.mem_filter.mp h2).1) (hIlin_Q α₁ h1) (hIlin_Q α₂ h2)
      have hd1 : 1 ≤ finrank (ZMod 2) ↥(W'' α₁ ⊓ W'' α₂) := by
        have hpar' : finrank (ZMod 2) ↥(W'' α₁ ⊓ stdW0 (ZMod 2) 5) % 2 =
            finrank (ZMod 2) ↥(W'' α₂ ⊓ stdW0 (ZMod 2) 5) % 2 := hpar
        set s1 := finrank (ZMod 2) ↥(W'' α₁ ⊓ stdW0 (ZMod 2) 5)
        set s2 := finrank (ZMod 2) ↥(W'' α₂ ⊓ stdW0 (ZMod 2) 5)
        set w := finrank (ZMod 2) ↥(W'' α₁ ⊓ W'' α₂)
        change w % 2 = (5 + s1 + s2) % 2 at hodd
        omega
      have hEq : Fnz.filter (fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂) =
          (Finset.univ.filter fun p : V => p ∈ (W'' α₁ ⊓ W'' α₂ : Submodule (ZMod 2) V)).erase 0 := by
        ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]
        exact ⟨fun ⟨⟨_, hp0⟩, a, b⟩ => ⟨hp0, a, b⟩, fun ⟨hp0, a, b⟩ => ⟨⟨hIlin_Q α₁ h1 p a, hp0⟩, a, b⟩⟩
      rw [hEq, card_sub_nz_h (W'' α₁ ⊓ W'' α₂), ZMod.card]
      have : 2 ^ 1 ≤ 2 ^ finrank (ZMod 2) ↥(W'' α₁ ⊓ W'' α₂) := Nat.pow_le_pow_right (by omega) hd1; omega
    have hfam : ∀ A : Finset ι, A ⊆ Ilin →
        (∀ α₁ ∈ A, ∀ α₂ ∈ A, finrank (ZMod 2) ↥(W'' α₁ ⊓ stdW0 (ZMod 2) 5) % 2 =
          finrank (ZMod 2) ↥(W'' α₂ ⊓ stdW0 (ZMod 2) 5) % 2) →
        A.card * (A.card - 1) ≤ ∑ α₁ ∈ A, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card :=
      fun A hAI hpar => calc
        A.card * (A.card - 1) = ∑ α₁ ∈ A, ∑ _α₂ ∈ A.erase α₁, 1 := by
          rw [Finset.sum_congr rfl fun α₁ hα₁ => by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα₁]]
          simp
        _ ≤ ∑ α₁ ∈ A, ∑ α₂ ∈ A.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card :=
          Finset.sum_le_sum fun α₁ h1 => Finset.sum_le_sum fun α₂ h2 =>
            hsame α₁ (hAI h1) α₂ (hAI (Finset.mem_of_mem_erase h2)) (hpar α₁ h1 α₂ (Finset.mem_of_mem_erase h2))
        _ ≤ ∑ α₁ ∈ A, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ hAI)
    have hsum_gl : G0.card * (G0.card - 1) + L0.card * (L0.card - 1) ≤ ∑ p ∈ Fnz, mlin p * (mlin p - 1) := by
      rw [sum_mult_pair_eq_h]
      have hsplit : ∑ α₁ ∈ Ilin, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card =
          ∑ α₁ ∈ G0, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card +
          ∑ α₁ ∈ L0, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card :=
        (Finset.sum_filter_add_sum_filter_not Ilin _ _).symm
      rw [hsplit]
      exact Nat.add_le_add
        (hfam G0 (Finset.filter_subset _ _) fun α₁ h1 α₂ h2 =>
          (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        (hfam L0 (Finset.filter_subset _ _) fun α₁ h1 α₂ h2 => by
          have h1ne := (Finset.mem_filter.mp h1).2; have h2ne := (Finset.mem_filter.mp h2).2; omega)
    exact (sum_mul_pred_ge_144_h hGL).trans hsum_gl
  have hsum_u_T : 41 ≤ U0.card + Tlin.card := by
    have hpt : ∀ p ∈ Fnz, mlin p * (mlin p - 1) + 2 ≤ 2 * mlin p + (if p ∈ U0 then 2 else 0) + (if mlin p = 3 then 2 else 0) :=
      fun p hp => by
        have hle3 := hmlin_le3 p hp
        by_cases hpU : p ∈ U0
        · have hm0 : mlin p = 0 := (Finset.mem_filter.mp hpU).2; simp [hpU, hm0]
        · have hm1 := hmlin_ge1_outside p hp hpU
          simp only [hpU, ↓reduceIte, add_zero]
          interval_cases h : mlin p <;> decide
    have hU0_sub : U0 ⊆ Fnz := (Finset.filter_subset _ _).trans hA₁_sub
    have hsum_le : ∑ p ∈ Fnz, (mlin p * (mlin p - 1) + 2) ≤
        ∑ p ∈ Fnz, (2 * mlin p + (if p ∈ U0 then 2 else 0) + (if mlin p = 3 then 2 else 0)) :=
      Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_mlin, Finset.sum_const, smul_eq_mul, hFnz_card, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum_le
    have hEqU : Fnz.filter (fun p => p ∈ U0) = U0 := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hU0_sub h, h⟩⟩
    rw [hEqU] at hsum_le; change _ ≤ _ + _ + Tlin.card * 2 at hsum_le; omega
  -- Apply `f2_odd_cover_saturated_dirs_totally_isotropic` (`b = 5`, `s = 3`): `Tlin ⊆ C_3`, so `W_T = span(Tlin)` is totally singular!
  let C3 : Finset V := Finset.univ.filter fun v : V => v ≠ 0 ∧ (I.filter fun α => v ∈ W'' α).card = 3
  let V3 : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (C3 : Set V)
  have ⟨hV3_iso, _, _, _⟩ := f2_odd_cover_saturated_dirs_totally_isotropic (b := 5) (s := 3) (by omega) (by omega)
    I z' W'' (by rw [hcard]; norm_num) hdim'' hin'' hcov''
  have hTlin_sub_C3 : Tlin ⊆ C3 := fun p hp => by
    have ⟨hpF, hm3⟩ := Finset.mem_filter.mp hp
    have hp0 : p ≠ 0 := (Finset.mem_filter.mp hpF).2.2
    have ⟨hc_le, _⟩ := f2_odd_cover_excess_slice_eq (by omega) I z' W'' hdim'' hin'' hcov'' p hp0
    have hsub : Ilin.filter (fun α => p ∈ W'' α) ⊆ I.filter (fun α => p ∈ W'' α) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hge3 : 3 ≤ (I.filter fun α => p ∈ W'' α).card := hm3 ▸ Finset.card_le_card hsub
    rw [hcard] at hc_le; norm_num at hc_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0, by omega⟩
  let WT : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Tlin : Set V)
  have hWT_iso : WT ≤ hypPerp WT := fun u hu v hv =>
    hV3_iso (Submodule.span_mono (fun x hx => hTlin_sub_C3 hx) hu) v
      (Submodule.span_mono (fun x hx => hTlin_sub_C3 hx) hv)
  have hWT_Q : ∀ w ∈ WT, hyperbolicQ (ZMod 2) 5 w = 0 := fun w hw => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro p hp; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    · simp [hyperbolicQ, dotProduct]
    · intro x y hx hy hQx hQy; rw [hyperbolicQ_add, hQx, hQy, hWT_iso hx y hy]; ring
    · intro a x _ hQx; rw [hyperbolicQ_smul, hQx, mul_zero]
  have hWT_dim_le5 : finrank (ZMod 2) WT ≤ 5 :=
    (hyperbolic_const_sheet_totally_isotropic 0 WT 0 (fun w hw => by simpa using hWT_Q w hw)).2
  -- Branch on `finrank WT ≤ 4` vs `finrank WT = 5`!
  by_cases hWT_le4 : finrank (ZMod 2) WT ≤ 4
  · -- Case A (`finrank WT ≤ 4`): `|Tlin| ≤ 15` forces `u = 26`, `|Tlin| = 15`, `hit = 6`, `|A₁ ∩ WT| = 6`, impossible (power of 2)!
    have hT_le15 : Tlin.card ≤ 15 := by
      have hsub : Tlin ⊆ (Finset.univ.filter fun p : V => p ∈ WT).erase 0 := fun p hp =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span hp⟩⟩
      calc Tlin.card ≤ ((Finset.univ.filter fun p : V => p ∈ WT).erase 0).card := Finset.card_le_card hsub
        _ = 2 ^ finrank (ZMod 2) WT - 1 := by rw [card_sub_nz_h WT, ZMod.card]
        _ ≤ 2 ^ 4 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hWT_le4) 1
        _ = 15 := by norm_num
    have hu_eq26 : U0.card = 26 := by omega
    have hT_eq15 : Tlin.card = 15 := by omega
    have hAhit_eq6 : Ahit.card = 6 := by omega
    have hWT_eq4 : finrank (ZMod 2) WT = 4 := by
      have hsub : Tlin ⊆ (Finset.univ.filter fun p : V => p ∈ WT).erase 0 := fun p hp =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span hp⟩⟩
      have h1 : 15 ≤ 2 ^ finrank (ZMod 2) WT - 1 := by
        rw [← hT_eq15]; exact (Finset.card_le_card hsub).trans (by rw [card_sub_nz_h WT, ZMod.card])
      have : ¬ finrank (ZMod 2) WT ≤ 3 := fun h3 => by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h3; norm_num at this; omega
      omega
    have hT_eq_WTnz : Tlin = (Finset.univ.filter fun p : V => p ∈ WT).erase 0 := by
      have hsub : Tlin ⊆ (Finset.univ.filter fun p : V => p ∈ WT).erase 0 := fun p hp =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span hp⟩⟩
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_sub_nz_h WT, hWT_eq4, ZMod.card, hT_eq15]; norm_num
    have hAhit_all3 : ∀ p ∈ Ahit, mlin p = 3 := by
      have hsum_hit : ∑ p ∈ Ahit, mlin p = 18 := by
        have h1 : ∑ p ∈ A₁, mlin p = ∑ p ∈ Ahit, mlin p := by
          rw [← Finset.sum_filter_add_sum_filter_not A₁ (fun p => mlin p = 0)]
          rw [Finset.sum_eq_zero fun p hp => (Finset.mem_filter.mp hp).2, zero_add]
        have hub : ∑ p ∈ Ahit, mlin p ≤ 3 * Ahit.card := calc
          ∑ p ∈ Ahit, mlin p ≤ ∑ _p ∈ Ahit, 3 := Finset.sum_le_sum fun p hp =>
            hmlin_le3 p (hA₁_sub (Finset.mem_filter.mp hp).1)
          _ = 3 * Ahit.card := by simp [mul_comm]
        omega
      have hdiff : ∑ p ∈ Ahit, (3 - mlin p) = 0 := by
        have hadd : ∑ p ∈ Ahit, (3 - mlin p) + ∑ p ∈ Ahit, mlin p = ∑ _p ∈ Ahit, 3 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hmlin_le3 p (hA₁_sub (Finset.mem_filter.mp hp).1))
        rw [hsum_hit, Finset.sum_const, smul_eq_mul, hAhit_eq6] at hadd; omega
      intro p hp
      have h0 := (Finset.sum_eq_zero_iff.mp hdiff) p hp
      have h3 := hmlin_le3 p (hA₁_sub (Finset.mem_filter.mp hp).1); omega
    have hInter_eq : (A₁.filter fun p => p ∈ WT) = Ahit := by
      ext p; simp only [Ahit, Finset.mem_filter]
      constructor
      · intro ⟨hpA, hpWT⟩
        have hp0 : p ≠ 0 := (Finset.mem_filter.mp (hA₁_sub hpA)).2.2
        have hpT : p ∈ Tlin := by rw [hT_eq_WTnz]; exact Finset.mem_erase.mpr ⟨hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpWT⟩⟩
        have hm3 : mlin p = 3 := (Finset.mem_filter.mp hpT).2
        exact ⟨hpA, by omega⟩
      · intro ⟨hpA, hne0⟩
        have hpT : p ∈ Tlin := Finset.mem_filter.mpr ⟨hA₁_sub hpA, hAhit_all3 p (Finset.mem_filter.mpr ⟨hpA, hne0⟩)⟩
        exact ⟨hpA, Submodule.subset_span hpT⟩
    -- Nonempty intersection of affine `A₁` and linear `WT` has cardinality `2 ^ finrank (W'' α₁ ⊓ WT)`, NEVER `6`!
    obtain ⟨q₀, hq₀⟩ : (A₁.filter fun p => p ∈ WT).Nonempty :=
      Finset.card_pos.mp (by rw [hInter_eq, hAhit_eq6]; omega)
    have ⟨hq₀A, hq₀WT⟩ := Finset.mem_filter.mp hq₀
    have hq₀A' : q₀ - z' α₁ ∈ W'' α₁ := (Finset.mem_filter.mp hq₀A).2
    have hpow2 : (A₁.filter fun p => p ∈ WT).card = 2 ^ finrank (ZMod 2) ↥(W'' α₁ ⊓ WT) := by
      have hbij : (A₁.filter fun p => p ∈ WT).card = Fintype.card ↥(W'' α₁ ⊓ WT) :=
        Finset.card_bij (fun p hp => ⟨p - q₀,
            by rw [show p - q₀ = (p - z' α₁) - (q₀ - z' α₁) by abel]
               exact (W'' α₁).sub_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 hq₀A',
            WT.sub_mem (Finset.mem_filter.mp hp).2 hq₀WT⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => sub_left_inj.mp (congrArg Subtype.val h))
          (fun x _ => ⟨q₀ + x.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change (q₀ + x.1) - z' α₁ ∈ W'' α₁; rw [show (q₀ + x.1) - z' α₁ = (q₀ - z' α₁) + x.1 by abel]
               exact (W'' α₁).add_mem hq₀A' x.2.1⟩, WT.add_mem hq₀WT x.2.2⟩, Subtype.ext (add_sub_cancel_left q₀ x.1)⟩)
      rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    rw [hInter_eq, hAhit_eq6] at hpow2
    have hdim_le : finrank (ZMod 2) ↥(W'' α₁ ⊓ WT) ≤ 4 := (Submodule.finrank_mono inf_le_right).trans hWT_eq4.le
    interval_cases h : finrank (ZMod 2) ↥(W'' α₁ ⊓ WT) <;> norm_num at hpow2
  · -- Case B (`finrank WT = 5`): `W* := WT` is 5-dim totally singular, and `m(p) = 1` outside `W*`!
    have hWT_eq5 : finrank (ZMod 2) WT = 5 := by omega
    have hWT_perp : hypPerp WT = WT := by
      have hsum : finrank (ZMod 2) WT + finrank (ZMod 2) (hypPerp WT) = 10 := finrank_add_finrank_hypPerp WT
      have hdim_eq : finrank (ZMod 2) WT = finrank (ZMod 2) (hypPerp WT) := by omega
      exact (Submodule.eq_of_le_of_finrank_eq hWT_iso hdim_eq).symm
    have hm1_out_WT : ∀ p ∈ Fnz, p ∉ WT → m p = 1 := fun p hp hpnot => by
      have hnot_perp : p ∉ hypPerp WT := by rwa [hWT_perp]
      have hnot_le : ¬ (WT ≤ LinearMap.ker (hyperbolicPolar (ZMod 2) 5 p)) := fun hle =>
        hnot_perp fun w hw => LinearMap.mem_ker.mp (hle hw)
      have hex : ∃ v ∈ Tlin, hyperbolicPolar (ZMod 2) 5 v p ≠ 0 := by
        by_contra hall; push Not at hall
        exact hnot_le (Submodule.span_le.mpr fun v hv => by
          change hyperbolicPolar (ZMod 2) 5 p v = 0; rw [hyperbolicPolar_symm]; exact hall v hv)
      obtain ⟨v, hvT, hpol_ne⟩ := hex
      have hvC3 := hTlin_sub_C3 hvT
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hvC3).2.1
      have hvQ : hyperbolicQ (ZMod 2) 5 v = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hvT).1).2.1
      have hcv : (I.filter fun α => v ∈ W'' α).card = 3 := (Finset.mem_filter.mp hvC3).2.2
      have hpol1 : hyperbolicPolar (ZMod 2) 5 v p = hyperbolicQ (ZMod 2) 5 v + 1 := by
        rw [hvQ, zero_add]; exact (zmod2_cases_h _).resolve_left hpol_ne
      have ⟨_, hsum⟩ := f2_odd_cover_excess_slice_eq (by omega) I z' W'' hdim'' hin'' hcov'' v hv0
      rw [hcard, hcv] at hsum
      have hz0 : (19 - 2 ^ (5 - 1) - 3) * 2 ^ (5 - 1) = 0 := by norm_num
      rw [hz0] at hsum
      have hpEv : p ∈ Finset.univ.filter fun y : V =>
          hyperbolicQ (ZMod 2) 5 y = 0 ∧ hyperbolicPolar (ZMod 2) 5 v y = hyperbolicQ (ZMod 2) 5 v + 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1, hpol1⟩
      have hm_sub : m p - 1 = 0 := (Finset.sum_eq_zero_iff.mp hsum) p hpEv
      obtain ⟨α, hαI, hpS⟩ := hcov'' p (Finset.mem_filter.mp hp).2.1
      have hm_ge1 : 1 ≤ m p := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hpS⟩⟩
      omega
    -- Consequences of `m(p) = 1` outside `WT`:
    -- (1) `∀ p ∈ A₁, p ∉ WT → mlin p = 0`, (2) `∀ α ≠ β ∈ Ilin, W'' α ⊓ W'' β ≤ WT`, (3) `r = dim(WT ⊓ W'' α₁) ≤ 4`!
    have hA₁_out_0 : ∀ p ∈ A₁, p ∉ WT → mlin p = 0 := fun p hpA hpnot => by
      have hm1 := hm1_out_WT p (hA₁_sub hpA) hpnot
      have h := hm_eq_mlin p; simp [hpA] at h; omega
    have hFnz_out_1 : ∀ p ∈ Fnz, p ∉ WT → p ∉ A₁ → mlin p = 1 := fun p hpF hpnot hpnotA => by
      have hm1 := hm1_out_WT p hpF hpnot
      have h := hm_eq_mlin p; simp [hpnotA] at h; omega
    have hinter_WT : ∀ α₁' ∈ Ilin, ∀ α₂' ∈ Ilin, α₁' ≠ α₂' → W'' α₁' ⊓ W'' α₂' ≤ WT :=
      fun α₁' h1 α₂' h2 hne p ⟨hp1, hp2⟩ => by
        by_cases hp0 : p = 0
        · rw [hp0]; exact WT.zero_mem
        · by_contra hpnot
          have hpF : p ∈ Fnz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIlin_Q α₁' h1 p hp1, hp0⟩
          have hm1 := hm1_out_WT p hpF hpnot
          have hmlin2 : 2 ≤ mlin p := Finset.one_lt_card.mpr
            ⟨α₁', Finset.mem_filter.mpr ⟨h1, hp1⟩, α₂', Finset.mem_filter.mpr ⟨h2, hp2⟩, hne⟩
          have h := hm_eq_mlin p; omega
    let r := finrank (ZMod 2) ↥(WT ⊓ W'' α₁)
    have hr_le4 : r ≤ 4 := by
      have hle5 : r ≤ 5 := (Submodule.finrank_mono inf_le_left).trans hWT_eq5.le
      by_contra hgt4; push Not at hgt4
      have hr5 : r = 5 := by omega
      have hEqW : WT = W'' α₁ := by
        have hle1 : WT ⊓ W'' α₁ ≤ WT := inf_le_left
        have hle2 : WT ⊓ W'' α₁ ≤ W'' α₁ := inf_le_right
        have h1 : WT ⊓ W'' α₁ = WT := Submodule.eq_of_le_of_finrank_eq hle1 (by omega)
        have h2 : WT ⊓ W'' α₁ = W'' α₁ := Submodule.eq_of_le_of_finrank_eq hle2 (by rw [hdim'' α₁ hα₁_I]; omega)
        exact h1.symm.trans h2
      have hQα₁ : ∀ w ∈ W'' α₁, hyperbolicQ (ZMod 2) 5 w = 0 := fun w hw => hWT_Q w (hEqW.symm ▸ hw)
      have hz_perp : z' α₁ ∈ hypPerp (W'' α₁) := fun w hw => by
        have h1 := hin'' α₁ hα₁_I w hw
        have hQz : hyperbolicQ (ZMod 2) 5 (z' α₁) = 0 := by simpa using hin'' α₁ hα₁_I 0 (W'' α₁).zero_mem
        rw [hyperbolicQ_add, hQz, hQα₁ w hw, zero_add, add_zero] at h1; exact h1
      have hiso1 : W'' α₁ ≤ hypPerp (W'' α₁) := (hyperbolic_const_sheet_totally_isotropic (z' α₁) (W'' α₁) 0 (hin'' α₁ hα₁_I)).1
      have hperp1 : hypPerp (W'' α₁) = W'' α₁ := by
        have hsum : finrank (ZMod 2) (W'' α₁) + finrank (ZMod 2) (hypPerp (W'' α₁)) = 10 :=
          finrank_add_finrank_hypPerp (W'' α₁)
        have hd1 := hdim'' α₁ hα₁_I
        have hdim_eq : finrank (ZMod 2) (W'' α₁) = finrank (ZMod 2) (hypPerp (W'' α₁)) := by omega
        exact (Submodule.eq_of_le_of_finrank_eq hiso1 hdim_eq).symm
      rw [hperp1] at hz_perp
      exact hα₁_not0 (by change (0 : V) - z' α₁ ∈ W'' α₁; simpa using (W'' α₁).neg_mem hz_perp)
    let AWT := A₁.filter fun p => p ∈ WT
    have hAWT_card : AWT.card = 2 ^ r := by
      have hEq : AWT = Finset.univ.filter fun p : V => p ∈ WT ∧ p ∈ affineSheetSet (z' α₁) (W'' α₁) := by
        ext p; simp only [AWT, A₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hA, hW⟩ => ⟨hW, hA⟩, fun ⟨hW, hA⟩ => ⟨hA, hW⟩⟩
      rw [hEq, f2_linear_meets_affine_card WT hWT_eq5 hWT_Q (z' α₁) (W'' α₁) (hdim'' α₁ hα₁_I) (hin'' α₁ hα₁_I)]
    have hsum_AWT_ge18 : 18 ≤ ∑ p ∈ AWT, mlin p := by
      have hEq : ∑ p ∈ A₁, mlin p = ∑ p ∈ AWT, mlin p := by
        rw [← Finset.sum_filter_add_sum_filter_not A₁ (fun p => p ∈ WT)]
        rw [Finset.sum_eq_zero fun p hp => hA₁_out_0 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2, add_zero]
      omega
    -- Exact sum of `mlin` on `WT \ {0}`: `558 - (496 - (32 - 2^r)) = 94 - 2^r`!
    let WTnz : Finset V := (Finset.univ.filter fun p : V => p ∈ WT).erase 0
    have hWTnz_card : WTnz.card = 31 := by rw [card_sub_nz_h WT, hWT_eq5, ZMod.card]; norm_num
    have hWTnz_sub : WTnz ⊆ Fnz := fun p hp => by
      have ⟨hp0, hpW⟩ := Finset.mem_erase.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWT_Q p (Finset.mem_filter.mp hpW).2, hp0⟩
    have hsum_WTnz : ∑ p ∈ WTnz, mlin p = 94 - 2 ^ r := by
      let Out := Fnz.filter fun p => p ∉ WT
      have hFnz_WT : Fnz.filter (fun p => p ∈ WT) = WTnz := by
        ext p; simp only [WTnz, Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hp0⟩, hpW⟩ => ⟨hp0, hpW⟩, fun ⟨hp0, hpW⟩ => ⟨⟨hWT_Q p hpW, hp0⟩, hpW⟩⟩
      have hpartF : ∑ p ∈ Fnz, mlin p = ∑ p ∈ WTnz, mlin p + ∑ p ∈ Out, mlin p := by
        rw [← Finset.sum_filter_add_sum_filter_not Fnz (fun p => p ∈ WT), hFnz_WT]
      let Aout := A₁.filter fun p => p ∉ WT
      have hAout_card : Aout.card = 32 - 2 ^ r := by
        have hp := card_filter_add_not_h A₁ (fun p => p ∈ WT); change AWT.card + Aout.card = A₁.card at hp; omega
      have hAout_sub : Aout ⊆ Out := fun p hp => by
        have ⟨hpA, hpnot⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hA₁_sub hpA, hpnot⟩
      have hOut_card : Out.card = 496 := by
        have hp := card_filter_add_not_h Fnz (fun p => p ∈ WT)
        rw [hFnz_WT, hWTnz_card, hFnz_card] at hp
        change 31 + Out.card = 527 at hp; omega
      have hsum_Out : ∑ p ∈ Out, mlin p = 464 + 2 ^ r := by
        rw [← Finset.sum_filter_add_sum_filter_not Out (fun p => p ∈ A₁)]
        have h1 : ∑ p ∈ Out.filter (fun p => p ∈ A₁), mlin p = 0 :=
          Finset.sum_eq_zero fun p hp => hA₁_out_0 p (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hEqA : Out.filter (fun p => p ∈ A₁) = Aout := by
          ext p; simp only [Out, Aout, Finset.mem_filter]; exact ⟨fun ⟨⟨_, hnot⟩, hA⟩ => ⟨hA, hnot⟩, fun ⟨hA, hnot⟩ => ⟨⟨hA₁_sub hA, hnot⟩, hA⟩⟩
        have h2 : ∑ p ∈ Out.filter (fun p => p ∉ A₁), mlin p = (Out.filter fun p => p ∉ A₁).card := by
          calc ∑ p ∈ Out.filter (fun p => p ∉ A₁), mlin p = ∑ _p ∈ Out.filter (fun p => p ∉ A₁), 1 :=
                Finset.sum_congr rfl fun p hp => hFnz_out_1 p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2
            _ = _ := by simp
        have hOut_part := card_filter_add_not_h Out (fun p => p ∈ A₁)
        rw [hEqA, hAout_card, hOut_card] at hOut_part
        have h2r_le : 2 ^ r ≤ 32 := (Nat.pow_le_pow_right (by omega) hr_le4).trans (by norm_num)
        rw [h1, zero_add, h2]; omega
      have h2r_le : 2 ^ r ≤ 32 := (Nat.pow_le_pow_right (by omega) hr_le4).trans (by norm_num)
      omega
    -- Now kill ALL 5 values `r ∈ {0, 1, 2, 3, 4}`!
    by_cases hr2 : r ≤ 2
    · -- `r ≤ 2` ⇒ `|AWT| = 2^r ≤ 4` ⇒ `18 ≤ ∑_{AWT} mlin ≤ 3 * 4 = 12`, contradiction!
      have hub : ∑ p ∈ AWT, mlin p ≤ 3 * AWT.card := calc
        ∑ p ∈ AWT, mlin p ≤ ∑ _p ∈ AWT, 3 := Finset.sum_le_sum fun p hp => hmlin_le3 p (hA₁_sub (Finset.mem_filter.mp hp).1)
        _ = 3 * AWT.card := by simp [mul_comm]
      have h2r : 2 ^ r ≤ 4 := (Nat.pow_le_pow_right (by omega) hr2).trans (by norm_num)
      omega
    · by_cases hr4 : r = 4
      · -- `r = 4`: `H = WT ⊓ W'' α₁` (`|H \ {0}| = 15`), `AWT = WT \ H` (`|AWT| = 16`),
        -- every `α ∈ Ilin` cuts `W'' α ⊓ WT` in half (`|W'' α ∩ AWT| = |(W'' α ∩ H) \ {0}| + 1`),
        -- so `S_A = 48, S_H = 30`, hence `∑_{WTnz} mlin(mlin - 1) ≤ 16·6 + 3·(30 - 15) = 141 < 144`!
        let H := WT ⊓ W'' α₁
        have hH_dim : finrank (ZMod 2) H = 4 := hr4
        let Hnz : Finset V := (Finset.univ.filter fun p : V => p ∈ H).erase 0
        have hHnz_card : Hnz.card = 15 := by rw [card_sub_nz_h H, hH_dim, ZMod.card]; norm_num
        have hAWT_eq16 : AWT.card = 16 := by rw [hAWT_card, hr4]; norm_num
        have hdisj_HA : Disjoint Hnz AWT := Finset.disjoint_left.mpr fun p hH hA => by
          have hpH : p ∈ W'' α₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hH).2).2.2
          have hpA : p - z' α₁ ∈ W'' α₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
          exact hα₁_not0 (by change (0 : V) - z' α₁ ∈ W'' α₁; rw [show (0 : V) - z' α₁ = (p - z' α₁) - p by abel]
                             exact (W'' α₁).sub_mem hpA hpH)
        have hWTnz_part : WTnz = Hnz ∪ AWT := by
          have hsub : Hnz ∪ AWT ⊆ WTnz := Finset.union_subset
            (fun p hp => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.1⟩⟩)
            (fun p hp => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (hA₁_sub (Finset.mem_filter.mp hp).1)).2.2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_union_of_disjoint hdisj_HA, hHnz_card, hAWT_eq16, hWTnz_card])).symm
        -- For every `α ∈ Ilin`: `|(AWT.filter (· ∈ W'' α))| = |(Hnz.filter (· ∈ W'' α))| + 1`!
        have hhalf : ∀ α ∈ Ilin, (AWT.filter fun p => p ∈ W'' α).card = (Hnz.filter fun p => p ∈ W'' α).card + 1 := fun α hα => by
          have hαI := (Finset.mem_filter.mp hα).1
          have hneA : (AWT.filter fun p => p ∈ W'' α).Nonempty := by
            have h1 := hlin_hits_A₁ α hα
            have hsub : A₁.filter (fun p => p ∈ W'' α) ⊆ AWT.filter (fun p => p ∈ W'' α) := fun p hp => by
              have ⟨hpA, hpW⟩ := Finset.mem_filter.mp hp
              by_cases hpWT : p ∈ WT
              · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpA, hpWT⟩, hpW⟩
              · exfalso
                have h0 := hA₁_out_0 p hpA hpWT
                have hpos : 1 ≤ mlin p := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpW⟩⟩
                omega
            exact Finset.card_pos.mp (h1.trans (Finset.card_le_card hsub))
          obtain ⟨q₀, hq₀⟩ := hneA
          have ⟨hq₀AWT, hq₀W⟩ := Finset.mem_filter.mp hq₀
          have ⟨hq₀A, hq₀WT⟩ := Finset.mem_filter.mp hq₀AWT
          have hq₀A' : q₀ - z' α₁ ∈ W'' α₁ := (Finset.mem_filter.mp hq₀A).2
          have hbij : (AWT.filter fun p => p ∈ W'' α).card = (Finset.univ.filter fun x : V => x ∈ H ∧ x ∈ W'' α).card :=
            Finset.card_bij (fun p _ => p - q₀)
              (fun p hp => by
                have ⟨hpAWT, hpW⟩ := Finset.mem_filter.mp hp
                have ⟨hpA, hpWT⟩ := Finset.mem_filter.mp hpAWT
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨WT.sub_mem hpWT hq₀WT, ?_⟩, (W'' α).sub_mem hpW hq₀W⟩
                rw [show p - q₀ = (p - z' α₁) - (q₀ - z' α₁) by abel]
                exact (W'' α₁).sub_mem (Finset.mem_filter.mp hpA).2 hq₀A')
              (fun _ _ _ _ h => sub_left_inj.mp h)
              (fun x hx => by
                have ⟨⟨hxWT, hxW1⟩, hxW⟩ := (Finset.mem_filter.mp hx).2
                refine ⟨q₀ + x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                  WT.add_mem hq₀WT hxWT⟩, (W'' α).add_mem hq₀W hxW⟩, by abel⟩
                change (q₀ + x) - z' α₁ ∈ W'' α₁
                rw [show (q₀ + x) - z' α₁ = (q₀ - z' α₁) + x by abel]; exact (W'' α₁).add_mem hq₀A' hxW1)
          have h0_mem : (0 : V) ∈ Finset.univ.filter fun x : V => x ∈ H ∧ x ∈ W'' α :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem, (W'' α).zero_mem⟩
          have herase : Hnz.filter (fun p => p ∈ W'' α) = (Finset.univ.filter fun x : V => x ∈ H ∧ x ∈ W'' α).erase 0 := by
            ext p; simp only [Hnz, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨h0, hH⟩, hW⟩ => ⟨h0, hH, hW⟩, fun ⟨h0, hH, hW⟩ => ⟨⟨h0, hH⟩, hW⟩⟩
          rw [hbij, herase, Finset.card_erase_of_mem h0_mem]
          have hpos : 1 ≤ (Finset.univ.filter fun x : V => x ∈ H ∧ x ∈ W'' α).card := Finset.card_pos.mpr ⟨0, h0_mem⟩
          omega
        have hdiff_18 : ∑ p ∈ AWT, mlin p = ∑ p ∈ Hnz, mlin p + 18 := by
          dsimp only [mlin]
          rw [sum_mult_eq_h AWT, sum_mult_eq_h Hnz, Finset.sum_congr rfl hhalf, Finset.sum_add_distrib,
            Finset.sum_const, smul_eq_mul, hIlin_card, mul_one]
        have hsum_78 : ∑ p ∈ Hnz, mlin p + ∑ p ∈ AWT, mlin p = 78 := by
          rw [← Finset.sum_union hdisj_HA, ← hWTnz_part, hsum_WTnz, hr4]; norm_num
        have hSA_48 : ∑ p ∈ AWT, mlin p = 48 := by omega
        have hSH_30 : ∑ p ∈ Hnz, mlin p = 30 := by omega
        -- Pair sum `144 ≤ ∑_{Fnz} mlin(mlin - 1) = ∑_{WTnz} mlin(mlin - 1) ≤ 96 + 45 = 141`, contradiction!
        have hpair_WT : ∑ p ∈ Fnz, mlin p * (mlin p - 1) = ∑ p ∈ WTnz, mlin p * (mlin p - 1) := by
          rw [← Finset.sum_subset hWTnz_sub]
          intro p hpF hpnot
          have hpnotW : p ∉ WT := fun hpW => hpnot (Finset.mem_erase.mpr
            ⟨(Finset.mem_filter.mp hpF).2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpW⟩⟩)
          by_cases hpA : p ∈ A₁
          · rw [hA₁_out_0 p hpA hpnotW]; rfl
          · rw [hFnz_out_1 p hpF hpnotW hpA]; rfl
        have hpair_A : ∑ p ∈ AWT, mlin p * (mlin p - 1) ≤ 96 := calc
          ∑ p ∈ AWT, mlin p * (mlin p - 1) ≤ ∑ _p ∈ AWT, 6 := Finset.sum_le_sum fun p hp => by
            have h3 := hmlin_le3 p (hA₁_sub (Finset.mem_filter.mp hp).1); interval_cases h : mlin p <;> decide
          _ = 96 := by rw [Finset.sum_const, smul_eq_mul, hAWT_eq16]
        have hpair_H : ∑ p ∈ Hnz, mlin p * (mlin p - 1) ≤ 45 := by
          have hH_ge1 : ∀ p ∈ Hnz, 1 ≤ mlin p := fun p hp => by
            have hpnotA : p ∉ A₁ := fun hpA =>
              Finset.disjoint_left.mp hdisj_HA hp (Finset.mem_filter.mpr ⟨hpA, (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.1⟩)
            have hpF : p ∈ Fnz := hWTnz_sub (hWTnz_part ▸ Finset.mem_union_left _ hp)
            have hm1 : 1 ≤ m p := by
              obtain ⟨α, hαI, hpS⟩ := hcov'' p (Finset.mem_filter.mp hpF).2.1
              exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hpS⟩⟩
            have h := hm_eq_mlin p; simp [hpnotA] at h; omega
          have hptH : ∀ p ∈ Hnz, mlin p * (mlin p - 1) + 3 ≤ 3 * mlin p := fun p hp => by
            have h1 := hH_ge1 p hp
            have h3 := hmlin_le3 p (hWTnz_sub (hWTnz_part ▸ Finset.mem_union_left _ hp))
            interval_cases h : mlin p <;> decide
          have hsumH := Finset.sum_le_sum hptH
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hHnz_card, hSH_30] at hsumH
          omega
        rw [hpair_WT, hWTnz_part, Finset.sum_union hdisj_HA] at hpair_lb144
        omega
      · -- `r = 3`: `|AWT| = 8`, `∑_{WTnz} mlin = 86`!
        have hr3 : r = 3 := by omega
        have hAWT_eq8 : AWT.card = 8 := by rw [hAWT_card, hr3]; norm_num
        have hsum_WTnz_86 : ∑ p ∈ WTnz, mlin p = 86 := by rw [hsum_WTnz, hr3]; norm_num
        -- Partition `Ilin = G' ⊔ L'` by `dim(W'' α ⊓ WT) % 2` (`1` vs `0`)!
        let G' := Ilin.filter fun α => finrank (ZMod 2) ↥(W'' α ⊓ WT) % 2 = 1
        let L' := Ilin.filter fun α => ¬ (finrank (ZMod 2) ↥(W'' α ⊓ WT) % 2 = 1)
        have hGL' : G'.card + L'.card = 18 := by rw [← hIlin_card]; exact card_filter_add_not_h Ilin _
        -- Family cap on `G'` and `L'`: if `α ∈ F` has `dim(W'' α ⊓ WT) ≤ d₀`, then `F.card - 1 ≤ (2^{d₀} - 1) * 2`!
        have hcap : ∀ (F : Finset ι), F ⊆ Ilin →
            (∀ α₁' ∈ F, ∀ α₂' ∈ F, finrank (ZMod 2) ↥(W'' α₁' ⊓ WT) % 2 = finrank (ZMod 2) ↥(W'' α₂' ⊓ WT) % 2) →
            ∀ (d₀ : ℕ), 2 * (2 ^ d₀ - 1) + 1 < F.card →
            ∀ α ∈ F, d₀ < finrank (ZMod 2) ↥(W'' α ⊓ WT) := fun F hFI hpar d₀ hbig α hαF => by
          by_contra hle; push Not at hle
          let UWnz : Finset V := (Finset.univ.filter fun p : V => p ∈ (W'' α ⊓ WT : Submodule (ZMod 2) V)).erase 0
          have hUW_card : UWnz.card ≤ 2 ^ d₀ - 1 := by
            rw [card_sub_nz_h (W'' α ⊓ WT), ZMod.card]
            exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hle) 1
          have hlb : F.card - 1 ≤ ∑ β ∈ F.erase α, (UWnz.filter fun p => p ∈ W'' β).card := by
            have heach : ∀ β ∈ F.erase α, 1 ≤ (UWnz.filter fun p => p ∈ W'' β).card := fun β hβ => by
              have ⟨hne, hβF⟩ := Finset.mem_erase.mp hβ
              have hαI := (Finset.mem_filter.mp (hFI hαF)).1
              have hβI := (Finset.mem_filter.mp (hFI hβF)).1
              have hp1 := hyperbolic_max_ts_inter_parity (W'' α) WT (hdim'' α hαI) hWT_eq5 (hIlin_Q α (hFI hαF)) hWT_Q
              have hp2 := hyperbolic_max_ts_inter_parity (W'' β) WT (hdim'' β hβI) hWT_eq5 (hIlin_Q β (hFI hβF)) hWT_Q
              have hp12 := hyperbolic_max_ts_inter_parity (W'' α) (W'' β) (hdim'' α hαI) (hdim'' β hβI)
                (hIlin_Q α (hFI hαF)) (hIlin_Q β (hFI hβF))
              have hsame := hpar α hαF β hβF
              have hd1 : 1 ≤ finrank (ZMod 2) ↥(W'' α ⊓ W'' β) :=
                mod2_odd_of_same_parity_h (b := 5) (by omega) hp1 hp2 hp12 hsame
              have hsub : (Finset.univ.filter fun p : V => p ∈ (W'' α ⊓ W'' β : Submodule (ZMod 2) V)).erase 0 ⊆
                  UWnz.filter (fun p => p ∈ W'' β) := fun p hp => by
                have ⟨hp0, hp12'⟩ := Finset.mem_erase.mp hp
                have ⟨hpα, hpβ⟩ : p ∈ W'' α ∧ p ∈ W'' β := (Finset.mem_filter.mp hp12').2
                have hpWT : p ∈ WT := hinter_WT α (hFI hαF) β (hFI hβF) hne.symm ⟨hpα, hpβ⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpα, hpWT⟩⟩, hpβ⟩
              have h1 : 1 ≤ ((Finset.univ.filter fun p : V => p ∈ (W'' α ⊓ W'' β : Submodule (ZMod 2) V)).erase 0).card := by
                rw [card_sub_nz_h (W'' α ⊓ W'' β), ZMod.card]
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd1; omega
              exact h1.trans (Finset.card_le_card hsub)
            calc F.card - 1 = (F.erase α).card := (Finset.card_erase_of_mem hαF).symm
              _ = ∑ _β ∈ F.erase α, 1 := by simp
              _ ≤ _ := Finset.sum_le_sum heach
          have hub : ∑ β ∈ F.erase α, (UWnz.filter fun p => p ∈ W'' β).card ≤ 2 * UWnz.card := by
            rw [← sum_mult_eq_h]
            calc ∑ p ∈ UWnz, ((F.erase α).filter fun β => p ∈ W'' β).card
                ≤ ∑ _p ∈ UWnz, 2 := Finset.sum_le_sum fun p hp => by
                  have hsub : (F.erase α).filter (fun β => p ∈ W'' β) ⊆ (Ilin.filter fun β => p ∈ W'' β).erase α :=
                    fun β hβ => by
                      have ⟨hβe, hpβ⟩ := Finset.mem_filter.mp hβ
                      have ⟨hne, hβF⟩ := Finset.mem_erase.mp hβe
                      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hFI hβF, hpβ⟩⟩
                  have hα_in : α ∈ Ilin.filter (fun β => p ∈ W'' β) :=
                    Finset.mem_filter.mpr ⟨hFI hαF, (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.1⟩
                  have hpF : p ∈ Fnz := hWTnz_sub (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.2⟩⟩)
                  have hm3 := hmlin_le3 p hpF
                  have h1 := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem hα_in] at h1; change _ ≤ mlin p - 1 at h1; omega
              _ = 2 * UWnz.card := by simp [mul_comm]
          omega
        -- Subcase 1: `8 ≤ L'.card` ⇒ every `α ∈ L'` has `dim(W'' α ⊓ WT) ≥ 4`, giving `120 ≤ 86`, contradiction!
        by_cases hL8 : 8 ≤ L'.card
        · have hL_ge4 : ∀ α ∈ L', 4 ≤ finrank (ZMod 2) ↥(W'' α ⊓ WT) := fun α hα => by
            have hgt := hcap L' (Finset.filter_subset _ _) (fun α₁' h1 α₂' h2 => by
              have h1ne := (Finset.mem_filter.mp h1).2; have h2ne := (Finset.mem_filter.mp h2).2; omega) 2 (by omega) α hα
            have hpar := (Finset.mem_filter.mp hα).2; omega
          have h120 : 120 ≤ ∑ p ∈ WTnz, mlin p := by
            rw [sum_mult_eq_h]
            have hsub : L' ⊆ Ilin := Finset.filter_subset _ _
            have hge15 : ∀ α ∈ L', 15 ≤ (WTnz.filter fun p => p ∈ W'' α).card := fun α hα => by
              have hEq : WTnz.filter (fun p => p ∈ W'' α) =
                  (Finset.univ.filter fun p : V => p ∈ (W'' α ⊓ WT : Submodule (ZMod 2) V)).erase 0 := by
                ext p; simp only [WTnz, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, Submodule.mem_inf]
                exact ⟨fun ⟨⟨h0, hW⟩, hα'⟩ => ⟨h0, hα', hW⟩, fun ⟨h0, hα', hW⟩ => ⟨⟨h0, hW⟩, hα'⟩⟩
              rw [hEq, card_sub_nz_h (W'' α ⊓ WT), ZMod.card]
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hL_ge4 α hα); norm_num at this; omega
            calc 120 ≤ 15 * L'.card := by omega
              _ = ∑ _α ∈ L', 15 := by simp [mul_comm]
              _ ≤ ∑ α ∈ L', (WTnz.filter fun p => p ∈ W'' α).card := Finset.sum_le_sum hge15
              _ ≤ ∑ α ∈ Ilin, (WTnz.filter fun p => p ∈ W'' α).card := Finset.sum_le_sum_of_subset hsub
          omega
        · -- Subcase 2: `L'.card ≤ 7`, hence `G'.card ≥ 11 > 3` ⇒ every `α ∈ G'` has `dim(W'' α ⊓ WT) ≥ 3`
          -- ⇒ `dim(W'' α ⊓ W'' α₁) ≥ 1` ⇒ `|W'' α ∩ AWT| ≥ 2` ⇒ `29 ≤ ∑_{AWT} mlin ≤ 24`, contradiction!
          have hG11 : 11 ≤ G'.card := by omega
          have hG_ge3 : ∀ α ∈ G', 3 ≤ finrank (ZMod 2) ↥(W'' α ⊓ WT) := fun α hα => by
            have hgt := hcap G' (Finset.filter_subset _ _) (fun α₁' h1 α₂' h2 =>
              (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) 1 (by omega) α hα
            have hpar := (Finset.mem_filter.mp hα).2; omega
          have hG_hit2 : ∀ α ∈ G', 2 ≤ (AWT.filter fun p => p ∈ W'' α).card := fun α hα => by
            have hαlin := (Finset.mem_filter.mp hα).1
            have hαI := (Finset.mem_filter.mp hαlin).1
            have hEq : AWT.filter (fun p => p ∈ W'' α) = A₁.filter (fun p => p ∈ W'' α) := by
              ext p; simp only [AWT, Finset.mem_filter]
              refine ⟨fun ⟨⟨hpA, _⟩, hpW⟩ => ⟨hpA, hpW⟩, fun ⟨hpA, hpW⟩ => ⟨⟨hpA, ?_⟩, hpW⟩⟩
              by_contra hpnot
              have h0 := hA₁_out_0 p hpA hpnot
              have hpos : 1 ≤ mlin p := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hαlin, hpW⟩⟩
              omega
            rw [hEq]
            have hEq2 : A₁.filter (fun p => p ∈ W'' α) =
                Finset.univ.filter fun p : V => p ∈ W'' α ∧ p ∈ affineSheetSet (z' α₁) (W'' α₁) := by
              ext p; simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨hA, hW⟩ => ⟨hW, hA⟩, fun ⟨hW, hA⟩ => ⟨hA, hW⟩⟩
            rw [hEq2, f2_linear_meets_affine_card (W'' α) (hdim'' α hαI) (hIlin_Q α hαlin)
              (z' α₁) (W'' α₁) (hdim'' α₁ hα₁_I) (hin'' α₁ hα₁_I)]
            -- Grassmann inside `WT`: `dim((W'' α ⊓ WT) ⊓ (WT ⊓ W'' α₁)) ≥ 3 + 3 - 5 = 1`!
            have hsup_le : (W'' α ⊓ WT) ⊔ (WT ⊓ W'' α₁) ≤ WT := sup_le inf_le_right inf_le_left
            have hsup_dim : finrank (ZMod 2) ↥((W'' α ⊓ WT) ⊔ (WT ⊓ W'' α₁)) ≤ 5 :=
              (Submodule.finrank_mono hsup_le).trans hWT_eq5.le
            have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (W'' α ⊓ WT) (WT ⊓ W'' α₁)
            have hinf_le : (W'' α ⊓ WT) ⊓ (WT ⊓ W'' α₁) ≤ W'' α ⊓ W'' α₁ :=
              fun x ⟨⟨hx1, _⟩, ⟨_, hx2⟩⟩ => ⟨hx1, hx2⟩
            have hdim1 : 1 ≤ finrank (ZMod 2) ↥(W'' α ⊓ W'' α₁) := by
              have h1 := hG_ge3 α hα
              have h2 := Submodule.finrank_mono hinf_le
              change finrank (ZMod 2) ↥(WT ⊓ W'' α₁) = 3 at hr3
              omega
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdim1; simpa using this
          have hL_hit1 : ∀ α ∈ L', 1 ≤ (AWT.filter fun p => p ∈ W'' α).card := fun α hα => by
            have hαlin := (Finset.mem_filter.mp hα).1
            have hEq : AWT.filter (fun p => p ∈ W'' α) = A₁.filter (fun p => p ∈ W'' α) := by
              ext p; simp only [AWT, Finset.mem_filter]
              refine ⟨fun ⟨⟨hpA, _⟩, hpW⟩ => ⟨hpA, hpW⟩, fun ⟨hpA, hpW⟩ => ⟨⟨hpA, ?_⟩, hpW⟩⟩
              by_contra hpnot
              have h0 := hA₁_out_0 p hpA hpnot
              have hpos : 1 ≤ mlin p := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hαlin, hpW⟩⟩
              omega
            rw [hEq]; exact hlin_hits_A₁ α hαlin
          have h29 : 29 ≤ ∑ p ∈ AWT, mlin p := by
            have hsplit : ∑ α ∈ Ilin, (AWT.filter fun p => p ∈ W'' α).card =
                ∑ α ∈ G', (AWT.filter fun p => p ∈ W'' α).card + ∑ α ∈ L', (AWT.filter fun p => p ∈ W'' α).card :=
              (Finset.sum_filter_add_sum_filter_not Ilin _ _).symm
            have hA : 2 * G'.card ≤ ∑ α ∈ G', (AWT.filter fun p => p ∈ W'' α).card := calc
              2 * G'.card = ∑ _α ∈ G', 2 := by simp [mul_comm]
              _ ≤ _ := Finset.sum_le_sum hG_hit2
            have hB : L'.card ≤ ∑ α ∈ L', (AWT.filter fun p => p ∈ W'' α).card := calc
              L'.card = ∑ _α ∈ L', 1 := by simp
              _ ≤ _ := Finset.sum_le_sum hL_hit1
            dsimp only [mlin]
            rw [sum_mult_eq_h, hsplit]
            omega
          have h24 : ∑ p ∈ AWT, mlin p ≤ 24 := calc
            ∑ p ∈ AWT, mlin p ≤ ∑ _p ∈ AWT, 3 := Finset.sum_le_sum fun p hp =>
              hmlin_le3 p (hA₁_sub (Finset.mem_filter.mp hp).1)
            _ = 24 := by rw [Finset.sum_const, smul_eq_mul, hAWT_eq8]
          omega

end Section2FrontBHyperbolic

end RhoFloor.Frontier.Track41
