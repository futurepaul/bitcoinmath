module

public import RhoFloor.SemaevAdvancedIPSAndS5Floor
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Coupled Multi-Equation Semaev `IPS` Projection, Multi-Order Border `roABP` & Unrestricted-Mix `ΣΠΣ` on `S₄`/`S₅`, and the `HasSpanWithOne` Multi-Block Unrestricted Formula Leaf-Size Engine

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
pushes our Semaev proof-complexity lower bounds on literal `NIST P-521` and `secp256k1` across
four new frontiers:

1. **Section 1 — Multi-Order Sums of `s` Arbitrary-Order Border `roABP`s on Semaev `S₄` & `S₅`:**
   * Extends `simultaneous_multiOrder_cut_separation` from `S₃` to `S₄` and `S₅`:
     - `NIST P-521` `S₄` (`k = 130`): sum of `2` arbitrary-order border `roABP`s **`> 2 ^ 28`**;
       sum of `3` **`> 2 ^ 12`**.
     - `secp256k1` `S₄` (`k = 63`): sum of `2` arbitrary-order border `roABP`s **`> 2 ^ 11`**.
     - `NIST P-521` `S₅` (`k = 104`): sum of `2` arbitrary-order border `roABP`s **`> 2 ^ 20`**.
     - `secp256k1` `S₅` (`k = 51`): sum of `2` arbitrary-order border `roABP`s **`> 2 ^ 6`**.

2. **Section 2 — Unrestricted-Mix Depth-3 `ΣΠ^{[d]}Σ`-IPS on Semaev `S₄` & `S₅`:**
   * Removes bounded-mixing on `S₄` and `S₅`:
     - `NIST P-521` `S₄` (`k = 130`, `d ≤ 80`): **`2 ^ 46 < s`**.
     - `NIST P-521` `S₅` (`k = 104`, `d ≤ 60`): **`2 ^ 38 < s`**.

3. **Section 3 — Coupled Multi-Equation Shared-Factor-Base Semaev `IPS` Projection Theorem:**
   * Proves `coupled_semaev_system_IPS_projection`: ANY coupled `m`-equation Semaev factor-base
     `IPS` refutation `∑ i, C_i(z) · F_i(z) = 1` projected onto a partial assignment vanishing on
     auxiliary equations `F_i` (`i ≠ i₀`) yields an exact single-equation `IPS_lin` certificate for
     `F_{i₀}` with ZERO blowup in factor rank or unrestricted formula leaf size!

4. **Section 4 — Sharp Multi-Block Unrestricted Algebraic Formula Leaf-Size Engine (`HasSpanWithOne`):**
   * Introduces the exact affine-span invariant `HasSpanWithOne M r` (`M u v = c v + ∑ t, a_t u * b_t v`)
     and proves by exact structural induction on ANY unrestricted `ArithFormula K V` (ZERO depth,
     ZERO multilinearity, ZERO homogeneity restrictions!) that for EVERY variable block `B ⊆ V`
     with `ℓ = F.blockLeaves B`:
     `HasSpanWithOne (fun u v => F.eval (mergeBlock B u v)) (2 ^ ℓ - 1)`
     and hence `HasFactorRank (fun u v => F.eval (mergeBlock B u v)) (2 ^ ℓ)`!
   * Summing over `m` pairwise-disjoint variable blocks (`∑ j, F.blockLeaves (B j) ≤ F.leafSize`)
     DOUBLES / TRIPLES / QUADRUPLES our unrestricted algebraic formula leaf-size lower bounds:
     - **`NIST P-521` `S₃` (`2 × 173` bits):** **`343 < F.leafSize`** (up from `172`!)
     - **`secp256k1` `S₃` (`2 × 85` bits):** **`167 < F.leafSize`** (up from `83`!)
     - **`NIST P-521` full 4-var `S₄` (`4 × 104` bits):** **`403 < F.leafSize`**!
     - **`secp256k1` full 4-var `S₄` (`4 × 51` bits):** **`191 < F.leafSize`**!
     - **`NIST P-521` `S₅` (`3 × 104` bits):** **`296 < F.leafSize`**!
     - **`secp256k1` `S₅` (`3 × 51` bits):** **`137 < F.leafSize`**!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.SemaevCoupledS5AndFormulaFloor

open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.SemaevS3S4Identities
open RhoFloor.SemaevRoABPIPSAndSplitFloor
open RhoFloor.SemaevTensorIPSBridge
open RhoFloor.SemaevVNPAndRepoBridge
open RhoFloor.SemaevAdvancedIPSAndS5Floor

/-! ## Section 1: Semaev `S₄`/`S₅` Symmetries & Multi-Order Border `roABP` Sums -/

/-- Symmetry of `semaevS4` in its first two arguments `(x₁, x₂)`. -/
theorem semaevS4_swap12 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ : R) :
    semaevS4 a b x₂ x₁ x₃ x₄ = semaevS4 a b x₁ x₂ x₃ x₄ := by
  unfold semaevS4 quadResultant semaevS3A semaevS3B semaevS3C
  ring

/-- Symmetry of `semaevS4Coeffs` in its first two arguments `(x₁, x₂)`. -/
theorem semaevS4Coeffs_swap12 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    semaevS4Coeffs a b x₂ x₁ x₃ = semaevS4Coeffs a b x₁ x₂ x₃ := by
  unfold semaevS4Coeffs
  have hA : semaevS3A x₂ x₁ = semaevS3A x₁ x₂ := by unfold semaevS3A; ring
  have hB : semaevS3B a b x₂ x₁ = semaevS3B a b x₁ x₂ := by unfold semaevS3B; ring
  have hC : semaevS3C a b x₂ x₁ = semaevS3C a b x₁ x₂ := by unfold semaevS3C; ring
  rw [hA, hB, hC]

/-- Symmetry of `semaevS5` in its first two arguments `(x₁, x₂)`. -/
theorem semaevS5_swap12 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ x₅ : R) :
    semaevS5 a b x₂ x₁ x₃ x₄ x₅ = semaevS5 a b x₁ x₂ x₃ x₄ x₅ := by
  unfold semaevS5
  rw [semaevS4Coeffs_swap12]

/-- **HEADLINE 6A — Multi-Order Border `roABP` Sum `IPS_lin` Floor on Semaev `S₄`:**
ANY sum of `s` completely arbitrary-order border `roABP`s refuting `S₄(x₁, c₀, x₂, x_R)` satisfies
`min (((2 ^ (k / 2 ^ s) - 2) + 12) / 13) ((2 ^ (k / 2 ^ s) + 3) / 4) ≤ ∑ t, W t`! -/
theorem sum_multiOrder_border_roABP_IPS_S4_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k s : ℕ} (ords : Fin s → ((Fin k ⊕ Fin k) ≃ Fin (2 * k))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 a b (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs K (Fin k ⊕ Fin k) s ords W C) :
    min (((2 ^ (k / 2 ^ s) - 2) + 12) / 13) ((2 ^ (k / 2 ^ s) + 3) / 4) ≤ ∑ t : Fin s, W t := by
  classical
  let A₀ : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inl
  let B₀ : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inr
  have hA₀_card : k ≤ A₀.card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hB₀_card : k ≤ B₀.card := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨A, B, hAsub, hBsub, hAc, hBc, hsep⟩ :=
    simultaneous_multiOrder_cut_separation A₀ B₀ k hA₀_card hB₀_card s ords
  obtain ⟨R, hRborder, hCsum⟩ := hsum
  let patch : ({a // a ∈ A} → Bool) → ({b // b ∈ B} → Bool) → (Fin k ⊕ Fin k → Bool) :=
    fun u v x => if hA : x ∈ A then u ⟨x, hA⟩ else if hB : x ∈ B then v ⟨x, hB⟩ else false
  have hfac_each : ∀ t : Fin s, HasFactorRank (fun u v => R t (patch u v)) (W t) := fun t => by
    obtain ⟨ct, _, hdir⟩ := hsep t
    exact factorRank_on_separated_subsets
      (anyOrderRoABP_of_anyOrderBorderRoABP (hRborder t)) A B hdir
  let M : Fin s → Matrix ({a // a ∈ A} → Bool) ({b // b ∈ B} → Bool) K :=
    fun t u v => R t (patch u v)
  have hfac_sum : HasFactorRank (fun u v => C (patch u v)) (∑ t : Fin s, W t) := by
    refine hasFactorRank_congr (hasFactorRank_sum_pieces M W hfac_each) fun u v => ?_
    rw [Matrix.sum_apply, hCsum (patch u v)]
  let pad₁ : ({a // a ∈ A} → Bool) → (Fin k → Bool) := fun u i =>
    if hA : (Sum.inl i : Fin k ⊕ Fin k) ∈ A then u ⟨Sum.inl i, hA⟩ else false
  let pad₂ : ({b // b ∈ B} → Bool) → (Fin k → Bool) := fun v j =>
    if hB : (Sum.inr j : Fin k ⊕ Fin k) ∈ B then v ⟨Sum.inr j, hB⟩ else false
  have hpad₁_inj : Function.Injective pad₁ := by
    intro u₁ u₂ heq
    funext ⟨x, hxA⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hAsub hxA)
    simpa [pad₁, hxA] using congrFun heq i
  have hpad₂_inj : Function.Injective pad₂ := by
    intro v₁ v₂ heq
    funext ⟨x, hxB⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hBsub hxB)
    simpa [pad₂, hxB] using congrFun heq j
  have hpatch_inl : ∀ u v i, patch u v (Sum.inl i) = pad₁ u i := by
    intro u v i; dsimp only [patch, pad₁]
    by_cases hA : (Sum.inl i : Fin k ⊕ Fin k) ∈ A
    · simp [hA]
    · have hB : (Sum.inl i : Fin k ⊕ Fin k) ∉ B := fun hb => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hBsub hb); exact Sum.inl_ne_inr hj.symm
      simp [hA, hB]
  have hpatch_inr : ∀ u v j, patch u v (Sum.inr j) = pad₂ v j := by
    intro u v j; dsimp only [patch, pad₂]
    have hA : (Sum.inr j : Fin k ⊕ Fin k) ∉ A := fun ha => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hAsub ha); exact Sum.inl_ne_inr hi
    by_cases hB : (Sum.inr j : Fin k ⊕ Fin k) ∈ B <;> simp [hA, hB]
  let S₁ : Finset K := Finset.univ.image (fun u => enc₁ (pad₁ u))
  let S₂ : Finset K := Finset.univ.image (fun v => enc₂ (pad₂ v))
  have hS₁_card : 2 ^ (k / 2 ^ s) ≤ S₁.card := by
    dsimp only [S₁]
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => hpad₁_inj (h1_inj h)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) hAc
  have hS₂_card : 2 ^ (k / 2 ^ s) ≤ S₂.card := by
    dsimp only [S₂]
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ h => hpad₂_inj (h2_inj h)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) hBc
  have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS4 a b x₁ c₀ x₂ x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂ h0
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h1 := hips (patch u v)
    simp only [hpatch_inl, hpatch_inr] at h1
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  let inv₁ : {x // x ∈ S₁} → ({a // a ∈ A} → Bool) :=
    fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ S₂} → ({b // b ∈ B} → Bool) :=
    fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (pad₁ (inv₁ x)) = x.1 := fun x =>
    (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (pad₂ (inv₂ y)) = y.1 := fun y =>
    (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  have hfac_S4 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
      (semaevS4 a b x.1 c₀ y.1 x_R)⁻¹) (∑ t : Fin s, W t) := by
    refine hasFactorRank_congr (hasFactorRank_submatrix hfac_sum inv₁ inv₂) fun x y => ?_
    change C (patch (inv₁ x) (inv₂ y)) = (semaevS4 a b x.1 c₀ y.1 x_R)⁻¹
    have h1 := hips (patch (inv₁ x) (inv₂ y))
    simp only [hpatch_inl, hpatch_inr, hinv₁, hinv₂] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hlb := semaevS4_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR S₁ S₂ hnz
    (∑ t : Fin s, W t) hfac_S4
  exact le_trans (min_le_min (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))) hlb

/-- **HEADLINE 6B — Multi-Order Border `roABP` Sum `IPS_lin` Floor on Semaev `S₅`:**
ANY sum of `s` completely arbitrary-order border `roABP`s refuting `S₅(x₁, c₀, x₃, x_R, x_R)`
satisfies `min (((2 ^ (k / 2 ^ s) - 3) + 40) / 41) ((2 ^ (k / 2 ^ s) + 7) / 8) ≤ ∑ t, W t`! -/
theorem sum_multiOrder_border_roABP_IPS_S5_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
    {k s : ℕ} (ords : Fin s → ((Fin k ⊕ Fin k) ≃ Fin (2 * k))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS5 a b (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j))) x_R x_R) C)
    (hsum : IsSumOfBorderRoABPs K (Fin k ⊕ Fin k) s ords W C) :
    min (((2 ^ (k / 2 ^ s) - 3) + 40) / 41) ((2 ^ (k / 2 ^ s) + 7) / 8) ≤ ∑ t : Fin s, W t := by
  classical
  let A₀ : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inl
  let B₀ : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inr
  have hA₀_card : k ≤ A₀.card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hB₀_card : k ≤ B₀.card := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨A, B, hAsub, hBsub, hAc, hBc, hsep⟩ :=
    simultaneous_multiOrder_cut_separation A₀ B₀ k hA₀_card hB₀_card s ords
  obtain ⟨R, hRborder, hCsum⟩ := hsum
  let patch : ({a // a ∈ A} → Bool) → ({b // b ∈ B} → Bool) → (Fin k ⊕ Fin k → Bool) :=
    fun u v x => if hA : x ∈ A then u ⟨x, hA⟩ else if hB : x ∈ B then v ⟨x, hB⟩ else false
  have hfac_each : ∀ t : Fin s, HasFactorRank (fun u v => R t (patch u v)) (W t) := fun t => by
    obtain ⟨ct, _, hdir⟩ := hsep t
    exact factorRank_on_separated_subsets
      (anyOrderRoABP_of_anyOrderBorderRoABP (hRborder t)) A B hdir
  let M : Fin s → Matrix ({a // a ∈ A} → Bool) ({b // b ∈ B} → Bool) K :=
    fun t u v => R t (patch u v)
  have hfac_sum : HasFactorRank (fun u v => C (patch u v)) (∑ t : Fin s, W t) := by
    refine hasFactorRank_congr (hasFactorRank_sum_pieces M W hfac_each) fun u v => ?_
    rw [Matrix.sum_apply, hCsum (patch u v)]
  let pad₁ : ({a // a ∈ A} → Bool) → (Fin k → Bool) := fun u i =>
    if hA : (Sum.inl i : Fin k ⊕ Fin k) ∈ A then u ⟨Sum.inl i, hA⟩ else false
  let pad₂ : ({b // b ∈ B} → Bool) → (Fin k → Bool) := fun v j =>
    if hB : (Sum.inr j : Fin k ⊕ Fin k) ∈ B then v ⟨Sum.inr j, hB⟩ else false
  have hpad₁_inj : Function.Injective pad₁ := by
    intro u₁ u₂ heq
    funext ⟨x, hxA⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hAsub hxA)
    simpa [pad₁, hxA] using congrFun heq i
  have hpad₂_inj : Function.Injective pad₂ := by
    intro v₁ v₂ heq
    funext ⟨x, hxB⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hBsub hxB)
    simpa [pad₂, hxB] using congrFun heq j
  have hpatch_inl : ∀ u v i, patch u v (Sum.inl i) = pad₁ u i := by
    intro u v i; dsimp only [patch, pad₁]
    by_cases hA : (Sum.inl i : Fin k ⊕ Fin k) ∈ A
    · simp [hA]
    · have hB : (Sum.inl i : Fin k ⊕ Fin k) ∉ B := fun hb => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hBsub hb); exact Sum.inl_ne_inr hj.symm
      simp [hA, hB]
  have hpatch_inr : ∀ u v j, patch u v (Sum.inr j) = pad₂ v j := by
    intro u v j; dsimp only [patch, pad₂]
    have hA : (Sum.inr j : Fin k ⊕ Fin k) ∉ A := fun ha => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hAsub ha); exact Sum.inl_ne_inr hi
    by_cases hB : (Sum.inr j : Fin k ⊕ Fin k) ∈ B <;> simp [hA, hB]
  let S₁ : Finset K := Finset.univ.image (fun u => enc₁ (pad₁ u))
  let S₂ : Finset K := Finset.univ.image (fun v => enc₂ (pad₂ v))
  have hS₁_card : 2 ^ (k / 2 ^ s) ≤ S₁.card := by
    dsimp only [S₁]
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => hpad₁_inj (h1_inj h)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) hAc
  have hS₂_card : 2 ^ (k / 2 ^ s) ≤ S₂.card := by
    dsimp only [S₂]
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ h => hpad₂_inj (h2_inj h)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) hBc
  have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS5 a b x₁ c₀ x₂ x_R x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂ h0
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h1 := hips (patch u v)
    simp only [hpatch_inl, hpatch_inr] at h1
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  let inv₁ : {x // x ∈ S₁} → ({a // a ∈ A} → Bool) :=
    fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ S₂} → ({b // b ∈ B} → Bool) :=
    fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (pad₁ (inv₁ x)) = x.1 := fun x =>
    (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (pad₂ (inv₂ y)) = y.1 := fun y =>
    (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  have hfac_S5 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
      (semaevS5 a b x.1 c₀ y.1 x_R x_R)⁻¹) (∑ t : Fin s, W t) := by
    refine hasFactorRank_congr (hasFactorRank_submatrix hfac_sum inv₁ inv₂) fun x y => ?_
    change C (patch (inv₁ x) (inv₂ y)) = (semaevS5 a b x.1 c₀ y.1 x_R x_R)⁻¹
    have h1 := hips (patch (inv₁ x) (inv₂ y))
    simp only [hpatch_inl, hpatch_inr, hinv₁, hinv₂] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hlb := semaevS5_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR h2R S₁ S₂ hnz
    (∑ t : Fin s, W t) hfac_S5
  exact le_trans (min_le_min (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))) hlb

private theorem two_ne_zero_p521_c6 : (2 : ZMod p521_p) ≠ 0 := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  intro h
  have hdvd : p521_p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h
  have hle : p521_p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  unfold p521_p at hle; omega

private theorem two_ne_zero_secp_c6 : (2 : ZMod Secp256k1.p) ≠ 0 := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  intro h
  have hdvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h
  have hle : Secp256k1.p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  unfold Secp256k1.p at hle; omega

/-- **CONCRETE — `NIST P-521` `S₄` (`k = 130`) Sum of 2 Arbitrary-Order Border `roABP`s `> 2 ^ 28`:** -/
theorem p521_S4_sum2_border_roABP_IPS_gt_2_pow_28
    (c₀ x_R : ZMod p521_p)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (ords : Fin 2 → ((Fin 130 ⊕ Fin 130) ≃ Fin (2 * 130))) (W : Fin 2 → ℕ)
    {enc₁ enc₂ : (Fin 130 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 130 ⊕ Fin 130 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 130 ⊕ Fin 130) 2 ords W C) :
    2 ^ 28 < ∑ t : Fin 2, W t := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := sum_multiOrder_border_roABP_IPS_S4_lb two_ne_zero_p521_c6
    (-3) (p521_b : ZMod p521_p) c₀ x_R hc₀ hR ords W h1_inj h2_inj hips hsum
  have hnum : 2 ^ 28 < min (((2 ^ (130 / 2 ^ 2) - 2) + 12) / 13) ((2 ^ (130 / 2 ^ 2) + 3) / 4) := by
    norm_num
  exact lt_of_lt_of_le hnum hlb

/-- **CONCRETE — `NIST P-521` `S₅` (`k = 104`) Sum of 2 Arbitrary-Order Border `roABP`s `> 2 ^ 20`:** -/
theorem p521_S5_sum2_border_roABP_IPS_gt_2_pow_20
    (c₀ x_R : ZMod p521_p)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (h2R : (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) ^ 3 +
      (-3 : ZMod p521_p) * (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) +
      (p521_b : ZMod p521_p) ≠ 0)
    (ords : Fin 2 → ((Fin 104 ⊕ Fin 104) ≃ Fin (2 * 104))) (W : Fin 2 → ℕ)
    {enc₁ enc₂ : (Fin 104 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 104 ⊕ Fin 104 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS5 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j))) x_R x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 104 ⊕ Fin 104) 2 ords W C) :
    2 ^ 20 < ∑ t : Fin 2, W t := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := sum_multiOrder_border_roABP_IPS_S5_lb two_ne_zero_p521_c6
    (-3) (p521_b : ZMod p521_p) c₀ x_R hc₀ hR h2R ords W h1_inj h2_inj hips hsum
  have hnum : 2 ^ 20 < min (((2 ^ (104 / 2 ^ 2) - 3) + 40) / 41) ((2 ^ (104 / 2 ^ 2) + 7) / 8) := by
    norm_num
  exact lt_of_lt_of_le hnum hlb

/-- **CONCRETE — `secp256k1` `S₄` (`k = 63`) Sum of 2 Arbitrary-Order Border `roABP`s `> 2 ^ 11`:** -/
theorem secp256k1_S4_sum2_border_roABP_IPS_gt_2_pow_11
    (c₀ x_R : ZMod Secp256k1.p)
    (hc₀ : c₀ ^ 3 + (0 : ZMod Secp256k1.p) * c₀ + (7 : ZMod Secp256k1.p) ≠ 0)
    (hR : x_R ^ 3 + (0 : ZMod Secp256k1.p) * x_R + (7 : ZMod Secp256k1.p) ≠ 0)
    (ords : Fin 2 → ((Fin 63 ⊕ Fin 63) ≃ Fin (2 * 63))) (W : Fin 2 → ℕ)
    {enc₁ enc₂ : (Fin 63 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 63 ⊕ Fin 63 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 0 (7 : ZMod Secp256k1.p)
        (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod Secp256k1.p) (Fin 63 ⊕ Fin 63) 2 ords W C) :
    2 ^ 11 < ∑ t : Fin 2, W t := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := sum_multiOrder_border_roABP_IPS_S4_lb two_ne_zero_secp_c6
    0 (7 : ZMod Secp256k1.p) c₀ x_R hc₀ hR ords W h1_inj h2_inj hips hsum
  have hnum : 2 ^ 11 < min (((2 ^ (63 / 2 ^ 2) - 2) + 12) / 13) ((2 ^ (63 / 2 ^ 2) + 3) / 4) := by
    norm_num
  exact lt_of_lt_of_le hnum hlb

/-- **CONCRETE — `secp256k1` `S₅` (`k = 51`) Sum of 2 Arbitrary-Order Border `roABP`s `> 2 ^ 6`:** -/
theorem secp256k1_S5_sum2_border_roABP_IPS_gt_2_pow_6
    (c₀ x_R : ZMod Secp256k1.p)
    (hc₀ : c₀ ^ 3 + (0 : ZMod Secp256k1.p) * c₀ + (7 : ZMod Secp256k1.p) ≠ 0)
    (hR : x_R ^ 3 + (0 : ZMod Secp256k1.p) * x_R + (7 : ZMod Secp256k1.p) ≠ 0)
    (h2R : (doubleAbscissa (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) x_R) ^ 3 +
      (0 : ZMod Secp256k1.p) * (doubleAbscissa (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) x_R) +
      (7 : ZMod Secp256k1.p) ≠ 0)
    (ords : Fin 2 → ((Fin 51 ⊕ Fin 51) ≃ Fin (2 * 51))) (W : Fin 2 → ℕ)
    {enc₁ enc₂ : (Fin 51 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 51 ⊕ Fin 51 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS5 0 (7 : ZMod Secp256k1.p)
        (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j))) x_R x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod Secp256k1.p) (Fin 51 ⊕ Fin 51) 2 ords W C) :
    2 ^ 6 < ∑ t : Fin 2, W t := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := sum_multiOrder_border_roABP_IPS_S5_lb two_ne_zero_secp_c6
    0 (7 : ZMod Secp256k1.p) c₀ x_R hc₀ hR h2R ords W h1_inj h2_inj hips hsum
  have hnum : 2 ^ 6 < min (((2 ^ (51 / 2 ^ 2) - 3) + 40) / 41) ((2 ^ (51 / 2 ^ 2) + 7) / 8) := by
    norm_num
  exact lt_of_lt_of_le hnum hlb

/-! ## Section 2: Unrestricted-Mix Depth-3 `ΣΠ^{[d]}Σ`-IPS on Semaev `S₄` & `S₅` -/

/-- **Unrestricted-Mix Depth-3 `ΣΠ^{[d]}Σ`-IPS on Semaev `S₄`:**
ANY depth-3 `ΣΠΣ`-IPS refutation of `S₄` with `s` product gates of fan-in `≤ d` and completely
arbitrary variable mixing satisfies `min (((2^k - 2) + 12) / 13) ((2^k + 3) / 4) ≤ s * 2 ^ d`! -/
theorem unrestrictedMix_degBounded_SPS_IPS_S4_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k s d : ℕ}
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k → Bool) → (Fin k → Bool) → K}
    (hips : ∀ u v, C u v * semaevS4 a b (enc₁ u) c₀ (enc₂ v) x_R = 1)
    (hsps : IsUnrestrictedMixDegSPS s d C) :
    min (((2 ^ k - 2) + 12) / 13) ((2 ^ k + 3) / 4) ≤ s * 2 ^ d := by
  classical
  obtain ⟨m, hm, f, g, hCeq⟩ := hsps
  have hpiece : ∀ t : Fin s,
      HasFactorRank (fun u v => ∏ j : Fin (m t), (f t j u + g t j v)) (2 ^ d) := fun t =>
    hasFactorRank_mono (hasFactorRank_prod_add_sep (f t) (g t))
      (Nat.pow_le_pow_right (by omega) (hm t))
  let M : Fin s → Matrix (Fin k → Bool) (Fin k → Bool) K :=
    fun t u v => ∏ j : Fin (m t), (f t j u + g t j v)
  have hfac : HasFactorRank C (s * 2 ^ d) := by
    have h := hasFactorRank_sum_pieces M (fun _ => 2 ^ d) hpiece
    have hcard : (∑ _t : Fin s, 2 ^ d) = s * 2 ^ d := by simp
    rw [hcard] at h
    exact hasFactorRank_congr h fun u v => by rw [Matrix.sum_apply, hCeq u v]
  let S₁ : Finset K := Finset.univ.image enc₁
  let S₂ : Finset K := Finset.univ.image enc₂
  have hS₁ : S₁.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hS₂ : S₂.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h2_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS4 a b x₁ c₀ x₂ x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂ h0
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h1 := hips u v
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  let inv₁ : {x // x ∈ S₁} → (Fin k → Bool) := fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ S₂} → (Fin k → Bool) := fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (inv₁ x) = x.1 := fun x => (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (inv₂ y) = y.1 := fun y => (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  have hfac_S4 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
      (semaevS4 a b x.1 c₀ y.1 x_R)⁻¹) (s * 2 ^ d) := by
    refine hasFactorRank_congr (hasFactorRank_submatrix hfac inv₁ inv₂) fun x y => ?_
    change C (inv₁ x) (inv₂ y) = (semaevS4 a b x.1 c₀ y.1 x_R)⁻¹
    have h1 := hips (inv₁ x) (inv₂ y)
    rw [hinv₁, hinv₂] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hlb := semaevS4_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR S₁ S₂ hnz (s * 2 ^ d) hfac_S4
  rwa [hS₁, hS₂] at hlb

/-- **Unrestricted-Mix Depth-3 `ΣΠ^{[d]}Σ`-IPS on Semaev `S₅`:** -/
theorem unrestrictedMix_degBounded_SPS_IPS_S5_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
    {k s d : ℕ}
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k → Bool) → (Fin k → Bool) → K}
    (hips : ∀ u v, C u v * semaevS5 a b (enc₁ u) c₀ (enc₂ v) x_R x_R = 1)
    (hsps : IsUnrestrictedMixDegSPS s d C) :
    min (((2 ^ k - 3) + 40) / 41) ((2 ^ k + 7) / 8) ≤ s * 2 ^ d := by
  classical
  obtain ⟨m, hm, f, g, hCeq⟩ := hsps
  have hpiece : ∀ t : Fin s,
      HasFactorRank (fun u v => ∏ j : Fin (m t), (f t j u + g t j v)) (2 ^ d) := fun t =>
    hasFactorRank_mono (hasFactorRank_prod_add_sep (f t) (g t))
      (Nat.pow_le_pow_right (by omega) (hm t))
  let M : Fin s → Matrix (Fin k → Bool) (Fin k → Bool) K :=
    fun t u v => ∏ j : Fin (m t), (f t j u + g t j v)
  have hfac : HasFactorRank C (s * 2 ^ d) := by
    have h := hasFactorRank_sum_pieces M (fun _ => 2 ^ d) hpiece
    have hcard : (∑ _t : Fin s, 2 ^ d) = s * 2 ^ d := by simp
    rw [hcard] at h
    exact hasFactorRank_congr h fun u v => by rw [Matrix.sum_apply, hCeq u v]
  let S₁ : Finset K := Finset.univ.image enc₁
  let S₂ : Finset K := Finset.univ.image enc₂
  have hS₁ : S₁.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hS₂ : S₂.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h2_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS5 a b x₁ c₀ x₂ x_R x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂ h0
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h1 := hips u v
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  let inv₁ : {x // x ∈ S₁} → (Fin k → Bool) := fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ S₂} → (Fin k → Bool) := fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (inv₁ x) = x.1 := fun x => (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (inv₂ y) = y.1 := fun y => (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  have hfac_S5 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
      (semaevS5 a b x.1 c₀ y.1 x_R x_R)⁻¹) (s * 2 ^ d) := by
    refine hasFactorRank_congr (hasFactorRank_submatrix hfac inv₁ inv₂) fun x y => ?_
    change C (inv₁ x) (inv₂ y) = (semaevS5 a b x.1 c₀ y.1 x_R x_R)⁻¹
    have h1 := hips (inv₁ x) (inv₂ y)
    rw [hinv₁, hinv₂] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hlb := semaevS5_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR h2R S₁ S₂ hnz (s * 2 ^ d) hfac_S5
  rwa [hS₁, hS₂] at hlb

/-- **CONCRETE — `NIST P-521` `S₄` (`k = 130`) Unrestricted-Mix `ΣΠ^{[80]}Σ`-IPS `> 2 ^ 46`:** -/
theorem p521_S4_unrestrictedMix_deg80_SPS_IPS_gt_2_pow_46
    (c₀ x_R : ZMod p521_p)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {s : ℕ}
    {enc₁ enc₂ : (Fin 130 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 130 → Bool) → (Fin 130 → Bool) → ZMod p521_p}
    (hips : ∀ u v, C u v * semaevS4 (-3) (p521_b : ZMod p521_p) (enc₁ u) c₀ (enc₂ v) x_R = 1)
    (hsps : IsUnrestrictedMixDegSPS s 80 C) :
    2 ^ 46 < s := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := unrestrictedMix_degBounded_SPS_IPS_S4_lb two_ne_zero_p521_c6
    (-3) (p521_b : ZMod p521_p) c₀ x_R hc₀ hR h1_inj h2_inj hips hsps
  have hnum : 2 ^ 46 * 2 ^ 80 < min (((2 ^ 130 - 2) + 12) / 13) ((2 ^ 130 + 3) / 4) := by norm_num
  have hlt : 2 ^ 46 * 2 ^ 80 < s * 2 ^ 80 := lt_of_lt_of_le hnum hlb
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **CONCRETE — `NIST P-521` `S₅` (`k = 104`) Unrestricted-Mix `ΣΠ^{[60]}Σ`-IPS `> 2 ^ 38`:** -/
theorem p521_S5_unrestrictedMix_deg60_SPS_IPS_gt_2_pow_38
    (c₀ x_R : ZMod p521_p)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (h2R : (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) ^ 3 +
      (-3 : ZMod p521_p) * (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) +
      (p521_b : ZMod p521_p) ≠ 0)
    {s : ℕ}
    {enc₁ enc₂ : (Fin 104 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 104 → Bool) → (Fin 104 → Bool) → ZMod p521_p}
    (hips : ∀ u v, C u v * semaevS5 (-3) (p521_b : ZMod p521_p) (enc₁ u) c₀ (enc₂ v) x_R x_R = 1)
    (hsps : IsUnrestrictedMixDegSPS s 60 C) :
    2 ^ 38 < s := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := unrestrictedMix_degBounded_SPS_IPS_S5_lb two_ne_zero_p521_c6
    (-3) (p521_b : ZMod p521_p) c₀ x_R hc₀ hR h2R h1_inj h2_inj hips hsps
  have hnum : 2 ^ 38 * 2 ^ 60 < min (((2 ^ 104 - 3) + 40) / 41) ((2 ^ 104 + 7) / 8) := by norm_num
  have hlt : 2 ^ 38 * 2 ^ 60 < s * 2 ^ 60 := lt_of_lt_of_le hnum hlb
  exact Nat.lt_of_mul_lt_mul_right hlt

/-! ## Section 3: Coupled Multi-Equation Shared-Factor-Base Semaev `IPS` Projection Theorem -/

/-- A coupled `m`-equation functional `IPS_lin` refutation `∑ i, C i z * F i z = 1` over a shared
variable set `V` (modeling simultaneous factor-base Semaev equations `F₀, ..., F_{m-1}`). -/
def IsCoupledIPSLin {K V : Type*} [CommRing K] {m : ℕ}
    (F C : Fin m → (V → Bool) → K) : Prop :=
  ∀ z : V → Bool, ∑ i : Fin m, C i z * F i z = 1

/-- **HEADLINE 6C — Coupled Multi-Equation Shared-Factor-Base Semaev `IPS` Projection Theorem:**
If `∑ i, C i z * F i z = 1` refutes a coupled `m`-equation system over shared variables `V`, and
`φ : (U → Bool) → (V → Bool)` is ANY partial assignment / factor-base slice on which all auxiliary
equations `F i (φ u) = 0` (`i ≠ i₀`) vanish, then `u ↦ C i₀ (φ u)` is an EXACT single-equation
`IsFunctionalIPSLin` refutation of `u ↦ F i₀ (φ u)`! -/
theorem coupled_semaev_system_IPS_projection {K U V : Type*} [CommRing K] {m : ℕ}
    {F C : Fin m → (V → Bool) → K} (hcoup : IsCoupledIPSLin F C)
    (i₀ : Fin m) (φ : (U → Bool) → (V → Bool))
    (hvanish : ∀ (i : Fin m), i ≠ i₀ → ∀ u : U → Bool, F i (φ u) = 0) :
    IsFunctionalIPSLin (fun u => F i₀ (φ u)) (fun u => C i₀ (φ u)) := by
  intro u
  have h := hcoup (φ u)
  rw [Finset.sum_eq_single i₀] at h
  · exact h
  · intro i _ hne
    rw [hvanish i hne u, mul_zero]
  · intro habs; exact (habs (Finset.mem_univ i₀)).elim

/-- Partial Boolean substitution into an unrestricted `ArithFormula`: replaces variables outside a
pullback map `V → U ⊕ Bool` with constants `0` / `1`, preserving `leafSize` (`≤`)! -/
def formulaSubstPartial {K U V : Type*} [CommRing K]
    (ρ : V → U ⊕ Bool) : ArithFormula K V → ArithFormula K U
  | .const c => .const c
  | .var i => match ρ i with
      | .inl u => .var u
      | .inr b => .const (if b then 1 else 0)
  | .neg a => .neg (formulaSubstPartial ρ a)
  | .add a b => .add (formulaSubstPartial ρ a) (formulaSubstPartial ρ b)
  | .mul a b => .mul (formulaSubstPartial ρ a) (formulaSubstPartial ρ b)

theorem eval_formulaSubstPartial {K U V : Type*} [CommRing K]
    (ρ : V → U ⊕ Bool) (F : ArithFormula K V) (z : U → Bool) :
    (formulaSubstPartial ρ F).eval z =
      F.eval (fun v => match ρ v with | .inl u => z u | .inr b => b) := by
  induction F with
  | const c => rfl
  | var i =>
    unfold formulaSubstPartial
    cases h : ρ i with
    | inl u => simp [ArithFormula.eval, h]
    | inr b => simp [ArithFormula.eval, h]
  | neg a ih => simp [formulaSubstPartial, ArithFormula.eval, ih]
  | add a b iha ihb => simp [formulaSubstPartial, ArithFormula.eval, iha, ihb]
  | mul a b iha ihb => simp [formulaSubstPartial, ArithFormula.eval, iha, ihb]

theorem leafSize_formulaSubstPartial_le {K U V : Type*} [CommRing K]
    (ρ : V → U ⊕ Bool) (F : ArithFormula K V) :
    (formulaSubstPartial ρ F).leafSize ≤ F.leafSize := by
  induction F with
  | const _ => exact le_rfl
  | var i =>
    unfold formulaSubstPartial
    cases ρ i <;> simp [ArithFormula.leafSize]
  | neg a ih => exact ih
  | add a b iha ihb => simp only [formulaSubstPartial, ArithFormula.leafSize]; omega
  | mul a b iha ihb => simp only [formulaSubstPartial, ArithFormula.leafSize]; omega

/-! ## Section 4: Sharp Multi-Block Unrestricted Algebraic Formula Leaf-Size Engine (`HasSpanWithOne`) -/

/-- Exact affine-span factorization invariant: `M u v = c v + ∑ t : Fin r, a t u * b t v`.
Unlike raw factor rank (which suffers a `+1` slack at `0` leaves), `HasSpanWithOne` satisfies the
**EXACT** closure law `r₁ + r₂ + r₁ * r₂ = 2^{ℓ₁ + ℓ₂} - 1` under BOTH `+` and `*`, enabling
block-by-block summation over ALL disjoint variable blocks of ANY unrestricted `ArithFormula`! -/
def HasSpanWithOne {K α β : Type*} [CommRing K] (M : α → β → K) (r : ℕ) : Prop :=
  ∃ (a : Fin r → α → K) (b : Fin r → β → K) (c : β → K),
    ∀ u v, M u v = c v + ∑ t : Fin r, a t u * b t v

theorem hasSpanWithOne_mono {K α β : Type*} [CommRing K] {M : α → β → K} {r₁ r₂ : ℕ}
    (h : HasSpanWithOne M r₁) (hle : r₁ ≤ r₂) : HasSpanWithOne M r₂ := by
  rcases h with ⟨a, b, c, hM⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨Fin.addCases a (fun _ _ => 0), Fin.addCases b (fun _ _ => 0), c, fun u v => ?_⟩
  rw [hM u v]
  congr 1
  symm
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

theorem hasSpanWithOne_neg {K α β : Type*} [CommRing K] {M : α → β → K} {r : ℕ}
    (h : HasSpanWithOne M r) : HasSpanWithOne (fun u v => -(M u v)) r := by
  rcases h with ⟨a, b, c, hM⟩
  refine ⟨a, fun t v => -(b t v), fun v => -(c v), fun u v => ?_⟩
  dsimp only
  rw [hM u v, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => by ring

theorem hasSpanWithOne_add {K α β : Type*} [CommRing K] {M₁ M₂ : α → β → K} {r₁ r₂ : ℕ}
    (h₁ : HasSpanWithOne M₁ r₁) (h₂ : HasSpanWithOne M₂ r₂) :
    HasSpanWithOne (fun u v => M₁ u v + M₂ u v) (r₁ + r₂) := by
  rcases h₁ with ⟨a₁, b₁, c₁, hM₁⟩
  rcases h₂ with ⟨a₂, b₂, c₂, hM₂⟩
  refine ⟨Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, fun v => c₁ v + c₂ v, fun u v => ?_⟩
  dsimp only
  rw [hM₁ u v, hM₂ u v]
  have hsum : (∑ t : Fin (r₁ + r₂), Fin.addCases a₁ a₂ t u * Fin.addCases b₁ b₂ t v) =
      (∑ i : Fin r₁, a₁ i u * b₁ i v) + (∑ j : Fin r₂, a₂ j u * b₂ j v) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  rw [hsum]; ring

theorem hasSpanWithOne_mul {K α β : Type*} [CommRing K] {M₁ M₂ : α → β → K} {r₁ r₂ : ℕ}
    (h₁ : HasSpanWithOne M₁ r₁) (h₂ : HasSpanWithOne M₂ r₂) :
    HasSpanWithOne (fun u v => M₁ u v * M₂ u v) (r₁ + r₂ + r₁ * r₂) := by
  rcases h₁ with ⟨a₁, b₁, c₁, hM₁⟩
  rcases h₂ with ⟨a₂, b₂, c₂, hM₂⟩
  let e : Fin r₁ × Fin r₂ ≃ Fin (r₁ * r₂) := finProdFinEquiv
  let a12 : Fin (r₁ * r₂) → α → K := fun k u => a₁ (e.symm k).1 u * a₂ (e.symm k).2 u
  let b12 : Fin (r₁ * r₂) → β → K := fun k v => b₁ (e.symm k).1 v * b₂ (e.symm k).2 v
  let aAll : Fin (r₁ + r₂ + r₁ * r₂) → α → K :=
    Fin.addCases (Fin.addCases a₁ a₂) a12
  let bAll : Fin (r₁ + r₂ + r₁ * r₂) → β → K :=
    Fin.addCases (Fin.addCases (fun t v => b₁ t v * c₂ v) (fun t v => c₁ v * b₂ t v)) b12
  refine ⟨aAll, bAll, fun v => c₁ v * c₂ v, fun u v => ?_⟩
  dsimp only
  rw [hM₁ u v, hM₂ u v]
  have hsplit : (∑ t : Fin (r₁ + r₂ + r₁ * r₂), aAll t u * bAll t v) =
      (∑ i : Fin r₁, a₁ i u * (b₁ i v * c₂ v)) +
      (∑ j : Fin r₂, a₂ j u * (c₁ v * b₂ j v)) +
      (∑ k : Fin (r₁ * r₂), a12 k u * b12 k v) := by
    dsimp only [aAll, bAll]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    congr 1
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  rw [hsplit]
  have hprod : (∑ k : Fin (r₁ * r₂), a12 k u * b12 k v) =
      (∑ i : Fin r₁, a₁ i u * b₁ i v) * (∑ j : Fin r₂, a₂ j u * b₂ j v) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [a12, b12, Equiv.symm_apply_apply]
    ring
  rw [hprod]
  have h1 : (∑ i : Fin r₁, a₁ i u * (b₁ i v * c₂ v)) =
      (∑ i : Fin r₁, a₁ i u * b₁ i v) * c₂ v := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ j : Fin r₂, a₂ j u * (c₁ v * b₂ j v)) =
      c₁ v * (∑ j : Fin r₂, a₂ j u * b₂ j v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  ring

/-- `HasSpanWithOne M r` immediately implies `HasFactorRank M (r + 1)`. -/
theorem hasSpanWithOne_to_factorRank {K α β : Type*} [CommRing K] {M : α → β → K} {r : ℕ}
    (h : HasSpanWithOne M r) : HasFactorRank M (r + 1) := by
  rcases h with ⟨a, b, c, hM⟩
  refine ⟨fun u t => Fin.snoc (α := fun _ => K) (fun i => a i u) (1 : K) t,
          fun t v => Fin.snoc (α := fun _ => K) (fun i => b i v) (c v) t, fun u v => ?_⟩
  rw [hM u v, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, add_comm]

/-- Count of variable leaves of `F : ArithFormula K V` belonging to block `B : Finset V`. -/
def formulaBlockLeaves {K V : Type*} [DecidableEq V] (B : Finset V) :
    ArithFormula K V → ℕ
  | .const _ => 0
  | .var i => if i ∈ B then 1 else 0
  | .neg a => formulaBlockLeaves B a
  | .add a b => formulaBlockLeaves B a + formulaBlockLeaves B b
  | .mul a b => formulaBlockLeaves B a + formulaBlockLeaves B b

/-- For ANY pairwise-disjoint family of `m` variable blocks `B : Fin m → Finset V`, the sum of
block leaf counts is bounded above by the total `leafSize` of `F`! -/
theorem formula_sum_blockLeaves_le_leafSize {K V : Type*} [DecidableEq V]
    {m : ℕ} (B : Fin m → Finset V)
    (hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
    (F : ArithFormula K V) :
    ∑ j : Fin m, formulaBlockLeaves (B j) F ≤ F.leafSize := by
  induction F with
  | const _ => simp [formulaBlockLeaves, ArithFormula.leafSize]
  | var i =>
    simp only [formulaBlockLeaves, ArithFormula.leafSize]
    by_cases hex : ∃ j₀ : Fin m, i ∈ B j₀
    · rcases hex with ⟨j₀, hj₀⟩
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hne
        have hnot : i ∉ B j := Finset.disjoint_left.mp (hdisj j₀ j hne.symm) hj₀
        simp [hnot]
      · intro habs; exact (habs (Finset.mem_univ j₀)).elim
    · push Not at hex
      have h0 : ∑ j : Fin m, (if i ∈ B j then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hex j]
      omega
  | neg a ih => exact ih
  | add a b iha ihb =>
    simp only [formulaBlockLeaves, ArithFormula.leafSize, Finset.sum_add_distrib]
    omega
  | mul a b iha ihb =>
    simp only [formulaBlockLeaves, ArithFormula.leafSize, Finset.sum_add_distrib]
    omega

/-- Merge an assignment `u` on block `B` and `v` on the complement `Bᶜ` into `V → Bool`. -/
def mergeBlock {V : Type*} [DecidableEq V] (B : Finset V)
    (u : {x // x ∈ B} → Bool) (v : {x // x ∉ B} → Bool) : V → Bool :=
  fun x => if h : x ∈ B then u ⟨x, h⟩ else v ⟨x, h⟩

/-- **CROWN JEWEL — Exact Block-Leaf `HasSpanWithOne` Theorem (`arithFormula_block_hasSpanWithOne`):**
For **ANY** unrestricted algebraic formula `F : ArithFormula K V` (ZERO depth, ZERO multilinearity,
ZERO homogeneity restrictions!) and **ANY** variable block `B ⊆ V` with `ℓ = formulaBlockLeaves B F`:
- `HasSpanWithOne (fun u v => F.eval (mergeBlock B u v)) (2 ^ ℓ - 1)`, AND
- `HasFactorRank (fun u v => F.eval (mergeBlock B u v)) (2 ^ ℓ)`! -/
theorem arithFormula_block_hasSpanWithOne {K V : Type*} [CommRing K] [DecidableEq V]
    (B : Finset V) (F : ArithFormula K V) :
    HasSpanWithOne (fun u v => F.eval (mergeBlock B u v)) (2 ^ formulaBlockLeaves B F - 1) := by
  induction F with
  | const k =>
    simp only [formulaBlockLeaves, pow_zero, Nat.sub_self]
    exact ⟨Fin.elim0, Fin.elim0, fun _ => k, fun _ _ => by simp [ArithFormula.eval]⟩
  | var i =>
    simp only [formulaBlockLeaves]
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte, pow_one, show 2 - 1 = 1 by rfl]
      refine ⟨fun _ u => if u ⟨i, hi⟩ then 1 else 0, fun _ _ => 1, fun _ => 0, fun u v => ?_⟩
      simp [ArithFormula.eval, mergeBlock, hi]
    · simp only [hi, ↓reduceIte, pow_zero, Nat.sub_self]
      refine ⟨Fin.elim0, Fin.elim0, fun v => if v ⟨i, hi⟩ then 1 else 0, fun u v => ?_⟩
      simp [ArithFormula.eval, mergeBlock, hi]
  | neg a iha =>
    exact hasSpanWithOne_neg iha
  | add a b iha ihb =>
    have hadd := hasSpanWithOne_add iha ihb
    have hle : (2 ^ formulaBlockLeaves B a - 1) + (2 ^ formulaBlockLeaves B b - 1) ≤
        2 ^ (formulaBlockLeaves B a + formulaBlockLeaves B b) - 1 := by
      have ha : 1 ≤ 2 ^ formulaBlockLeaves B a := Nat.one_le_pow _ _ (by omega)
      have hb : 1 ≤ 2 ^ formulaBlockLeaves B b := Nat.one_le_pow _ _ (by omega)
      have hab : 1 ≤ 2 ^ formulaBlockLeaves B a * 2 ^ formulaBlockLeaves B b := Nat.mul_pos ha hb
      rw [pow_add]
      zify [ha, hb, hab]
      nlinarith
    simpa only [formulaBlockLeaves, ArithFormula.eval] using
      hasSpanWithOne_mono hadd hle
  | mul a b iha ihb =>
    have hmul := hasSpanWithOne_mul iha ihb
    have heq : (2 ^ formulaBlockLeaves B a - 1) + (2 ^ formulaBlockLeaves B b - 1) +
        (2 ^ formulaBlockLeaves B a - 1) * (2 ^ formulaBlockLeaves B b - 1) =
        2 ^ (formulaBlockLeaves B a + formulaBlockLeaves B b) - 1 := by
      have ha : 1 ≤ 2 ^ formulaBlockLeaves B a := Nat.one_le_pow _ _ (by omega)
      have hb : 1 ≤ 2 ^ formulaBlockLeaves B b := Nat.one_le_pow _ _ (by omega)
      have hab : 1 ≤ 2 ^ formulaBlockLeaves B a * 2 ^ formulaBlockLeaves B b := Nat.mul_pos ha hb
      rw [pow_add]
      zify [ha, hb, hab]
      ring
    simpa only [formulaBlockLeaves, ArithFormula.eval, heq] using hmul

theorem arithFormula_block_factorRank {K V : Type*} [CommRing K] [DecidableEq V]
    (B : Finset V) (F : ArithFormula K V) :
    HasFactorRank (fun u v => F.eval (mergeBlock B u v)) (2 ^ formulaBlockLeaves B F) := by
  have hpos : 1 ≤ 2 ^ formulaBlockLeaves B F := Nat.one_le_pow _ _ (by omega)
  have h := hasSpanWithOne_to_factorRank (arithFormula_block_hasSpanWithOne B F)
  rwa [Nat.sub_add_cancel hpos] at h

/-! ### Concrete Multi-Block Unrestricted Formula Leaf-Size Headlines (`S₃`, `S₄`, `S₅`) -/

/-- **HEADLINE 6D — Universal 2-Block Unrestricted Formula Leaf-Size Floor on Semaev `S₃`:**
For ANY unrestricted `ArithFormula K (Fin k ⊕ Fin k)` refuting `S₃(enc₁ u, enc₂ v, x_R)`:
- Block `0` (`x₁`) requires `(2^k + 1) / 3 ≤ 2 ^ L₀`,
- Block `1` (`x₂`) requires `(2^k + 1) / 3 ≤ 2 ^ L₁`,
- Hence **`L₀ + L₁ ≤ F.leafSize`** (DOUBLING our PR #6 single-block bound!). -/
theorem semaevS3_multiBlock_formula_leafSize_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k : ℕ} {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (F : ArithFormula K (Fin k ⊕ Fin k))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 a b (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R)
      F.eval) :
    ∃ L₀ L₁ : ℕ,
      (2 ^ k + 1) / 3 ≤ 2 ^ L₀ ∧
      (2 ^ k + 1) / 3 ≤ 2 ^ L₁ ∧
      L₀ + L₁ ≤ F.leafSize := by
  classical
  let B₀ : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inl
  let B₁ : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inr
  let blocks : Fin 2 → Finset (Fin k ⊕ Fin k) := ![B₀, B₁]
  have hdisj : ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → Disjoint (blocks j₁) (blocks j₂) := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂
    · exact (hne rfl).elim
    · rw [Finset.disjoint_left]; intro x hx0 hx1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx0
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx1
      exact Sum.inl_ne_inr (hi.trans hj.symm)
    · rw [Finset.disjoint_left]; intro x hx1 hx0
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx0
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx1
      exact Sum.inl_ne_inr (hi.trans hj.symm)
    · exact (hne rfl).elim
  have hsum_le : formulaBlockLeaves B₀ F + formulaBlockLeaves B₁ F ≤ F.leafSize := by
    have h := formula_sum_blockLeaves_le_leafSize blocks hdisj F
    simpa [blocks, Fin.sum_univ_two] using h
  -- Helper: extract S₃ factor rank on B₀ (rows = x₁, cols = x₂)
  let S₁ : Finset K := Finset.univ.image enc₁
  let S₂ : Finset K := Finset.univ.image enc₂
  have hS₁ : S₁.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hS₂ : S₂.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h2_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS3 a b x₁ x₂ x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂ h0
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h1 := hips (Sum.elim u v)
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  let inv₁ : {x // x ∈ S₁} → (Fin k → Bool) := fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ S₂} → (Fin k → Bool) := fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (inv₁ x) = x.1 := fun x => (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (inv₂ y) = y.1 := fun y => (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  -- Map `Fin k → Bool` into `{x // x ∈ B₀} → Bool` and `{x // x ∉ B₀} → Bool`
  let toB₀ : (Fin k → Bool) → ({x // x ∈ B₀} → Bool) := fun u x =>
    match x.1 with | .inl i => u i | .inr _ => false
  let toB₀c : (Fin k → Bool) → ({x // x ∉ B₀} → Bool) := fun v x =>
    match x.1 with | .inl _ => false | .inr j => v j
  have hmerge0 : ∀ u v, mergeBlock B₀ (toB₀ u) (toB₀c v) = Sum.elim u v := by
    intro u v; funext x
    cases x with
    | inl i =>
      have hi : (Sum.inl i : Fin k ⊕ Fin k) ∈ B₀ := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simp [mergeBlock, hi, toB₀]
    | inr j =>
      have hj : (Sum.inr j : Fin k ⊕ Fin k) ∉ B₀ := fun h => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact Sum.inl_ne_inr hi
      simp [mergeBlock, hj, toB₀c]
  have hfac0 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
      (semaevS3 a b x.1 y.1 x_R)⁻¹) (2 ^ formulaBlockLeaves B₀ F) := by
    have hbase := arithFormula_block_factorRank B₀ F
    refine hasFactorRank_congr
      (hasFactorRank_submatrix hbase (fun x => toB₀ (inv₁ x)) (fun y => toB₀c (inv₂ y))) fun x y => ?_
    change F.eval (mergeBlock B₀ (toB₀ (inv₁ x)) (toB₀c (inv₂ y))) = (semaevS3 a b x.1 y.1 x_R)⁻¹
    rw [hmerge0]
    have h1 := hips (Sum.elim (inv₁ x) (inv₂ y))
    simp only [Sum.elim_inl, Sum.elim_inr, hinv₁, hinv₂] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hL0 : (2 ^ k + 1) / 3 ≤ 2 ^ formulaBlockLeaves B₀ F := by
    have h := semaevS3_inv_evalMatrix_factorRank_lb h2 a b x_R hR S₁ S₂ hnz _ hfac0
    have her : S₁.card - 1 ≤ (S₁.erase x_R).card := Finset.pred_card_le_card_erase
    rw [hS₁] at her; rw [hS₂] at h
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have hmin : (2 ^ k + 1) / 3 ≤ min (((S₁.erase x_R).card + 2) / 3) ((2 ^ k + 1) / 2) := by omega
    exact le_trans hmin h
  -- Same on B₁ (rows = x₂, cols = x₁; transpose!)
  let toB₁ : (Fin k → Bool) → ({x // x ∈ B₁} → Bool) := fun v x =>
    match x.1 with | .inl _ => false | .inr j => v j
  let toB₁c : (Fin k → Bool) → ({x // x ∉ B₁} → Bool) := fun u x =>
    match x.1 with | .inl i => u i | .inr _ => false
  have hmerge1 : ∀ v u, mergeBlock B₁ (toB₁ v) (toB₁c u) = Sum.elim u v := by
    intro v u; funext x
    cases x with
    | inl i =>
      have hi : (Sum.inl i : Fin k ⊕ Fin k) ∉ B₁ := fun h => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact Sum.inl_ne_inr hj.symm
      simp [mergeBlock, hi, toB₁c]
    | inr j =>
      have hj : (Sum.inr j : Fin k ⊕ Fin k) ∈ B₁ := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp [mergeBlock, hj, toB₁]
  have hfac1 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
      (semaevS3 a b x.1 y.1 x_R)⁻¹) (2 ^ formulaBlockLeaves B₁ F) := by
    have hbase := hasFactorRank_transpose (arithFormula_block_factorRank B₁ F)
    refine hasFactorRank_congr
      (hasFactorRank_submatrix hbase (fun x => toB₁c (inv₁ x)) (fun y => toB₁ (inv₂ y))) fun x y => ?_
    change F.eval (mergeBlock B₁ (toB₁ (inv₂ y)) (toB₁c (inv₁ x))) = (semaevS3 a b x.1 y.1 x_R)⁻¹
    rw [hmerge1]
    have h1 := hips (Sum.elim (inv₁ x) (inv₂ y))
    simp only [Sum.elim_inl, Sum.elim_inr, hinv₁, hinv₂] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hL1 : (2 ^ k + 1) / 3 ≤ 2 ^ formulaBlockLeaves B₁ F := by
    have h := semaevS3_inv_evalMatrix_factorRank_lb h2 a b x_R hR S₁ S₂ hnz _ hfac1
    have her : S₁.card - 1 ≤ (S₁.erase x_R).card := Finset.pred_card_le_card_erase
    rw [hS₁] at her; rw [hS₂] at h
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have hmin : (2 ^ k + 1) / 3 ≤ min (((S₁.erase x_R).card + 2) / 3) ((2 ^ k + 1) / 2) := by omega
    exact le_trans hmin h
  exact ⟨formulaBlockLeaves B₀ F, formulaBlockLeaves B₁ F, hL0, hL1, hsum_le⟩

/-- **CONCRETE — `NIST P-521` `S₃` Unrestricted Formula Leaf Size `> 343` (MORE THAN DOUBLING PR #6!):** -/
theorem p521_S3_multiBlock_formula_leafSize_gt_343
    (x_R : ZMod p521_p)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {enc₁ enc₂ : (Fin 173 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (F : ArithFormula (ZMod p521_p) (Fin 173 ⊕ Fin 173))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) F.eval) :
    343 < F.leafSize := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  obtain ⟨L₀, L₁, h0, h1, hsum⟩ :=
    semaevS3_multiBlock_formula_leafSize_lb two_ne_zero_p521_c6
      (-3) (p521_b : ZMod p521_p) x_R hR h1_inj h2_inj F hips
  have hge0 : 172 ≤ L₀ := by
    by_contra hlt
    have hle : L₀ ≤ 171 := by omega
    have hpow : 2 ^ L₀ ≤ 2 ^ 171 := Nat.pow_le_pow_right (by omega) hle
    have hnum : 2 ^ 171 < (2 ^ 173 + 1) / 3 := by norm_num
    omega
  have hge1 : 172 ≤ L₁ := by
    by_contra hlt
    have hle : L₁ ≤ 171 := by omega
    have hpow : 2 ^ L₁ ≤ 2 ^ 171 := Nat.pow_le_pow_right (by omega) hle
    have hnum : 2 ^ 171 < (2 ^ 173 + 1) / 3 := by norm_num
    omega
  omega

/-- **CONCRETE — `secp256k1` `S₃` Unrestricted Formula Leaf Size `> 167` (DOUBLING PR #6!):** -/
theorem secp256k1_S3_multiBlock_formula_leafSize_gt_167
    (x_R : ZMod Secp256k1.p)
    (hR : x_R ^ 3 + (0 : ZMod Secp256k1.p) * x_R + (7 : ZMod Secp256k1.p) ≠ 0)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (F : ArithFormula (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 0 (7 : ZMod Secp256k1.p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) F.eval) :
    167 < F.leafSize := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  obtain ⟨L₀, L₁, h0, h1, hsum⟩ :=
    semaevS3_multiBlock_formula_leafSize_lb two_ne_zero_secp_c6
      0 (7 : ZMod Secp256k1.p) x_R hR h1_inj h2_inj F hips
  have hge0 : 84 ≤ L₀ := by
    by_contra hlt
    have hle : L₀ ≤ 83 := by omega
    have hpow : 2 ^ L₀ ≤ 2 ^ 83 := Nat.pow_le_pow_right (by omega) hle
    have hnum : 2 ^ 83 < (2 ^ 85 + 1) / 3 := by norm_num
    omega
  have hge1 : 84 ≤ L₁ := by
    by_contra hlt
    have hle : L₁ ≤ 83 := by omega
    have hpow : 2 ^ L₁ ≤ 2 ^ 83 := Nat.pow_le_pow_right (by omega) hle
    have hnum : 2 ^ 83 < (2 ^ 85 + 1) / 3 := by norm_num
    omega
  omega

/-- Helper: extract a 2-block `HasFactorRank` bound from `arithFormula_block_factorRank` on a
4-block variable type `Fin 4 × Fin k` by fixing two blocks and varying one block inside `B j` and
one partner block `B j'` (`j ≠ j'`). -/
private theorem formula_fourBlock_slice_factorRank {K : Type*} [CommRing K] {k : ℕ}
    (F : ArithFormula K (Fin 4 × Fin k)) (j j' : Fin 4) (_hne : j ≠ j')
    (fixed : Fin 4 → Fin k → Bool) :
    let B : Finset (Fin 4 × Fin k) := Finset.univ.filter (fun p => p.1 = j)
    let eval4 : (Fin k → Bool) → (Fin k → Bool) → K :=
      fun u v => F.eval (fun p =>
        if p.1 = j then u p.2 else if p.1 = j' then v p.2 else fixed p.1 p.2)
    HasFactorRank eval4 (2 ^ formulaBlockLeaves B F) := by
  classical
  intro B eval4
  have hbase := arithFormula_block_factorRank B F
  let toB : (Fin k → Bool) → ({p // p ∈ B} → Bool) := fun u p => u p.1.2
  let toBc : (Fin k → Bool) → ({p // p ∉ B} → Bool) := fun v p =>
    if p.1.1 = j' then v p.1.2 else fixed p.1.1 p.1.2
  refine hasFactorRank_congr (hasFactorRank_submatrix hbase toB toBc) fun u v => ?_
  change F.eval (mergeBlock B (toB u) (toBc v)) = eval4 u v
  dsimp only [eval4]
  congr 1
  funext p
  by_cases hp : p.1 = j
  · have hmem : p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
    simp [mergeBlock, hmem, hp, toB]
  · have hmem : p ∉ B := fun h => hp (Finset.mem_filter.mp h).2
    simp [mergeBlock, hmem, hp, toBc]

/-- **HEADLINE 6E — Universal 4-Block Unrestricted Formula Leaf-Size Floor on Full 4-Variable Semaev `S₄`:**
On ANY unrestricted `ArithFormula K (Fin 4 × Fin k)` refuting `S₄(enc₀ z₀, enc₁ z₁, enc₂ z₂, enc₃ z₃)`
where the default constant `enc_j (fun _ => false)` is non-2-torsion for each `j : Fin 4`:
ALL FOUR disjoint variable blocks require `min (((2^k - 2) + 12) / 13) ((2^k + 3) / 4) ≤ 2 ^ L_j`,
giving **`L₀ + L₁ + L₂ + L₃ ≤ F.leafSize`**! -/
theorem semaevS4_fourBlock_formula_leafSize_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b : K) {k : ℕ}
    (enc : Fin 4 → (Fin k → Bool) → K)
    (hinj : ∀ j : Fin 4, Function.Injective (enc j))
    (hnon2 : ∀ j : Fin 4, (enc j (fun _ => false)) ^ 3 + a * (enc j (fun _ => false)) + b ≠ 0)
    (F : ArithFormula K (Fin 4 × Fin k))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 a b
        (enc 0 (fun i => z (0, i)))
        (enc 1 (fun i => z (1, i)))
        (enc 2 (fun i => z (2, i)))
        (enc 3 (fun i => z (3, i))))
      F.eval) :
    ∃ L : Fin 4 → ℕ,
      (∀ j : Fin 4, min (((2 ^ k - 2) + 12) / 13) ((2 ^ k + 3) / 4) ≤ 2 ^ (L j)) ∧
      ∑ j : Fin 4, L j ≤ F.leafSize := by
  classical
  let B : Fin 4 → Finset (Fin 4 × Fin k) := fun j => Finset.univ.filter (fun p => p.1 = j)
  have hdisj : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hsum_le : ∑ j : Fin 4, formulaBlockLeaves (B j) F ≤ F.leafSize :=
    formula_sum_blockLeaves_le_leafSize B hdisj F
  let zeroVec : Fin k → Bool := fun _ => false
  let fixed : Fin 4 → Fin k → Bool := fun _ => zeroVec
  -- Helper: given a pair (j, j') with j ≠ j' whose evaluation equals S₄(enc j u, c₀, enc j' v, x_R)
  have hrank_of_eq : ∀ (j j' : Fin 4) (hne : j ≠ j') (c₀ x_R : K),
      c₀ ^ 3 + a * c₀ + b ≠ 0 → x_R ^ 3 + a * x_R + b ≠ 0 →
      (∀ u v, F.eval (fun p => if p.1 = j then u p.2 else if p.1 = j' then v p.2 else zeroVec p.2) *
        semaevS4 a b (enc j u) c₀ (enc j' v) x_R = 1) →
      min (((2 ^ k - 2) + 12) / 13) ((2 ^ k + 3) / 4) ≤ 2 ^ formulaBlockLeaves (B j) F := by
    intro j j' hne c₀ x_R hc₀ hR hslice
    have hfac := formula_fourBlock_slice_factorRank F j j' hne fixed
    let S₁ : Finset K := Finset.univ.image (enc j)
    let S₂ : Finset K := Finset.univ.image (enc j')
    have hS₁ : S₁.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ (hinj j), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hS₂ : S₂.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ (hinj j'), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS4 a b x₁ c₀ x₂ x_R ≠ 0 := by
      intro x₁ hx₁ x₂ hx₂ h0
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
      have h1 := hslice u v; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    let inv₁ : {x // x ∈ S₁} → (Fin k → Bool) := fun x => Classical.choose (Finset.mem_image.mp x.2)
    let inv₂ : {y // y ∈ S₂} → (Fin k → Bool) := fun y => Classical.choose (Finset.mem_image.mp y.2)
    have hinv₁ : ∀ x, enc j (inv₁ x) = x.1 := fun x => (Classical.choose_spec (Finset.mem_image.mp x.2)).2
    have hinv₂ : ∀ y, enc j' (inv₂ y) = y.1 := fun y => (Classical.choose_spec (Finset.mem_image.mp y.2)).2
    have hfac_S4 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
        (semaevS4 a b x.1 c₀ y.1 x_R)⁻¹) (2 ^ formulaBlockLeaves (B j) F) := by
      refine hasFactorRank_congr (hasFactorRank_submatrix hfac inv₁ inv₂) fun x y => ?_
      have h1 := hslice (inv₁ x) (inv₂ y)
      rw [hinv₁, hinv₂] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hlb := semaevS4_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR S₁ S₂ hnz _ hfac_S4
    rwa [hS₁, hS₂] at hlb
  -- Helper: transpose version (when j is in the 3rd slot of S₄, j' is in the 1st slot!)
  have hrank_of_eq_T : ∀ (j j' : Fin 4) (hne : j ≠ j') (c₀ x_R : K),
      c₀ ^ 3 + a * c₀ + b ≠ 0 → x_R ^ 3 + a * x_R + b ≠ 0 →
      (∀ u v, F.eval (fun p => if p.1 = j then u p.2 else if p.1 = j' then v p.2 else zeroVec p.2) *
        semaevS4 a b (enc j' v) c₀ (enc j u) x_R = 1) →
      min (((2 ^ k - 2) + 12) / 13) ((2 ^ k + 3) / 4) ≤ 2 ^ formulaBlockLeaves (B j) F := by
    intro j j' hne c₀ x_R hc₀ hR hslice
    have hfac := hasFactorRank_transpose (formula_fourBlock_slice_factorRank F j j' hne fixed)
    let S₁ : Finset K := Finset.univ.image (enc j')
    let S₂ : Finset K := Finset.univ.image (enc j)
    have hS₁ : S₁.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ (hinj j'), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hS₂ : S₂.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ (hinj j), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS4 a b x₁ c₀ x₂ x_R ≠ 0 := by
      intro x₁ hx₁ x₂ hx₂ h0
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₂
      have h1 := hslice u v; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    let inv₁ : {x // x ∈ S₁} → (Fin k → Bool) := fun x => Classical.choose (Finset.mem_image.mp x.2)
    let inv₂ : {y // y ∈ S₂} → (Fin k → Bool) := fun y => Classical.choose (Finset.mem_image.mp y.2)
    have hinv₁ : ∀ x, enc j' (inv₁ x) = x.1 := fun x => (Classical.choose_spec (Finset.mem_image.mp x.2)).2
    have hinv₂ : ∀ y, enc j (inv₂ y) = y.1 := fun y => (Classical.choose_spec (Finset.mem_image.mp y.2)).2
    have hfac_S4 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
        (semaevS4 a b x.1 c₀ y.1 x_R)⁻¹) (2 ^ formulaBlockLeaves (B j) F) := by
      refine hasFactorRank_congr (hasFactorRank_submatrix hfac inv₁ inv₂) fun x y => ?_
      have h1 := hslice (inv₂ y) (inv₁ x)
      rw [hinv₁, hinv₂] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hlb := semaevS4_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR S₁ S₂ hnz _ hfac_S4
    rwa [hS₁, hS₂] at hlb
  refine ⟨fun j => formulaBlockLeaves (B j) F, ?_, hsum_le⟩
  intro j
  fin_cases j
  · -- Block 0 vs Block 2 (fixing 1, 3)
    refine hrank_of_eq 0 2 (by decide) (enc 1 zeroVec) (enc 3 zeroVec) (hnon2 1) (hnon2 3) fun u v => ?_
    simpa [zeroVec] using hips (fun p => if p.1 = 0 then u p.2 else if p.1 = 2 then v p.2 else zeroVec p.2)
  · -- Block 1 vs Block 2 (fixing 0, 3; swap 1 & 2 via `semaevS4_swap12`!)
    refine hrank_of_eq 1 2 (by decide) (enc 0 zeroVec) (enc 3 zeroVec) (hnon2 0) (hnon2 3) fun u v => ?_
    have h := hips (fun p => if p.1 = 1 then u p.2 else if p.1 = 2 then v p.2 else zeroVec p.2)
    simp only [Fin.reduceEq, ↓reduceIte] at h
    rwa [semaevS4_swap12]
  · -- Block 2 vs Block 0 (transpose of Block 0 vs Block 2!)
    refine hrank_of_eq_T 2 0 (by decide) (enc 1 zeroVec) (enc 3 zeroVec) (hnon2 1) (hnon2 3) fun u v => ?_
    simpa [zeroVec] using hips (fun p => if p.1 = 2 then u p.2 else if p.1 = 0 then v p.2 else zeroVec p.2)
  · -- Block 3 vs Block 0 (fixing 1, 2; swap 3 & 4 via `semaevS4_swap34`!)
    refine hrank_of_eq_T 3 0 (by decide) (enc 1 zeroVec) (enc 2 zeroVec) (hnon2 1) (hnon2 2) fun u v => ?_
    have h := hips (fun p => if p.1 = 3 then u p.2 else if p.1 = 0 then v p.2 else zeroVec p.2)
    simp only [Fin.reduceEq, ↓reduceIte] at h
    rwa [semaevS4_swap34]

/-- **CONCRETE — `NIST P-521` Full 4-Variable `S₄` (`4 × 104` bits) Unrestricted Formula Leaf Size `> 403`:** -/
theorem p521_S4_multiBlock_formula_leafSize_gt_403
    (enc : Fin 4 → (Fin 104 → Bool) → ZMod p521_p)
    (hinj : ∀ j : Fin 4, Function.Injective (enc j))
    (hnon2 : ∀ j : Fin 4,
      (enc j (fun _ => false)) ^ 3 + (-3 : ZMod p521_p) * (enc j (fun _ => false)) +
        (p521_b : ZMod p521_p) ≠ 0)
    (F : ArithFormula (ZMod p521_p) (Fin 4 × Fin 104))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 (-3) (p521_b : ZMod p521_p)
        (enc 0 (fun i => z (0, i)))
        (enc 1 (fun i => z (1, i)))
        (enc 2 (fun i => z (2, i)))
        (enc 3 (fun i => z (3, i))))
      F.eval) :
    403 < F.leafSize := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  obtain ⟨L, hL, hsum⟩ := semaevS4_fourBlock_formula_leafSize_lb two_ne_zero_p521_c6
    (-3) (p521_b : ZMod p521_p) enc hinj hnon2 F hips
  have hge : ∀ j : Fin 4, 101 ≤ L j := fun j => by
    by_contra hlt
    have hle : L j ≤ 100 := by omega
    have hpow : 2 ^ L j ≤ 2 ^ 100 := Nat.pow_le_pow_right (by omega) hle
    have hnum : 2 ^ 100 < min (((2 ^ 104 - 2) + 12) / 13) ((2 ^ 104 + 3) / 4) := by norm_num
    have hj := hL j
    omega
  have h4 : 404 ≤ ∑ j : Fin 4, L j := by
    calc 404 = ∑ _j : Fin 4, 101 := by decide
      _ ≤ ∑ j : Fin 4, L j := Finset.sum_le_sum fun j _ => hge j
  omega

/-- **CONCRETE — `secp256k1` Full 4-Variable `S₄` (`4 × 51` bits) Unrestricted Formula Leaf Size `> 191`:** -/
theorem secp256k1_S4_multiBlock_formula_leafSize_gt_191
    (enc : Fin 4 → (Fin 51 → Bool) → ZMod Secp256k1.p)
    (hinj : ∀ j : Fin 4, Function.Injective (enc j))
    (hnon2 : ∀ j : Fin 4,
      (enc j (fun _ => false)) ^ 3 + (0 : ZMod Secp256k1.p) * (enc j (fun _ => false)) +
        (7 : ZMod Secp256k1.p) ≠ 0)
    (F : ArithFormula (ZMod Secp256k1.p) (Fin 4 × Fin 51))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 0 (7 : ZMod Secp256k1.p)
        (enc 0 (fun i => z (0, i)))
        (enc 1 (fun i => z (1, i)))
        (enc 2 (fun i => z (2, i)))
        (enc 3 (fun i => z (3, i))))
      F.eval) :
    191 < F.leafSize := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  obtain ⟨L, hL, hsum⟩ := semaevS4_fourBlock_formula_leafSize_lb two_ne_zero_secp_c6
    0 (7 : ZMod Secp256k1.p) enc hinj hnon2 F hips
  have hge : ∀ j : Fin 4, 48 ≤ L j := fun j => by
    by_contra hlt
    have hle : L j ≤ 47 := by omega
    have hpow : 2 ^ L j ≤ 2 ^ 47 := Nat.pow_le_pow_right (by omega) hle
    have hnum : 2 ^ 47 < min (((2 ^ 51 - 2) + 12) / 13) ((2 ^ 51 + 3) / 4) := by norm_num
    have hj := hL j
    omega
  have h4 : 192 ≤ ∑ j : Fin 4, L j := by
    calc 192 = ∑ _j : Fin 4, 48 := by decide
      _ ≤ ∑ j : Fin 4, L j := Finset.sum_le_sum fun j _ => hge j
  omega

/-- Helper: 3-block slice factor rank on `Fin 3 × Fin k`. -/
private theorem formula_threeBlock_slice_factorRank {K : Type*} [CommRing K] {k : ℕ}
    (F : ArithFormula K (Fin 3 × Fin k)) (j j' : Fin 3) (_hne : j ≠ j')
    (fixed : Fin 3 → Fin k → Bool) :
    let B : Finset (Fin 3 × Fin k) := Finset.univ.filter (fun p => p.1 = j)
    let eval3 : (Fin k → Bool) → (Fin k → Bool) → K :=
      fun u v => F.eval (fun p =>
        if p.1 = j then u p.2 else if p.1 = j' then v p.2 else fixed p.1 p.2)
    HasFactorRank eval3 (2 ^ formulaBlockLeaves B F) := by
  classical
  intro B eval3
  have hbase := arithFormula_block_factorRank B F
  let toB : (Fin k → Bool) → ({p // p ∈ B} → Bool) := fun u p => u p.1.2
  let toBc : (Fin k → Bool) → ({p // p ∉ B} → Bool) := fun v p =>
    if p.1.1 = j' then v p.1.2 else fixed p.1.1 p.1.2
  refine hasFactorRank_congr (hasFactorRank_submatrix hbase toB toBc) fun u v => ?_
  change F.eval (mergeBlock B (toB u) (toBc v)) = eval3 u v
  dsimp only [eval3]
  congr 1
  funext p
  by_cases hp : p.1 = j
  · have hmem : p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
    simp [mergeBlock, hmem, hp, toB]
  · have hmem : p ∉ B := fun h => hp (Finset.mem_filter.mp h).2
    simp [mergeBlock, hmem, hp, toBc]

/-- **HEADLINE 6F — Universal 3-Block Unrestricted Formula Leaf-Size Floor on Semaev `S₅`:**
On ANY unrestricted `ArithFormula K (Fin 3 × Fin k)` refuting `S₅(enc₀ z₀, enc₁ z₁, enc₂ z₂, x_R, x_R)`:
ALL THREE disjoint variable blocks require `min (((2^k - 3) + 40) / 41) ((2^k + 7) / 8) ≤ 2 ^ L_j`,
giving **`L₀ + L₁ + L₂ ≤ F.leafSize`**! -/
theorem semaevS5_threeBlock_formula_leafSize_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
    {k : ℕ} (enc : Fin 3 → (Fin k → Bool) → K)
    (hinj : ∀ j : Fin 3, Function.Injective (enc j))
    (hnon2 : ∀ j : Fin 3, (enc j (fun _ => false)) ^ 3 + a * (enc j (fun _ => false)) + b ≠ 0)
    (F : ArithFormula K (Fin 3 × Fin k))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS5 a b
        (enc 0 (fun i => z (0, i)))
        (enc 1 (fun i => z (1, i)))
        (enc 2 (fun i => z (2, i)))
        x_R x_R)
      F.eval) :
    ∃ L : Fin 3 → ℕ,
      (∀ j : Fin 3, min (((2 ^ k - 3) + 40) / 41) ((2 ^ k + 7) / 8) ≤ 2 ^ (L j)) ∧
      ∑ j : Fin 3, L j ≤ F.leafSize := by
  classical
  let B : Fin 3 → Finset (Fin 3 × Fin k) := fun j => Finset.univ.filter (fun p => p.1 = j)
  have hdisj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hsum_le : ∑ j : Fin 3, formulaBlockLeaves (B j) F ≤ F.leafSize :=
    formula_sum_blockLeaves_le_leafSize B hdisj F
  let zeroVec : Fin k → Bool := fun _ => false
  let fixed : Fin 3 → Fin k → Bool := fun _ => zeroVec
  have hrank_of_eq : ∀ (j j' : Fin 3) (hne : j ≠ j') (c₀ : K),
      c₀ ^ 3 + a * c₀ + b ≠ 0 →
      (∀ u v, F.eval (fun p => if p.1 = j then u p.2 else if p.1 = j' then v p.2 else zeroVec p.2) *
        semaevS5 a b (enc j u) c₀ (enc j' v) x_R x_R = 1) →
      min (((2 ^ k - 3) + 40) / 41) ((2 ^ k + 7) / 8) ≤ 2 ^ formulaBlockLeaves (B j) F := by
    intro j j' hne c₀ hc₀ hslice
    have hfac := formula_threeBlock_slice_factorRank F j j' hne fixed
    let S₁ : Finset K := Finset.univ.image (enc j)
    let S₂ : Finset K := Finset.univ.image (enc j')
    have hS₁ : S₁.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ (hinj j), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hS₂ : S₂.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ (hinj j'), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS5 a b x₁ c₀ x₂ x_R x_R ≠ 0 := by
      intro x₁ hx₁ x₂ hx₂ h0
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
      have h1 := hslice u v; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    let inv₁ : {x // x ∈ S₁} → (Fin k → Bool) := fun x => Classical.choose (Finset.mem_image.mp x.2)
    let inv₂ : {y // y ∈ S₂} → (Fin k → Bool) := fun y => Classical.choose (Finset.mem_image.mp y.2)
    have hinv₁ : ∀ x, enc j (inv₁ x) = x.1 := fun x => (Classical.choose_spec (Finset.mem_image.mp x.2)).2
    have hinv₂ : ∀ y, enc j' (inv₂ y) = y.1 := fun y => (Classical.choose_spec (Finset.mem_image.mp y.2)).2
    have hfac_S5 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
        (semaevS5 a b x.1 c₀ y.1 x_R x_R)⁻¹) (2 ^ formulaBlockLeaves (B j) F) := by
      refine hasFactorRank_congr (hasFactorRank_submatrix hfac inv₁ inv₂) fun x y => ?_
      have h1 := hslice (inv₁ x) (inv₂ y)
      rw [hinv₁, hinv₂] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hlb := semaevS5_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR h2R S₁ S₂ hnz _ hfac_S5
    rwa [hS₁, hS₂] at hlb
  have hrank_of_eq_T : ∀ (j j' : Fin 3) (hne : j ≠ j') (c₀ : K),
      c₀ ^ 3 + a * c₀ + b ≠ 0 →
      (∀ u v, F.eval (fun p => if p.1 = j then u p.2 else if p.1 = j' then v p.2 else zeroVec p.2) *
        semaevS5 a b (enc j' v) c₀ (enc j u) x_R x_R = 1) →
      min (((2 ^ k - 3) + 40) / 41) ((2 ^ k + 7) / 8) ≤ 2 ^ formulaBlockLeaves (B j) F := by
    intro j j' hne c₀ hc₀ hslice
    have hfac := hasFactorRank_transpose (formula_threeBlock_slice_factorRank F j j' hne fixed)
    let S₁ : Finset K := Finset.univ.image (enc j')
    let S₂ : Finset K := Finset.univ.image (enc j)
    have hS₁ : S₁.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ (hinj j'), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hS₂ : S₂.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ (hinj j), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS5 a b x₁ c₀ x₂ x_R x_R ≠ 0 := by
      intro x₁ hx₁ x₂ hx₂ h0
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₂
      have h1 := hslice u v; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    let inv₁ : {x // x ∈ S₁} → (Fin k → Bool) := fun x => Classical.choose (Finset.mem_image.mp x.2)
    let inv₂ : {y // y ∈ S₂} → (Fin k → Bool) := fun y => Classical.choose (Finset.mem_image.mp y.2)
    have hinv₁ : ∀ x, enc j' (inv₁ x) = x.1 := fun x => (Classical.choose_spec (Finset.mem_image.mp x.2)).2
    have hinv₂ : ∀ y, enc j (inv₂ y) = y.1 := fun y => (Classical.choose_spec (Finset.mem_image.mp y.2)).2
    have hfac_S5 : HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) =>
        (semaevS5 a b x.1 c₀ y.1 x_R x_R)⁻¹) (2 ^ formulaBlockLeaves (B j) F) := by
      refine hasFactorRank_congr (hasFactorRank_submatrix hfac inv₁ inv₂) fun x y => ?_
      have h1 := hslice (inv₂ y) (inv₁ x)
      rw [hinv₁, hinv₂] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hlb := semaevS5_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR h2R S₁ S₂ hnz _ hfac_S5
    rwa [hS₁, hS₂] at hlb
  refine ⟨fun j => formulaBlockLeaves (B j) F, ?_, hsum_le⟩
  intro j
  fin_cases j
  · refine hrank_of_eq 0 2 (by decide) (enc 1 zeroVec) (hnon2 1) fun u v => ?_
    simpa [zeroVec] using hips (fun p => if p.1 = 0 then u p.2 else if p.1 = 2 then v p.2 else zeroVec p.2)
  · refine hrank_of_eq 1 2 (by decide) (enc 0 zeroVec) (hnon2 0) fun u v => ?_
    have h := hips (fun p => if p.1 = 1 then u p.2 else if p.1 = 2 then v p.2 else zeroVec p.2)
    simp only [Fin.reduceEq, ↓reduceIte] at h
    rwa [semaevS5_swap12]
  · refine hrank_of_eq_T 2 0 (by decide) (enc 1 zeroVec) (hnon2 1) fun u v => ?_
    simpa [zeroVec] using hips (fun p => if p.1 = 2 then u p.2 else if p.1 = 0 then v p.2 else zeroVec p.2)

/-- **CONCRETE — `NIST P-521` `S₅` (`3 × 104` bits) Unrestricted Formula Leaf Size `> 296`:** -/
theorem p521_S5_multiBlock_formula_leafSize_gt_296
    (x_R : ZMod p521_p)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (h2R : (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) ^ 3 +
      (-3 : ZMod p521_p) * (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) +
      (p521_b : ZMod p521_p) ≠ 0)
    (enc : Fin 3 → (Fin 104 → Bool) → ZMod p521_p)
    (hinj : ∀ j : Fin 3, Function.Injective (enc j))
    (hnon2 : ∀ j : Fin 3,
      (enc j (fun _ => false)) ^ 3 + (-3 : ZMod p521_p) * (enc j (fun _ => false)) +
        (p521_b : ZMod p521_p) ≠ 0)
    (F : ArithFormula (ZMod p521_p) (Fin 3 × Fin 104))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS5 (-3) (p521_b : ZMod p521_p)
        (enc 0 (fun i => z (0, i)))
        (enc 1 (fun i => z (1, i)))
        (enc 2 (fun i => z (2, i)))
        x_R x_R)
      F.eval) :
    296 < F.leafSize := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  obtain ⟨L, hL, hsum⟩ := semaevS5_threeBlock_formula_leafSize_lb two_ne_zero_p521_c6
    (-3) (p521_b : ZMod p521_p) x_R hR h2R enc hinj hnon2 F hips
  have hge : ∀ j : Fin 3, 99 ≤ L j := fun j => by
    by_contra hlt
    have hle : L j ≤ 98 := by omega
    have hpow : 2 ^ L j ≤ 2 ^ 98 := Nat.pow_le_pow_right (by omega) hle
    have hnum : 2 ^ 98 < min (((2 ^ 104 - 3) + 40) / 41) ((2 ^ 104 + 7) / 8) := by norm_num
    have hj := hL j
    omega
  have h3 : 297 ≤ ∑ j : Fin 3, L j := by
    calc 297 = ∑ _j : Fin 3, 99 := by decide
      _ ≤ ∑ j : Fin 3, L j := Finset.sum_le_sum fun j _ => hge j
  omega

/-- **CONCRETE — `secp256k1` `S₅` (`3 × 51` bits) Unrestricted Formula Leaf Size `> 137`:** -/
theorem secp256k1_S5_multiBlock_formula_leafSize_gt_137
    (x_R : ZMod Secp256k1.p)
    (hR : x_R ^ 3 + (0 : ZMod Secp256k1.p) * x_R + (7 : ZMod Secp256k1.p) ≠ 0)
    (h2R : (doubleAbscissa (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) x_R) ^ 3 +
      (0 : ZMod Secp256k1.p) * (doubleAbscissa (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) x_R) +
      (7 : ZMod Secp256k1.p) ≠ 0)
    (enc : Fin 3 → (Fin 51 → Bool) → ZMod Secp256k1.p)
    (hinj : ∀ j : Fin 3, Function.Injective (enc j))
    (hnon2 : ∀ j : Fin 3,
      (enc j (fun _ => false)) ^ 3 + (0 : ZMod Secp256k1.p) * (enc j (fun _ => false)) +
        (7 : ZMod Secp256k1.p) ≠ 0)
    (F : ArithFormula (ZMod Secp256k1.p) (Fin 3 × Fin 51))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS5 0 (7 : ZMod Secp256k1.p)
        (enc 0 (fun i => z (0, i)))
        (enc 1 (fun i => z (1, i)))
        (enc 2 (fun i => z (2, i)))
        x_R x_R)
      F.eval) :
    137 < F.leafSize := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  obtain ⟨L, hL, hsum⟩ := semaevS5_threeBlock_formula_leafSize_lb two_ne_zero_secp_c6
    0 (7 : ZMod Secp256k1.p) x_R hR h2R enc hinj hnon2 F hips
  have hge : ∀ j : Fin 3, 46 ≤ L j := fun j => by
    by_contra hlt
    have hle : L j ≤ 45 := by omega
    have hpow : 2 ^ L j ≤ 2 ^ 45 := Nat.pow_le_pow_right (by omega) hle
    have hnum : 2 ^ 45 < min (((2 ^ 51 - 3) + 40) / 41) ((2 ^ 51 + 7) / 8) := by norm_num
    have hj := hL j
    omega
  have h3 : 138 ≤ ∑ j : Fin 3, L j := by
    calc 138 = ∑ _j : Fin 3, 46 := by decide
      _ ≤ ∑ j : Fin 3, L j := Finset.sum_le_sum fun j _ => hge j
  omega

/-- **CONCRETE — Coupled Multi-Equation Shared-Factor-Base Semaev `S₃` Unrestricted Formula Floor (`> 343` on `NIST P-521`):**
Any coupled `m`-equation `IPS` refutation `∑ i, (C i).eval z * F_i z = 1` over arbitrary shared
variables `V` that admits a partial Boolean assignment `ρ : V → (Fin 173 ⊕ Fin 173) ⊕ Bool`
vanishing on all auxiliary equations `i ≠ i₀` while restricting `F_{i₀}` to `NIST P-521` `S₃`
forces **`343 < (C i₀).leafSize`**! -/
theorem p521_coupled_S3_system_formula_leafSize_gt_343 {V : Type*} {m : ℕ}
    (x_R : ZMod p521_p)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {enc₁ enc₂ : (Fin 173 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (F : Fin m → (V → Bool) → ZMod p521_p)
    (C : Fin m → ArithFormula (ZMod p521_p) V)
    (hcoup : IsCoupledIPSLin F (fun i => (C i).eval))
    (i₀ : Fin m) (ρ : V → (Fin 173 ⊕ Fin 173) ⊕ Bool)
    (hvanish : ∀ i : Fin m, i ≠ i₀ → ∀ u : Fin 173 ⊕ Fin 173 → Bool,
      F i (fun v => match ρ v with | .inl w => u w | .inr b => b) = 0)
    (hslice : ∀ u : Fin 173 ⊕ Fin 173 → Bool,
      F i₀ (fun v => match ρ v with | .inl w => u w | .inr b => b) =
        semaevS3 (-3) (p521_b : ZMod p521_p)
          (enc₁ (fun i => u (Sum.inl i))) (enc₂ (fun j => u (Sum.inr j))) x_R) :
    343 < (C i₀).leafSize := by
  let φ : (Fin 173 ⊕ Fin 173 → Bool) → (V → Bool) :=
    fun u v => match ρ v with | .inl w => u w | .inr b => b
  have hproj := coupled_semaev_system_IPS_projection hcoup i₀ φ hvanish
  have hips_sub : IsFunctionalIPSLin
      (fun u => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => u (Sum.inl i))) (enc₂ (fun j => u (Sum.inr j))) x_R)
      (formulaSubstPartial ρ (C i₀)).eval := by
    intro u
    have h1 := hproj u
    dsimp only [φ] at h1
    dsimp only
    rw [eval_formulaSubstPartial, ← hslice u]
    convert h1 using 2
    congr 1
    funext v
    cases ρ v <;> rfl
  have hgt := p521_S3_multiBlock_formula_leafSize_gt_343 x_R hR h1_inj h2_inj
    (formulaSubstPartial ρ (C i₀)) hips_sub
  have hle := leafSize_formulaSubstPartial_le ρ (C i₀)
  omega

end RhoFloor.SemaevCoupledS5AndFormulaFloor
