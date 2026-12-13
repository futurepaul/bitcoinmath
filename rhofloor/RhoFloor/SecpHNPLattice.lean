module

public import RhoFloor.LatticeHardnessFloor
public import RhoFloor.Secp256k1

/-!
# Boneh–Venkatesan Hidden Number Problem (HNP) Lattice & Nonce-Uniformity on `secp256k1`

This module formalizes the classic Boneh–Venkatesan (CRYPTO 1996) and Nguyen–Shparlinski
(EUROCRYPT 2002) lattice theory of the Hidden Number Problem (`HNP`), explaining mathematically
why ECDSA on Bitcoin's `secp256k1` requires uniform ephemeral nonces (RFC 6979) rather than
biased nonces.

## Main Components

1. **Linear Modular Congruence Reduction & Degenerate Equal-Nonce Uniqueness:**
   * `ecdsa_congruence_iff_hnp` / `ecdsa_system_to_hnp`: exact equivalence between ECDSA linear
     congruences `s_i * k_i = z_i + r_i * α` (`s_i ≠ 0`) and standard HNP congruences
     `t_i * α - u_i = k_i` in `ZMod q` with `t_i = r_i * s_i⁻¹` and `u_i = -(z_i * s_i⁻¹)`.
   * `equal_nonce_uniqueness` & `secp256k1_equal_nonce_uniqueness`: exact algebraic recovery
     `α = (s₂ * z₁ - s₁ * z₂) * (s₁ * r₂ - s₂ * r₁)⁻¹` when `k₁ = k₂` and `s₁ * r₂ - s₂ * r₁ ≠ 0`
     (specializing when `r₁ = r₂ = r ≠ 0, s₁ ≠ s₂` to `AlgebraicGroupModel`'s nonce-reuse formula).

2. **Exact `(d + 1) × (d + 1)` Boneh–Venkatesan Modular Lattice Basis, Integer Scaling,
   Determinant & Target-Distance Theorem:**
   * `hnpBasis q t B hq hB : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))` with basis
     vectors `q · e_i` (`i < d`) and `(t₀, ..., t_{d-1}, B / q)`.
   * `hnpIntBasis q t B_nat hq hB`: `q`-scaled integer variant satisfying
     `LatticeHardnessFloor.IntegralGram`.
   * Exact upper-triangular determinants (`hnpBasis_det`, `hnpBasis_abs_det`,
     `hnpBasis_abs_det_pos`: `|det| = q^(d - 1) * B` for `1 ≤ d`, `q^d * (B / q)` in general;
     `hnpIntBasis_det`: `q^(2 * d) * B_nat`), exact membership `mem_hnpLattice_iff`,
     period-vector geometry `hnpLattice_period_vector_norm` (`‖(0, ..., 0, B)‖ = B`), and
     target-distance bounds `hnp_hidden_vector_distance_lt` / `hnp_hidden_vector_distance_le`
     (`‖v_α - w_target‖ ≤ √(d + 1) * B`).

3. **Direct Wiring into `LatticeHardnessFloor` (Uniqueness, Exact Babai Decoding, `3/4`-LLL CVP
   & Polynomial LLL Swap Bound):**
   * `lllTrace_preserves_lattice`: every sequence of LLL shears and swaps preserves the lattice.
   * `hnp_unique_closest_of_lt_half` & `hnp_unique_of_lambda1`: uniqueness of closest points and
     uniqueness of `α (mod q)` under mod-`q` separation `λ₁^(mod q) > 2 * √(d + 1) * B`.
   * `hnp_babai_exact_decoding`: exact Babai nearest-plane decoding via
     `LatticeHardnessFloor.babai_exact_decoding`.
   * `hnp_lll_babai_dist_le` & `hnp_lll_babai_exact`: unconditional `2^((d + 1)/2) * √(d + 1) * B`
     CVP distance via `LatticeHardnessFloor.babai_lll_cvp`, and exact mod-`q` key and nonce
     recovery when `λ₁^(mod q) > (1 + 2^((d + 1)/2)) * √(d + 1) * B`.
   * `hnpIntBasis_lll_swap_count_polynomial` & `secp256k1_hnp_lll_polynomial_swaps`: polynomial
     `3/4`-LLL swap bound via `LatticeHardnessFloor.lll_swap_count_polynomial`.
   * Projected `d`-dimensional HNP lattice `hnpModLattice` / `hnpModBasis` (determinant `q^(d - 1)`),
     which has no norm-`B` period vector and therefore yields non-vacuous exact vector equality
     via `unique_closest_of_lt_half`, `babai_exact_decoding`, and `babai_lll_cvp` for all `α ∈ [0, q)`.

4. **Exact Finite-Cardinal Union Bounds & Concrete `Secp256k1.n` Instantiations:**
   * `hnpCollisionTuples_card_le`, `hnp_diff_window_card_le` (`(q - 1) * (2 * B - 1) ^ d`),
     `hnp_centered_window_card_le` (`(q - 1) * (4 * B + 1) ^ d`), and spurious-key corollaries.
   * `hnp_mod_q_lambda1_of_no_collision` & `hnpMod_lambda1_of_no_collision`: bridge from
     collision-free multipliers to explicit lattice minimum-distance lower bounds.
   * Concrete `Secp256k1.n` bounds:
     - `secp256k1_hnp_128bit_bias_3samples`: `B = 2^128, d = 3` ⇒ ratio `< 2^(-124)`.
     - `secp256k1_hnp_8bit_bias_40samples`: `B = 2^248, d = 40` ⇒ ratio `< 2^(-23)`.
     - `secp256k1_hnp_4bit_bias_100samples`: `B = 2^252, d = 100` ⇒ ratio `< 2^(-43)`.
   * Concrete `Secp256k1.n` lattice theorems (`secp256k1_hnp_unique_of_lambda1`,
     `secp256k1_hnp_lll_babai_exact`, `secp256k1_hnp_lll_polynomial_swaps`, and explicit
     non-vacuity witness `secp256k1_hnp_nonvacuous_lll_separation`).
-/

@[expose] public section

namespace RhoFloor.SecpHNPLattice

open scoped BigOperators
open Module RhoFloor.LatticeHardnessFloor

/-! ## 1. Linear Modular Congruence Reduction & Algebraic Equal-Nonce Uniqueness -/

section ModularReduction

/-- Equivalence between an ECDSA signing congruence `s * k = z + r * α` (with `s ≠ 0`) and
the standard Hidden Number Problem congruence `t * α - u = k` in `ZMod q`, where
`t = r * s⁻¹` and `u = -(z * s⁻¹)`. -/
theorem ecdsa_congruence_iff_hnp {q : ℕ} [Fact q.Prime]
    {s k z r α : ZMod q} (hs : s ≠ 0) :
    s * k = z + r * α ↔ (r * s⁻¹) * α - (-(z * s⁻¹)) = k := by
  constructor
  · intro h
    calc (r * s⁻¹) * α - (-(z * s⁻¹))
        = (z + r * α) * s⁻¹ := by ring
      _ = (s * k) * s⁻¹ := by rw [h]
      _ = k * (s * s⁻¹) := by ring
      _ = k * 1 := by rw [mul_inv_cancel₀ hs]
      _ = k := mul_one k
  · intro h
    calc s * k = s * ((r * s⁻¹) * α - (-(z * s⁻¹))) := by rw [h]
      _ = (z + r * α) * (s * s⁻¹) := by ring
      _ = (z + r * α) * 1 := by rw [mul_inv_cancel₀ hs]
      _ = z + r * α := mul_one _

/-- Forward reduction from an ECDSA congruence `s * k = z + r * α` (`s ≠ 0`) to the
standard HNP congruence `t * α - u = k` with `t = r * s⁻¹` and `u = -(z * s⁻¹)`. -/
theorem ecdsa_congruence_to_hnp {q : ℕ} [Fact q.Prime]
    {s k z r α : ZMod q} (hs : s ≠ 0) (h : s * k = z + r * α) :
    let t := r * s⁻¹
    let u := -(z * s⁻¹)
    t * α - u = k :=
  (ecdsa_congruence_iff_hnp hs).mp h

/-- System-level reduction of `d` ECDSA congruences `s_i * k_i = z_i + r_i * α` (`s_i ≠ 0`)
to `d` HNP congruences `t_i * α - u_i = k_i` in `ZMod q`. -/
theorem ecdsa_system_to_hnp {q d : ℕ} [Fact q.Prime]
    {s k z r : Fin d → ZMod q} {α : ZMod q}
    (hs : ∀ i, s i ≠ 0) (h : ∀ i, s i * k i = z i + r i * α) :
    ∀ i, (r i * (s i)⁻¹) * α - (-(z i * (s i)⁻¹)) = k i :=
  fun i => ecdsa_congruence_to_hnp (hs i) (h i)

/-- Instantiation of `ecdsa_system_to_hnp` on Bitcoin's `secp256k1` prime order `Secp256k1.n`. -/
theorem secp256k1_ecdsa_system_to_hnp {d : ℕ}
    {s k z r : Fin d → ZMod Secp256k1.n} {α : ZMod Secp256k1.n}
    (hs : ∀ i, s i ≠ 0) (h : ∀ i, s i * k i = z i + r i * α) :
    ∀ i, (r i * (s i)⁻¹) * α - (-(z i * (s i)⁻¹)) = k i :=
  ecdsa_system_to_hnp hs h

/-- **Degenerate Equal-Nonce Algebraic Uniqueness (`k₁ = k₂`):**
If two linear modular congruences `s₁ * k₁ = z₁ + r₁ * α` and `s₂ * k₂ = z₂ + r₂ * α` over
`ZMod q` share the same nonce `k₁ = k₂` and have non-vanishing determinant
`s₁ * r₂ - s₂ * r₁ ≠ 0`, then `α` is uniquely determined algebraically as
`(s₂ * z₁ - s₁ * z₂) * (s₁ * r₂ - s₂ * r₁)⁻¹`. -/
theorem equal_nonce_uniqueness {q : ℕ} [Fact q.Prime]
    {s₁ s₂ k₁ k₂ z₁ z₂ r₁ r₂ α : ZMod q}
    (h₁ : s₁ * k₁ = z₁ + r₁ * α)
    (h₂ : s₂ * k₂ = z₂ + r₂ * α)
    (hk : k₁ = k₂)
    (hdet : s₁ * r₂ - s₂ * r₁ ≠ 0) :
    α = (s₂ * z₁ - s₁ * z₂) * (s₁ * r₂ - s₂ * r₁)⁻¹ := by
  subst hk
  have hlin : (s₁ * r₂ - s₂ * r₁) * α = s₂ * z₁ - s₁ * z₂ := by
    linear_combination s₂ * h₁ - s₁ * h₂
  calc α = α * 1 := (mul_one α).symm
    _ = α * ((s₁ * r₂ - s₂ * r₁) * (s₁ * r₂ - s₂ * r₁)⁻¹) := by rw [mul_inv_cancel₀ hdet]
    _ = ((s₁ * r₂ - s₂ * r₁) * α) * (s₁ * r₂ - s₂ * r₁)⁻¹ := by ring
    _ = (s₂ * z₁ - s₁ * z₂) * (s₁ * r₂ - s₂ * r₁)⁻¹ := by rw [hlin]

/-- Unique existence version of `equal_nonce_uniqueness`: whenever `s₁ * r₂ - s₂ * r₁ ≠ 0`
and `s₁ ≠ 0`, there is a unique secret `α : ZMod q` with a shared nonce `k`. -/
theorem equal_nonce_existsUnique {q : ℕ} [Fact q.Prime]
    {s₁ s₂ z₁ z₂ r₁ r₂ : ZMod q}
    (hs₁ : s₁ ≠ 0) (hdet : s₁ * r₂ - s₂ * r₁ ≠ 0) :
    ∃! α : ZMod q, ∃ k : ZMod q, s₁ * k = z₁ + r₁ * α ∧ s₂ * k = z₂ + r₂ * α := by
  let α₀ := (s₂ * z₁ - s₁ * z₂) * (s₁ * r₂ - s₂ * r₁)⁻¹
  refine ⟨α₀, ⟨(z₁ + r₁ * α₀) * s₁⁻¹, ?_, ?_⟩, ?_⟩
  · calc s₁ * ((z₁ + r₁ * α₀) * s₁⁻¹) = (z₁ + r₁ * α₀) * (s₁ * s₁⁻¹) := by ring
      _ = (z₁ + r₁ * α₀) * 1 := by rw [mul_inv_cancel₀ hs₁]
      _ = z₁ + r₁ * α₀ := mul_one _
  · have hα₀ : (s₁ * r₂ - s₂ * r₁) * α₀ = s₂ * z₁ - s₁ * z₂ := by
      dsimp [α₀]
      calc (s₁ * r₂ - s₂ * r₁) * ((s₂ * z₁ - s₁ * z₂) * (s₁ * r₂ - s₂ * r₁)⁻¹)
          = (s₂ * z₁ - s₁ * z₂) * ((s₁ * r₂ - s₂ * r₁) * (s₁ * r₂ - s₂ * r₁)⁻¹) := by ring
        _ = (s₂ * z₁ - s₁ * z₂) * 1 := by rw [mul_inv_cancel₀ hdet]
        _ = s₂ * z₁ - s₁ * z₂ := mul_one _
    have hs₁_eq : s₁ * (s₂ * ((z₁ + r₁ * α₀) * s₁⁻¹)) = s₁ * (z₂ + r₂ * α₀) := by
      have hmul : s₁ * ((z₁ + r₁ * α₀) * s₁⁻¹) = z₁ + r₁ * α₀ := by
        calc s₁ * ((z₁ + r₁ * α₀) * s₁⁻¹) = (z₁ + r₁ * α₀) * (s₁ * s₁⁻¹) := by ring
          _ = z₁ + r₁ * α₀ := by rw [mul_inv_cancel₀ hs₁, mul_one]
      calc s₁ * (s₂ * ((z₁ + r₁ * α₀) * s₁⁻¹))
          = s₂ * (s₁ * ((z₁ + r₁ * α₀) * s₁⁻¹)) := by ring
        _ = s₂ * (z₁ + r₁ * α₀) := by rw [hmul]
        _ = s₁ * (z₂ + r₂ * α₀) := by linear_combination -hα₀
    exact mul_left_cancel₀ hs₁ hs₁_eq
  · rintro α ⟨k, h₁, h₂⟩
    exact equal_nonce_uniqueness h₁ h₂ rfl hdet

/-- Non-degeneracy equivalence: for `s₁ ≠ 0` and `s₂ ≠ 0`, distinct HNP multipliers
`r₁ * s₁⁻¹ ≠ r₂ * s₂⁻¹` are equivalent to `s₁ * r₂ - s₂ * r₁ ≠ 0`. -/
theorem hnp_multiplier_ne_iff_det_ne_zero {q : ℕ} [Fact q.Prime]
    {s₁ s₂ r₁ r₂ : ZMod q} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    r₁ * s₁⁻¹ ≠ r₂ * s₂⁻¹ ↔ s₁ * r₂ - s₂ * r₁ ≠ 0 := by
  constructor
  · intro hne hzero
    apply hne
    have heq : s₁ * r₂ = s₂ * r₁ := sub_eq_zero.mp hzero
    calc r₁ * s₁⁻¹ = (s₂ * r₁) * (s₁⁻¹ * s₂⁻¹) := by
          rw [show (s₂ * r₁) * (s₁⁻¹ * s₂⁻¹) = r₁ * s₁⁻¹ * (s₂ * s₂⁻¹) by ring,
            mul_inv_cancel₀ hs₂, mul_one]
      _ = (s₁ * r₂) * (s₁⁻¹ * s₂⁻¹) := by rw [← heq]
      _ = r₂ * s₂⁻¹ * (s₁ * s₁⁻¹) := by ring
      _ = r₂ * s₂⁻¹ := by rw [mul_inv_cancel₀ hs₁, mul_one]
  · intro hdet heq
    apply hdet
    have hmul : s₁ * s₂ * (r₁ * s₁⁻¹) = s₁ * s₂ * (r₂ * s₂⁻¹) := congrArg (s₁ * s₂ * ·) heq
    have h1 : s₁ * s₂ * (r₁ * s₁⁻¹) = s₂ * r₁ := by
      calc s₁ * s₂ * (r₁ * s₁⁻¹) = s₂ * r₁ * (s₁ * s₁⁻¹) := by ring
        _ = s₂ * r₁ := by rw [mul_inv_cancel₀ hs₁, mul_one]
    have h2 : s₁ * s₂ * (r₂ * s₂⁻¹) = s₁ * r₂ := by
      calc s₁ * s₂ * (r₂ * s₂⁻¹) = s₁ * r₂ * (s₂ * s₂⁻¹) := by ring
        _ = s₁ * r₂ := by rw [mul_inv_cancel₀ hs₂, mul_one]
    rw [h1, h2] at hmul
    exact sub_eq_zero.mpr hmul.symm

/-- HNP-form equal-nonce uniqueness: if `t₁ * α - u₁ = k` and `t₂ * α - u₂ = k` with `t₁ ≠ t₂`,
then `α = (u₁ - u₂) * (t₁ - t₂)⁻¹`. -/
theorem equal_nonce_hnp_uniqueness {q : ℕ} [Fact q.Prime]
    {t₁ t₂ u₁ u₂ k α : ZMod q}
    (h₁ : t₁ * α - u₁ = k) (h₂ : t₂ * α - u₂ = k) (ht : t₁ ≠ t₂) :
    α = (u₁ - u₂) * (t₁ - t₂)⁻¹ := by
  have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr ht
  have hlin : (t₁ - t₂) * α = u₁ - u₂ := by linear_combination h₁ - h₂
  calc α = α * 1 := (mul_one α).symm
    _ = α * ((t₁ - t₂) * (t₁ - t₂)⁻¹) := by rw [mul_inv_cancel₀ hsub]
    _ = ((t₁ - t₂) * α) * (t₁ - t₂)⁻¹ := by ring
    _ = (u₁ - u₂) * (t₁ - t₂)⁻¹ := by rw [hlin]

/-- Specialization of `equal_nonce_uniqueness` to Bitcoin's `Secp256k1.n`. -/
theorem secp256k1_equal_nonce_uniqueness
    {s₁ s₂ k₁ k₂ z₁ z₂ r₁ r₂ α : ZMod Secp256k1.n}
    (h₁ : s₁ * k₁ = z₁ + r₁ * α)
    (h₂ : s₂ * k₂ = z₂ + r₂ * α)
    (hk : k₁ = k₂)
    (hdet : s₁ * r₂ - s₂ * r₁ ≠ 0) :
    α = (s₂ * z₁ - s₁ * z₂) * (s₁ * r₂ - s₂ * r₁)⁻¹ :=
  equal_nonce_uniqueness h₁ h₂ hk hdet

/-- Equal-`r` ECDSA nonce-reuse corollary on `Secp256k1.n`: when `r₁ = r₂ = r ≠ 0` and
`s₁ ≠ s₂`, `s₁ * r - s₂ * r = r * (s₁ - s₂) ≠ 0` and
`α = (s₂ * z₁ - s₁ * z₂) * (r * (s₁ - s₂))⁻¹`. -/
theorem secp256k1_equal_nonce_same_r_uniqueness
    {s₁ s₂ k z₁ z₂ r α : ZMod Secp256k1.n}
    (hr : r ≠ 0) (hs : s₁ ≠ s₂)
    (h₁ : s₁ * k = z₁ + r * α) (h₂ : s₂ * k = z₂ + r * α) :
    α = (s₂ * z₁ - s₁ * z₂) * (r * (s₁ - s₂))⁻¹ := by
  have hdet : s₁ * r - s₂ * r ≠ 0 := by
    rw [show s₁ * r - s₂ * r = r * (s₁ - s₂) by ring]
    exact mul_ne_zero hr (sub_ne_zero.mpr hs)
  have h := secp256k1_equal_nonce_uniqueness h₁ h₂ rfl hdet
  rwa [show s₁ * r - s₂ * r = r * (s₁ - s₂) by ring] at h

/-- Bridge from `ZMod q` HNP congruences to integer `Int.ModEq` congruences. -/
theorem hnp_zmod_to_int_modeq {q d : ℕ}
    {t u k : Fin d → ℤ} {α : ℤ}
    (h : ∀ i, (t i : ZMod q) * (α : ZMod q) - (u i : ZMod q) = (k i : ZMod q)) :
    ∀ i, k i ≡ t i * α - u i [ZMOD (q : ℤ)] := by
  intro i
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact (h i).symm

end ModularReduction

/-! ## 2. Explicit `(d + 1) × (d + 1)` Boneh–Venkatesan Lattice Basis, Determinant & Distance Bound -/

section LatticeConstruction

/-- The `ℤ`-linear lattice map `z ↦ ∑ i, (z i : ℝ) • b i` bundled as an `AddMonoidHom`. -/
noncomputable def latticePointHom {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) : (Fin n → ℤ) →+ E where
  toFun := latticePoint b
  map_zero' := by simp [latticePoint]
  map_add' x y := by
    simp only [latticePoint, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

@[simp] theorem latticePointHom_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) (z : Fin n → ℤ) :
    latticePointHom b z = latticePoint b z :=
  rfl

/-- Predicate asserting that `b` is a `ℤ`-basis of the additive subgroup `L ⊆ E`. -/
def IsLatticeBasisOf {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) (L : AddSubgroup E) : Prop :=
  Set.range (latticePoint b) = (L : Set E)

theorem mem_of_isLatticeBasisOf {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : Basis (Fin n) ℝ E} {L : AddSubgroup E} (hb : IsLatticeBasisOf b L) {v : E} :
    v ∈ L ↔ ∃ z : Fin n → ℤ, latticePoint b z = v := by
  change v ∈ (L : Set E) ↔ v ∈ Set.range (latticePoint b)
  rw [hb]

/-- Every LLL execution trace (`LLLTrace`) of integer shears and basis swaps preserves
the generated lattice `Set.range (latticePoint b)`. -/
theorem lllTrace_preserves_range {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {δ : ℝ} {b b' : Basis (Fin n) ℝ E} {s : ℕ}
    (tr : LLLTrace δ b b' s) :
    Set.range (latticePoint b') = Set.range (latticePoint b) := by
  induction tr with
  | nil => rfl
  | @shear a a' _ prev p q hpq c step ih =>
    rw [← ih]
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨Function.update z p (z p + c * z q), ?_⟩
      simp only [latticePoint]
      have hne : p ≠ q := hpq.ne
      have hsum : ∀ (f : Fin n → E),
          ∑ i : Fin n, f i =
            f p + f q + ∑ i ∈ (Finset.univ.erase p).erase q, f i := by
        intro f
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p)]
        have hqmem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase p) f hqmem, add_assoc]
      rw [hsum (fun i => (Function.update z p (z p + c * z q) i : ℝ) • a i),
          hsum (fun i => (z i : ℝ) • a' i)]
      have hrest :
          ∑ i ∈ (Finset.univ.erase p).erase q,
            (Function.update z p (z p + c * z q) i : ℝ) • a i =
          ∑ i ∈ (Finset.univ.erase p).erase q, (z i : ℝ) • a' i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
        have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have ha' : a' i = a i := by
          have := congrFun step i
          simpa [Function.update_of_ne hiq] using this
        rw [Function.update_of_ne hip, ha']
      have ha'p : a' p = a p := by
        have := congrFun step p
        simpa [Function.update_of_ne hne] using this
      have ha'q : a' q = a q + (c : ℝ) • a p := by
        have := congrFun step q
        simpa using this
      rw [hrest, Function.update_self, Function.update_of_ne hne.symm, ha'p, ha'q]
      push_cast
      rw [add_smul, smul_add, smul_smul, mul_comm (z q : ℝ) (c : ℝ)]
      abel
    · rintro ⟨z, rfl⟩
      refine ⟨Function.update z p (z p - c * z q), ?_⟩
      simp only [latticePoint]
      have hne : p ≠ q := hpq.ne
      have hsum : ∀ (f : Fin n → E),
          ∑ i : Fin n, f i =
            f p + f q + ∑ i ∈ (Finset.univ.erase p).erase q, f i := by
        intro f
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p)]
        have hqmem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase p) f hqmem, add_assoc]
      rw [hsum (fun i => (Function.update z p (z p - c * z q) i : ℝ) • a' i),
          hsum (fun i => (z i : ℝ) • a i)]
      have hrest :
          ∑ i ∈ (Finset.univ.erase p).erase q,
            (Function.update z p (z p - c * z q) i : ℝ) • a' i =
          ∑ i ∈ (Finset.univ.erase p).erase q, (z i : ℝ) • a i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
        have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have ha' : a' i = a i := by
          have := congrFun step i
          simpa [Function.update_of_ne hiq] using this
        rw [Function.update_of_ne hip, ha']
      have ha'p : a' p = a p := by
        have := congrFun step p
        simpa [Function.update_of_ne hne] using this
      have ha'q : a' q = a q + (c : ℝ) • a p := by
        have := congrFun step q
        simpa using this
      rw [hrest, Function.update_self, Function.update_of_ne hne.symm, ha'p, ha'q]
      push_cast
      rw [sub_smul, smul_add, smul_smul, mul_comm (z q : ℝ) (c : ℝ)]
      abel
  | @swap a _ prev p q _ _ ih =>
    rw [← ih]
    let σ := Equiv.swap p q
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨z ∘ σ, ?_⟩
      simp only [latticePoint, Basis.reindex_apply, Equiv.symm_swap, Function.comp_apply]
      calc ∑ i : Fin n, (z (σ i) : ℝ) • a i
          = ∑ i : Fin n, (z (σ (σ i)) : ℝ) • a (σ i) :=
            (Equiv.sum_comp σ (fun i => (z (σ i) : ℝ) • a i)).symm
        _ = ∑ i : Fin n, (z i : ℝ) • a (σ i) :=
            Finset.sum_congr rfl fun i _ => by simp [σ]
    · rintro ⟨z, rfl⟩
      refine ⟨z ∘ σ, ?_⟩
      simp only [latticePoint, Basis.reindex_apply, Equiv.symm_swap, Function.comp_apply]
      exact Equiv.sum_comp σ (fun i => (z i : ℝ) • a i)

/-- Corollary: `LLLTrace` preserves `IsLatticeBasisOf`. -/
theorem lllTrace_preserves_lattice {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {δ : ℝ} {b b' : Basis (Fin n) ℝ E}
    {s : ℕ} {L : AddSubgroup E} (tr : LLLTrace δ b b' s) (hb : IsLatticeBasisOf b L) :
    IsLatticeBasisOf b' L :=
  (lllTrace_preserves_range tr).trans hb

/-- The `(d + 1)` Boneh–Venkatesan lattice basis vectors in `EuclideanSpace ℝ (Fin (d + 1))`:
* For `i : Fin d`, vector `i.castSucc` is `q · e_{i.castSucc}`.
* Vector `Fin.last d` is `(t₀, ..., t_{d-1}, B / q)`. -/
noncomputable def hnpVec {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
  Fin.snoc
    (fun i : Fin d => WithLp.toLp 2 (fun j : Fin (d + 1) => if j = i.castSucc then (q : ℝ) else 0))
    (WithLp.toLp 2 (Fin.snoc (fun j : Fin d => (t j : ℝ)) (B / (q : ℝ))))

@[simp] theorem hnpVec_castSucc_apply {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (i : Fin d) (j : Fin (d + 1)) :
    hnpVec q t B i.castSucc j = if j = i.castSucc then (q : ℝ) else 0 := by
  simp [hnpVec]

@[simp] theorem hnpVec_castSucc_castSucc {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (i j : Fin d) :
    hnpVec q t B i.castSucc j.castSucc = if j = i then (q : ℝ) else 0 := by
  simp [hnpVec, Fin.castSucc_inj]

@[simp] theorem hnpVec_castSucc_last {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (i : Fin d) :
    hnpVec q t B i.castSucc (Fin.last d) = 0 := by
  simp [hnpVec, (Fin.castSucc_lt_last i).ne']

@[simp] theorem hnpVec_last_castSucc {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (j : Fin d) :
    hnpVec q t B (Fin.last d) j.castSucc = (t j : ℝ) := by
  simp [hnpVec]

@[simp] theorem hnpVec_last_last {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) :
    hnpVec q t B (Fin.last d) (Fin.last d) = B / (q : ℝ) := by
  simp [hnpVec]

/-- Exact linear independence of the `(d + 1)` Boneh–Venkatesan basis vectors for `0 < q`, `0 < B`. -/
theorem hnpVec_linearIndependent {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    LinearIndependent ℝ (hnpVec q t B) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hBq : B / (q : ℝ) ≠ 0 := (div_pos hB hqR).ne'
  have hlast : c (Fin.last d) = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v (Fin.last d)) hc
    rw [Fin.sum_univ_castSucc] at h0
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      PiLp.zero_apply, hnpVec_castSucc_last, mul_zero, Finset.sum_const_zero, zero_add,
      hnpVec_last_last] at h0
    exact (mul_eq_zero.mp h0).resolve_right hBq
  intro i
  refine Fin.lastCases hlast (fun j => ?_) i
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v j.castSucc) hc
  rw [Fin.sum_univ_castSucc] at hj
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    PiLp.zero_apply, hnpVec_castSucc_castSucc, hnpVec_last_castSucc, hlast, zero_mul,
    add_zero] at hj
  have hsum : (∑ k : Fin d, c k.castSucc * if j = k then (q : ℝ) else 0) =
      c j.castSucc * (q : ℝ) := by
    simp
  rw [hsum] at hj
  exact (mul_eq_zero.mp hj).resolve_right hqR.ne'

/-- The explicit `(d + 1) × (d + 1)` Boneh–Venkatesan modular lattice basis in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def hnpBasis {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  basisOfLinearIndependentOfCardEqFinrank (hnpVec_linearIndependent q t B hq hB)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

@[simp] theorem hnpBasis_apply {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (hq : 0 < q) (hB : 0 < B)
    (i : Fin (d + 1)) :
    hnpBasis q t B hq hB i = hnpVec q t B i := by
  simp [hnpBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Helper: coordinates in the standard orthonormal basis `EuclideanSpace.basisFun`. -/
private theorem basisFun_toBasis_toMatrix_apply {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix v i j = v j i := by
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]

/-- The matrix of `hnpBasis q t B` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin (d + 1))` is upper triangular. -/
theorem hnpBasis_toMatrix_isUpperTriangular {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.toMatrix
      (hnpBasis q t B hq hB)).IsUpperTriangular := by
  intro i j hij
  rw [basisFun_toBasis_toMatrix_apply, hnpBasis_apply]
  refine Fin.lastCases (fun hk => ?_) (fun k hk => ?_) j hij
  · exact absurd hk (Fin.not_lt.mpr (Fin.le_last i))
  · have hne : i ≠ k.castSucc := ne_of_gt hk
    rw [hnpVec_castSucc_apply]
    simp [hne]

/-- Exact determinant of `hnpBasis q t B` in the standard orthonormal basis:
`det(hnpBasis q t B) = q^d * (B / q)`. -/
theorem hnpBasis_det {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.det (hnpBasis q t B hq hB) =
      (q : ℝ) ^ d * (B / (q : ℝ)) := by
  rw [Basis.det_apply,
    Matrix.det_of_isUpperTriangular (hnpBasis_toMatrix_isUpperTriangular q t B hq hB),
    Fin.prod_univ_castSucc]
  simp [basisFun_toBasis_toMatrix_apply]

/-- Exact absolute determinant `|det(hnpBasis q t B)| = q^d * (B / q)` for all `d : ℕ`. -/
theorem hnpBasis_abs_det {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    |(EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.det (hnpBasis q t B hq hB)| =
      (q : ℝ) ^ d * (B / (q : ℝ)) := by
  rw [hnpBasis_det]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact abs_of_pos (mul_pos (pow_pos hqR d) (div_pos hB hqR))

/-- Exact absolute determinant `|det(hnpBasis q t B)| = q^(d - 1) * B` for `1 ≤ d`. -/
theorem hnpBasis_abs_det_pos {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    |(EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.det (hnpBasis q t B hq hB)| =
      (q : ℝ) ^ (d - 1) * B := by
  rw [hnpBasis_abs_det]
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpow : (q : ℝ) ^ d = (q : ℝ) ^ (d - 1) * (q : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hpow, mul_assoc, mul_div_cancel₀ _ hqne]

/-- Exact Gram determinant of `hnpBasis q t B`:
`(Matrix.gram ℝ (hnpBasis q t B hq hB)).det = (q^d * (B / q))^2` (and `(q^(d - 1) * B)^2` for `1 ≤ d`). -/
theorem hnpBasis_gram_det {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    (Matrix.gram ℝ (hnpBasis q t B hq hB)).det = ((q : ℝ) ^ d * (B / (q : ℝ))) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let M := e.toBasis.toMatrix (hnpBasis q t B hq hB)
  have hgram : Matrix.gram ℝ (hnpBasis q t B hq hB) = M.transpose * M := by
    ext i j
    rw [Matrix.gram_apply, Matrix.mul_apply, ← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply]
    dsimp only [M, e]
    rw [basisFun_toBasis_toMatrix_apply, basisFun_toBasis_toMatrix_apply,
      real_inner_comm]
    simp [EuclideanSpace.inner_single_left]
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, ← sq, ← Basis.det_apply, hnpBasis_det]

theorem hnpBasis_gram_det_pos {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    (Matrix.gram ℝ (hnpBasis q t B hq hB)).det = ((q : ℝ) ^ (d - 1) * B) ^ 2 := by
  rw [hnpBasis_gram_det]
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpow : (q : ℝ) ^ d = (q : ℝ) ^ (d - 1) * (q : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hpow, mul_assoc, mul_div_cancel₀ _ hqne]

/-- The `q`-scaled integer Boneh–Venkatesan basis vectors in `EuclideanSpace ℝ (Fin (d + 1))`:
* For `i : Fin d`, vector `i.castSucc` is `q² · e_{i.castSucc}`.
* Vector `Fin.last d` is `(q * t₀, ..., q * t_{d-1}, B_nat)`. -/
noncomputable def hnpIntVec {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
  Fin.snoc
    (fun i : Fin d =>
      WithLp.toLp 2 (fun j : Fin (d + 1) => if j = i.castSucc then ((q : ℝ) ^ 2) else 0))
    (WithLp.toLp 2 (Fin.snoc (fun j : Fin d => (q : ℝ) * (t j : ℝ)) (B_nat : ℝ)))

@[simp] theorem hnpIntVec_castSucc_apply {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (i : Fin d) (j : Fin (d + 1)) :
    hnpIntVec q t B_nat i.castSucc j = if j = i.castSucc then (q : ℝ) ^ 2 else 0 := by
  simp [hnpIntVec]

@[simp] theorem hnpIntVec_last_castSucc {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ) (j : Fin d) :
    hnpIntVec q t B_nat (Fin.last d) j.castSucc = (q : ℝ) * (t j : ℝ) := by
  simp [hnpIntVec]

@[simp] theorem hnpIntVec_last_last {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ) :
    hnpIntVec q t B_nat (Fin.last d) (Fin.last d) = (B_nat : ℝ) := by
  simp [hnpIntVec]

/-- Exact scaling relation between `hnpIntVec` and `hnpVec`: `hnpIntVec = q • hnpVec`. -/
theorem hnpIntVec_eq_smul {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ) (hq : 0 < q)
    (i : Fin (d + 1)) :
    hnpIntVec q t B_nat i = (q : ℝ) • hnpVec q t (B_nat : ℝ) i := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [mul_div_cancel₀ _ hqne]
    · simp
  · simp only [hnpIntVec_castSucc_apply, PiLp.smul_apply, smul_eq_mul, hnpVec_castSucc_apply]
    split_ifs <;> ring

/-- Linear independence of the integer-scaled Boneh–Venkatesan basis vectors. -/
theorem hnpIntVec_linearIndependent {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (hq : 0 < q) (hB : 0 < B_nat) :
    LinearIndependent ℝ (hnpIntVec q t B_nat) := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hBR : (0 : ℝ) < (B_nat : ℝ) := by exact_mod_cast hB
  have hli := hnpVec_linearIndependent q t (B_nat : ℝ) hq hBR
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  have hsmul : (q : ℝ) • (∑ i : Fin (d + 1), c i • hnpVec q t (B_nat : ℝ) i) = 0 := by
    rw [Finset.smul_sum]
    simpa only [smul_comm (q : ℝ), ← hnpIntVec_eq_smul q t B_nat hq] using hc
  exact (smul_eq_zero.mp hsmul).resolve_left hqne

/-- The integer-scaled `(d + 1) × (d + 1)` Boneh–Venkatesan basis `hnpIntBasis q t B_nat`. -/
noncomputable def hnpIntBasis {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (hq : 0 < q) (hB : 0 < B_nat) :
    Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  basisOfLinearIndependentOfCardEqFinrank (hnpIntVec_linearIndependent q t B_nat hq hB)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

@[simp] theorem hnpIntBasis_apply {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (hq : 0 < q) (hB : 0 < B_nat) (i : Fin (d + 1)) :
    hnpIntBasis q t B_nat hq hB i = hnpIntVec q t B_nat i := by
  simp [hnpIntBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Exact determinant of `hnpIntBasis`: `det(hnpIntBasis q t B_nat) = q^(2 * d) * B_nat`. -/
theorem hnpIntBasis_det {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (hq : 0 < q) (hB : 0 < B_nat) :
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.det (hnpIntBasis q t B_nat hq hB) =
      (q : ℝ) ^ (2 * d) * (B_nat : ℝ) := by
  have htri : ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.toMatrix
      (hnpIntBasis q t B_nat hq hB)).IsUpperTriangular := by
    intro i j hij
    rw [basisFun_toBasis_toMatrix_apply, hnpIntBasis_apply]
    refine Fin.lastCases (fun hk => ?_) (fun k hk => ?_) j hij
    · exact absurd hk (Fin.not_lt.mpr (Fin.le_last i))
    · have hne : i ≠ k.castSucc := ne_of_gt hk
      rw [hnpIntVec_castSucc_apply]
      simp [hne]
  rw [Basis.det_apply, Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]
  simp only [basisFun_toBasis_toMatrix_apply, hnpIntBasis_apply, hnpIntVec_castSucc_apply,
    ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hnpIntVec_last_last,
    ← pow_mul]

/-- Every coordinate of `hnpIntVec q t B_nat` is an integer cast. -/
theorem hnpIntVec_coord_int {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (i j : Fin (d + 1)) :
    ∃ z : ℤ, hnpIntVec q t B_nat i j = (z : ℝ) := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · exact ⟨(B_nat : ℤ), by simp⟩
    · exact ⟨(q : ℤ) * t l, by simp⟩
  · by_cases hjk : j = k.castSucc
    · exact ⟨(q : ℤ) ^ 2, by simp [hjk]⟩
    · exact ⟨0, by simp [hjk]⟩

/-- The integer-scaled Boneh–Venkatesan basis `hnpIntBasis` satisfies
`LatticeHardnessFloor.IntegralGram`, enabling `lll_swap_count_polynomial`. -/
theorem hnpIntBasis_integralGram {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (hq : 0 < q) (hB : 0 < B_nat) :
    IntegralGram (hnpIntBasis q t B_nat hq hB) := by
  intro i j
  choose Z hZ using fun k => hnpIntVec_coord_int q t B_nat i k
  choose W hW using fun k => hnpIntVec_coord_int q t B_nat j k
  refine ⟨∑ k : Fin (d + 1), W k * Z k, ?_⟩
  simp only [hnpIntBasis_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hZ, hW]
  push_cast
  rfl

/-- Exact squared norm of the `i.castSucc` basis vector of `hnpIntBasis`. -/
theorem hnpIntBasis_norm_sq_castSucc {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (hq : 0 < q) (hB : 0 < B_nat) (i : Fin d) :
    ‖hnpIntBasis q t B_nat hq hB i.castSucc‖ ^ 2 = (q : ℝ) ^ 4 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [hnpIntBasis_apply, hnpIntVec_castSucc_apply]
  have hsum : (∑ j : Fin (d + 1), (if j = i.castSucc then (q : ℝ) ^ 2 else 0) ^ 2) =
      ((q : ℝ) ^ 2) ^ 2 := by
    simp [apply_ite (· ^ 2)]
  rw [hsum]
  ring

/-- Exact squared norm of the `Fin.last d` basis vector of `hnpIntBasis`. -/
theorem hnpIntBasis_norm_sq_last {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (hq : 0 < q) (hB : 0 < B_nat) :
    ‖hnpIntBasis q t B_nat hq hB (Fin.last d)‖ ^ 2 =
      (∑ j : Fin d, ((q : ℝ) * (t j : ℝ)) ^ 2) + (B_nat : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp

/-- Uniform squared-norm bound on `hnpIntBasis` when multipliers satisfy `|t j| ≤ q` and `B_nat ≤ q`. -/
theorem hnpIntBasis_norm_sq_le {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (hq : 0 < q) (hB : 0 < B_nat)
    (ht : ∀ j : Fin d, |t j| ≤ (q : ℤ)) (hBq : B_nat ≤ q) :
    ∀ i : Fin (d + 1), ‖hnpIntBasis q t B_nat hq hB i‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * (q : ℝ) ^ 4 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  intro i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [hnpIntBasis_norm_sq_last]
    have hsum : (∑ j : Fin d, ((q : ℝ) * (t j : ℝ)) ^ 2) ≤ (d : ℝ) * (q : ℝ) ^ 4 := by
      calc (∑ j : Fin d, ((q : ℝ) * (t j : ℝ)) ^ 2)
          ≤ ∑ _j : Fin d, (q : ℝ) ^ 4 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have htj : |(t j : ℝ)| ≤ (q : ℝ) := by exact_mod_cast ht j
            have hsq : (t j : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
              simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hq0).mpr htj
            nlinarith [sq_nonneg (q : ℝ)]
        _ = (d : ℝ) * (q : ℝ) ^ 4 := by simp
    have hBsq : (B_nat : ℝ) ^ 2 ≤ (q : ℝ) ^ 4 := by
      have hB_le : (B_nat : ℝ) ≤ (q : ℝ) := by exact_mod_cast hBq
      have hB2 : (B_nat : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 :=
        (sq_le_sq₀ (Nat.cast_nonneg B_nat) hq0).mpr hB_le
      have hq2_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have hq24 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 4 := by nlinarith [sq_nonneg (q : ℝ)]
      exact hB2.trans hq24
    push_cast
    linarith
  · rw [hnpIntBasis_norm_sq_castSucc]
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
    nlinarith [pow_nonneg hq0 4]

/-- The `(d + 1)`-dimensional Boneh–Venkatesan modular lattice as an `AddSubgroup` of
`EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def hnpLattice {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    AddSubgroup (EuclideanSpace ℝ (Fin (d + 1))) :=
  (latticePointHom (hnpBasis q t B hq hB)).range

theorem hnpBasis_isLatticeBasisOf {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    IsLatticeBasisOf (hnpBasis q t B hq hB) (hnpLattice q t B hq hB) :=
  rfl

/-- Explicit coordinate formula for `latticePoint (hnpBasis q t B hq hB) z`. -/
theorem hnpLatticePoint_castSucc {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) (z : Fin (d + 1) → ℤ) (i : Fin d) :
    latticePoint (hnpBasis q t B hq hB) z i.castSucc =
      (q : ℝ) * (z i.castSucc : ℝ) + (z (Fin.last d) : ℝ) * (t i : ℝ) := by
  unfold latticePoint
  rw [Fin.sum_univ_castSucc]
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    hnpBasis_apply, hnpVec_castSucc_castSucc, hnpVec_last_castSucc]
  have hsum : (∑ k : Fin d, (z k.castSucc : ℝ) * if i = k then (q : ℝ) else 0) =
      (q : ℝ) * (z i.castSucc : ℝ) := by
    simp [mul_comm]
  rw [hsum]

theorem hnpLatticePoint_last {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) (z : Fin (d + 1) → ℤ) :
    latticePoint (hnpBasis q t B hq hB) z (Fin.last d) =
      (z (Fin.last d) : ℝ) * (B / (q : ℝ)) := by
  unfold latticePoint
  rw [Fin.sum_univ_castSucc]
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    hnpBasis_apply, hnpVec_castSucc_last, mul_zero, Finset.sum_const_zero, zero_add,
    hnpVec_last_last]

/-- Exact lattice membership characterization for `hnpLattice q t B`:
`v ∈ hnpLattice q t B ↔ ∃ (m : Fin d → ℤ) (a : ℤ), (∀ i, v i = q * m i + a * t i) ∧ v (Fin.last d) = a * (B / q)`. -/
theorem mem_hnpLattice_iff {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (hq : 0 < q) (hB : 0 < B)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    v ∈ hnpLattice q t B hq hB ↔
      ∃ (m : Fin d → ℤ) (a : ℤ),
        (∀ i : Fin d, v i.castSucc = (q : ℝ) * (m i : ℝ) + (a : ℝ) * (t i : ℝ)) ∧
        v (Fin.last d) = (a : ℝ) * (B / (q : ℝ)) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨fun i => z i.castSucc, z (Fin.last d), ?_, ?_⟩
    · intro i
      exact hnpLatticePoint_castSucc q t B hq hB z i
    · exact hnpLatticePoint_last q t B hq hB z
  · rintro ⟨m, a, hcast, hlast⟩
    refine ⟨Fin.snoc m a, ?_⟩
    ext j
    simp only [latticePointHom_apply]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hnpLatticePoint_last, Fin.snoc_last, hlast]
    · rw [hnpLatticePoint_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hcast]

/-- Canonical extraction of the integer `α`-coefficient from the last coordinate of a vector
in `hnpLattice q t B`: `round (v (Fin.last d) * (q / B))`. -/
noncomputable def hnpAlphaCoeff {d : ℕ} (q : ℕ) (B : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) : ℤ :=
  round (v (Fin.last d) * ((q : ℝ) / B))

theorem hnpAlphaCoeff_of_last {d : ℕ} (q : ℕ) (B : ℝ) (hq : 0 < q) (hB : 0 < B)
    {v : EuclideanSpace ℝ (Fin (d + 1))} {a : ℤ}
    (hv : v (Fin.last d) = (a : ℝ) * (B / (q : ℝ))) :
    hnpAlphaCoeff q B v = a := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hBne : B ≠ 0 := hB.ne'
  unfold hnpAlphaCoeff
  rw [hv, mul_assoc, show (B / (q : ℝ)) * ((q : ℝ) / B) = 1 by field_simp [hqne, hBne], mul_one,
    round_intCast]

theorem hnpAlphaCoeff_latticePoint {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) (z : Fin (d + 1) → ℤ) :
    hnpAlphaCoeff q B (latticePoint (hnpBasis q t B hq hB) z) = z (Fin.last d) :=
  hnpAlphaCoeff_of_last q B hq hB (hnpLatticePoint_last q t B hq hB z)

theorem hnpAlphaCoeff_last_coord {d : ℕ} {q : ℕ} {t : Fin d → ℤ} {B : ℝ}
    {hq : 0 < q} {hB : 0 < B} {v : EuclideanSpace ℝ (Fin (d + 1))}
    (hv : v ∈ hnpLattice q t B hq hB) :
    v (Fin.last d) = (hnpAlphaCoeff q B v : ℝ) * (B / (q : ℝ)) := by
  rcases (mem_hnpLattice_iff q t B hq hB v).mp hv with ⟨_, a, _, hlast⟩
  rw [hnpAlphaCoeff_of_last q B hq hB hlast, hlast]

theorem hnpAlphaCoeff_exists_m {d : ℕ} {q : ℕ} {t : Fin d → ℤ} {B : ℝ}
    {hq : 0 < q} {hB : 0 < B} {v : EuclideanSpace ℝ (Fin (d + 1))}
    (hv : v ∈ hnpLattice q t B hq hB) :
    ∃ m : Fin d → ℤ,
      ∀ i : Fin d, v i.castSucc = (q : ℝ) * (m i : ℝ) + (hnpAlphaCoeff q B v : ℝ) * (t i : ℝ) := by
  rcases (mem_hnpLattice_iff q t B hq hB v).mp hv with ⟨m, a, hcast, hlast⟩
  rw [hnpAlphaCoeff_of_last q B hq hB hlast]
  exact ⟨m, hcast⟩

theorem hnpAlphaCoeff_sub {d : ℕ} {q : ℕ} {t : Fin d → ℤ} {B : ℝ}
    {hq : 0 < q} {hB : 0 < B} {v w : EuclideanSpace ℝ (Fin (d + 1))}
    (hv : v ∈ hnpLattice q t B hq hB) (hw : w ∈ hnpLattice q t B hq hB) :
    hnpAlphaCoeff q B (v - w) = hnpAlphaCoeff q B v - hnpAlphaCoeff q B w := by
  have hvl := hnpAlphaCoeff_last_coord hv
  have hwl := hnpAlphaCoeff_last_coord hw
  apply hnpAlphaCoeff_of_last q B hq hB
  simp only [PiLp.sub_apply, hvl, hwl, Int.cast_sub, sub_mul]

/-- The trivial mod-`q` period vector `(0, ..., 0, B) = q · b_{last} - ∑ t_i · b_i` in
`hnpLattice q t B`. Its existence shows that `λ₁(hnpLattice q t B) ≤ B` unconditionally,
explaining why Boneh–Venkatesan recovery operates modulo `q` (on vectors with
`(hnpAlphaCoeff v : ZMod q) ≠ 0`). -/
noncomputable def hnpPeriodVector {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) : EuclideanSpace ℝ (Fin (d + 1)) :=
  latticePoint (hnpBasis q t B hq hB) (Fin.snoc (fun i => -t i) (q : ℤ))

theorem hnpPeriodVector_mem {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    hnpPeriodVector q t B hq hB ∈ hnpLattice q t B hq hB :=
  ⟨Fin.snoc (fun i => -t i) (q : ℤ), rfl⟩

theorem hnpPeriodVector_alphaCoeff {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    hnpAlphaCoeff q B (hnpPeriodVector q t B hq hB) = (q : ℤ) := by
  unfold hnpPeriodVector
  rw [hnpAlphaCoeff_latticePoint, Fin.snoc_last]

theorem hnpPeriodVector_castSucc {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) (i : Fin d) :
    hnpPeriodVector q t B hq hB i.castSucc = 0 := by
  unfold hnpPeriodVector
  rw [hnpLatticePoint_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast
  ring

theorem hnpPeriodVector_last {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    hnpPeriodVector q t B hq hB (Fin.last d) = B := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold hnpPeriodVector
  rw [hnpLatticePoint_last, Fin.snoc_last, Int.cast_natCast, mul_div_cancel₀ _ hqne]

/-- **Period-Vector Geometric Obstruction Lemma:**
`hnpPeriodVector q t B` is always a nonzero vector in `hnpLattice q t B` with
`(hnpAlphaCoeff : ZMod q) = 0` and exact Euclidean norm `B`. -/
theorem hnpLattice_period_vector_norm {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    hnpPeriodVector q t B hq hB ∈ hnpLattice q t B hq hB ∧
    hnpPeriodVector q t B hq hB ≠ 0 ∧
    ((hnpAlphaCoeff q B (hnpPeriodVector q t B hq hB) : ℤ) : ZMod q) = 0 ∧
    ‖hnpPeriodVector q t B hq hB‖ = B := by
  have hnorm_sq : ‖hnpPeriodVector q t B hq hB‖ ^ 2 = B ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp [hnpPeriodVector_castSucc, hnpPeriodVector_last]
  have hnorm : ‖hnpPeriodVector q t B hq hB‖ = B := by
    nlinarith [norm_nonneg (hnpPeriodVector q t B hq hB), hB]
  refine ⟨hnpPeriodVector_mem q t B hq hB, ?_, ?_, hnorm⟩
  · intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  · rw [hnpPeriodVector_alphaCoeff]
    simp

/-- The Boneh–Venkatesan target vector `w_target = (u₀, ..., u_{d-1}, 0)`. -/
noncomputable def hnpTarget {d : ℕ} (u : Fin d → ℤ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin d => (u i : ℝ)) 0)

@[simp] theorem hnpTarget_castSucc {d : ℕ} (u : Fin d → ℤ) (i : Fin d) :
    hnpTarget u i.castSucc = (u i : ℝ) := by
  simp [hnpTarget]

@[simp] theorem hnpTarget_last {d : ℕ} (u : Fin d → ℤ) :
    hnpTarget u (Fin.last d) = 0 := by
  simp [hnpTarget]

/-- The canonical hidden lattice point `v_α ∈ hnpLattice q t B` associated with hidden secret `α`,
multipliers `t`, offsets `u`, and biased remainders `k`. -/
noncomputable def hnpHiddenPoint {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) : EuclideanSpace ℝ (Fin (d + 1)) :=
  latticePoint (hnpBasis q t B hq hB)
    (Fin.snoc (fun i : Fin d => (k i + u i - t i * α) / (q : ℤ)) α)

theorem hnpHiddenPoint_mem {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    hnpHiddenPoint q t u k α B hq hB ∈ hnpLattice q t B hq hB :=
  ⟨Fin.snoc (fun i : Fin d => (k i + u i - t i * α) / (q : ℤ)) α, rfl⟩

theorem hnpHiddenPoint_alphaCoeff {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    hnpAlphaCoeff q B (hnpHiddenPoint q t u k α B hq hB) = α := by
  unfold hnpHiddenPoint
  rw [hnpAlphaCoeff_latticePoint, Fin.snoc_last]

theorem hnpHiddenPoint_last {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    hnpHiddenPoint q t u k α B hq hB (Fin.last d) = (α : ℝ) * (B / (q : ℝ)) := by
  unfold hnpHiddenPoint
  rw [hnpLatticePoint_last, Fin.snoc_last]

theorem hnpHiddenPoint_castSucc {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B)
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)]) (i : Fin d) :
    hnpHiddenPoint q t u k α B hq hB i.castSucc = (u i : ℝ) + (k i : ℝ) := by
  unfold hnpHiddenPoint
  rw [hnpLatticePoint_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hdvd : (q : ℤ) ∣ k i + u i - t i * α := by
    have h1 : (q : ℤ) ∣ (t i * α - u i) - k i := Int.modEq_iff_dvd.mp (hmod i)
    have h2 : k i + u i - t i * α = -((t i * α - u i) - k i) := by ring
    rw [h2]
    exact dvd_neg.mpr h1
  have hmul : (q : ℤ) * ((k i + u i - t i * α) / (q : ℤ)) = k i + u i - t i * α :=
    Int.mul_ediv_cancel' hdvd
  have hmulR : (q : ℝ) * (((k i + u i - t i * α) / (q : ℤ) : ℤ) : ℝ) =
      (k i : ℝ) + (u i : ℝ) - (t i : ℝ) * (α : ℝ) := by
    exact_mod_cast hmul
  rw [hmulR]
  ring

/-- **Strict Target-Distance Theorem:**
For `0 ≤ α < q` and remainders `k_i` with `|k_i| ≤ B` satisfying `k_i ≡ t_i * α - u_i [ZMOD q]`,
the hidden lattice point `v_α ∈ hnpLattice q t B` lies strictly within `√(d + 1) * B` of
`w_target = (u₀, ..., u_{d-1}, 0)`. -/
theorem hnp_hidden_vector_distance_lt {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B)
    (hα0 : 0 ≤ α) (hαq : α < (q : ℤ))
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B) :
    ‖hnpHiddenPoint q t u k α B hq hB - hnpTarget u‖ < Real.sqrt (d + 1 : ℝ) * B := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hα0R : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα0
  have hαqR : (α : ℝ) < (q : ℝ) := by exact_mod_cast hαq
  have hlast_lt : (α : ℝ) * (B / (q : ℝ)) < B := by
    have hmul : (α : ℝ) * (B / (q : ℝ)) < (q : ℝ) * (B / (q : ℝ)) :=
      mul_lt_mul_of_pos_right hαqR (div_pos hB hqR)
    rwa [mul_div_cancel₀ _ hqR.ne'] at hmul
  have hlast_sq : ((α : ℝ) * (B / (q : ℝ))) ^ 2 < B ^ 2 := by
    nlinarith [mul_nonneg hα0R (div_pos hB hqR).le]
  have hsum_le : (∑ i : Fin d, (k i : ℝ) ^ 2) ≤ (d : ℝ) * B ^ 2 := by
    calc (∑ i : Fin d, (k i : ℝ) ^ 2)
        ≤ ∑ _i : Fin d, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB.le).mpr (hk i)
      _ = (d : ℝ) * B ^ 2 := by simp
  have hrhs_sq : (Real.sqrt (d + 1 : ℝ) * B) ^ 2 = ((d : ℝ) + 1) * B ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
  have hnorm_sq : ‖hnpHiddenPoint q t u k α B hq hB - hnpTarget u‖ ^ 2 <
      (Real.sqrt (d + 1 : ℝ) * B) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, hrhs_sq]
    simp only [PiLp.sub_apply, hnpHiddenPoint_castSucc q t u k α B hq hB hmod,
      hnpTarget_castSucc, add_sub_cancel_left, hnpHiddenPoint_last, hnpTarget_last, sub_zero]
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (d + 1 : ℝ) * B := by positivity
  nlinarith [norm_nonneg (hnpHiddenPoint q t u k α B hq hB - hnpTarget u)]

/-- **Boneh–Venkatesan Target-Distance Theorem (`hnp_hidden_vector_distance_le`):**
`‖v_α - w_target‖ ≤ √(d + 1) * B`. -/
theorem hnp_hidden_vector_distance_le {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B)
    (hα0 : 0 ≤ α) (hαq : α < (q : ℤ))
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B) :
    ‖hnpHiddenPoint q t u k α B hq hB - hnpTarget u‖ ≤ Real.sqrt (d + 1 : ℝ) * B :=
  (hnp_hidden_vector_distance_lt q t u k α B hq hB hα0 hαq hmod hk).le

end LatticeConstruction

/-! ## 3. Wiring Directly Into `LatticeHardnessFloor` -/

section LatticeHardnessWiring

/-- Direct wiring of `LatticeHardnessFloor.unique_closest_of_lt_half` on `hnpLattice`:
whenever every nonzero `v ∈ hnpLattice` has `s ≤ ‖v‖` and the hidden point satisfies
`‖v_α - w_target‖ < s / 2`, `v_α` is the strictly unique closest lattice point to `w_target`. -/
theorem hnp_unique_closest_of_lt_half {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B) {s : ℝ}
    (hs : ∀ v ∈ hnpLattice q t B hq hB, v ≠ 0 → s ≤ ‖v‖)
    (hdist : ‖hnpHiddenPoint q t u k α B hq hB - hnpTarget u‖ < s / 2) :
    ∀ w ∈ hnpLattice q t B hq hB, w ≠ hnpHiddenPoint q t u k α B hq hB →
      dist (hnpTarget u) (hnpHiddenPoint q t u k α B hq hB) < dist (hnpTarget u) w := by
  apply LatticeHardnessFloor.unique_closest_of_lt_half (hnpLattice q t B hq hB)
    (hnpHiddenPoint_mem q t u k α B hq hB) hs
  rw [dist_eq_norm, norm_sub_rev]
  exact hdist

/-- **Boneh–Venkatesan Uniqueness Theorem (`hnp_unique_of_lambda1`):**
Under the non-vacuous mod-`q` separation condition `λ₁^(mod q)(hnpLattice) > 2 * √(d + 1) * B`
(every lattice vector `v ∈ hnpLattice` with `(hnpAlphaCoeff v : ZMod q) ≠ 0` has
`‖v‖ > 2 * √(d + 1) * B`):
1. Every `w ∈ hnpLattice` within `√(d + 1) * B` of `w_target` satisfies
   `(hnpAlphaCoeff w : ZMod q) = (α : ZMod q)` and `(hnpAlphaCoeff w) % q = α`.
2. If in addition `2 * √(d + 1) * B < q`, every such `w` recovers every coordinate
   `w i.castSucc = u i + k i` identically.
3. Any HNP solution `(α', k')` with `0 ≤ α' < q`, `|k' i| ≤ B`, and
   `k' i ≡ t i * α' - u i [ZMOD q]` satisfies `α' = α` and `(α' : ZMod q) = (α : ZMod q)`. -/
theorem hnp_unique_of_lambda1 {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B)
    (hα0 : 0 ≤ α) (hαq : α < (q : ℤ))
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B)
    (hlam : ∀ v ∈ hnpLattice q t B hq hB,
      ((hnpAlphaCoeff q B v : ℤ) : ZMod q) ≠ 0 →
      2 * (Real.sqrt (d + 1 : ℝ) * B) < ‖v‖) :
    (∀ w ∈ hnpLattice q t B hq hB,
      ‖w - hnpTarget u‖ ≤ Real.sqrt (d + 1 : ℝ) * B →
      ((hnpAlphaCoeff q B w : ℤ) : ZMod q) = (α : ZMod q) ∧
      (hnpAlphaCoeff q B w) % (q : ℤ) = α ∧
      (2 * (Real.sqrt (d + 1 : ℝ) * B) < (q : ℝ) →
        ∀ i : Fin d, w i.castSucc = (u i : ℝ) + (k i : ℝ))) ∧
    (∀ (α' : ℤ) (k' : Fin d → ℤ),
      0 ≤ α' → α' < (q : ℤ) →
      (∀ i : Fin d, k' i ≡ t i * α' - u i [ZMOD (q : ℤ)]) →
      (∀ i : Fin d, |(k' i : ℝ)| ≤ B) →
      α' = α ∧ (α' : ZMod q) = (α : ZMod q)) := by
  let vα := hnpHiddenPoint q t u k α B hq hB
  have hvα_mem : vα ∈ hnpLattice q t B hq hB := hnpHiddenPoint_mem q t u k α B hq hB
  have hvα_dist : ‖vα - hnpTarget u‖ ≤ Real.sqrt (d + 1 : ℝ) * B :=
    hnp_hidden_vector_distance_le q t u k α B hq hB hα0 hαq hmod hk
  have hmain : ∀ w ∈ hnpLattice q t B hq hB,
      ‖w - hnpTarget u‖ ≤ Real.sqrt (d + 1 : ℝ) * B →
      ((hnpAlphaCoeff q B w : ℤ) : ZMod q) = (α : ZMod q) ∧
      (hnpAlphaCoeff q B w) % (q : ℤ) = α ∧
      (2 * (Real.sqrt (d + 1 : ℝ) * B) < (q : ℝ) →
        ∀ i : Fin d, w i.castSucc = (u i : ℝ) + (k i : ℝ)) := by
    intro w hw hwd
    have hdiff_mem : w - vα ∈ hnpLattice q t B hq hB :=
      (hnpLattice q t B hq hB).sub_mem hw hvα_mem
    have hdiff_norm : ‖w - vα‖ ≤ 2 * (Real.sqrt (d + 1 : ℝ) * B) := by
      calc ‖w - vα‖ = ‖(w - hnpTarget u) - (vα - hnpTarget u)‖ := by congr 1; abel
        _ ≤ ‖w - hnpTarget u‖ + ‖vα - hnpTarget u‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (d + 1 : ℝ) * B + Real.sqrt (d + 1 : ℝ) * B := add_le_add hwd hvα_dist
        _ = 2 * (Real.sqrt (d + 1 : ℝ) * B) := by ring
    have hdiff_zero : ((hnpAlphaCoeff q B (w - vα) : ℤ) : ZMod q) = 0 := by
      by_contra hne
      linarith [hlam (w - vα) hdiff_mem hne]
    have hcoeff_sub : hnpAlphaCoeff q B (w - vα) = hnpAlphaCoeff q B w - α := by
      rw [hnpAlphaCoeff_sub hw hvα_mem, hnpHiddenPoint_alphaCoeff]
    have hzmod : ((hnpAlphaCoeff q B w : ℤ) : ZMod q) = (α : ZMod q) := by
      rw [hcoeff_sub, Int.cast_sub] at hdiff_zero
      exact sub_eq_zero.mp hdiff_zero
    have hmod_eq : (hnpAlphaCoeff q B w) % (q : ℤ) = α := by
      have hmeq : hnpAlphaCoeff q B w ≡ α [ZMOD (q : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mp hzmod
      rw [Int.ModEq] at hmeq
      rw [hmeq, Int.emod_eq_of_lt hα0 hαq]
    refine ⟨hzmod, hmod_eq, ?_⟩
    intro hltq i
    rcases hnpAlphaCoeff_exists_m hdiff_mem with ⟨m, hm⟩
    have hdvd_a : (q : ℤ) ∣ hnpAlphaCoeff q B (w - vα) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hdiff_zero
    rcases hdvd_a with ⟨c, hc⟩
    have hcoord : (w - vα) i.castSucc = (q : ℝ) * ((m i + c * t i : ℤ) : ℝ) := by
      rw [hm i, hc]
      push_cast
      ring
    have habs_le : |(w - vα) i.castSucc| ≤ ‖w - vα‖ := PiLp.norm_apply_le (w - vα) i.castSucc
    have hlt_q : |(q : ℝ) * ((m i + c * t i : ℤ) : ℝ)| < (q : ℝ) := by
      rw [← hcoord]; linarith
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [abs_mul, abs_of_pos hqR] at hlt_q
    have hint_lt : |((m i + c * t i : ℤ) : ℝ)| < 1 := by nlinarith
    have hint_zero : m i + c * t i = 0 := by
      have h1 : |m i + c * t i| < 1 := by exact_mod_cast hint_lt
      rw [abs_lt] at h1
      omega
    have hzero_coord : (w - vα) i.castSucc = 0 := by
      rw [hcoord, hint_zero, Int.cast_zero, mul_zero]
    have heq : w i.castSucc = vα i.castSucc := sub_eq_zero.mp hzero_coord
    rw [heq, hnpHiddenPoint_castSucc q t u k α B hq hB hmod i]
  refine ⟨hmain, ?_⟩
  intro α' k' hα'0 hα'q hmod' hk'
  let w' := hnpHiddenPoint q t u k' α' B hq hB
  have hw'_mem : w' ∈ hnpLattice q t B hq hB := hnpHiddenPoint_mem q t u k' α' B hq hB
  have hw'_dist : ‖w' - hnpTarget u‖ ≤ Real.sqrt (d + 1 : ℝ) * B :=
    hnp_hidden_vector_distance_le q t u k' α' B hq hB hα'0 hα'q hmod' hk'
  obtain ⟨hzmod, hmod_eq, _⟩ := hmain w' hw'_mem hw'_dist
  rw [hnpHiddenPoint_alphaCoeff] at hzmod hmod_eq
  rw [Int.emod_eq_of_lt hα'0 hα'q] at hmod_eq
  exact ⟨hmod_eq, hzmod⟩

/-- **Exact Babai Nearest-Plane Decoding on `hnpLattice` (`hnp_babai_exact_decoding`):**
Direct wiring of `LatticeHardnessFloor.babai_exact_decoding`: for any basis `b'` of
`hnpLattice q t B` whose Gram–Schmidt norms satisfy `2 * ‖v_α - w_target‖ < ‖gsOrtho b' i‖`,
Babai nearest-plane rounding on `w_target` returns `v_α` identically and recovers `α` from
the last coordinate. -/
theorem hnp_babai_exact_decoding {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B)
    (b' : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (hb' : IsLatticeBasisOf b' (hnpLattice q t B hq hB))
    (hgs : ∀ i : Fin (d + 1),
      2 * ‖hnpHiddenPoint q t u k α B hq hB - hnpTarget u‖ < ‖gsOrtho b' i‖) :
    babaiNearestPlane b' (hnpTarget u) = hnpHiddenPoint q t u k α B hq hB ∧
    hnpAlphaCoeff q B (babaiNearestPlane b' (hnpTarget u)) = α := by
  obtain ⟨w, hw⟩ := (mem_of_isLatticeBasisOf hb').mp (hnpHiddenPoint_mem q t u k α B hq hB)
  have hdec : babaiNearestPlane b' (hnpTarget u) = latticePoint b' w := by
    apply LatticeHardnessFloor.babai_exact_decoding b' (hnpTarget u) w
    intro i
    rw [hw, norm_sub_rev]
    linarith [hgs i]
  rw [hw] at hdec
  exact ⟨hdec, by rw [hdec, hnpHiddenPoint_alphaCoeff]⟩

/-- **Unconditional `3/4`-LLL Babai CVP Distance Bound on `hnpLattice`:**
Direct wiring of `LatticeHardnessFloor.babai_lll_cvp`: for ANY `3/4`-LLL-reduced basis `b'` of
`hnpLattice q t B`, the Babai CVP output lies within `2^((d + 1)/2) * √(d + 1) * B` of `w_target`. -/
theorem hnp_lll_babai_dist_le {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B)
    (hα0 : 0 ≤ α) (hαq : α < (q : ℤ))
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B)
    (b' : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (hb' : IsLatticeBasisOf b' (hnpLattice q t B hq hB))
    (hlll : IsLLLReduced (3 / 4) b') :
    ‖babaiNearestPlane b' (hnpTarget u) - hnpTarget u‖ ≤
      (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (Real.sqrt (d + 1 : ℝ) * B) := by
  have hcvp := LatticeHardnessFloor.babai_lll_cvp hlll (hnpTarget u)
  rw [norm_sub_rev] at hcvp
  have hmem : hnpHiddenPoint q t u k α B hq hB ∈ Set.range (latticePoint b') := by
    rw [hb']
    exact hnpHiddenPoint_mem q t u k α B hq hB
  have hinf : Metric.infDist (hnpTarget u) (Set.range (latticePoint b')) ≤
      Real.sqrt (d + 1 : ℝ) * B := by
    calc Metric.infDist (hnpTarget u) (Set.range (latticePoint b'))
        ≤ dist (hnpTarget u) (hnpHiddenPoint q t u k α B hq hB) :=
          Metric.infDist_le_dist_of_mem hmem
      _ = ‖hnpHiddenPoint q t u k α B hq hB - hnpTarget u‖ := by
          rw [dist_eq_norm, norm_sub_rev]
      _ ≤ Real.sqrt (d + 1 : ℝ) * B :=
          hnp_hidden_vector_distance_le q t u k α B hq hB hα0 hαq hmod hk
  exact hcvp.trans (mul_le_mul_of_nonneg_left hinf (by positivity))

/-- **Boneh–Venkatesan `3/4`-LLL Babai Exact Recovery Theorem (`hnp_lll_babai_exact`):**
For ANY `3/4`-LLL-reduced basis `b'` of `hnpLattice q t B`:
1. `v_babai := babaiNearestPlane b' (hnpTarget u)` satisfies
   `‖v_babai - hnpTarget u‖ ≤ 2^((d + 1)/2) * √(d + 1) * B` (from `babai_lll_cvp`).
2. Whenever `λ₁^(mod q)(hnpLattice) > (1 + 2^((d + 1)/2)) * √(d + 1) * B` (non-vacuous!),
   `v_babai` **exactly recovers the secret key** `(hnpAlphaCoeff q B v_babai : ZMod q) = (α : ZMod q)`
   and `(hnpAlphaCoeff q B v_babai) % q = α`.
3. If in addition `(1 + 2^((d + 1)/2)) * √(d + 1) * B < q`, `v_babai` **exactly recovers every
   biased nonce** `v_babai i.castSucc = u i + k i` and differs from `v_α` only by an integer
   multiple of the trivial period vector `hnpPeriodVector q t B`. -/
theorem hnp_lll_babai_exact {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hq : 0 < q) (hB : 0 < B)
    (hα0 : 0 ≤ α) (hαq : α < (q : ℤ))
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B)
    (b' : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (hb' : IsLatticeBasisOf b' (hnpLattice q t B hq hB))
    (hlll : IsLLLReduced (3 / 4) b')
    (hlam : ∀ v ∈ hnpLattice q t B hq hB,
      ((hnpAlphaCoeff q B v : ℤ) : ZMod q) ≠ 0 →
      (1 + (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (d + 1 : ℝ) * B) < ‖v‖) :
    let v_babai := babaiNearestPlane b' (hnpTarget u)
    ‖v_babai - hnpTarget u‖ ≤
      (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (Real.sqrt (d + 1 : ℝ) * B) ∧
    ((hnpAlphaCoeff q B v_babai : ℤ) : ZMod q) = (α : ZMod q) ∧
    (hnpAlphaCoeff q B v_babai) % (q : ℤ) = α ∧
    ((1 + (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (d + 1 : ℝ) * B) < (q : ℝ) →
      (∀ i : Fin d, v_babai i.castSucc = (u i : ℝ) + (k i : ℝ)) ∧
      ∃ c : ℤ, v_babai =
        hnpHiddenPoint q t u k α B hq hB + (c : ℝ) • hnpPeriodVector q t B hq hB) := by
  dsimp only
  let vα := hnpHiddenPoint q t u k α B hq hB
  let vb := babaiNearestPlane b' (hnpTarget u)
  have hvb_mem : vb ∈ hnpLattice q t B hq hB := by
    rw [mem_of_isLatticeBasisOf hb']
    exact ⟨babaiCoeff b' (hnpTarget u), rfl⟩
  have hvα_mem : vα ∈ hnpLattice q t B hq hB := hnpHiddenPoint_mem q t u k α B hq hB
  have hvb_dist : ‖vb - hnpTarget u‖ ≤
      (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (Real.sqrt (d + 1 : ℝ) * B) :=
    hnp_lll_babai_dist_le q t u k α B hq hB hα0 hαq hmod hk b' hb' hlll
  have hvα_dist : ‖vα - hnpTarget u‖ ≤ Real.sqrt (d + 1 : ℝ) * B :=
    hnp_hidden_vector_distance_le q t u k α B hq hB hα0 hαq hmod hk
  have hdiff_mem : vb - vα ∈ hnpLattice q t B hq hB :=
    (hnpLattice q t B hq hB).sub_mem hvb_mem hvα_mem
  have hdiff_norm : ‖vb - vα‖ ≤
      (1 + (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (d + 1 : ℝ) * B) := by
    calc ‖vb - vα‖ = ‖(vb - hnpTarget u) - (vα - hnpTarget u)‖ := by congr 1; abel
      _ ≤ ‖vb - hnpTarget u‖ + ‖vα - hnpTarget u‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (Real.sqrt (d + 1 : ℝ) * B) +
          Real.sqrt (d + 1 : ℝ) * B := add_le_add hvb_dist hvα_dist
      _ = (1 + (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (d + 1 : ℝ) * B) := by ring
  have hdiff_zero : ((hnpAlphaCoeff q B (vb - vα) : ℤ) : ZMod q) = 0 := by
    by_contra hne
    linarith [hlam (vb - vα) hdiff_mem hne]
  have hcoeff_sub : hnpAlphaCoeff q B (vb - vα) = hnpAlphaCoeff q B vb - α := by
    rw [hnpAlphaCoeff_sub hvb_mem hvα_mem, hnpHiddenPoint_alphaCoeff]
  have hzmod : ((hnpAlphaCoeff q B vb : ℤ) : ZMod q) = (α : ZMod q) := by
    rw [hcoeff_sub, Int.cast_sub] at hdiff_zero
    exact sub_eq_zero.mp hdiff_zero
  have hmod_eq : (hnpAlphaCoeff q B vb) % (q : ℤ) = α := by
    have hmeq : hnpAlphaCoeff q B vb ≡ α [ZMOD (q : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp hzmod
    rw [Int.ModEq] at hmeq
    rw [hmeq, Int.emod_eq_of_lt hα0 hαq]
  refine ⟨hvb_dist, hzmod, hmod_eq, ?_⟩
  intro hltq
  rcases hnpAlphaCoeff_exists_m hdiff_mem with ⟨m, hm⟩
  have hdvd_a : (q : ℤ) ∣ hnpAlphaCoeff q B (vb - vα) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hdiff_zero
  rcases hdvd_a with ⟨c, hc⟩
  have hcast_eq : ∀ i : Fin d, vb i.castSucc = (u i : ℝ) + (k i : ℝ) := by
    intro i
    have hcoord : (vb - vα) i.castSucc = (q : ℝ) * ((m i + c * t i : ℤ) : ℝ) := by
      rw [hm i, hc]
      push_cast
      ring
    have habs_le : |(vb - vα) i.castSucc| ≤ ‖vb - vα‖ := PiLp.norm_apply_le (vb - vα) i.castSucc
    have hlt_q : |(q : ℝ) * ((m i + c * t i : ℤ) : ℝ)| < (q : ℝ) := by
      rw [← hcoord]; linarith
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [abs_mul, abs_of_pos hqR] at hlt_q
    have hint_lt : |((m i + c * t i : ℤ) : ℝ)| < 1 := by nlinarith
    have hint_zero : m i + c * t i = 0 := by
      have h1 : |m i + c * t i| < 1 := by exact_mod_cast hint_lt
      rw [abs_lt] at h1
      omega
    have hzero_coord : (vb - vα) i.castSucc = 0 := by
      rw [hcoord, hint_zero, Int.cast_zero, mul_zero]
    have heq : vb i.castSucc = vα i.castSucc := sub_eq_zero.mp hzero_coord
    rw [heq, hnpHiddenPoint_castSucc q t u k α B hq hB hmod i]
  refine ⟨hcast_eq, c, ?_⟩
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hnpPeriodVector_last]
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hlast_diff : (vb - vα) (Fin.last d) = (c : ℝ) * B := by
      rw [hnpAlphaCoeff_last_coord hdiff_mem, hc]
      push_cast
      rw [mul_assoc, show (c : ℝ) * (B / (q : ℝ)) = (c : ℝ) * B / (q : ℝ) by ring]
      field_simp [hqne]
    have hlast_sub : vb (Fin.last d) - vα (Fin.last d) = (c : ℝ) * B := hlast_diff
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hnpPeriodVector_castSucc, mul_zero,
      add_zero]
    rw [hcast_eq i, hnpHiddenPoint_castSucc q t u k α B hq hB hmod i]

/-- **Polynomial `3/4`-LLL Swap Bound on `hnpIntBasis` (General `M` Version):**
Direct wiring of `LatticeHardnessFloor.lll_swap_count_polynomial` onto `hnpIntBasis q t B_nat`. -/
theorem hnpIntBasis_lll_swap_count_polynomial_of_bound {d : ℕ} (q : ℕ) (t : Fin d → ℤ)
    (B_nat : ℕ) (hq : 0 < q) (hB : 0 < B_nat)
    {b' : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))} {s : ℕ}
    (tr : LLLTrace (3 / 4) (hnpIntBasis q t B_nat hq hB) b' s)
    (M : ℝ) (hM : 1 ≤ M) (hm : ∀ i, ‖hnpIntBasis q t B_nat hq hB i‖ ^ 2 ≤ M) :
    (s : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * Real.logb (3 / 4 : ℝ)⁻¹ M :=
  LatticeHardnessFloor.lll_swap_count_polynomial
    (by norm_num) (by norm_num) tr (hnpIntBasis_integralGram q t B_nat hq hB) M hM hm

/-- **Polynomial `3/4`-LLL Swap Bound on `hnpIntBasis` for Canonical Multipliers (`|t j| ≤ q`, `B_nat ≤ q`):**
Every `3/4`-LLL trace on `hnpIntBasis q t B_nat` performs at most
`(d + 1)² · log_{4/3}((d + 1) · q⁴)` Lovász swaps. -/
theorem hnpIntBasis_lll_swap_count_polynomial {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (B_nat : ℕ)
    (hq : 0 < q) (hB : 0 < B_nat)
    (ht : ∀ j : Fin d, |t j| ≤ (q : ℤ)) (hBq : B_nat ≤ q)
    {b' : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))} {s : ℕ}
    (tr : LLLTrace (3 / 4) (hnpIntBasis q t B_nat hq hB) b' s) :
    (s : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 *
      Real.logb (3 / 4 : ℝ)⁻¹ (((d + 1 : ℕ) : ℝ) * (q : ℝ) ^ 4) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  have hM : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (q : ℝ) ^ 4 := by
    nlinarith [one_le_pow₀ hq1 (n := 4)]
  exact hnpIntBasis_lll_swap_count_polynomial_of_bound q t B_nat hq hB tr
    (((d + 1 : ℕ) : ℝ) * (q : ℝ) ^ 4) hM (hnpIntBasis_norm_sq_le q t B_nat hq hB ht hBq)

/-! ### Projected `d`-Dimensional HNP Modular Lattice (Non-Vacuous Full-`λ₁` Exact Vector Equality) -/

/-- The projected `d`-dimensional HNP modular lattice
`L_mod(q, t) = { (q * m_i + a * t_i)_{i : Fin d} | m : Fin d → ℤ, a : ℤ } ⊆ EuclideanSpace ℝ (Fin d)`.
Unlike the `(d + 1)`-dimensional embedding `hnpLattice q t B`, this lattice has **no** norm-`B`
period vector: every nonzero vector with `a ≡ 0 (mod q)` has norm `≥ q`, so full-`λ₁`
conditions `λ₁ > 2 * √d * B` and `λ₁ > (1 + 2^(d/2)) * √d * B` are non-vacuous for all `α ∈ [0, q)`. -/
noncomputable def hnpModLattice {d : ℕ} (q : ℕ) (t : Fin d → ℤ) :
    AddSubgroup (EuclideanSpace ℝ (Fin d)) where
  carrier := { v | ∃ (m : Fin d → ℤ) (a : ℤ),
    ∀ i : Fin d, v i = (q : ℝ) * (m i : ℝ) + (a : ℝ) * (t i : ℝ) }
  zero_mem' := ⟨0, 0, fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨mx, ax, hx⟩ ⟨my, ay, hy⟩
    refine ⟨mx + my, ax + ay, fun i => ?_⟩
    simp only [PiLp.add_apply, hx i, hy i, Pi.add_apply, Int.cast_add]
    ring
  neg_mem' := by
    rintro x ⟨mx, ax, hx⟩
    refine ⟨-mx, -ax, fun i => ?_⟩
    simp only [PiLp.neg_apply, hx i, Pi.neg_apply, Int.cast_neg]
    ring

theorem mem_hnpModLattice_iff {d : ℕ} (q : ℕ) (t : Fin d → ℤ) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ hnpModLattice q t ↔
      ∃ (m : Fin d → ℤ) (a : ℤ),
        ∀ i : Fin d, v i = (q : ℝ) * (m i : ℝ) + (a : ℝ) * (t i : ℝ) :=
  Iff.rfl

/-- Explicit `(d + 1)`-dimensional integral lower-triangular basis vectors for
`hnpModLattice q t` when `q` is prime and `(t 0 : ZMod q) ≠ 0`:
* Column `0`: `(1, inv₀ * t₁, ..., inv₀ * t_d)` where `inv₀ * t₀ ≡ 1 (mod q)`.
* Column `j.succ`: `q · e_{j.succ}`. -/
noncomputable def hnpModVec {d : ℕ} (q : ℕ) (t : Fin (d + 1) → ℤ) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
  let inv0 : ℤ := ((((t 0 : ZMod q)⁻¹)).val : ℤ)
  Fin.cons
    (WithLp.toLp 2 (Fin.cons (1 : ℝ) (fun i : Fin d => (inv0 : ℝ) * (t i.succ : ℝ))))
    (fun j : Fin d =>
      WithLp.toLp 2 (fun k : Fin (d + 1) => if k = j.succ then (q : ℝ) else 0))

theorem hnpModVec_linearIndependent {d : ℕ} (q : ℕ) (hq : 0 < q) (t : Fin (d + 1) → ℤ) :
    LinearIndependent ℝ (hnpModVec q t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h0 : c 0 = 0 := by
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v 0) hc
    rw [Fin.sum_univ_succ] at hz
    have hsum0 : (∑ x : Fin d, c x.succ * if (0 : Fin (d + 1)) = x.succ then (q : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : (0 : Fin (d + 1)) ≠ x.succ := (Fin.succ_ne_zero x).symm
      simp [hne]
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      PiLp.zero_apply, hnpModVec, Fin.cons_zero, Fin.cons_succ, mul_one] at hz
    linarith
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v j.succ) hc
  rw [Fin.sum_univ_succ] at hj
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    PiLp.zero_apply, hnpModVec, Fin.cons_zero, Fin.cons_succ, h0, zero_mul, zero_add,
    Fin.succ_inj] at hj
  have hsum : (∑ k : Fin d, c k.succ * if j = k then (q : ℝ) else 0) = c j.succ * (q : ℝ) := by
    simp
  rw [hsum] at hj
  exact (mul_eq_zero.mp hj).resolve_right hqR.ne'

/-- Explicit integral `Basis` of the projected `(d + 1)`-dimensional HNP modular lattice. -/
noncomputable def hnpModBasis {d : ℕ} (q : ℕ) (hq : 0 < q) (t : Fin (d + 1) → ℤ) :
    Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  basisOfLinearIndependentOfCardEqFinrank (hnpModVec_linearIndependent q hq t)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

@[simp] theorem hnpModBasis_apply {d : ℕ} (q : ℕ) (hq : 0 < q) (t : Fin (d + 1) → ℤ)
    (i : Fin (d + 1)) :
    hnpModBasis q hq t i = hnpModVec q t i := by
  simp [hnpModBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Exact determinant of `hnpModBasis`: `det(hnpModBasis q t) = q^d` (`= q^(dim - 1)`). -/
theorem hnpModBasis_det {d : ℕ} (q : ℕ) (hq : 0 < q) (t : Fin (d + 1) → ℤ) :
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.det (hnpModBasis q hq t) = (q : ℝ) ^ d := by
  have htri : ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.toMatrix
      (hnpModBasis q hq t)).transpose.IsUpperTriangular := by
    intro i j hij
    rw [Matrix.transpose_apply, basisFun_toBasis_toMatrix_apply, hnpModBasis_apply]
    refine Fin.cases (fun hk => ?_) (fun k hk => ?_) i hij
    · exact absurd hk (Fin.not_lt_zero j)
    · have hne : j ≠ k.succ := ne_of_lt hk
      simp [hnpModVec, hne]
  rw [Basis.det_apply, ← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri,
    Fin.prod_univ_succ]
  simp [Matrix.transpose_apply, basisFun_toBasis_toMatrix_apply, hnpModVec]

/-- Every coordinate of `hnpModVec q t` is an integer cast, so `hnpModBasis` satisfies
`LatticeHardnessFloor.IntegralGram` directly (without needing extra scaling). -/
theorem hnpModBasis_integralGram {d : ℕ} (q : ℕ) (hq : 0 < q) (t : Fin (d + 1) → ℤ) :
    IntegralGram (hnpModBasis q hq t) := by
  have hcoord : ∀ i j : Fin (d + 1), ∃ z : ℤ, hnpModVec q t i j = (z : ℝ) := by
    intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · exact ⟨1, by simp [hnpModVec]⟩
      · exact ⟨((((t 0 : ZMod q)⁻¹)).val : ℤ) * t l.succ, by simp [hnpModVec]⟩
    · by_cases hjk : j = k.succ
      · exact ⟨(q : ℤ), by simp [hnpModVec, hjk]⟩
      · exact ⟨0, by simp [hnpModVec, hjk]⟩
  intro i j
  choose Z hZ using fun k => hcoord i k
  choose W hW using fun k => hcoord j k
  refine ⟨∑ k : Fin (d + 1), W k * Z k, ?_⟩
  simp only [hnpModBasis_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hZ, hW]
  push_cast
  rfl

/-- `hnpModBasis` generates `hnpModLattice q t` whenever `q` is prime and `(t 0 : ZMod q) ≠ 0`. -/
theorem hnpModBasis_isLatticeBasisOf {d : ℕ} (q : ℕ) [Fact q.Prime]
    (t : Fin (d + 1) → ℤ) (ht0 : (t 0 : ZMod q) ≠ 0) :
    IsLatticeBasisOf (hnpModBasis q (Fact.out : q.Prime).pos t) (hnpModLattice q t) := by
  let hq := (Fact.out : q.Prime).pos
  let inv0 : ℤ := ((((t 0 : ZMod q)⁻¹)).val : ℤ)
  have hinv_mod : (inv0 : ZMod q) * (t 0 : ZMod q) = 1 := by
    simp only [inv0, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact inv_mul_cancel₀ ht0
  have hdvd_inv : (q : ℤ) ∣ 1 - inv0 * t 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hinv_mod, sub_self]
  ext v
  change v ∈ Set.range (latticePoint (hnpModBasis q hq t)) ↔ v ∈ hnpModLattice q t
  rw [mem_hnpModLattice_iff]
  constructor
  · rintro ⟨z, rfl⟩
    let c0 : ℤ := (1 - inv0 * t 0) / (q : ℤ)
    have hc0 : (q : ℤ) * c0 = 1 - inv0 * t 0 := Int.mul_ediv_cancel' hdvd_inv
    refine ⟨Fin.cons (z 0 * c0) (fun i => z i.succ), z 0 * inv0, fun k => ?_⟩
    unfold latticePoint
    rw [Fin.sum_univ_succ]
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      hnpModBasis_apply, hnpModVec, Fin.cons_zero, Fin.cons_succ]
    refine Fin.cases ?_ (fun i => ?_) k
    · have hsum0 : (∑ x : Fin d, (z x.succ : ℝ) * if (0 : Fin (d + 1)) = x.succ then (q : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : (0 : Fin (d + 1)) ≠ x.succ := (Fin.succ_ne_zero x).symm
        simp [hne]
      simp only [Fin.cons_zero, mul_one]
      rw [hsum0, add_zero]
      have hcast : (q : ℝ) * (c0 : ℝ) = 1 - (inv0 : ℝ) * (t 0 : ℝ) := by exact_mod_cast hc0
      push_cast
      linear_combination -(z 0 : ℝ) * hcast
    · simp only [Fin.cons_succ, Fin.succ_inj]
      have hsum : (∑ j : Fin d, (z j.succ : ℝ) * if i = j then (q : ℝ) else 0) =
          (q : ℝ) * (z i.succ : ℝ) := by
        simp [mul_comm]
      rw [hsum]
      dsimp only [inv0]
      push_cast
      ring
  · rintro ⟨m, a, hv⟩
    let z0 : ℤ := (q : ℤ) * m 0 + a * t 0
    have hdvd_i : ∀ i : Fin d,
        (q : ℤ) ∣ ((q : ℤ) * m i.succ + a * t i.succ) - z0 * (inv0 * t i.succ) := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [z0, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        zero_add]
      calc (a : ZMod q) * (t i.succ : ZMod q) -
            (a : ZMod q) * (t 0 : ZMod q) * ((inv0 : ZMod q) * (t i.succ : ZMod q))
          = (a : ZMod q) * (t i.succ : ZMod q) * (1 - (inv0 : ZMod q) * (t 0 : ZMod q)) := by ring
        _ = 0 := by rw [hinv_mod, sub_self, mul_zero]
    let z : Fin (d + 1) → ℤ :=
      Fin.cons z0 (fun i => (((q : ℤ) * m i.succ + a * t i.succ) - z0 * (inv0 * t i.succ)) / (q : ℤ))
    refine ⟨z, ?_⟩
    ext k
    unfold latticePoint
    rw [Fin.sum_univ_succ]
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      hnpModBasis_apply, hnpModVec, Fin.cons_zero, Fin.cons_succ]
    refine Fin.cases ?_ (fun i => ?_) k
    · have hsum0 : (∑ x : Fin d, (z x.succ : ℝ) * if (0 : Fin (d + 1)) = x.succ then (q : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : (0 : Fin (d + 1)) ≠ x.succ := (Fin.succ_ne_zero x).symm
        simp [hne]
      simp only [Fin.cons_zero, mul_one, hv 0]
      rw [hsum0, add_zero]
      simp only [z, Fin.cons_zero, z0]
      push_cast
      rfl
    · simp only [Fin.cons_succ, Fin.succ_inj, hv i.succ, z, Fin.cons_zero]
      have hsum : (∑ j : Fin d,
          ((((((q : ℤ) * m j.succ + a * t j.succ) - z0 * (inv0 * t j.succ)) / (q : ℤ) : ℤ) : ℝ)) *
            if i = j then (q : ℝ) else 0) =
          (q : ℝ) * (((((q : ℤ) * m i.succ + a * t i.succ) - z0 * (inv0 * t i.succ)) / (q : ℤ) : ℤ) : ℝ) := by
        simp [mul_comm]
      rw [hsum]
      have hmul : (q : ℤ) * ((((q : ℤ) * m i.succ + a * t i.succ) - z0 * (inv0 * t i.succ)) / (q : ℤ)) =
          ((q : ℤ) * m i.succ + a * t i.succ) - z0 * (inv0 * t i.succ) :=
        Int.mul_ediv_cancel' (hdvd_i i)
      have hmulR : (q : ℝ) * (((((q : ℤ) * m i.succ + a * t i.succ) - z0 * (inv0 * t i.succ)) / (q : ℤ) : ℤ) : ℝ) =
          ((q : ℝ) * (m i.succ : ℝ) + (a : ℝ) * (t i.succ : ℝ)) - (z0 : ℝ) * ((inv0 : ℝ) * (t i.succ : ℝ)) := by
        exact_mod_cast hmul
      rw [hmulR]
      dsimp only [inv0]
      push_cast
      ring

/-- The projected `d`-dimensional hidden vector `v_α^proj = (u_i + k_i)_{i : Fin d}` in `hnpModLattice`. -/
noncomputable def hnpModHiddenPoint {d : ℕ} (u k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => (u i : ℝ) + (k i : ℝ))

/-- The projected `d`-dimensional target vector `u_vec = (u_i)_{i : Fin d}`. -/
noncomputable def hnpModTarget {d : ℕ} (u : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => (u i : ℝ))

theorem hnpModHiddenPoint_mem {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ)
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)]) :
    hnpModHiddenPoint u k ∈ hnpModLattice q t := by
  refine ⟨fun i => (k i + u i - t i * α) / (q : ℤ), α, fun i => ?_⟩
  have hdvd : (q : ℤ) ∣ k i + u i - t i * α := by
    have h1 : (q : ℤ) ∣ (t i * α - u i) - k i := Int.modEq_iff_dvd.mp (hmod i)
    have h2 : k i + u i - t i * α = -((t i * α - u i) - k i) := by ring
    rw [h2]; exact dvd_neg.mpr h1
  have hmul : (q : ℤ) * ((k i + u i - t i * α) / (q : ℤ)) = k i + u i - t i * α :=
    Int.mul_ediv_cancel' hdvd
  have hmulR : (q : ℝ) * (((k i + u i - t i * α) / (q : ℤ) : ℤ) : ℝ) =
      (k i : ℝ) + (u i : ℝ) - (t i : ℝ) * (α : ℝ) := by exact_mod_cast hmul
  change (u i : ℝ) + (k i : ℝ) = _
  rw [hmulR]; ring

theorem hnpMod_hidden_vector_distance_le {d : ℕ} (u k : Fin d → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B) :
    ‖hnpModHiddenPoint u k - hnpModTarget u‖ ≤ Real.sqrt (d : ℝ) * B := by
  have hsq : ‖hnpModHiddenPoint u k - hnpModTarget u‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * B) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc (∑ i : Fin d, ((hnpModHiddenPoint u k - hnpModTarget u) i) ^ 2)
        = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change ((u i : ℝ) + (k i : ℝ) - (u i : ℝ)) ^ 2 = (k i : ℝ) ^ 2
          ring
      _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ => by
          simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hk i)
      _ = (d : ℝ) * B ^ 2 := by simp
  nlinarith [norm_nonneg (hnpModHiddenPoint u k - hnpModTarget u),
    mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hB]

/-- Direct wiring of `LatticeHardnessFloor.unique_closest_of_lt_half` on the projected
`d`-dimensional modular lattice `hnpModLattice q t`: non-vacuous for all `α ∈ [0, q)`
whenever `∀ v ∈ hnpModLattice q t, v ≠ 0 → s ≤ ‖v‖` with `2 * √d * B < s`. -/
theorem hnpMod_unique_closest_of_lt_half {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hB : 0 ≤ B)
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B)
    {s : ℝ} (hs : ∀ v ∈ hnpModLattice q t, v ≠ 0 → s ≤ ‖v‖)
    (hs_gt : 2 * (Real.sqrt (d : ℝ) * B) < s) :
    ∀ w ∈ hnpModLattice q t, w ≠ hnpModHiddenPoint u k →
      dist (hnpModTarget u) (hnpModHiddenPoint u k) < dist (hnpModTarget u) w := by
  apply LatticeHardnessFloor.unique_closest_of_lt_half (hnpModLattice q t)
    (hnpModHiddenPoint_mem q t u k α hmod) hs
  rw [dist_eq_norm, norm_sub_rev]
  have hd := hnpMod_hidden_vector_distance_le u k B hB hk
  linarith

/-- **Non-Vacuous Full-`λ₁` Uniqueness on `hnpModLattice`:**
Directly wires `LatticeHardnessFloor.unique_closest_of_lt_half` on `hnpModLattice q t`:
if every nonzero `v ∈ hnpModLattice q t` has `‖v‖ > 2 * √d * B`, then `hnpModHiddenPoint u k`
is the strictly unique closest lattice point to `hnpModTarget u` (and unique within `√d * B`). -/
theorem hnpMod_unique_of_lambda1 {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hB : 0 ≤ B)
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B)
    (hlam : ∀ v ∈ hnpModLattice q t, v ≠ 0 → 2 * (Real.sqrt (d : ℝ) * B) < ‖v‖) :
    (∀ w ∈ hnpModLattice q t, w ≠ hnpModHiddenPoint u k →
      dist (hnpModTarget u) (hnpModHiddenPoint u k) < dist (hnpModTarget u) w) ∧
    (∀ w ∈ hnpModLattice q t, ‖w - hnpModTarget u‖ ≤ Real.sqrt (d : ℝ) * B →
      w = hnpModHiddenPoint u k) := by
  have hv_mem := hnpModHiddenPoint_mem q t u k α hmod
  have hv_dist := hnpMod_hidden_vector_distance_le u k B hB hk
  constructor
  · intro w hw hne
    have hdiff := hlam (w - hnpModHiddenPoint u k)
      ((hnpModLattice q t).sub_mem hw hv_mem) (sub_ne_zero.mpr hne)
    rw [← dist_eq_norm] at hdiff
    have htri := dist_triangle w (hnpModTarget u) (hnpModHiddenPoint u k)
    rw [dist_comm w (hnpModTarget u)] at htri
    have hdv : dist (hnpModTarget u) (hnpModHiddenPoint u k) ≤ Real.sqrt (d : ℝ) * B := by
      rwa [dist_eq_norm, norm_sub_rev]
    linarith
  · intro w hw hwd
    by_contra hne
    have hdiff := hlam (w - hnpModHiddenPoint u k)
      ((hnpModLattice q t).sub_mem hw hv_mem) (sub_ne_zero.mpr hne)
    have htri : ‖w - hnpModHiddenPoint u k‖ ≤
        ‖w - hnpModTarget u‖ + ‖hnpModHiddenPoint u k - hnpModTarget u‖ := by
      calc ‖w - hnpModHiddenPoint u k‖
          = ‖(w - hnpModTarget u) - (hnpModHiddenPoint u k - hnpModTarget u)‖ := by
            congr 1; abel
        _ ≤ ‖w - hnpModTarget u‖ + ‖hnpModHiddenPoint u k - hnpModTarget u‖ := norm_sub_le _ _
    linarith

/-- **Non-Vacuous Full-`λ₁` Exact Babai Decoding on `hnpModLattice`:**
Direct wiring of `LatticeHardnessFloor.babai_exact_decoding` giving literal vector equality
`babaiNearestPlane b' (hnpModTarget u) = hnpModHiddenPoint u k`. -/
theorem hnpMod_babai_exact_decoding {d : ℕ} (q : ℕ) (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hB : 0 ≤ B)
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B)
    (b' : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hb' : IsLatticeBasisOf b' (hnpModLattice q t))
    (hgs : ∀ i : Fin d, 2 * (Real.sqrt (d : ℝ) * B) < ‖gsOrtho b' i‖) :
    babaiNearestPlane b' (hnpModTarget u) = hnpModHiddenPoint u k := by
  obtain ⟨w, hw⟩ := (mem_of_isLatticeBasisOf hb').mp (hnpModHiddenPoint_mem q t u k α hmod)
  have hdec : babaiNearestPlane b' (hnpModTarget u) = latticePoint b' w := by
    apply LatticeHardnessFloor.babai_exact_decoding b' (hnpModTarget u) w
    intro i
    rw [hw, norm_sub_rev]
    have hd := hnpMod_hidden_vector_distance_le u k B hB hk
    linarith [hgs i]
  rwa [hw] at hdec

/-- **Non-Vacuous Full-`λ₁` `3/4`-LLL Babai Exact Vector Recovery on `hnpModLattice`:**
Direct wiring of `LatticeHardnessFloor.babai_lll_cvp` on `hnpModLattice q t`:
for ANY `3/4`-LLL-reduced basis `b'` of `hnpModLattice q t`, whenever
`λ₁(hnpModLattice q t) > (1 + 2^(d / 2)) * √d * B`, Babai nearest-plane returns
`hnpModHiddenPoint u k` identically (recovering every `k_i`, and hence `(α : ZMod q)` from
any index with `(t i : ZMod q) ≠ 0`). -/
theorem hnpMod_lll_babai_exact {d : ℕ} (q : ℕ) [Fact q.Prime] (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hB : 0 ≤ B)
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (q : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B)
    (b' : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hb' : IsLatticeBasisOf b' (hnpModLattice q t))
    (hlll : IsLLLReduced (3 / 4) b')
    (hlam : ∀ v ∈ hnpModLattice q t, v ≠ 0 →
      (1 + (2 : ℝ) ^ ((d : ℝ) / 2)) * (Real.sqrt (d : ℝ) * B) < ‖v‖) :
    babaiNearestPlane b' (hnpModTarget u) = hnpModHiddenPoint u k ∧
    ∀ i : Fin d, (t i : ZMod q) ≠ 0 →
      ((u i + k i : ℤ) : ZMod q) * (t i : ZMod q)⁻¹ = (α : ZMod q) := by
  have hv_mem := hnpModHiddenPoint_mem q t u k α hmod
  have hv_dist := hnpMod_hidden_vector_distance_le u k B hB hk
  have hvb_mem : babaiNearestPlane b' (hnpModTarget u) ∈ hnpModLattice q t := by
    rw [mem_of_isLatticeBasisOf hb']
    exact ⟨babaiCoeff b' (hnpModTarget u), rfl⟩
  have hcvp := LatticeHardnessFloor.babai_lll_cvp hlll (hnpModTarget u)
  rw [norm_sub_rev] at hcvp
  have hmem_range : hnpModHiddenPoint u k ∈ Set.range (latticePoint b') := by
    rw [hb']; exact hv_mem
  have hinf : Metric.infDist (hnpModTarget u) (Set.range (latticePoint b')) ≤
      Real.sqrt (d : ℝ) * B := by
    calc Metric.infDist (hnpModTarget u) (Set.range (latticePoint b'))
        ≤ dist (hnpModTarget u) (hnpModHiddenPoint u k) :=
          Metric.infDist_le_dist_of_mem hmem_range
      _ = ‖hnpModHiddenPoint u k - hnpModTarget u‖ := by rw [dist_eq_norm, norm_sub_rev]
      _ ≤ Real.sqrt (d : ℝ) * B := hv_dist
  have hvb_dist : ‖babaiNearestPlane b' (hnpModTarget u) - hnpModTarget u‖ ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (Real.sqrt (d : ℝ) * B) :=
    hcvp.trans (mul_le_mul_of_nonneg_left hinf (by positivity))
  have heq : babaiNearestPlane b' (hnpModTarget u) = hnpModHiddenPoint u k := by
    by_contra hne
    have hdiff := hlam (babaiNearestPlane b' (hnpModTarget u) - hnpModHiddenPoint u k)
      ((hnpModLattice q t).sub_mem hvb_mem hv_mem) (sub_ne_zero.mpr hne)
    have htri : ‖babaiNearestPlane b' (hnpModTarget u) - hnpModHiddenPoint u k‖ ≤
        ‖babaiNearestPlane b' (hnpModTarget u) - hnpModTarget u‖ +
        ‖hnpModHiddenPoint u k - hnpModTarget u‖ := by
      calc ‖babaiNearestPlane b' (hnpModTarget u) - hnpModHiddenPoint u k‖
          = ‖(babaiNearestPlane b' (hnpModTarget u) - hnpModTarget u) -
              (hnpModHiddenPoint u k - hnpModTarget u)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith
  refine ⟨heq, fun i hti => ?_⟩
  have hzm : (k i : ZMod q) = (t i : ZMod q) * (α : ZMod q) - (u i : ZMod q) := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hmod i)
    simpa [Int.cast_sub, Int.cast_mul] using h
  have huk : ((u i + k i : ℤ) : ZMod q) = (t i : ZMod q) * (α : ZMod q) := by
    push_cast; linear_combination hzm
  rw [huk, mul_comm (t i : ZMod q) (α : ZMod q), mul_assoc, mul_inv_cancel₀ hti, mul_one]

end LatticeHardnessWiring

/-! ## 4. Exact Finite-Cardinal Union Bounds & Concrete `Secp256k1.n` Instantiations -/

section CountingAndSecp256k1

/-- Symmetric residue window `{ (-R : ZMod q), ..., (R : ZMod q) } ⊆ ZMod q`. -/
def symWindow (q R : ℕ) : Finset (ZMod q) :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ)).image (fun z : ℤ => (z : ZMod q))

theorem mem_symWindow_iff (q R : ℕ) (x : ZMod q) :
    x ∈ symWindow q R ↔ ∃ z : ℤ, -(R : ℤ) ≤ z ∧ z ≤ (R : ℤ) ∧ (z : ZMod q) = x := by
  simp [symWindow, and_assoc]

theorem symWindow_card_le (q R : ℕ) : (symWindow q R).card ≤ 2 * R + 1 := by
  calc (symWindow q R).card
      ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ)).card := Finset.card_image_le
    _ = ((R : ℤ) + 1 - (-(R : ℤ))).toNat := Int.card_Icc _ _
    _ = 2 * R + 1 := by omega

theorem symWindow_card_eq (q R : ℕ) (hRq : 2 * R + 1 ≤ q) :
    (symWindow q R).card = 2 * R + 1 := by
  unfold symWindow
  rw [Finset.card_image_of_injOn]
  · rw [Int.card_Icc]; omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hdvd : (q : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) q).mp (by
      push_cast; exact sub_eq_zero.mpr hab)
    have hlt : |a - b| < (q : ℤ) := by
      rw [abs_lt]; omega
    rcases hdvd with ⟨c, hc⟩
    have hc0 : c = 0 := by
      by_contra hne
      have h1 : 1 ≤ |c| := Int.one_le_abs hne
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
      have hge : (q : ℤ) ≤ |a - b| := by
        rw [hc, abs_mul, abs_of_nonneg hq0]
        nlinarith
      omega
    rw [hc0, mul_zero] at hc
    omega

/-- The finite set of multiplier tuples `t : Fin d → ZMod q` having at least one distinct
`α' ≠ α` such that `∀ i, t i * (α' - α) ∈ S`. -/
def hnpCollisionTuples (d q : ℕ) [NeZero q] (S : Finset (ZMod q)) (α : ZMod q) :
    Finset (Fin d → ZMod q) :=
  Finset.univ.filter (fun t => ∃ α' : ZMod q, α' ≠ α ∧ ∀ i : Fin d, t i * (α' - α) ∈ S)

/-- For any prime modulus `q` and nonzero difference `δ : ZMod q`, the number of tuples
`t : Fin d → ZMod q` satisfying `∀ i, t i * δ ∈ S` is exact: `S.card ^ d`. -/
theorem hnpCollisionTuples_fixed_delta_card (d q : ℕ) [Fact q.Prime]
    (S : Finset (ZMod q)) {δ : ZMod q} (hδ : δ ≠ 0) :
    (Finset.univ.filter (fun t : Fin d → ZMod q => ∀ i : Fin d, t i * δ ∈ S)).card =
      S.card ^ d := by
  let e : (Fin d → ZMod q) ≃ (Fin d → ZMod q) :=
    { toFun := fun t i => t i * δ
      invFun := fun y i => y i * δ⁻¹
      left_inv := fun t => by
        funext i; simp [mul_assoc, mul_inv_cancel₀ hδ]
      right_inv := fun y => by
        funext i; simp [mul_assoc, inv_mul_cancel₀ hδ] }
  have himg :
      (Finset.univ.filter (fun t : Fin d → ZMod q => ∀ i : Fin d, t i * δ ∈ S)).map e.toEmbedding =
      Fintype.piFinset (fun _ : Fin d => S) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Fintype.mem_piFinset]
    constructor
    · rintro ⟨t, ht, rfl⟩ i
      exact ht i
    · intro hy
      refine ⟨e.symm y, fun i => ?_, e.apply_symm_apply y⟩
      simpa [e, mul_assoc, inv_mul_cancel₀ hδ] using hy i
  rw [← Finset.card_map e.toEmbedding, himg, Fintype.card_piFinset]
  simp

/-- **General Finite-Cardinal Union Bound for HNP Collisions:**
For any prime `q`, any target window `S : Finset (ZMod q)`, and any fixed `α : ZMod q`,
at most `(q - 1) * S.card ^ d` multiplier tuples `t : Fin d → ZMod q` have a distinct `α' ≠ α`
with `∀ i, t i * (α' - α) ∈ S`. -/
theorem hnpCollisionTuples_card_le (d q : ℕ) [Fact q.Prime]
    (S : Finset (ZMod q)) (α : ZMod q) :
    (hnpCollisionTuples d q S α).card ≤ (q - 1) * S.card ^ d := by
  have hsub : hnpCollisionTuples d q S α ⊆
      (Finset.univ.erase α).biUnion
        (fun α' => Finset.univ.filter (fun t : Fin d → ZMod q => ∀ i, t i * (α' - α) ∈ S)) := by
    intro t ht
    simp only [hnpCollisionTuples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨α', hne, hall⟩
    exact Finset.mem_biUnion.mpr ⟨α', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
  calc (hnpCollisionTuples d q S α).card
      ≤ ((Finset.univ.erase α).biUnion
          (fun α' => Finset.univ.filter (fun t : Fin d → ZMod q => ∀ i, t i * (α' - α) ∈ S))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ α' ∈ Finset.univ.erase α,
          (Finset.univ.filter (fun t : Fin d → ZMod q => ∀ i, t i * (α' - α) ∈ S)).card :=
        Finset.card_biUnion_le
    _ = ∑ _α' ∈ Finset.univ.erase α, S.card ^ d := by
        refine Finset.sum_congr rfl fun α' hα' => ?_
        have hne : α' - α ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hα').1
        exact hnpCollisionTuples_fixed_delta_card d q S hne
    _ = (Finset.univ.erase α).card * S.card ^ d := by simp
    _ = (q - 1) * S.card ^ d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, ZMod.card]

/-- **Difference-Window HNP Collision Bound (`0 ≤ k_i < B`):**
For any prime `q`, bias `B` (`0 < B`), and fixed `α : ZMod q`, the number of multiplier tuples
`t : Fin d → ZMod q` having any `α' ≠ α` with `∀ i, t i * (α' - α) ∈ symWindow q (B - 1)`
(the `(-(B - 1), B - 1) mod q` difference window) is at most `(q - 1) * (2 * B - 1) ^ d`. -/
theorem hnp_diff_window_card_le (d q : ℕ) [Fact q.Prime] (B : ℕ) (hB : 0 < B)
    (α : ZMod q) :
    (hnpCollisionTuples d q (symWindow q (B - 1)) α).card ≤ (q - 1) * (2 * B - 1) ^ d := by
  have hcard : (symWindow q (B - 1)).card ≤ 2 * B - 1 := by
    have h := symWindow_card_le q (B - 1)
    omega
  exact (hnpCollisionTuples_card_le d q (symWindow q (B - 1)) α).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard d))

/-- **Centered-Window HNP Collision Bound (`|k_i| ≤ B`):**
For centered remainders `|k_i| ≤ B` (difference window `[-2B, 2B] mod q`), the number of
collision multiplier tuples is at most `(q - 1) * (4 * B + 1) ^ d`. -/
theorem hnp_centered_window_card_le (d q : ℕ) [Fact q.Prime] (B : ℕ) (α : ZMod q) :
    (hnpCollisionTuples d q (symWindow q (2 * B)) α).card ≤ (q - 1) * (4 * B + 1) ^ d := by
  have hcard : (symWindow q (2 * B)).card ≤ 4 * B + 1 := by
    have h := symWindow_card_le q (2 * B)
    omega
  exact (hnpCollisionTuples_card_le d q (symWindow q (2 * B)) α).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard d))

open Classical in
/-- **Spurious-Key Uniqueness Counting Bound (Nonnegative Bias `0 ≤ k_i < B`):**
For any fixed secret `α : ZMod q` and biased nonces `k : Fin d → ℤ` with `0 ≤ k i < B`,
setting `u_i(t) = t_i * α - k_i`, the number of multiplier tuples `t : Fin d → ZMod q`
having ANY spurious secret `α' ≠ α` with consistent biased nonces `0 ≤ k'_i < B` is at most
`(q - 1) * (2 * B - 1) ^ d`. -/
theorem hnp_nonneg_spurious_key_card_le (d q : ℕ) [Fact q.Prime] (B : ℕ) (hB : 0 < B)
    (α : ZMod q) (k : Fin d → ℤ) (hk : ∀ i, 0 ≤ k i ∧ k i < (B : ℤ)) :
    (Finset.univ.filter (fun t : Fin d → ZMod q =>
      ∃ (α' : ZMod q) (k' : Fin d → ℤ), α' ≠ α ∧
        (∀ i, 0 ≤ k' i ∧ k' i < (B : ℤ)) ∧
        (∀ i, t i * α' - (t i * α - (k i : ZMod q)) = (k' i : ZMod q)))).card ≤
      (q - 1) * (2 * B - 1) ^ d := by
  have hsub :
      (Finset.univ.filter (fun t : Fin d → ZMod q =>
        ∃ (α' : ZMod q) (k' : Fin d → ℤ), α' ≠ α ∧
          (∀ i, 0 ≤ k' i ∧ k' i < (B : ℤ)) ∧
          (∀ i, t i * α' - (t i * α - (k i : ZMod q)) = (k' i : ZMod q)))) ⊆
      hnpCollisionTuples d q (symWindow q (B - 1)) α := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨α', k', hne, hk', heq⟩
    simp only [hnpCollisionTuples, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨α', hne, fun i => ?_⟩
    rw [mem_symWindow_iff]
    refine ⟨k' i - k i, ?_, ?_, ?_⟩
    · have := hk i; have := hk' i; omega
    · have := hk i; have := hk' i; omega
    · push_cast
      linear_combination -(heq i)
  exact (Finset.card_le_card hsub).trans (hnp_diff_window_card_le d q B hB α)

open Classical in
/-- **Spurious-Key Uniqueness Counting Bound (Centered Bias `|k_i| ≤ B`):**
For any fixed secret `α : ZMod q` and centered biased nonces `|k_i| ≤ B`, the number of
multiplier tuples `t : Fin d → ZMod q` having ANY spurious `α' ≠ α` with `|k'_i| ≤ B`
is at most `(q - 1) * (4 * B + 1) ^ d`. -/
theorem hnp_centered_spurious_key_card_le (d q : ℕ) [Fact q.Prime] (B : ℕ)
    (α : ZMod q) (k : Fin d → ℤ) (hk : ∀ i, |k i| ≤ (B : ℤ)) :
    (Finset.univ.filter (fun t : Fin d → ZMod q =>
      ∃ (α' : ZMod q) (k' : Fin d → ℤ), α' ≠ α ∧
        (∀ i, |k' i| ≤ (B : ℤ)) ∧
        (∀ i, t i * α' - (t i * α - (k i : ZMod q)) = (k' i : ZMod q)))).card ≤
      (q - 1) * (4 * B + 1) ^ d := by
  have hsub :
      (Finset.univ.filter (fun t : Fin d → ZMod q =>
        ∃ (α' : ZMod q) (k' : Fin d → ℤ), α' ≠ α ∧
          (∀ i, |k' i| ≤ (B : ℤ)) ∧
          (∀ i, t i * α' - (t i * α - (k i : ZMod q)) = (k' i : ZMod q)))) ⊆
      hnpCollisionTuples d q (symWindow q (2 * B)) α := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨α', k', hne, hk', heq⟩
    simp only [hnpCollisionTuples, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨α', hne, fun i => ?_⟩
    rw [mem_symWindow_iff]
    refine ⟨k' i - k i, ?_, ?_, ?_⟩
    · have h1 := abs_le.mp (hk i); have h2 := abs_le.mp (hk' i); omega
    · have h1 := abs_le.mp (hk i); have h2 := abs_le.mp (hk' i); omega
    · push_cast
      linear_combination -(heq i)
  exact (Finset.card_le_card hsub).trans (hnp_centered_window_card_le d q B α)

/-! ### Bridge from Collision-Free Multipliers to Lattice Minimum-Distance Separation -/

/-- **Counting-to-Lattice Bridge (`hnpLattice` Mod-`q` Separation):**
If `t_mod = (fun i => (t i : ZMod q))` avoids `hnpCollisionTuples d q (symWindow q R) 0`, then
EVERY vector `v ∈ hnpLattice q t B` with `(hnpAlphaCoeff q B v : ZMod q) ≠ 0` has Euclidean
norm `‖v‖ ≥ R + 1`. -/
theorem hnp_mod_q_lambda1_of_no_collision {d : ℕ} (q : ℕ) [NeZero q] (t : Fin d → ℤ)
    (B : ℝ) (hq : 0 < q) (hB : 0 < B) (R : ℕ)
    (hgood : (fun i : Fin d => (t i : ZMod q)) ∉ hnpCollisionTuples d q (symWindow q R) 0) :
    ∀ v ∈ hnpLattice q t B hq hB,
      ((hnpAlphaCoeff q B v : ℤ) : ZMod q) ≠ 0 → (R : ℝ) + 1 ≤ ‖v‖ := by
  intro v hv ha_ne
  simp only [hnpCollisionTuples, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero,
    not_exists, not_and, not_forall] at hgood
  obtain ⟨i, hi⟩ := hgood ((hnpAlphaCoeff q B v : ℤ) : ZMod q) ha_ne
  rcases hnpAlphaCoeff_exists_m hv with ⟨m, hm⟩
  let z : ℤ := (q : ℤ) * m i + hnpAlphaCoeff q B v * t i
  have hz_mod : (z : ZMod q) = (t i : ZMod q) * ((hnpAlphaCoeff q B v : ℤ) : ZMod q) := by
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      zero_add]
    ring
  have hz_not : ¬ (-(R : ℤ) ≤ z ∧ z ≤ (R : ℤ)) := by
    intro hbounds
    exact hi ((mem_symWindow_iff q R _).mpr ⟨z, hbounds.1, hbounds.2, hz_mod⟩)
  have hz_abs : (R : ℤ) + 1 ≤ |z| := by
    rcases le_or_gt 0 z with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg h0]; omega
  have hcoord : v i.castSucc = (z : ℝ) := by
    rw [hm i]; simp [z]
  have hle : |(v i.castSucc)| ≤ ‖v‖ := PiLp.norm_apply_le v i.castSucc
  have hzR : (R : ℝ) + 1 ≤ |(z : ℝ)| := by exact_mod_cast hz_abs
  rw [hcoord] at hle
  exact hzR.trans hle

/-- **Counting-to-Lattice Bridge (`hnpModLattice` Full `λ₁` Separation):**
If `R < q` and `(fun i => (t i : ZMod q)) ∉ hnpCollisionTuples d q (symWindow q R) 0`, then
EVERY nonzero vector `v ∈ hnpModLattice q t` satisfies `‖v‖ ≥ R + 1` (with no mod-`q`
exception!). -/
theorem hnpMod_lambda1_of_no_collision {d : ℕ} (q : ℕ) [NeZero q] (t : Fin d → ℤ)
    (R : ℕ) (hRq : R < q)
    (hgood : (fun i : Fin d => (t i : ZMod q)) ∉ hnpCollisionTuples d q (symWindow q R) 0) :
    ∀ v ∈ hnpModLattice q t, v ≠ 0 → (R : ℝ) + 1 ≤ ‖v‖ := by
  intro v hv hvne
  rcases (mem_hnpModLattice_iff q t v).mp hv with ⟨m, a, hm⟩
  by_cases ha : (a : ZMod q) = 0
  · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha with ⟨c, rfl⟩
    have hex : ∃ i : Fin d, m i + c * t i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hvne
      ext i
      rw [hm i]
      have hi : m i + c * t i = 0 := hall i
      have h0 : (q : ℝ) * (m i : ℝ) + ((q : ℤ) * c : ℤ) * (t i : ℝ) =
          (q : ℝ) * ((m i + c * t i : ℤ) : ℝ) := by push_cast; ring
      rw [h0, hi, Int.cast_zero, mul_zero]
      rfl
    rcases hex with ⟨i, hi⟩
    have hcoord : v i = (q : ℝ) * ((m i + c * t i : ℤ) : ℝ) := by
      rw [hm i]; push_cast; ring
    have h1 : (1 : ℝ) ≤ |((m i + c * t i : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hi
    have hq_le : (q : ℝ) ≤ |v i| := by
      rw [hcoord, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hRqR : (R : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hRq
    exact hRqR.trans (hq_le.trans (PiLp.norm_apply_le v i))
  · simp only [hnpCollisionTuples, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero,
      not_exists, not_and, not_forall] at hgood
    obtain ⟨i, hi⟩ := hgood (a : ZMod q) ha
    let z : ℤ := (q : ℤ) * m i + a * t i
    have hz_mod : (z : ZMod q) = (t i : ZMod q) * (a : ZMod q) := by
      simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        zero_add]
      ring
    have hz_not : ¬ (-(R : ℤ) ≤ z ∧ z ≤ (R : ℤ)) := by
      intro hbounds
      exact hi ((mem_symWindow_iff q R _).mpr ⟨z, hbounds.1, hbounds.2, hz_mod⟩)
    have hz_abs : (R : ℤ) + 1 ≤ |z| := by
      rcases le_or_gt 0 z with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega
    have hcoord : v i = (z : ℝ) := by rw [hm i]; simp [z]
    have hzR : (R : ℝ) + 1 ≤ |(z : ℝ)| := by exact_mod_cast hz_abs
    rw [← hcoord] at hzR
    exact hzR.trans (PiLp.norm_apply_le v i)

/-! ### Concrete `Secp256k1.n` Security-Margin & Lattice Instantiations -/

/-- Bernoulli lower bound: `(1 - x) ^ d ≥ 1 - d * x` for `x ≤ 1`. -/
private theorem one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1x
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- Fast kernel-verified lower bound on `Secp256k1.n ^ d` for all `d ≤ 2 ^ 126`:
`(2 : ℝ) ^ (256 * d) / 2 ≤ (Secp256k1.n : ℝ) ^ d`. -/
theorem secp256k1_n_pow_ge_half_two_pow (d : ℕ) (hd : d ≤ 2 ^ 126) :
    (2 : ℝ) ^ (256 * d) / 2 ≤ (Secp256k1.n : ℝ) ^ d := by
  have hn_low : 2 ^ 256 - 2 ^ 129 ≤ Secp256k1.n := by decide
  have hn_lowR : (2 : ℝ) ^ 256 * (1 - (1 : ℝ) / 2 ^ 127) ≤ (Secp256k1.n : ℝ) := by
    have h1 : ((2 ^ 256 - 2 ^ 129 : ℕ) : ℝ) ≤ (Secp256k1.n : ℝ) := by exact_mod_cast hn_low
    have h2 : ((2 ^ 256 - 2 ^ 129 : ℕ) : ℝ) = (2 : ℝ) ^ 256 - (2 : ℝ) ^ 129 := by
      rw [Nat.cast_sub (by norm_num : 2 ^ 129 ≤ 2 ^ 256)]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ 256 * (1 - (1 : ℝ) / 2 ^ 127) = (2 : ℝ) ^ 256 - (2 : ℝ) ^ 129 := by
      ring
    linarith
  have hbern : (1 : ℝ) / 2 ≤ (1 - (1 : ℝ) / 2 ^ 127) ^ d := by
    have hb := one_sub_mul_le_pow_real (x := (1 : ℝ) / 2 ^ 127) (by norm_num) d
    have hdR : (d : ℝ) ≤ (2 : ℝ) ^ 126 := by exact_mod_cast hd
    have hdx : (d : ℝ) * ((1 : ℝ) / 2 ^ 127) ≤ 1 / 2 := by
      calc (d : ℝ) * ((1 : ℝ) / 2 ^ 127)
          ≤ (2 : ℝ) ^ 126 * ((1 : ℝ) / 2 ^ 127) :=
            mul_le_mul_of_nonneg_right hdR (by positivity)
        _ = 1 / 2 := by norm_num
    linarith
  calc (2 : ℝ) ^ (256 * d) / 2
      = ((2 : ℝ) ^ 256) ^ d * ((1 : ℝ) / 2) := by rw [pow_mul]; ring
    _ ≤ ((2 : ℝ) ^ 256) ^ d * (1 - (1 : ℝ) / 2 ^ 127) ^ d :=
        mul_le_mul_of_nonneg_left hbern (by positivity)
    _ = ((2 : ℝ) ^ 256 * (1 - (1 : ℝ) / 2 ^ 127)) ^ d := by rw [mul_pow]
    _ ≤ (Secp256k1.n : ℝ) ^ d :=
        pow_le_pow_left₀ (by norm_num) hn_lowR d

/-- Exponent-only power-of-two identity avoiding large decimal expansions. -/
private theorem two_pow_ratio_eq (k d e : ℕ) (h : 1 + 256 + (k + 1) * d + e = 256 * d) :
    (2 : ℝ) * (2 : ℝ) ^ 256 * ((2 * 2 ^ k : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (256 * d) =
      (2 : ℝ) ^ (-(e : ℤ)) := by
  have hcast : ((2 * 2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ']
  rw [hcast, ← pow_mul, zpow_neg, zpow_natCast, inv_eq_one_div,
    div_eq_div_iff (by positivity) (by positivity), one_mul]
  have h1 : (2 : ℝ) * (2 : ℝ) ^ 256 * (2 : ℝ) ^ ((k + 1) * d) * (2 : ℝ) ^ e =
      (2 : ℝ) ^ (1 + 256 + (k + 1) * d + e) := by
    simp only [pow_add, pow_one]
  rw [h1, h]

/-- Reusable ratio master lemma on `Secp256k1.n`: for `0 < B`, `d ≤ 2 ^ 126`, and any
`α : ZMod Secp256k1.n`, the spurious-collision ratio for difference window `(-(B-1), B-1)`
satisfies `card / n^d < 2 * 2^256 * (2 * B)^d / 2^(256 * d)`. -/
theorem secp256k1_hnp_collision_ratio_lt (d B : ℕ) (hB : 0 < B) (hd : d ≤ 2 ^ 126)
    (α : ZMod Secp256k1.n) :
    ((hnpCollisionTuples d Secp256k1.n (symWindow Secp256k1.n (B - 1)) α).card : ℝ) /
      (Fintype.card (Fin d → ZMod Secp256k1.n) : ℝ) <
      (2 : ℝ) * (2 : ℝ) ^ 256 * ((2 * B : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (256 * d) := by
  have hcard_nat := hnp_diff_window_card_le d Secp256k1.n B hB α
  have hcard_real :
      ((hnpCollisionTuples d Secp256k1.n (symWindow Secp256k1.n (B - 1)) α).card : ℝ) ≤
        ((Secp256k1.n - 1 : ℕ) : ℝ) * ((2 * B - 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hcard_nat
  have htot : (Fintype.card (Fin d → ZMod Secp256k1.n) : ℝ) = (Secp256k1.n : ℝ) ^ d := by
    simp [Fintype.card_pi, ZMod.card]
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := by
    exact_mod_cast (Fact.out : Secp256k1.n.Prime).pos
  have hn_lt : ((Secp256k1.n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ 256 := by
    have hlt : Secp256k1.n - 1 < 2 ^ 256 := by
      have := Secp256k1.n_bit_bounds.2; omega
    exact_mod_cast hlt
  have hB_le : ((2 * B - 1 : ℕ) : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le (2 * B) 1
  have hnum_lt :
      ((Secp256k1.n - 1 : ℕ) : ℝ) * ((2 * B - 1 : ℕ) : ℝ) ^ d <
        (2 : ℝ) ^ 256 * ((2 * B : ℕ) : ℝ) ^ d := by
    have hpow_le : ((2 * B - 1 : ℕ) : ℝ) ^ d ≤ ((2 * B : ℕ) : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le d
    have hpow_pos : (0 : ℝ) < ((2 * B : ℕ) : ℝ) ^ d := by positivity
    calc ((Secp256k1.n - 1 : ℕ) : ℝ) * ((2 * B - 1 : ℕ) : ℝ) ^ d
        ≤ ((Secp256k1.n - 1 : ℕ) : ℝ) * ((2 * B : ℕ) : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ < (2 : ℝ) ^ 256 * ((2 * B : ℕ) : ℝ) ^ d :=
          mul_lt_mul_of_pos_right hn_lt hpow_pos
  have hden := secp256k1_n_pow_ge_half_two_pow d hd
  rw [htot]
  calc ((hnpCollisionTuples d Secp256k1.n (symWindow Secp256k1.n (B - 1)) α).card : ℝ) /
        (Secp256k1.n : ℝ) ^ d
      ≤ (((Secp256k1.n - 1 : ℕ) : ℝ) * ((2 * B - 1 : ℕ) : ℝ) ^ d) / (Secp256k1.n : ℝ) ^ d :=
        div_le_div_of_nonneg_right hcard_real (pow_nonneg hn_pos.le d)
    _ < ((2 : ℝ) ^ 256 * ((2 * B : ℕ) : ℝ) ^ d) / (Secp256k1.n : ℝ) ^ d :=
        div_lt_div_of_pos_right hnum_lt (pow_pos hn_pos d)
    _ ≤ ((2 : ℝ) ^ 256 * ((2 * B : ℕ) : ℝ) ^ d) / ((2 : ℝ) ^ (256 * d) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (2 : ℝ) * (2 : ℝ) ^ 256 * ((2 * B : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (256 * d) := by ring

/-- **Bitcoin `secp256k1` 128-Bit Nonce Bias (`B = 2^128`, `d = 3` Samples):**
The fraction of multiplier triples `t : Fin 3 → ZMod Secp256k1.n` having any spurious
HNP collision is strictly less than `2^(-124)`. -/
theorem secp256k1_hnp_128bit_bias_3samples (α : ZMod Secp256k1.n) :
    ((hnpCollisionTuples 3 Secp256k1.n (symWindow Secp256k1.n (2 ^ 128 - 1)) α).card : ℝ) /
      (Fintype.card (Fin 3 → ZMod Secp256k1.n) : ℝ) < (2 : ℝ) ^ (-124 : ℤ) :=
  (secp256k1_hnp_collision_ratio_lt 3 (2 ^ 128) (by positivity) (by norm_num) α).trans_eq
    (two_pow_ratio_eq 128 3 124 (by norm_num))

/-- **Bitcoin `secp256k1` 8-Bit MSB Nonce Bias (`B = 2^248`, `d = 40` Samples):**
The fraction of multiplier 40-tuples `t : Fin 40 → ZMod Secp256k1.n` having any spurious
HNP collision is strictly less than `2^(-23)`. -/
theorem secp256k1_hnp_8bit_bias_40samples (α : ZMod Secp256k1.n) :
    ((hnpCollisionTuples 40 Secp256k1.n (symWindow Secp256k1.n (2 ^ 248 - 1)) α).card : ℝ) /
      (Fintype.card (Fin 40 → ZMod Secp256k1.n) : ℝ) < (2 : ℝ) ^ (-23 : ℤ) :=
  (secp256k1_hnp_collision_ratio_lt 40 (2 ^ 248) (by positivity) (by norm_num) α).trans_eq
    (two_pow_ratio_eq 248 40 23 (by norm_num))

/-- **Bitcoin `secp256k1` 4-Bit MSB Nonce Bias (`B = 2^252`, `d = 100` Samples):**
The fraction of multiplier 100-tuples `t : Fin 100 → ZMod Secp256k1.n` having any spurious
HNP collision is strictly less than `2^(-43)`. -/
theorem secp256k1_hnp_4bit_bias_100samples (α : ZMod Secp256k1.n) :
    ((hnpCollisionTuples 100 Secp256k1.n (symWindow Secp256k1.n (2 ^ 252 - 1)) α).card : ℝ) /
      (Fintype.card (Fin 100 → ZMod Secp256k1.n) : ℝ) < (2 : ℝ) ^ (-43 : ℤ) :=
  (secp256k1_hnp_collision_ratio_lt 100 (2 ^ 252) (by positivity) (by norm_num) α).trans_eq
    (two_pow_ratio_eq 252 100 43 (by norm_num))

/-- Convenience instantiation of `hnpBasis` at Bitcoin's prime order `Secp256k1.n`. -/
noncomputable abbrev secp256k1_hnpBasis {d : ℕ} (t : Fin d → ℤ) (B : ℝ) (hB : 0 < B) :
    Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  hnpBasis Secp256k1.n t B (Fact.out : Secp256k1.n.Prime).pos hB

/-- Convenience instantiation of `hnpIntBasis` at Bitcoin's prime order `Secp256k1.n`. -/
noncomputable abbrev secp256k1_hnpIntBasis {d : ℕ} (t : Fin d → ℤ) (B_nat : ℕ) (hB : 0 < B_nat) :
    Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  hnpIntBasis Secp256k1.n t B_nat (Fact.out : Secp256k1.n.Prime).pos hB

/-- Convenience instantiation of `hnpLattice` at Bitcoin's prime order `Secp256k1.n`. -/
noncomputable abbrev secp256k1_hnpLattice {d : ℕ} (t : Fin d → ℤ) (B : ℝ) (hB : 0 < B) :
    AddSubgroup (EuclideanSpace ℝ (Fin (d + 1))) :=
  hnpLattice Secp256k1.n t B (Fact.out : Secp256k1.n.Prime).pos hB

/-- **Concrete `Secp256k1.n` Uniqueness Theorem (`secp256k1_hnp_unique_of_lambda1`):**
Instantiation of `hnp_unique_of_lambda1` on Bitcoin's `secp256k1` order `Secp256k1.n`. -/
theorem secp256k1_hnp_unique_of_lambda1 {d : ℕ} (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hB : 0 < B)
    (hα0 : 0 ≤ α) (hαn : α < (Secp256k1.n : ℤ))
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (Secp256k1.n : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B)
    (hlam : ∀ v ∈ secp256k1_hnpLattice t B hB,
      ((hnpAlphaCoeff Secp256k1.n B v : ℤ) : ZMod Secp256k1.n) ≠ 0 →
      2 * (Real.sqrt (d + 1 : ℝ) * B) < ‖v‖) :
    (∀ w ∈ secp256k1_hnpLattice t B hB,
      ‖w - hnpTarget u‖ ≤ Real.sqrt (d + 1 : ℝ) * B →
      ((hnpAlphaCoeff Secp256k1.n B w : ℤ) : ZMod Secp256k1.n) = (α : ZMod Secp256k1.n) ∧
      (hnpAlphaCoeff Secp256k1.n B w) % (Secp256k1.n : ℤ) = α ∧
      (2 * (Real.sqrt (d + 1 : ℝ) * B) < (Secp256k1.n : ℝ) →
        ∀ i : Fin d, w i.castSucc = (u i : ℝ) + (k i : ℝ))) ∧
    (∀ (α' : ℤ) (k' : Fin d → ℤ),
      0 ≤ α' → α' < (Secp256k1.n : ℤ) →
      (∀ i : Fin d, k' i ≡ t i * α' - u i [ZMOD (Secp256k1.n : ℤ)]) →
      (∀ i : Fin d, |(k' i : ℝ)| ≤ B) →
      α' = α ∧ (α' : ZMod Secp256k1.n) = (α : ZMod Secp256k1.n)) :=
  hnp_unique_of_lambda1 Secp256k1.n t u k α B (Fact.out : Secp256k1.n.Prime).pos hB
    hα0 hαn hmod hk hlam

/-- **Concrete `Secp256k1.n` `3/4`-LLL Babai Exact Recovery Theorem (`secp256k1_hnp_lll_babai_exact`):**
Instantiation of `hnp_lll_babai_exact` on Bitcoin's `secp256k1` order `Secp256k1.n`. -/
theorem secp256k1_hnp_lll_babai_exact {d : ℕ} (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ)
    (hB : 0 < B)
    (hα0 : 0 ≤ α) (hαn : α < (Secp256k1.n : ℤ))
    (hmod : ∀ i : Fin d, k i ≡ t i * α - u i [ZMOD (Secp256k1.n : ℤ)])
    (hk : ∀ i : Fin d, |(k i : ℝ)| ≤ B)
    (b' : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (hb' : IsLatticeBasisOf b' (secp256k1_hnpLattice t B hB))
    (hlll : IsLLLReduced (3 / 4) b')
    (hlam : ∀ v ∈ secp256k1_hnpLattice t B hB,
      ((hnpAlphaCoeff Secp256k1.n B v : ℤ) : ZMod Secp256k1.n) ≠ 0 →
      (1 + (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (d + 1 : ℝ) * B) < ‖v‖) :
    let v_babai := babaiNearestPlane b' (hnpTarget u)
    ‖v_babai - hnpTarget u‖ ≤
      (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (Real.sqrt (d + 1 : ℝ) * B) ∧
    ((hnpAlphaCoeff Secp256k1.n B v_babai : ℤ) : ZMod Secp256k1.n) = (α : ZMod Secp256k1.n) ∧
    (hnpAlphaCoeff Secp256k1.n B v_babai) % (Secp256k1.n : ℤ) = α ∧
    ((1 + (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (d + 1 : ℝ) * B) < (Secp256k1.n : ℝ) →
      (∀ i : Fin d, v_babai i.castSucc = (u i : ℝ) + (k i : ℝ)) ∧
      ∃ c : ℤ, v_babai =
        hnpHiddenPoint Secp256k1.n t u k α B (Fact.out : Secp256k1.n.Prime).pos hB +
          (c : ℝ) • hnpPeriodVector Secp256k1.n t B (Fact.out : Secp256k1.n.Prime).pos hB) :=
  hnp_lll_babai_exact Secp256k1.n t u k α B (Fact.out : Secp256k1.n.Prime).pos hB
    hα0 hαn hmod hk b' hb' hlll hlam

/-- **Concrete `Secp256k1.n` Polynomial `3/4`-LLL Swap Bound (`secp256k1_hnp_lll_polynomial_swaps`):**
On the integer-scaled Boneh–Venkatesan basis `secp256k1_hnpIntBasis` (`IntegralGram`), any
`3/4`-LLL trace performs at most `(d + 1)² · log_{4/3}((d + 1) · n⁴) ≤ (d + 1)² · log_{4/3}((d + 1) · 2¹⁰²⁴)`
Lovász swaps. -/
theorem secp256k1_hnp_lll_polynomial_swaps {d : ℕ} (t : Fin d → ℤ) (B_nat : ℕ) (hB : 0 < B_nat)
    (ht : ∀ j : Fin d, |t j| ≤ (Secp256k1.n : ℤ)) (hBn : B_nat ≤ Secp256k1.n)
    {b' : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))} {s : ℕ}
    (tr : LLLTrace (3 / 4) (secp256k1_hnpIntBasis t B_nat hB) b' s) :
    (s : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 *
      Real.logb (3 / 4 : ℝ)⁻¹ (((d + 1 : ℕ) : ℝ) * (Secp256k1.n : ℝ) ^ 4) ∧
    (s : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 *
      Real.logb (3 / 4 : ℝ)⁻¹ (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 1024) := by
  have h1 := hnpIntBasis_lll_swap_count_polynomial Secp256k1.n t B_nat
    (Fact.out : Secp256k1.n.Prime).pos hB ht hBn tr
  refine ⟨h1, h1.trans ?_⟩
  have hbase : (1 : ℝ) < (3 / 4 : ℝ)⁻¹ := by norm_num
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := by
    exact_mod_cast (Fact.out : Secp256k1.n.Prime).pos
  have hn_lt : (Secp256k1.n : ℝ) ≤ (2 : ℝ) ^ 256 := by
    exact_mod_cast Secp256k1.n_bit_bounds.2.le
  have hpow_le : (Secp256k1.n : ℝ) ^ 4 ≤ (2 : ℝ) ^ 1024 := by
    calc (Secp256k1.n : ℝ) ^ 4
        ≤ ((2 : ℝ) ^ 256) ^ 4 := pow_le_pow_left₀ hn_pos.le hn_lt 4
      _ = (2 : ℝ) ^ 1024 := by rw [← pow_mul]
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le hbase (by positivity)
    (mul_le_mul_of_nonneg_left hpow_le hd_pos.le)
  exact mul_le_mul_of_nonneg_left hlog (sq_nonneg _)

/-- Helper: any finite subset of cardinality strictly below `Fintype.card α` omits some element.
Abstracted over `S` so Lean never unfolds huge concrete `Finset`s during proof checking. -/
private theorem exists_not_mem_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (h : S.card < Fintype.card α) : ∃ x : α, x ∉ S := by
  by_contra hall
  push Not at hall
  have heq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  rw [heq, Finset.card_univ] at h
  exact lt_irrefl _ h

/-- General existence theorem for collision-free integer multipliers achieving separation `≥ R + 1`
in BOTH `hnpLattice` (mod-`q` separation) and `hnpModLattice` (full `λ₁` separation). -/
theorem hnp_exists_good_multipliers (d q R : ℕ) [Fact q.Prime] (B : ℝ) (hB : 0 < B)
    (hRq : R < q)
    (hcard : (hnpCollisionTuples d q (symWindow q R) 0).card < Fintype.card (Fin d → ZMod q)) :
    ∃ t : Fin d → ℤ,
      (∀ i, 0 ≤ t i ∧ t i < (q : ℤ)) ∧
      (∀ v ∈ hnpLattice q t B (Fact.out : q.Prime).pos hB,
        ((hnpAlphaCoeff q B v : ℤ) : ZMod q) ≠ 0 → (R : ℝ) + 1 ≤ ‖v‖) ∧
      (∀ v ∈ hnpModLattice q t, v ≠ 0 → (R : ℝ) + 1 ≤ ‖v‖) := by
  obtain ⟨tm, htm⟩ := exists_not_mem_of_card_lt (hnpCollisionTuples d q (symWindow q R) 0) hcard
  let t : Fin d → ℤ := fun i => ((tm i).val : ℤ)
  have ht_mod : (fun i : Fin d => (t i : ZMod q)) = tm := by
    funext i; simp [t]
  have ht_not : (fun i : Fin d => (t i : ZMod q)) ∉ hnpCollisionTuples d q (symWindow q R) 0 :=
    ht_mod.symm ▸ htm
  refine ⟨t, fun i => ⟨Int.natCast_nonneg _,
      show ((tm i).val : ℤ) < (q : ℤ) by exact_mod_cast ZMod.val_lt (tm i)⟩, ?_, ?_⟩
  · intro v hv hne
    exact hnp_mod_q_lambda1_of_no_collision q t B (Fact.out : q.Prime).pos hB R ht_not v hv hne
  · intro v hv hne
    exact hnpMod_lambda1_of_no_collision q t R hRq ht_not v hv hne

/-- Reusable ratio master lemma on `Secp256k1.n` for any symmetric window `symWindow Secp256k1.n R`
and sample count `d ≤ 2 ^ 126`. -/
theorem secp256k1_hnp_symWindow_ratio_lt (d R : ℕ) (hd : d ≤ 2 ^ 126)
    (α : ZMod Secp256k1.n) :
    ((hnpCollisionTuples d Secp256k1.n (symWindow Secp256k1.n R) α).card : ℝ) /
      (Fintype.card (Fin d → ZMod Secp256k1.n) : ℝ) <
      (2 : ℝ) * (2 : ℝ) ^ 256 * ((2 * R + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (256 * d) := by
  have hcard_nat :
      (hnpCollisionTuples d Secp256k1.n (symWindow Secp256k1.n R) α).card ≤
        (Secp256k1.n - 1) * (2 * R + 1) ^ d :=
    (hnpCollisionTuples_card_le d Secp256k1.n (symWindow Secp256k1.n R) α).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (symWindow_card_le Secp256k1.n R) d))
  have hcard_real :
      ((hnpCollisionTuples d Secp256k1.n (symWindow Secp256k1.n R) α).card : ℝ) ≤
        ((Secp256k1.n - 1 : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hcard_nat
  have htot : (Fintype.card (Fin d → ZMod Secp256k1.n) : ℝ) = (Secp256k1.n : ℝ) ^ d := by
    simp [Fintype.card_pi, ZMod.card]
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := by
    exact_mod_cast (Fact.out : Secp256k1.n.Prime).pos
  have hn_lt : ((Secp256k1.n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ 256 := by
    have hlt : Secp256k1.n - 1 < 2 ^ 256 := by
      have := Secp256k1.n_bit_bounds.2; omega
    exact_mod_cast hlt
  have hnum_lt :
      ((Secp256k1.n - 1 : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ d <
        (2 : ℝ) ^ 256 * ((2 * R + 1 : ℕ) : ℝ) ^ d :=
    mul_lt_mul_of_pos_right hn_lt (by positivity)
  have hden := secp256k1_n_pow_ge_half_two_pow d hd
  rw [htot]
  calc ((hnpCollisionTuples d Secp256k1.n (symWindow Secp256k1.n R) α).card : ℝ) /
        (Secp256k1.n : ℝ) ^ d
      ≤ (((Secp256k1.n - 1 : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ d) / (Secp256k1.n : ℝ) ^ d :=
        div_le_div_of_nonneg_right hcard_real (pow_nonneg hn_pos.le d)
    _ < ((2 : ℝ) ^ 256 * ((2 * R + 1 : ℕ) : ℝ) ^ d) / (Secp256k1.n : ℝ) ^ d :=
        div_lt_div_of_pos_right hnum_lt (pow_pos hn_pos d)
    _ ≤ ((2 : ℝ) ^ 256 * ((2 * R + 1 : ℕ) : ℝ) ^ d) / ((2 : ℝ) ^ (256 * d) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (2 : ℝ) * (2 : ℝ) ^ 256 * ((2 * R + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (256 * d) := by ring

private theorem two_mul_pow_add_one_le (k : ℕ) : 2 * 2 ^ k + 1 ≤ 2 * 2 ^ (k + 1) := by
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rw [pow_succ']
  omega

private theorem two_pow_add_seven (k : ℕ) : (2 : ℝ) ^ (k + 7) = 128 * (2 : ℝ) ^ k := by
  rw [pow_add, show (2 : ℝ) ^ 7 = 128 by norm_num, mul_comm]

/-- Abstract upper bound on `secp256k1_hnp_symWindow_ratio_lt` when `R = 2 ^ k`. -/
private theorem secp256k1_hnp_symWindow_pow_ratio_lt (d k e : ℕ) (hd : d ≤ 2 ^ 126)
    (he : 1 + 256 + (k + 2) * d + e = 256 * d) (α : ZMod Secp256k1.n) :
    ((hnpCollisionTuples d Secp256k1.n (symWindow Secp256k1.n (2 ^ k)) α).card : ℝ) /
      (Fintype.card (Fin d → ZMod Secp256k1.n) : ℝ) < (2 : ℝ) ^ (-(e : ℤ)) := by
  have h1 := secp256k1_hnp_symWindow_ratio_lt d (2 ^ k) hd α
  have hw : ((2 * 2 ^ k + 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_pow_add_one_le k
  have h2 : (2 : ℝ) * (2 : ℝ) ^ 256 * ((2 * 2 ^ k + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (256 * d) ≤
      (2 : ℝ) * (2 : ℝ) ^ 256 * ((2 * 2 ^ (k + 1) : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (256 * d) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hw d) (by positivity))
      (by positivity)
  have h3 : (2 : ℝ) * (2 : ℝ) ^ 256 * ((2 * 2 ^ (k + 1) : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (256 * d) =
      (2 : ℝ) ^ (-(e : ℤ)) :=
    two_pow_ratio_eq (k + 1) d e (by omega)
  exact (h1.trans_le h2).trans_eq h3

private theorem card_lt_of_ratio_lt_two_neg {α : Type*} [Fintype α] [Nonempty α]
    (S : Finset α) (e : ℕ) (he : 0 < e)
    (hr : (S.card : ℝ) / (Fintype.card α : ℝ) < (2 : ℝ) ^ (-(e : ℤ))) :
    S.card < Fintype.card α := by
  have htot_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have h2neg : (2 : ℝ) ^ (-(e : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) he.ne')
  have hlt1 : (S.card : ℝ) / (Fintype.card α : ℝ) < 1 := hr.trans h2neg
  have hltR : (S.card : ℝ) < (Fintype.card α : ℝ) := (div_lt_one htot_pos).mp hlt1
  exact_mod_cast hltR

/-- **Explicit Non-Vacuity Witness for `Secp256k1.n` LLL-CVP Separation (`B = 2^128, d = 3`):**
For `R = 2^135`, strictly less than `2^(-100)` of multiplier triples `t : Fin 3 → ZMod Secp256k1.n`
fall in `hnpCollisionTuples 3 Secp256k1.n (symWindow Secp256k1.n (2^135)) 0`; consequently, there
exist canonical integer multiplier triples `t : Fin 3 → ℤ` satisfying BOTH:
1. the `(3 + 1)`-dimensional `secp256k1_hnp_lll_babai_exact` mod-`n` separation threshold
   `(1 + 2^((3 + 1)/2)) * √(3 + 1) * 2^128 < ‖v‖`, AND
2. the `3`-dimensional `hnpMod_lll_babai_exact` full-`λ₁` separation threshold
   `(1 + 2^(3/2)) * √3 * 2^128 < ‖v‖`. -/
theorem secp256k1_hnp_nonvacuous_lll_separation :
    ((hnpCollisionTuples 3 Secp256k1.n (symWindow Secp256k1.n (2 ^ 135)) 0).card : ℝ) /
      (Fintype.card (Fin 3 → ZMod Secp256k1.n) : ℝ) < (2 : ℝ) ^ (-100 : ℤ) ∧
    ∃ t : Fin 3 → ℤ,
      (∀ i, 0 ≤ t i ∧ t i < (Secp256k1.n : ℤ)) ∧
      (∀ v ∈ secp256k1_hnpLattice t ((2 : ℝ) ^ 128) (pow_pos (by norm_num : (0 : ℝ) < 2) 128),
        ((hnpAlphaCoeff Secp256k1.n ((2 : ℝ) ^ 128) v : ℤ) : ZMod Secp256k1.n) ≠ 0 →
        (1 + (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (3 + 1 : ℝ) * (2 : ℝ) ^ 128) < ‖v‖) ∧
      (∀ v ∈ hnpModLattice Secp256k1.n t, v ≠ 0 →
        (1 + (2 : ℝ) ^ ((3 : ℝ) / 2)) * (Real.sqrt (3 : ℝ) * (2 : ℝ) ^ 128) < ‖v‖) := by
  have hB : (0 : ℝ) < (2 : ℝ) ^ 128 := pow_pos (by norm_num) 128
  have hratio :
      ((hnpCollisionTuples 3 Secp256k1.n (symWindow Secp256k1.n (2 ^ 135)) 0).card : ℝ) /
        (Fintype.card (Fin 3 → ZMod Secp256k1.n) : ℝ) < (2 : ℝ) ^ (-100 : ℤ) :=
    secp256k1_hnp_symWindow_pow_ratio_lt 3 135 100 (by norm_num) (by norm_num) 0
  refine ⟨hratio, ?_⟩
  have hlt_card :
      (hnpCollisionTuples 3 Secp256k1.n (symWindow Secp256k1.n (2 ^ 135)) 0).card <
        Fintype.card (Fin 3 → ZMod Secp256k1.n) :=
    card_lt_of_ratio_lt_two_neg _ 100 (by norm_num) hratio
  have hRn : 2 ^ 135 < Secp256k1.n :=
    (Nat.pow_lt_pow_right (by norm_num) (by norm_num : 135 < 255)).trans_le
      Secp256k1.n_bit_bounds.1
  obtain ⟨t, ht_bounds, ht_hnp, ht_mod⟩ :=
    hnp_exists_good_multipliers 3 Secp256k1.n (2 ^ 135) ((2 : ℝ) ^ 128) hB hRn hlt_card
  have hthresh4 :
      (1 + (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (3 + 1 : ℝ) * (2 : ℝ) ^ 128) <
        ((2 ^ 135 : ℕ) : ℝ) + 1 := by
    have h2 : (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2) = 4 := by norm_num
    have hs : Real.sqrt (3 + 1 : ℝ) = 2 := by
      rw [show (3 + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2, hs]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ 135 = 128 * (2 : ℝ) ^ 128 from two_pow_add_seven 128]
    set P : ℝ := (2 : ℝ) ^ 128
    have hP : 0 < P := hB
    linarith
  have hthresh3 :
      (1 + (2 : ℝ) ^ ((3 : ℝ) / 2)) * (Real.sqrt (3 : ℝ) * (2 : ℝ) ^ 128) <
        ((2 ^ 135 : ℕ) : ℝ) + 1 := by
    have hpow_le : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hsqrt_le : Real.sqrt (3 : ℝ) ≤ Real.sqrt (3 + 1 : ℝ) :=
      Real.sqrt_le_sqrt (by norm_num)
    have hmul_le :
        (1 + (2 : ℝ) ^ ((3 : ℝ) / 2)) * (Real.sqrt (3 : ℝ) * (2 : ℝ) ^ 128) ≤
          (1 + (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (3 + 1 : ℝ) * (2 : ℝ) ^ 128) := by
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hsqrt_le hB.le)
        (mul_nonneg (Real.sqrt_nonneg _) hB.le) (by positivity)
    exact hmul_le.trans_lt hthresh4
  exact ⟨t, ht_bounds,
    fun v hv hne => hthresh4.trans_le (ht_hnp v hv hne),
    fun v hv hne => hthresh3.trans_le (ht_mod v hv hne)⟩

end CountingAndSecp256k1

end RhoFloor.SecpHNPLattice
