module

public import RhoFloor.Secp256k1
public import RhoFloor.Secp384k1CurveFloor
public import RhoFloor.DualLimbBridgeFloor
public import RhoFloor.WalshDivisibilityMCFloor
public import RhoFloor.SingleKeyForsterTC0Floor
public import RhoFloor.ExpanderSpectralFloor

/-!
# Wave 25A — `×λ` GLV Cross-Room Collusion, Hexagonal `A_2` Eisenstein Lattice Geometry, Discrete Expander Mixing vs. Smart `n = p` Collapse, and Rosenbaum's Walsh 2-Adic Parity Ceiling

This module promotes **Sketch 16** (`sketches/16-linux-spectral-glv-microscope.md`,
`sketches/linux-microscope-results.md`) and attacks **Smuggler #1's remaining 5-bit middle waist
(`k ∈ {126..130}`)** across four sections plus a unified capstone:

1. **Section 1 — Exact 2D Hexagonal `A_2` Eisenstein Lattice Geometry of `×λ` GLV & `k = 128`
   Cross-Room Non-Collapse on REAL 256-Bit Bitcoin `secp256k1` (and All Five `secp384k1` Curves):**
   * Formalizes the 2D GLV lattice `L_β = {(u, v) ∈ ℤ² : p ∣ (u · β - v)}`, the hexagonal
     Eisenstein quadratic form `eisensteinNorm u v := u² + u v + v²`, exact Cramer basis spanning
     (`glvLattice_basis_span`), and Gauss-reduced Minkowski shortest-vector lower bounds
     (`glvLattice_min_euclidNormSq_of_gauss_reduced`).
   * Kernel-certifies the exact Gauss-reduced hexagonal `A_2` Eisenstein basis `(v₁, v₂)` of
     Bitcoin's `secp256k1` (`det = p`, `eisensteinNorm = p`, exact `60°/120°` Eisenstein angle,
     shortest Euclidean squared norm `‖v₁‖² > 2^{255}`, `> 0.8309 · 2^{256}`) and all five 384-bit
     `secp384k1` candidates (`‖v₁‖² > 2^{383}`).
   * Proves the general elementary 2D lattice box-counting lemma (`lattice_points_in_box_le`) and
     deduces exact `≤ 4` cross-room non-collapse for BOTH `MSB` (`x / 2^128`) AND `LSB`
     (`x % 2^128`) `k = 128` room pairs on Bitcoin `secp256k1` (`secp256k1_glv_msb128_roomPair_card_le`,
     `secp256k1_glv_lsb128_roomPair_card_le`), full 5-bit waist non-collapse across
     `k ∈ {126..130}` (`secp256k1_glv_waist_roomPair_card_le`), global `Ω(S)` room-scattering
     (`secp256k1_glv_scatters_every_k128_room`), and exact `≤ 4` `k = 192` `MSB`/`LSB` room-pair
     non-collapse across all five 384-bit `secp384k1` candidates
     (`all_five_secp384k1_glv_roomPair_card_le`).

2. **Section 2 — `×λ` GLV-Coherent Cross-Room Algebraic Floor AT `k = 128` AND `B = 2^{256}` &
   Exact Wrap-Slip Separation vs. Anomalous `j = 0` (`n = p`):**
   * Defines `GLVCoherentStripCircuit p B T` and `GLVCoherentExprCircuit p B T` (arbitrary `B`
     rooms, e.g. `B = 2^{128}` or `B = 2^{256}`, grouped into `T` algebraic classes) and proves
     `secp256k1_glv_orbit_class_deg_floor`: unconditional `2^{252} < T^2 · D` for all
     `T ≤ 2^{125}` (even at `B = 2^{256}` rooms!), linear `2^{252} < T · D` under shift-coherence
     (`T = 1 → 2^{252} < D`, `T = 2^{60} → 2^{192} < D`), component collapse `T = 1 → 2^{252} < D`
     on connected GLV-closed room graphs, and `M ≤ 4 · rooms` orbit-absorption amplification.
   * Proves `glv_wrap_slip_vs_anomalous_n_eq_p`: on the genuine anomalous `j = 0` curve
     `y² = x³ + 5` over `𝔽_7` (`#E(𝔽_7) = 7 = p`, `β = 2`, `λ = 4`), there is **ZERO** `p`-vs-`n`
     wrap slip (`(4 * m % 7 : ZMod 7) = 4 * (m : ZMod 7)` identically) and a `T = 1, deg = 1,
     depth = 1` `GLVCoherentExprCircuit` solves exact ECDLP on the additive coordinate; on Bitcoin
     `secp256k1` (`n ≠ p`), exact wrap-slip `-(q(m) : ZMod p) * (n : ZMod p)` breaks `c = λ` on
     ALL `n - 4` points `m ∈ [4, n - 1]`, bounds every wrap-slip fiber to `≤ 4` scalars (forcing
     `> 2^{253}` distinct wrap-slip constants), and forbids ANY `c : ZMod p` from holding on even
     two consecutive points `{m, m + 1}` with `4 ≤ m`!

3. **Section 3 — Discrete Expander Mixing Lemma, Smart `n = p` Spectral Collapse (`μ₂ → 1`), &
   Kernel-Certified `p = 349, n = 313, R = 16` `GLV ∪ +1G` vs. Smart Spectral Gap Separation:**
   * Proves both the regular-matrix `expander_mixing_lemma_of_opNorm` and general weighted
     `weighted_expander_mixing_lemma`, plus the exact Cholesky + symmetric diagonal dominance
     spectral certificate theorems (`centered_opNorm_le_of_cholesky_diagDom` and
     `weighted_spectral_bound_of_cholesky_diagDom`) via `SingleKeyForsterTC0Floor.symmetric_diagDom_quadForm_nonneg`.
   * Proves Smart's anomalous `n = p` non-expansion theorem (`smart_anomalous_shift_rayleigh_ge`):
     the mean-zero cosine wave `cos(2π r / R)` is an EXACT eigenvector of the symmetrized shift
     operator `smartShiftMat R 1` with eigenvalue `cos(2π / R) ≥ 1 - 2π² / R²` (`> 9/10` at
     `R = 16`, `> 99/100` at `R = 256`).
   * Kernel-verifies ALL `312` nonzero Mathlib curve points of `y² = x³ + 7` over `𝔽_{349}`
     (prime order `n = 313 ≠ 349`, `β = 226`, `λ = 98`, `G = (2, 240)`), builds the exact
     `R = 16` `LSB` `GLV ∪ +1G` room-transition matrix directly from those verified curve points,
     and certifies via exact integer Cholesky (`K = 4`) that **`μ₂ ≤ 1/4`** (`≤ 1/2`, spectral gap
     `≥ 3/4`) while Smart `n = p` on the same `R = 16` rooms has **`μ₂ > 9/10`** (gap `< 1/10`)
     (`glv_plusG_vs_smart_spectral_gap_separation`).

4. **Section 4 — Sketch 16's Exact 3-Line Rosenbaum Walsh 2-Adic Parity Ceiling:**
   * Proves `two_dvd_boolWalshCoeff`, `four_dvd_boolWalshCoeff_of_even_popcount`, the exact
     characterization `f2Degree_lt_iff_four_dvd_all_walsh`, and the headline ceiling
     `rosenbaum_walsh_cannot_beat_anfDeg_of_high_deg`: whenever `n ≥ 2` and `n - 1 ≤ f2Degree f`,
     Rosenbaum's Walsh 2-adic bound `n + 1 - r` (from `(2 : ℤ)^r ∤ boolWalshCoeff n f a`) is
     provably `≤ f2Degree f - 1`, certifying Sketch 16's `0 / 277` `Low16..Low24` barrier!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.GLVCrossRoomExpanderFloor

open scoped BigOperators Matrix Polynomial
open RhoFloor.Secp256k1
open RhoFloor.Primality
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.AlgebraicBooleanBridgeFloor
open RhoFloor.StructuredScissorBridgeFloor
open RhoFloor.LSBStripAlgebraBridgeFloor
open RhoFloor.DualLimbBridgeFloor
open RhoFloor.SingleKeyForsterTC0Floor
open RhoFloor.WalshDivisibilityMCFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.FullBasisGateElimFloor

/-! ## Section 1: Exact 2D Hexagonal `A_2` Eisenstein Lattice Geometry of `×λ` GLV & `k = 128` Cross-Room Non-Collapse -/

section Section1EisensteinLattice

/-! ### 1A. General 2D GLV Lattice, Hexagonal Eisenstein Norm, & Gauss-Reduced Minkowski Floor -/

/-- Membership in the 2D GLV lattice `L_β = {(u, v) ∈ ℤ² : u · β ≡ v (mod p)}`. -/
def InGLVLattice (p beta : ℕ) (u v : ℤ) : Prop :=
  (p : ℤ) ∣ (u * (beta : ℤ) - v)

/-- Hexagonal `A_2` Eisenstein quadratic norm `Q(u, v) = u² + u v + v²`. -/
def eisensteinNorm (u v : ℤ) : ℤ :=
  u ^ 2 + u * v + v ^ 2

/-- Standard squared Euclidean norm `u² + v²`. -/
def euclidNormSq (u v : ℤ) : ℤ :=
  u ^ 2 + v ^ 2

/-- Hexagonal `A_2` Eisenstein bilinear pairing `2 u₁ u₂ + u₁ v₂ + v₁ u₂ + 2 v₁ v₂`. -/
def eisensteinInner (u₁ v₁ u₂ v₂ : ℤ) : ℤ :=
  2 * u₁ * u₂ + u₁ * v₂ + v₁ * u₂ + 2 * v₁ * v₂

theorem inGLVLattice_sub {p beta : ℕ} {u₁ v₁ u₂ v₂ : ℤ}
    (h₁ : InGLVLattice p beta u₁ v₁) (h₂ : InGLVLattice p beta u₂ v₂) :
    InGLVLattice p beta (u₁ - u₂) (v₁ - v₂) := by
  unfold InGLVLattice at *
  have h : (u₁ - u₂) * (beta : ℤ) - (v₁ - v₂) =
      (u₁ * (beta : ℤ) - v₁) - (u₂ * (beta : ℤ) - v₂) := by ring
  rw [h]
  exact dvd_sub h₁ h₂

theorem eisensteinNorm_pos_of_ne_zero {u v : ℤ} (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < eisensteinNorm u v := by
  unfold eisensteinNorm
  have hid : 4 * (u ^ 2 + u * v + v ^ 2) = (2 * u + v) ^ 2 + 3 * v ^ 2 := by ring
  rcases hne with hu | hv
  · by_cases hv0 : v = 0
    · subst hv0; nlinarith [sq_pos_of_ne_zero hu]
    · nlinarith [sq_nonneg (2 * u + v), sq_pos_of_ne_zero hv0]
  · nlinarith [sq_nonneg (2 * u + v), sq_pos_of_ne_zero hv]

theorem two_mul_eisensteinNorm_le_three_mul_euclidNormSq (u v : ℤ) :
    2 * eisensteinNorm u v ≤ 3 * euclidNormSq u v := by
  unfold eisensteinNorm euclidNormSq
  nlinarith [sq_nonneg (u - v)]

/-- Whenever `p ∣ β² + β + 1`, every vector `(u, v) ∈ L_β` has Eisenstein norm divisible by `p`. -/
theorem dvd_eisensteinNorm_of_mem_glvLattice {p beta : ℕ}
    (hbeta : (p : ℤ) ∣ ((beta : ℤ) ^ 2 + (beta : ℤ) + 1))
    {u v : ℤ} (hmem : InGLVLattice p beta u v) :
    (p : ℤ) ∣ eisensteinNorm u v := by
  rcases hmem with ⟨k, hk⟩
  rcases hbeta with ⟨m, hm⟩
  have hv : v = u * (beta : ℤ) - (p : ℤ) * k := by linarith
  unfold eisensteinNorm
  rw [hv]
  refine ⟨u ^ 2 * m - (2 * u * (beta : ℤ) + u) * k + (p : ℤ) * k ^ 2, ?_⟩
  linear_combination u ^ 2 * hm

/-- Universal Eisenstein norm lower bound: every nonzero `(u, v) ∈ L_β` satisfies
`p ≤ u² + u v + v²` and `2 p ≤ 3 (u² + v²)`. -/
theorem glvLattice_eisensteinNorm_ge {p beta : ℕ}
    (hbeta : (p : ℤ) ∣ ((beta : ℤ) ^ 2 + (beta : ℤ) + 1))
    {u v : ℤ} (hmem : InGLVLattice p beta u v) (hne : u ≠ 0 ∨ v ≠ 0) :
    (p : ℤ) ≤ eisensteinNorm u v ∧ 2 * (p : ℤ) ≤ 3 * euclidNormSq u v := by
  have hpos : 0 < eisensteinNorm u v := eisensteinNorm_pos_of_ne_zero hne
  have hdvd : (p : ℤ) ∣ eisensteinNorm u v := dvd_eisensteinNorm_of_mem_glvLattice hbeta hmem
  have hle : (p : ℤ) ≤ eisensteinNorm u v := Int.le_of_dvd hpos hdvd
  exact ⟨hle, le_trans (by linarith) (two_mul_eisensteinNorm_le_three_mul_euclidNormSq u v)⟩

/-- **Exact Cramer Spanning Theorem for 2D GLV Lattices (`glvLattice_basis_span`):**
Any two vectors `(a₁, b₁), (a₂, b₂) ∈ L_β` of determinant `a₁ b₂ - b₁ a₂ = p` (`p > 0`)
generate **ALL** of `L_β` over `ℤ`! -/
theorem glvLattice_basis_span {p beta : ℕ} (hp : 0 < p) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : InGLVLattice p beta a₁ b₁) (h₂ : InGLVLattice p beta a₂ b₂)
    (hdet : a₁ * b₂ - b₁ * a₂ = (p : ℤ))
    {u v : ℤ} (hmem : InGLVLattice p beta u v) :
    ∃ c₁ c₂ : ℤ, u = c₁ * a₁ + c₂ * a₂ ∧ v = c₁ * b₁ + c₂ * b₂ := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  rcases hmem with ⟨k, hk⟩
  have hnum1 : (p : ℤ) ∣ (u * b₂ - v * a₂) := by
    refine ⟨a₂ * k - u * k₂, ?_⟩
    linear_combination a₂ * hk - u * hk₂
  have hnum2 : (p : ℤ) ∣ (a₁ * v - b₁ * u) := by
    refine ⟨u * k₁ - a₁ * k, ?_⟩
    linear_combination u * hk₁ - a₁ * hk
  rcases hnum1 with ⟨c₁, hc₁⟩
  rcases hnum2 with ⟨c₂, hc₂⟩
  refine ⟨c₁, c₂, ?_, ?_⟩
  · have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hp)
    apply mul_left_cancel₀ hpz
    linear_combination -u * hdet + a₁ * hc₁ + a₂ * hc₂
  · have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hp)
    apply mul_left_cancel₀ hpz
    linear_combination -v * hdet + b₁ * hc₁ + b₂ * hc₂

/-- Positive-definite integer quadratic lower bound: `c₁² - |c₁||c₂| + c₂² ≥ 1` for every
nonzero integer pair `(c₁, c₂) ≠ (0, 0)`. -/
private theorem int_hex_quad_ge_one {c₁ c₂ : ℤ} (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    1 ≤ c₁ ^ 2 - |c₁| * |c₂| + c₂ ^ 2 := by
  have h1 : c₁ ^ 2 = |c₁| ^ 2 := (sq_abs c₁).symm
  have h2 : c₂ ^ 2 = |c₂| ^ 2 := (sq_abs c₂).symm
  rw [h1, h2]
  set x := |c₁|
  set y := |c₂|
  have hx : 0 ≤ x := abs_nonneg c₁
  have hy : 0 ≤ y := abs_nonneg c₂
  have hpos : 1 ≤ x ∨ 1 ≤ y := by
    rcases hne with h | h
    · left; have : 0 < |c₁| := abs_pos.mpr h; omega
    · right; have : 0 < |c₂| := abs_pos.mpr h; omega
  have h2q : 2 * (x ^ 2 - x * y + y ^ 2) = (x - y) ^ 2 + x ^ 2 + y ^ 2 := by ring
  rcases hpos with hx1 | hy1
  · nlinarith [sq_nonneg (x - y), sq_nonneg y]
  · nlinarith [sq_nonneg (x - y), sq_nonneg x]

/-- **Exact Gauss-Reduced Minkowski Shortest-Vector Theorem (`glvLattice_min_euclidNormSq_of_gauss_reduced`):**
For ANY Gauss-reduced basis `(a₁, b₁), (a₂, b₂) ∈ L_β` with `det = p`, `‖v₁‖² ≤ ‖v₂‖²`, and
`2 |v₁ · v₂| ≤ ‖v₁‖²`, EVERY nonzero `(u, v) ∈ L_β` satisfies **`a₁² + b₁² ≤ u² + v²`**! -/
theorem glvLattice_min_euclidNormSq_of_gauss_reduced {p beta : ℕ} (hp : 0 < p)
    {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : InGLVLattice p beta a₁ b₁) (h₂ : InGLVLattice p beta a₂ b₂)
    (hdet : a₁ * b₂ - b₁ * a₂ = (p : ℤ))
    (hle : euclidNormSq a₁ b₁ ≤ euclidNormSq a₂ b₂)
    (hgauss : 2 * |a₁ * a₂ + b₁ * b₂| ≤ euclidNormSq a₁ b₁)
    {u v : ℤ} (hmem : InGLVLattice p beta u v) (hne : u ≠ 0 ∨ v ≠ 0) :
    euclidNormSq a₁ b₁ ≤ euclidNormSq u v := by
  obtain ⟨c₁, c₂, rfl, rfl⟩ := glvLattice_basis_span hp h₁ h₂ hdet hmem
  have hcne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra h0
    push Not at h0
    rcases h0 with ⟨rfl, rfl⟩
    simp at hne
  have hexp : euclidNormSq (c₁ * a₁ + c₂ * a₂) (c₁ * b₁ + c₂ * b₂) =
      c₁ ^ 2 * euclidNormSq a₁ b₁ + 2 * c₁ * c₂ * (a₁ * a₂ + b₁ * b₂) +
      c₂ ^ 2 * euclidNormSq a₂ b₂ := by
    unfold euclidNormSq; ring
  have hcross : -(|c₁| * |c₂| * euclidNormSq a₁ b₁) ≤ 2 * c₁ * c₂ * (a₁ * a₂ + b₁ * b₂) := by
    have habs : -(2 * |c₁| * |c₂| * |a₁ * a₂ + b₁ * b₂|) ≤ 2 * c₁ * c₂ * (a₁ * a₂ + b₁ * b₂) := by
      have h := neg_abs_le (2 * c₁ * c₂ * (a₁ * a₂ + b₁ * b₂))
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at h
      linarith
    have hmul : |c₁| * |c₂| * (2 * |a₁ * a₂ + b₁ * b₂|) ≤ |c₁| * |c₂| * euclidNormSq a₁ b₁ :=
      mul_le_mul_of_nonneg_left hgauss (mul_nonneg (abs_nonneg c₁) (abs_nonneg c₂))
    linarith
  have hc2 : c₂ ^ 2 * euclidNormSq a₁ b₁ ≤ c₂ ^ 2 * euclidNormSq a₂ b₂ :=
    mul_le_mul_of_nonneg_left hle (sq_nonneg c₂)
  have hquad : 1 ≤ c₁ ^ 2 - |c₁| * |c₂| + c₂ ^ 2 := int_hex_quad_ge_one hcne
  have hn1_nn : 0 ≤ euclidNormSq a₁ b₁ := by unfold euclidNormSq; positivity
  have hlow : euclidNormSq a₁ b₁ ≤ (c₁ ^ 2 - |c₁| * |c₂| + c₂ ^ 2) * euclidNormSq a₁ b₁ := by
    nlinarith
  rw [hexp]
  linarith

/-- **General 2D Lattice Box-Counting Lemma (`lattice_points_in_box_le`):**
Given ANY 2D integer lattice predicate `L` closed under subtraction whose every nonzero vector
satisfies `M ≤ u² + v²`, and ANY axis-aligned square box `[x₀, x₀ + d · s) × [y₀, y₀ + d · s)`
with sub-box side `s ≥ 1` obeying `2 * s² ≤ M`, at most **`d ^ 2`** lattice points lie in the box! -/
theorem lattice_points_in_box_le
    (L : ℤ → ℤ → Prop)
    (hsub : ∀ u₁ v₁ u₂ v₂ : ℤ, L u₁ v₁ → L u₂ v₂ → L (u₁ - u₂) (v₁ - v₂))
    (M : ℤ)
    (hmin : ∀ u v : ℤ, L u v → (u ≠ 0 ∨ v ≠ 0) → M ≤ u ^ 2 + v ^ 2)
    (x₀ y₀ : ℤ) (d s : ℕ) (hs : 1 ≤ s) (hM : 2 * (s : ℤ) ^ 2 ≤ M)
    (S : Finset (ℤ × ℤ))
    (hSL : ∀ p ∈ S, L p.1 p.2)
    (hSbox : ∀ p ∈ S,
      x₀ ≤ p.1 ∧ p.1 < x₀ + (d : ℤ) * (s : ℤ) ∧
      y₀ ≤ p.2 ∧ p.2 < y₀ + (d : ℤ) * (s : ℤ)) :
    S.card ≤ d ^ 2 := by
  have hs_pos : (0 : ℤ) < (s : ℤ) := by omega
  let cell : ℤ × ℤ → ℕ × ℕ := fun p =>
    (((p.1 - x₀) / (s : ℤ)).toNat, ((p.2 - y₀) / (s : ℤ)).toNat)
  have hmaps : Set.MapsTo cell (S : Set (ℤ × ℤ))
      ((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp
    have hb := hSbox p hp
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, cell]
    have hq1_nn : 0 ≤ (p.1 - x₀) / (s : ℤ) := Int.ediv_nonneg (by omega) hs_pos.le
    have hq1_lt : (p.1 - x₀) / (s : ℤ) < (d : ℤ) :=
      (Int.ediv_lt_iff_lt_mul hs_pos).mpr (by linarith)
    have hq2_nn : 0 ≤ (p.2 - y₀) / (s : ℤ) := Int.ediv_nonneg (by omega) hs_pos.le
    have hq2_lt : (p.2 - y₀) / (s : ℤ) < (d : ℤ) :=
      (Int.ediv_lt_iff_lt_mul hs_pos).mpr (by linarith)
    exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn cell (S : Set (ℤ × ℤ)) := by
    intro p₁ hp₁ p₂ hp₂ hcell
    have hb₁ := hSbox p₁ hp₁
    have hb₂ := hSbox p₂ hp₂
    have hq1_nn₁ : 0 ≤ (p₁.1 - x₀) / (s : ℤ) := Int.ediv_nonneg (by omega) hs_pos.le
    have hq1_nn₂ : 0 ≤ (p₂.1 - x₀) / (s : ℤ) := Int.ediv_nonneg (by omega) hs_pos.le
    have hq2_nn₁ : 0 ≤ (p₁.2 - y₀) / (s : ℤ) := Int.ediv_nonneg (by omega) hs_pos.le
    have hq2_nn₂ : 0 ≤ (p₂.2 - y₀) / (s : ℤ) := Int.ediv_nonneg (by omega) hs_pos.le
    have hfst : (p₁.1 - x₀) / (s : ℤ) = (p₂.1 - x₀) / (s : ℤ) := by
      have hc := congrArg Prod.fst hcell
      dsimp only [cell] at hc
      omega
    have hsnd : (p₁.2 - y₀) / (s : ℤ) = (p₂.2 - y₀) / (s : ℤ) := by
      have hc := congrArg Prod.snd hcell
      dsimp only [cell] at hc
      omega
    have hdu : |p₁.1 - p₂.1| < (s : ℤ) := by
      have h1 := Int.emod_add_mul_ediv (p₁.1 - x₀) (s : ℤ)
      have h2 := Int.emod_add_mul_ediv (p₂.1 - x₀) (s : ℤ)
      have hm1a : 0 ≤ (p₁.1 - x₀) % (s : ℤ) := Int.emod_nonneg _ hs_pos.ne'
      have hm1b : (p₁.1 - x₀) % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos _ hs_pos
      have hm2a : 0 ≤ (p₂.1 - x₀) % (s : ℤ) := Int.emod_nonneg _ hs_pos.ne'
      have hm2b : (p₂.1 - x₀) % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos _ hs_pos
      have hdiff : p₁.1 - p₂.1 = (p₁.1 - x₀) % (s : ℤ) - (p₂.1 - x₀) % (s : ℤ) := by
        rw [hfst] at h1; linarith
      rw [hdiff, abs_lt]
      omega
    have hdv : |p₁.2 - p₂.2| < (s : ℤ) := by
      have h1 := Int.emod_add_mul_ediv (p₁.2 - y₀) (s : ℤ)
      have h2 := Int.emod_add_mul_ediv (p₂.2 - y₀) (s : ℤ)
      have hm1a : 0 ≤ (p₁.2 - y₀) % (s : ℤ) := Int.emod_nonneg _ hs_pos.ne'
      have hm1b : (p₁.2 - y₀) % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos _ hs_pos
      have hm2a : 0 ≤ (p₂.2 - y₀) % (s : ℤ) := Int.emod_nonneg _ hs_pos.ne'
      have hm2b : (p₂.2 - y₀) % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos _ hs_pos
      have hdiff : p₁.2 - p₂.2 = (p₁.2 - y₀) % (s : ℤ) - (p₂.2 - y₀) % (s : ℤ) := by
        rw [hsnd] at h1; linarith
      rw [hdiff, abs_lt]
      omega
    have hsq_lt : (p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2 < 2 * (s : ℤ) ^ 2 := by
      have hu2 : (p₁.1 - p₂.1) ^ 2 < (s : ℤ) ^ 2 := by
        rw [← sq_abs (p₁.1 - p₂.1)]
        nlinarith [abs_nonneg (p₁.1 - p₂.1)]
      have hv2 : (p₁.2 - p₂.2) ^ 2 < (s : ℤ) ^ 2 := by
        rw [← sq_abs (p₁.2 - p₂.2)]
        nlinarith [abs_nonneg (p₁.2 - p₂.2)]
      linarith
    by_contra hne
    have hdiff_ne : p₁.1 - p₂.1 ≠ 0 ∨ p₁.2 - p₂.2 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne (Prod.ext (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2))
    have hLdiff : L (p₁.1 - p₂.1) (p₁.2 - p₂.2) :=
      hsub p₁.1 p₁.2 p₂.1 p₂.2 (hSL p₁ hp₁) (hSL p₂ hp₂)
    have hge := hmin (p₁.1 - p₂.1) (p₁.2 - p₂.2) hLdiff hdiff_ne
    linarith
  have hcard := Finset.card_le_card_of_injOn cell hmaps hinj
  simpa [Finset.card_product, Finset.card_range, sq] using hcard

/-- **Universal `MSB` Room-Pair Non-Collapse from Shortest-Vector Floor (`glv_msb_roomPair_card_le`):**
If every nonzero vector in `L_β` has `M ≤ u² + v²` and `2 * s² ≤ M` with `2^k ≤ d * s`, then EVERY
`MSB` `k`-bit room pair `(x / 2^k = r₁, (x * β % p) / 2^k = r₂)` holds **at most `d ^ 2`** values
of `x ∈ [0, p)`. -/
theorem glv_msb_roomPair_card_le {p beta k d s : ℕ} {M : ℤ}
    (hmin : ∀ u v : ℤ, InGLVLattice p beta u v → (u ≠ 0 ∨ v ≠ 0) → M ≤ euclidNormSq u v)
    (hs : 1 ≤ s) (hM : 2 * (s : ℤ) ^ 2 ≤ M) (hW : 2 ^ k ≤ d * s)
    (r₁ r₂ : ℕ) :
    ((Finset.range p).filter fun x =>
      x / 2 ^ k = r₁ ∧ (x * beta % p) / 2 ^ k = r₂).card ≤ d ^ 2 := by
  let A := (Finset.range p).filter fun x => x / 2 ^ k = r₁ ∧ (x * beta % p) / 2 ^ k = r₂
  let emb : ℕ → ℤ × ℤ := fun x => ((x : ℤ), ((x * beta % p : ℕ) : ℤ))
  have hinj : Set.InjOn emb (A : Set ℕ) := fun x₁ _ x₂ _ h => by
    have h1 : (x₁ : ℤ) = (x₂ : ℤ) := congrArg Prod.fst h
    exact_mod_cast h1
  rw [← Finset.card_image_of_injOn hinj]
  apply lattice_points_in_box_le (InGLVLattice p beta)
    (fun _ _ _ _ h₁ h₂ => inGLVLattice_sub h₁ h₂) M hmin
    ((r₁ * 2 ^ k : ℕ) : ℤ) ((r₂ * 2 ^ k : ℕ) : ℤ) d s hs hM
  · intro q hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    unfold InGLVLattice emb
    refine ⟨((x * beta / p : ℕ) : ℤ), ?_⟩
    have hdiv : p * (x * beta / p) + x * beta % p = x * beta := Nat.div_add_mod (x * beta) p
    have hdivZ : (p : ℤ) * ((x * beta / p : ℕ) : ℤ) + ((x * beta % p : ℕ) : ℤ) =
        (x : ℤ) * (beta : ℤ) := by exact_mod_cast hdiv
    linarith
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rcases (Finset.mem_filter.mp hx).2 with ⟨hr₁, hr₂⟩
    have hpow_pos : 0 < 2 ^ k := by positivity
    have hx_lo : r₁ * 2 ^ k ≤ x := by
      have := Nat.div_mul_le_self x (2 ^ k); rw [hr₁] at this; exact this
    have hx_hi : x < r₁ * 2 ^ k + 2 ^ k := by
      have hdm := Nat.div_add_mod x (2 ^ k)
      have hml := Nat.mod_lt x hpow_pos
      rw [hr₁, mul_comm (2 ^ k) r₁] at hdm; omega
    have hy_lo : r₂ * 2 ^ k ≤ x * beta % p := by
      have := Nat.div_mul_le_self (x * beta % p) (2 ^ k); rw [hr₂] at this; exact this
    have hy_hi : x * beta % p < r₂ * 2 ^ k + 2 ^ k := by
      have hdm := Nat.div_add_mod (x * beta % p) (2 ^ k)
      have hml := Nat.mod_lt (x * beta % p) hpow_pos
      rw [hr₂, mul_comm (2 ^ k) r₂] at hdm; omega
    have hWz : ((2 ^ k : ℕ) : ℤ) ≤ (d : ℤ) * (s : ℤ) := by exact_mod_cast hW
    dsimp only [emb]
    refine ⟨by exact_mod_cast hx_lo, ?_, by exact_mod_cast hy_lo, ?_⟩
    · have : (x : ℤ) < ((r₁ * 2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hx_hi
      linarith
    · have : ((x * beta % p : ℕ) : ℤ) < ((r₂ * 2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) := by
        exact_mod_cast hy_hi
      linarith

/-- **Universal `LSB` Room-Pair Non-Collapse from Shortest-Vector Floor (`glv_lsb_roomPair_card_le`):**
Because `p` is odd (`gcd(p, 2^k) = 1`), any two points `x, x' ∈ [0, p)` sharing an `LSB` `k`-bit
room pair `(x % 2^k = r₁, (x * β % p) % 2^k = r₂)` have quotient difference `(Δq₁, Δq₂)` lying
in the **EXACT SAME GLV LATTICE `L_β`**! Hence whenever `p ≤ d * s * 2^k` and `2 * s² ≤ M`, EVERY
`LSB` `k`-bit room pair holds **at most `d ^ 2`** values of `x ∈ [0, p)`. -/
theorem glv_lsb_roomPair_card_le {p beta k d s : ℕ} {M : ℤ}
    (hp_odd : p % 2 = 1)
    (hmin : ∀ u v : ℤ, InGLVLattice p beta u v → (u ≠ 0 ∨ v ≠ 0) → M ≤ euclidNormSq u v)
    (hs : 1 ≤ s) (hM : 2 * (s : ℤ) ^ 2 ≤ M) (hpW : p ≤ d * s * 2 ^ k)
    (r₁ r₂ : ℕ) :
    ((Finset.range p).filter fun x =>
      x % 2 ^ k = r₁ ∧ (x * beta % p) % 2 ^ k = r₂).card ≤ d ^ 2 := by
  set A := (Finset.range p).filter fun x => x % 2 ^ k = r₁ ∧ (x * beta % p) % 2 ^ k = r₂
  by_cases hA_empty : A = ∅
  · rw [hA_empty, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨x₀, hx₀A⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
  have hcop : Nat.Coprime p (2 ^ k) := by
    have h2p : Nat.Coprime p 2 := by
      rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hp_odd
    exact h2p.pow_right k
  have hcopZ : IsCoprime (p : ℤ) ((2 ^ k : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  let q₁ : ℕ → ℤ := fun x => ((x / 2 ^ k : ℕ) : ℤ)
  let q₂ : ℕ → ℤ := fun x => (((x * beta % p) / 2 ^ k : ℕ) : ℤ)
  let emb : ℕ → ℤ × ℤ := fun x => (q₁ x - q₁ x₀, q₂ x - q₂ x₀)
  have hinj : Set.InjOn emb (A : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ h
    have hf : q₁ x₁ - q₁ x₀ = q₁ x₂ - q₁ x₀ := congrArg Prod.fst h
    have hqeq : x₁ / 2 ^ k = x₂ / 2 ^ k := by
      have : ((x₁ / 2 ^ k : ℕ) : ℤ) = ((x₂ / 2 ^ k : ℕ) : ℤ) := by dsimp only [q₁] at hf; linarith
      exact_mod_cast this
    have hr₁ := (Finset.mem_filter.mp hx₁).2.1
    have hr₂ := (Finset.mem_filter.mp hx₂).2.1
    have hd1 := Nat.div_add_mod x₁ (2 ^ k)
    have hd2 := Nat.div_add_mod x₂ (2 ^ k)
    rw [hqeq, hr₁] at hd1; rw [hr₂] at hd2; omega
  rw [← Finset.card_image_of_injOn hinj]
  apply lattice_points_in_box_le (InGLVLattice p beta)
    (fun _ _ _ _ h₁ h₂ => inGLVLattice_sub h₁ h₂) M hmin
    (-q₁ x₀) (-q₂ x₀) d s hs hM
  · intro pt hpt
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hpt
    have hrx := (Finset.mem_filter.mp hxA).2
    have hrx₀ := (Finset.mem_filter.mp hx₀A).2
    have hdx : ((2 ^ k : ℕ) : ℤ) * (q₁ x - q₁ x₀) = (x : ℤ) - (x₀ : ℤ) := by
      have h1 : 2 ^ k * (x / 2 ^ k) + r₁ = x := by rw [← hrx.1]; exact Nat.div_add_mod x (2 ^ k)
      have h0 : 2 ^ k * (x₀ / 2 ^ k) + r₁ = x₀ := by rw [← hrx₀.1]; exact Nat.div_add_mod x₀ (2 ^ k)
      have h1z : ((2 ^ k : ℕ) : ℤ) * q₁ x + (r₁ : ℤ) = (x : ℤ) := by dsimp only [q₁]; exact_mod_cast h1
      have h0z : ((2 ^ k : ℕ) : ℤ) * q₁ x₀ + (r₁ : ℤ) = (x₀ : ℤ) := by dsimp only [q₁]; exact_mod_cast h0
      linarith
    have hdy : ((2 ^ k : ℕ) : ℤ) * (q₂ x - q₂ x₀) =
        ((x * beta % p : ℕ) : ℤ) - ((x₀ * beta % p : ℕ) : ℤ) := by
      have h1 : 2 ^ k * ((x * beta % p) / 2 ^ k) + r₂ = x * beta % p := by
        rw [← hrx.2]; exact Nat.div_add_mod (x * beta % p) (2 ^ k)
      have h0 : 2 ^ k * ((x₀ * beta % p) / 2 ^ k) + r₂ = x₀ * beta % p := by
        rw [← hrx₀.2]; exact Nat.div_add_mod (x₀ * beta % p) (2 ^ k)
      have h1z : ((2 ^ k : ℕ) : ℤ) * q₂ x + (r₂ : ℤ) = ((x * beta % p : ℕ) : ℤ) := by
        dsimp only [q₂]; exact_mod_cast h1
      have h0z : ((2 ^ k : ℕ) : ℤ) * q₂ x₀ + (r₂ : ℤ) = ((x₀ * beta % p : ℕ) : ℤ) := by
        dsimp only [q₂]; exact_mod_cast h0
      linarith
    have hmul_dvd : (p : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) * ((q₁ x - q₁ x₀) * (beta : ℤ) - (q₂ x - q₂ x₀)) := by
      have hrew : ((2 ^ k : ℕ) : ℤ) * ((q₁ x - q₁ x₀) * (beta : ℤ) - (q₂ x - q₂ x₀)) =
          ((x : ℤ) * (beta : ℤ) - ((x * beta % p : ℕ) : ℤ)) -
          ((x₀ : ℤ) * (beta : ℤ) - ((x₀ * beta % p : ℕ) : ℤ)) := by
        linear_combination (beta : ℤ) * hdx - hdy
      rw [hrew]
      refine dvd_sub ?_ ?_
      · refine ⟨((x * beta / p : ℕ) : ℤ), ?_⟩
        have h1 : p * (x * beta / p) + x * beta % p = x * beta := Nat.div_add_mod (x * beta) p
        have h1z : (p : ℤ) * ((x * beta / p : ℕ) : ℤ) + ((x * beta % p : ℕ) : ℤ) =
            (x : ℤ) * (beta : ℤ) := by exact_mod_cast h1
        linarith
      · refine ⟨((x₀ * beta / p : ℕ) : ℤ), ?_⟩
        have h0 : p * (x₀ * beta / p) + x₀ * beta % p = x₀ * beta := Nat.div_add_mod (x₀ * beta) p
        have h0z : (p : ℤ) * ((x₀ * beta / p : ℕ) : ℤ) + ((x₀ * beta % p : ℕ) : ℤ) =
            (x₀ : ℤ) * (beta : ℤ) := by exact_mod_cast h0
        linarith
    exact hcopZ.dvd_of_dvd_mul_left hmul_dvd
  · intro pt hpt
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hpt
    have hxp : x < p := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
    have hp_pos : 0 < p := by omega
    have hyp : x * beta % p < p := Nat.mod_lt _ hp_pos
    have hpow_pos : 0 < 2 ^ k := by positivity
    have hq1_lt : x / 2 ^ k < d * s :=
      (Nat.div_lt_iff_lt_mul hpow_pos).mpr (lt_of_lt_of_le hxp hpW)
    have hq2_lt : (x * beta % p) / 2 ^ k < d * s :=
      (Nat.div_lt_iff_lt_mul hpow_pos).mpr (lt_of_lt_of_le hyp hpW)
    have hq1_nn : 0 ≤ q₁ x := Int.natCast_nonneg _
    have hq2_nn : 0 ≤ q₂ x := Int.natCast_nonneg _
    have hq1_ltZ : q₁ x < (d : ℤ) * (s : ℤ) := by dsimp only [q₁]; exact_mod_cast hq1_lt
    have hq2_ltZ : q₂ x < (d : ℤ) * (s : ℤ) := by dsimp only [q₂]; exact_mod_cast hq2_lt
    dsimp only [emb]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 1B. Exact Gauss-Reduced Hexagonal `A_2` Eisenstein Basis & `k = 128` Non-Collapse on REAL Bitcoin `secp256k1` -/

/-- Exact Gauss-reduced basis vector `v₁ = (a₁, b₁)` of Bitcoin `secp256k1`'s GLV lattice `L_β`. -/
def secp256k1GlvA1 : ℤ := 303414439467246543595250775667605759171
def secp256k1GlvB1 : ℤ := 64502973549206556628585045361533709078

/-- Exact Gauss-reduced basis vector `v₂ = (a₂, b₂) = (-b₁, a₁ + b₁)` of `secp256k1`'s `L_β`. -/
def secp256k1GlvA2 : ℤ := -64502973549206556628585045361533709078
def secp256k1GlvB2 : ℤ := 367917413016453100223835821029139468249

/-- **Exact GLV Lattice Membership (`secp256k1_glv_lattice_basis_mem`):**
Both `v₁ = (a₁, b₁)` and `v₂ = (a₂, b₂)` lie in Bitcoin `secp256k1`'s 2D GLV lattice `L_β`. -/
theorem secp256k1_glv_lattice_basis_mem :
    InGLVLattice Secp256k1.p Secp256k1.beta secp256k1GlvA1 secp256k1GlvB1 ∧
    InGLVLattice Secp256k1.p Secp256k1.beta secp256k1GlvA2 secp256k1GlvB2 := by
  exact ⟨Int.dvd_of_emod_eq_zero (by decide), Int.dvd_of_emod_eq_zero (by decide)⟩

/-- **Exact Lattice Determinant `det(v₁, v₂) = Secp256k1.p` (`secp256k1_glv_lattice_det`):**
Certifies that `{v₁, v₂}` generates ALL of Bitcoin `secp256k1`'s GLV lattice `L_β` over `ℤ`. -/
theorem secp256k1_glv_lattice_det :
    secp256k1GlvA1 * secp256k1GlvB2 - secp256k1GlvB1 * secp256k1GlvA2 = (Secp256k1.p : ℤ) ∧
    |secp256k1GlvA1 * secp256k1GlvB2 - secp256k1GlvB1 * secp256k1GlvA2| = (Secp256k1.p : ℤ) := by
  decide

/-- **Exact Hexagonal `A_2` Eisenstein Norm & `60°` Angle (`secp256k1_glv_eisenstein_norm`):**
Certifies `Q(v₁) = Q(v₂) = Secp256k1.p`, exact hexagonal inner product `B_E(v₁, v₂) = Secp256k1.p`
(`cos θ_E = 1/2`, exact `60°` `A_2` angle!), and exact quadratic form identity
`Q(c₁ v₁ + c₂ v₂) = p · (c₁² + c₁ c₂ + c₂²)` for every `(c₁, c₂) ∈ ℤ²`! -/
theorem secp256k1_glv_eisenstein_norm :
    eisensteinNorm secp256k1GlvA1 secp256k1GlvB1 = (Secp256k1.p : ℤ) ∧
    eisensteinNorm secp256k1GlvA2 secp256k1GlvB2 = (Secp256k1.p : ℤ) ∧
    eisensteinInner secp256k1GlvA1 secp256k1GlvB1 secp256k1GlvA2 secp256k1GlvB2 = (Secp256k1.p : ℤ) ∧
    ∀ c₁ c₂ : ℤ,
      eisensteinNorm (c₁ * secp256k1GlvA1 + c₂ * secp256k1GlvA2)
        (c₁ * secp256k1GlvB1 + c₂ * secp256k1GlvB2) =
      (Secp256k1.p : ℤ) * (c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2) := by
  have h1 : eisensteinNorm secp256k1GlvA1 secp256k1GlvB1 = (Secp256k1.p : ℤ) := by decide
  have h2 : eisensteinNorm secp256k1GlvA2 secp256k1GlvB2 = (Secp256k1.p : ℤ) := by decide
  have h3 : eisensteinInner secp256k1GlvA1 secp256k1GlvB1 secp256k1GlvA2 secp256k1GlvB2 =
      (Secp256k1.p : ℤ) := by decide
  refine ⟨h1, h2, h3, fun c₁ c₂ => ?_⟩
  have hrel1 : secp256k1GlvA2 = -secp256k1GlvB1 := by decide
  have hrel2 : secp256k1GlvB2 = secp256k1GlvA1 + secp256k1GlvB1 := by decide
  rw [hrel1, hrel2, ← h1]
  unfold eisensteinNorm
  ring

/-- **Exact Minkowski Shortest-Vector Lower Bound on Bitcoin `secp256k1` (`secp256k1_glv_lattice_min_norm`):**
For EVERY nonzero vector `(u, v) ∈ L_β` on REAL 256-bit Bitcoin `secp256k1`,
`u² + v² ≥ a₁² + b₁² > 2^{255}` (`≈ 0.83098 · 2^{256}`)! -/
theorem secp256k1_glv_lattice_min_norm :
    (2 : ℤ) ^ 255 < euclidNormSq secp256k1GlvA1 secp256k1GlvB1 ∧
    ∀ u v : ℤ, InGLVLattice Secp256k1.p Secp256k1.beta u v → (u ≠ 0 ∨ v ≠ 0) →
      euclidNormSq secp256k1GlvA1 secp256k1GlvB1 ≤ euclidNormSq u v := by
  refine ⟨by decide, fun u v hmem hne => ?_⟩
  exact glvLattice_min_euclidNormSq_of_gauss_reduced (by decide)
    secp256k1_glv_lattice_basis_mem.1 secp256k1_glv_lattice_basis_mem.2
    secp256k1_glv_lattice_det.1 (by decide) (by decide) hmem hne

/-- **Exact `k = 128` `MSB` Cross-Room Non-Collapse on REAL 256-Bit Bitcoin `secp256k1`
(`secp256k1_glv_msb128_roomPair_card_le`):**
For EVERY pair of `k = 128` `MSB` rooms `(r₁, r₂)`, AT MOST **`4`** field coordinates
`x ∈ [0, Secp256k1.p)` satisfy `x / 2^128 = r₁` AND `(x * β % p) / 2^128 = r₂`! -/
theorem secp256k1_glv_msb128_roomPair_card_le (r₁ r₂ : ℕ) :
    ((Finset.range Secp256k1.p).filter fun x =>
      x / 2 ^ 128 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128 = r₂).card ≤ 4 := by
  have h := glv_msb_roomPair_card_le (p := Secp256k1.p) (beta := Secp256k1.beta)
    (k := 128) (d := 2) (s := 2 ^ 127) (M := euclidNormSq secp256k1GlvA1 secp256k1GlvB1)
    secp256k1_glv_lattice_min_norm.2 (by decide) (by decide) (by decide) r₁ r₂
  simpa using h

/-- **Exact `k = 128` `LSB` Cross-Room Non-Collapse on REAL 256-Bit Bitcoin `secp256k1`
(`secp256k1_glv_lsb128_roomPair_card_le`):**
For EVERY pair of `k = 128` `LSB` pasta-strip rooms `(r₁, r₂)`, AT MOST **`4`** field coordinates
`x ∈ [0, Secp256k1.p)` satisfy `x % 2^128 = r₁` AND `(x * β % p) % 2^128 = r₂`! -/
theorem secp256k1_glv_lsb128_roomPair_card_le (r₁ r₂ : ℕ) :
    ((Finset.range Secp256k1.p).filter fun x =>
      x % 2 ^ 128 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 128 = r₂).card ≤ 4 := by
  have h := glv_lsb_roomPair_card_le (p := Secp256k1.p) (beta := Secp256k1.beta)
    (k := 128) (d := 2) (s := 2 ^ 127) (M := euclidNormSq secp256k1GlvA1 secp256k1GlvB1)
    (by decide) secp256k1_glv_lattice_min_norm.2 (by decide) (by decide) (by decide) r₁ r₂
  simpa using h

/-- **Complete 5-Bit Middle-Waist (`k ∈ {126, 127, 128, 129, 130}`) Cross-Room Non-Collapse
(`secp256k1_glv_waist_roomPair_card_le`):**
Directly covers ALL FIVE remaining waist positions from `DualLimbBridgeFloor` (`k ∈ {126..130}`)
for BOTH `MSB` AND `LSB` room pairs (`≤ 1, 4, 16, 64`!):
* `k = 126`: `MSB` pair `≤ 1`, `LSB` pair `≤ 64`;
* `k = 127`: `MSB` pair `≤ 1`, `LSB` pair `≤ 16`;
* `k = 128`: `MSB` pair `≤ 4`, `LSB` pair `≤ 4`;
* `k = 129`: `MSB` pair `≤ 16`, `LSB` pair `≤ 1`;
* `k = 130`: `MSB` pair `≤ 64`, `LSB` pair `≤ 1`. -/
theorem secp256k1_glv_waist_roomPair_card_le (r₁ r₂ : ℕ) :
    (((Finset.range Secp256k1.p).filter fun x =>
        x / 2 ^ 126 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 126 = r₂).card ≤ 1 ∧
     ((Finset.range Secp256k1.p).filter fun x =>
        x % 2 ^ 126 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 126 = r₂).card ≤ 64) ∧
    (((Finset.range Secp256k1.p).filter fun x =>
        x / 2 ^ 127 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 127 = r₂).card ≤ 1 ∧
     ((Finset.range Secp256k1.p).filter fun x =>
        x % 2 ^ 127 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 127 = r₂).card ≤ 16) ∧
    (((Finset.range Secp256k1.p).filter fun x =>
        x / 2 ^ 128 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128 = r₂).card ≤ 4 ∧
     ((Finset.range Secp256k1.p).filter fun x =>
        x % 2 ^ 128 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 128 = r₂).card ≤ 4) ∧
    (((Finset.range Secp256k1.p).filter fun x =>
        x / 2 ^ 129 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 129 = r₂).card ≤ 16 ∧
     ((Finset.range Secp256k1.p).filter fun x =>
        x % 2 ^ 129 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 129 = r₂).card ≤ 1) ∧
    (((Finset.range Secp256k1.p).filter fun x =>
        x / 2 ^ 130 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 130 = r₂).card ≤ 64 ∧
     ((Finset.range Secp256k1.p).filter fun x =>
        x % 2 ^ 130 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 130 = r₂).card ≤ 1) := by
  have hmin := secp256k1_glv_lattice_min_norm.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨secp256k1_glv_msb128_roomPair_card_le r₁ r₂,
    secp256k1_glv_lsb128_roomPair_card_le r₁ r₂⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa using glv_msb_roomPair_card_le (k := 126) (d := 1) (s := 2 ^ 127) hmin
      (by decide) (by decide) (by decide) r₁ r₂
  · simpa using glv_lsb_roomPair_card_le (k := 126) (d := 8) (s := 2 ^ 127) (by decide) hmin
      (by decide) (by decide) (by decide) r₁ r₂
  · simpa using glv_msb_roomPair_card_le (k := 127) (d := 1) (s := 2 ^ 127) hmin
      (by decide) (by decide) (by decide) r₁ r₂
  · simpa using glv_lsb_roomPair_card_le (k := 127) (d := 4) (s := 2 ^ 127) (by decide) hmin
      (by decide) (by decide) (by decide) r₁ r₂
  · simpa using glv_msb_roomPair_card_le (k := 129) (d := 4) (s := 2 ^ 127) hmin
      (by decide) (by decide) (by decide) r₁ r₂
  · simpa using glv_lsb_roomPair_card_le (k := 129) (d := 1) (s := 2 ^ 127) (by decide) hmin
      (by decide) (by decide) (by decide) r₁ r₂
  · simpa using glv_msb_roomPair_card_le (k := 130) (d := 8) (s := 2 ^ 127) hmin
      (by decide) (by decide) (by decide) r₁ r₂
  · simpa using glv_lsb_roomPair_card_le (k := 130) (d := 1) (s := 2 ^ 127) (by decide) hmin
      (by decide) (by decide) (by decide) r₁ r₂

/-- **Global Room-Scattering Corollary (`secp256k1_glv_scatters_every_k128_room`):**
Every `MSB` or `LSB` `k = 128` room containing a subset `S ⊆ [0, Secp256k1.p)` scatters under
`×λ` GLV across at least `⌈S.card / 4⌉` DISTINCT partner rooms (`S.card ≤ 4 * (partnerRooms).card`)! -/
theorem secp256k1_glv_scatters_every_k128_room :
    (∀ (r₁ : ℕ) (S : Finset ℕ),
      S ⊆ Finset.range Secp256k1.p → (∀ x ∈ S, x / 2 ^ 128 = r₁) →
      S.card ≤ 4 * (S.image fun x => (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128).card) ∧
    (∀ (r₁ : ℕ) (S : Finset ℕ),
      S ⊆ Finset.range Secp256k1.p → (∀ x ∈ S, x % 2 ^ 128 = r₁) →
      S.card ≤ 4 * (S.image fun x => (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 128).card) := by
  constructor
  · intro r₁ S hS_range hS_room
    let f : ℕ → ℕ := fun x => (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128
    have hcard : S.card = ∑ r₂ ∈ S.image f, (S.filter fun x => f x = r₂).card := by
      have hbi : S = (S.image f).biUnion fun r₂ => S.filter fun x => f x = r₂ := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hx => ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro a _ b _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro x h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hcard]
    calc ∑ r₂ ∈ S.image f, (S.filter fun x => f x = r₂).card
        ≤ ∑ _r₂ ∈ S.image f, 4 := by
          refine Finset.sum_le_sum fun r₂ _ => ?_
          have hsub : S.filter (fun x => f x = r₂) ⊆
              (Finset.range Secp256k1.p).filter fun x =>
                x / 2 ^ 128 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128 = r₂ := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxS, hfx⟩
            exact Finset.mem_filter.mpr ⟨hS_range hxS, hS_room x hxS, hfx⟩
          exact le_trans (Finset.card_le_card hsub) (secp256k1_glv_msb128_roomPair_card_le r₁ r₂)
      _ = 4 * (S.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro r₁ S hS_range hS_room
    let f : ℕ → ℕ := fun x => (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 128
    have hcard : S.card = ∑ r₂ ∈ S.image f, (S.filter fun x => f x = r₂).card := by
      have hbi : S = (S.image f).biUnion fun r₂ => S.filter fun x => f x = r₂ := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hx => ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro a _ b _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro x h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hcard]
    calc ∑ r₂ ∈ S.image f, (S.filter fun x => f x = r₂).card
        ≤ ∑ _r₂ ∈ S.image f, 4 := by
          refine Finset.sum_le_sum fun r₂ _ => ?_
          have hsub : S.filter (fun x => f x = r₂) ⊆
              (Finset.range Secp256k1.p).filter fun x =>
                x % 2 ^ 128 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 128 = r₂ := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxS, hfx⟩
            exact Finset.mem_filter.mpr ⟨hS_range hxS, hS_room x hxS, hfx⟩
          exact le_trans (Finset.card_le_card hsub) (secp256k1_glv_lsb128_roomPair_card_le r₁ r₂)
      _ = 4 * (S.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 1C. Exact Gauss-Reduced `A_2` Eisenstein Bases & `k = 192` Room-Pair Non-Collapse Across ALL FIVE 384-Bit `secp384k1` Candidates -/

/-- Exact Gauss-reduced Eisenstein basis certificate for a `j = 0` curve `(p, β)`. -/
structure GLVEisensteinBasis (p beta : ℕ) where
  a1 : ℤ
  b1 : ℤ
  a2 : ℤ
  b2 : ℤ

/-- Complete kernel-checked validity predicate for a 384-bit Gauss-reduced `A_2` Eisenstein basis
and its `k = 192` `MSB`/`LSB` `≤ 4` cross-room non-collapse! -/
def GLV384BasisCertValid (c : J0CurveParams) (g : GLVParams) (B : GLVEisensteinBasis c.p g.beta) :
    Prop :=
  InGLVLattice c.p g.beta B.a1 B.b1 ∧
  InGLVLattice c.p g.beta B.a2 B.b2 ∧
  B.a1 * B.b2 - B.b1 * B.a2 = (c.p : ℤ) ∧
  eisensteinNorm B.a1 B.b1 = (c.p : ℤ) ∧
  eisensteinNorm B.a2 B.b2 = (c.p : ℤ) ∧
  (2 : ℤ) ^ 383 < euclidNormSq B.a1 B.b1 ∧
  (∀ u v : ℤ, InGLVLattice c.p g.beta u v → (u ≠ 0 ∨ v ≠ 0) →
    euclidNormSq B.a1 B.b1 ≤ euclidNormSq u v) ∧
  (∀ r₁ r₂ : ℕ,
    ((Finset.range c.p).filter fun x =>
      x / 2 ^ 192 = r₁ ∧ (x * g.beta % c.p) / 2 ^ 192 = r₂).card ≤ 4) ∧
  (∀ r₁ r₂ : ℕ,
    ((Finset.range c.p).filter fun x =>
      x % 2 ^ 192 = r₁ ∧ (x * g.beta % c.p) % 2 ^ 192 = r₂).card ≤ 4)

private theorem glv384BasisCertValid_of_checks (c : J0CurveParams) (g : GLVParams)
    (B : GLVEisensteinBasis c.p g.beta)
    (hp_pos : 0 < c.p) (hp_odd : c.p % 2 = 1) (hp_lt : c.p ≤ 2 * 2 ^ 191 * 2 ^ 192)
    (hm1 : (B.a1 * (g.beta : ℤ) - B.b1) % (c.p : ℤ) = 0)
    (hm2 : (B.a2 * (g.beta : ℤ) - B.b2) % (c.p : ℤ) = 0)
    (hdet : B.a1 * B.b2 - B.b1 * B.a2 = (c.p : ℤ))
    (he1 : eisensteinNorm B.a1 B.b1 = (c.p : ℤ))
    (he2 : eisensteinNorm B.a2 B.b2 = (c.p : ℤ))
    (hle : euclidNormSq B.a1 B.b1 ≤ euclidNormSq B.a2 B.b2)
    (hgauss : 2 * |B.a1 * B.a2 + B.b1 * B.b2| ≤ euclidNormSq B.a1 B.b1)
    (h383 : (2 : ℤ) ^ 383 < euclidNormSq B.a1 B.b1) :
    GLV384BasisCertValid c g B := by
  have h1 : InGLVLattice c.p g.beta B.a1 B.b1 := Int.dvd_of_emod_eq_zero hm1
  have h2 : InGLVLattice c.p g.beta B.a2 B.b2 := Int.dvd_of_emod_eq_zero hm2
  have hmin : ∀ u v : ℤ, InGLVLattice c.p g.beta u v → (u ≠ 0 ∨ v ≠ 0) →
      euclidNormSq B.a1 B.b1 ≤ euclidNormSq u v :=
    fun u v hmem hne => glvLattice_min_euclidNormSq_of_gauss_reduced hp_pos h1 h2 hdet hle hgauss hmem hne
  have hM : 2 * ((2 ^ 191 : ℕ) : ℤ) ^ 2 ≤ euclidNormSq B.a1 B.b1 := by
    have hpow : 2 * ((2 ^ 191 : ℕ) : ℤ) ^ 2 = (2 : ℤ) ^ 383 := by decide
    linarith
  refine ⟨h1, h2, hdet, he1, he2, h383, hmin, ?_, ?_⟩
  · intro r₁ r₂
    simpa using glv_msb_roomPair_card_le (k := 192) (d := 2) (s := 2 ^ 191)
      hmin (by decide) hM (by decide) r₁ r₂
  · intro r₁ r₂
    simpa using glv_lsb_roomPair_card_le (k := 192) (d := 2) (s := 2 ^ 191)
      hp_odd hmin (by decide) hM hp_lt r₁ r₂

def basisCallebtc384k1 : GLVEisensteinBasis callebtc384k1.p glvCallebtc384k1.beta where
  a1 := 2171794170581041870231784361256477346844305047591305053862
  b1 := 4902799664158989512819200323035281017727987012065482471065
  a2 := -7074593834740031383050984684291758364572292059656787524927
  b2 := 2171794170581041870231784361256477346844305047591305053862

def basisRoasbeefMain384k1 : GLVEisensteinBasis roasbeefMain384k1.p glvRoasbeefMain384k1.beta where
  a1 := 2756817100539413827891894226366311444892308428587373936637
  b1 := 4426931732782146525873756167996138179436508151861783272777
  a2 := -7183748833321560353765650394362449624328816580449157209414
  b2 := 2756817100539413827891894226366311444892308428587373936637

def basisRoasbeefSmallC384k1 : GLVEisensteinBasis roasbeefSmallC384k1.p glvRoasbeefSmallC384k1.beta where
  a1 := 2722779631016413538474346945007139991056261296121139086269
  b1 := 4455985839122158548304480817625371162995140355045618113818
  a2 := -7178765470138572086778827762632511154051401651166757200087
  b2 := 2722779631016413538474346945007139991056261296121139086269

def basisRoasbeefTwistOptB11 : GLVEisensteinBasis roasbeefTwistOptB11.p glvRoasbeefTwistOptB11.beta where
  a1 := 5519894953373286081329018189285906727620685037740158012314
  b1 := 1308230982303028066324486688125457806456135551685336801887
  a2 := -1308230982303028066324486688125457806456135551685336801887
  b2 := 6828125935676314147653504877411364534076820589425494814201

def basisRoasbeefLeanCert384k1 :
    GLVEisensteinBasis roasbeefLeanCert384k1.p glvRoasbeefLeanCert384k1.beta where
  a1 := 3844902187488918944046698961490815365307265163178510874547
  b1 := 3398690848816053892420674813550278357604462765706702796366
  a2 := -3398690848816053892420674813550278357604462765706702796366
  b2 := 7243593036304972836467373775041093722911727928885213670913

/-- **Exact `A_2` Eisenstein Shortest-Vector & `k = 192` Room-Pair Non-Collapse (`≤ 4`) Across
ALL FIVE 384-Bit `secp384k1` Candidates (`all_five_secp384k1_glv_roomPair_card_le`):** -/
theorem all_five_secp384k1_glv_roomPair_card_le :
    GLV384BasisCertValid callebtc384k1 glvCallebtc384k1 basisCallebtc384k1 ∧
    GLV384BasisCertValid roasbeefMain384k1 glvRoasbeefMain384k1 basisRoasbeefMain384k1 ∧
    GLV384BasisCertValid roasbeefSmallC384k1 glvRoasbeefSmallC384k1 basisRoasbeefSmallC384k1 ∧
    GLV384BasisCertValid roasbeefTwistOptB11 glvRoasbeefTwistOptB11 basisRoasbeefTwistOptB11 ∧
    GLV384BasisCertValid roasbeefLeanCert384k1 glvRoasbeefLeanCert384k1 basisRoasbeefLeanCert384k1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact glv384BasisCertValid_of_checks callebtc384k1 glvCallebtc384k1 basisCallebtc384k1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact glv384BasisCertValid_of_checks roasbeefMain384k1 glvRoasbeefMain384k1 basisRoasbeefMain384k1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact glv384BasisCertValid_of_checks roasbeefSmallC384k1 glvRoasbeefSmallC384k1 basisRoasbeefSmallC384k1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact glv384BasisCertValid_of_checks roasbeefTwistOptB11 glvRoasbeefTwistOptB11 basisRoasbeefTwistOptB11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact glv384BasisCertValid_of_checks roasbeefLeanCert384k1 glvRoasbeefLeanCert384k1 basisRoasbeefLeanCert384k1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

end Section1EisensteinLattice

/-! ## Section 2: `×λ` GLV-Coherent Cross-Room Algebraic Floor AT `k = 128` AND `B = 2^{256}` & Wrap-Slip Separation vs. Anomalous `n = p` -/

section Section2GLVCoherentAndWrapSlip

/-! ### 2A. `GLVCoherentStripCircuit` & `GLVCoherentExprCircuit` at Arbitrary `B` Rooms -/

/-- **GLV-Coherent Cross-Room Strip Circuit (`GLVCoherentStripCircuit p B T`):**
Partitions affine inputs `(x, y)` into **arbitrarily many `B` rooms** (e.g., `B = 2^{128}` at the
middle waist OR `B = 2^{256}`!), groups rooms into `T` algebraic classes via `cls : Fin B → Fin T`,
and evaluates a bivariate rational formula `num t / den t` on each class `t : Fin T`. -/
structure GLVCoherentStripCircuit (p B T : ℕ) where
  room : ZMod p × ZMod p → Fin B
  cls : Fin B → Fin T
  num : Fin T → MvPolynomial (Fin 2) (ZMod p)
  den : Fin T → MvPolynomial (Fin 2) (ZMod p)

namespace GLVCoherentStripCircuit

noncomputable def maxDeg {p B T : ℕ} (C : GLVCoherentStripCircuit p B T) : ℕ :=
  Finset.univ.sup fun t : Fin T => max (C.num t).totalDegree (C.den t).totalDegree

theorem class_maxDeg_le {p B T : ℕ} (C : GLVCoherentStripCircuit p B T) (t : Fin T) :
    max (C.num t).totalDegree (C.den t).totalDegree ≤ C.maxDeg :=
  Finset.le_sup (f := fun s : Fin T => max (C.num s).totalDegree (C.den s).totalDegree)
    (Finset.mem_univ t)

noncomputable def evalOpt {p B T : ℕ} [Fact p.Prime] (C : GLVCoherentStripCircuit p B T)
    (x y : ZMod p) : Option (ZMod p) :=
  let t := C.cls (C.room (x, y))
  let d := MvPolynomial.eval ![x, y] (C.den t)
  if d = 0 then none else some (MvPolynomial.eval ![x, y] (C.num t) / d)

theorem evalOpt_eq_some_iff {p B T : ℕ} [Fact p.Prime] (C : GLVCoherentStripCircuit p B T)
    (x y val : ZMod p) :
    C.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y] (C.den (C.cls (C.room (x, y)))) ≠ 0 ∧
      MvPolynomial.eval ![x, y] (C.num (C.cls (C.room (x, y)))) /
        MvPolynomial.eval ![x, y] (C.den (C.cls (C.room (x, y)))) = val := by
  unfold evalOpt; dsimp only; split_ifs with hd <;> simp [hd]

end GLVCoherentStripCircuit

/-- Depth-tracked rational-expression variant `GLVCoherentExprCircuit p B T` using `RatExpr p`. -/
structure GLVCoherentExprCircuit (p B T : ℕ) where
  room : ZMod p × ZMod p → Fin B
  cls : Fin B → Fin T
  branch : Fin T → RatExpr p

namespace GLVCoherentExprCircuit

noncomputable def maxDepth {p B T : ℕ} (E : GLVCoherentExprCircuit p B T) : ℕ :=
  Finset.univ.sup fun t : Fin T => (E.branch t).depth

noncomputable def toPolyCircuit {p B T : ℕ} (E : GLVCoherentExprCircuit p B T) :
    GLVCoherentStripCircuit p B T where
  room := E.room
  cls := E.cls
  num := fun t => (E.branch t).toRat.1
  den := fun t => (E.branch t).toRat.2

theorem toPolyCircuit_maxDeg_le {p B T : ℕ} (E : GLVCoherentExprCircuit p B T) :
    E.toPolyCircuit.maxDeg ≤ 2 ^ E.maxDepth := by
  unfold GLVCoherentStripCircuit.maxDeg toPolyCircuit maxDepth
  rw [Finset.sup_le_iff]
  intro t _
  exact le_trans (E.branch t).maxDegree_le_two_pow_depth
    (Nat.pow_le_pow_right (by decide)
      (Finset.le_sup (f := fun s : Fin T => (E.branch s).depth) (Finset.mem_univ t)))

def evalOpt {p B T : ℕ} [Fact p.Prime] (E : GLVCoherentExprCircuit p B T)
    (x y : ZMod p) : Option (ZMod p) :=
  (E.branch (E.cls (E.room (x, y)))).evalOpt x y

theorem evalOpt_eq_some_toPoly {p B T : ℕ} [Fact p.Prime] (E : GLVCoherentExprCircuit p B T)
    {x y val : ZMod p} (h : E.evalOpt x y = some val) :
    E.toPolyCircuit.evalOpt x y = some val := by
  rw [GLVCoherentStripCircuit.evalOpt_eq_some_iff]
  exact RatExpr.evalOpt_eq_div (E.branch (E.cls (E.room (x, y)))) x y val h

end GLVCoherentExprCircuit

private theorem secp256k1_b7_ne_zero_local : (7 : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp h0
  have hle : Secp256k1.p ≤ 7 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 7 < Secp256k1.p := by decide
  omega

private theorem secp256k1_addOrderOf_G_local :
    addOrderOf (Secp256k1.G : (j0AffCurve Secp256k1.p 7).Point) = Secp256k1.n := by
  have hdvd : addOrderOf (Secp256k1.G : (j0AffCurve Secp256k1.p 7).Point) ∣ Secp256k1.n :=
    addOrderOf_dvd_of_nsmul_eq_zero Secp256k1.n_nsmul_G
  rcases Secp256k1.n_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hn
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) Secp256k1.G_ne_zero
  · exact hn

private theorem secp256k1_j0Pt_eq_pt_local {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < Secp256k1.n) :
    j0PtX (b := (7 : ZMod Secp256k1.p)) Secp256k1.G m = AlgebraicFloor.ptX m ∧
    j0PtY (b := (7 : ZMod Secp256k1.p)) Secp256k1.G m = AlgebraicFloor.ptY m :=
  secp256k1_j0Pt_eq_pt hm1 hmn

/-- **GLV-Orbit Class Algebraic Floor (`secp256k1_glv_orbit_class_deg_floor`):**
Works at **ARBITRARY room count `B`** — including **`B = 2^{128}`** (dead-center middle waist)
AND **`B = 2^{256}`** (full field!):
1. **Unconditional `T`-class floor (ZERO shift-coherence hypothesis!):** For ANY `B : ℕ` and ANY
   `T ≤ 2 ^ 125`, every `C : GLVCoherentStripCircuit Secp256k1.p B T` solving `secp256k1` ECDLP
   satisfies **`2 ^ 252 < T ^ 2 * C.maxDeg`** (`T = 1 → 2 ^ 252 < D`; `T = 2 ^ 60 → 2 ^ 132 < D`;
   `T = 2 ^ 125 → 5 ≤ D`); and every `E : GLVCoherentExprCircuit Secp256k1.p B 1` forces
   **`253 ≤ E.maxDepth`**!
2. **Shift-coherent linear-in-`T` floor (`T = 1 → 2 ^ 252 < D`, `T = 2 ^ 60 → 2 ^ 192 < D`):**
   If `C : GLVCoherentStripCircuit Secp256k1.p B T` has non-degenerate cross-shift transitions
   across `T_tr` distinct class-transition pairs on `[1, n - 2]`, then
   `Secp256k1.n - 2 ≤ T_tr * (12 * C.maxDeg + 2)`, yielding `T_tr = 1 → 2 ^ 252 < C.maxDeg` and
   `T_tr = 2 ^ 60 → 2 ^ 192 < C.maxDeg`!
3. **GLV-Connected-Component Collapse (`T_eff = 1 → 2 ^ 252 < C.maxDeg` EVEN AT `B = 2^{256}`!):**
   If `C.cls` is constant across all `B` rooms (e.g., whenever `cls` is invariant across edges of a
   connected `×λ` GLV expander graph!), then regardless of `B` and `T`, **`2 ^ 252 < C.maxDeg`**!
4. **GLV-Orbit Room-Absorption Amplification at `k = 128`:**
   For ANY `k = 128` `MSB` (or `LSB`) room-class map `cls : ℕ → Fin T` that is `×λ`-GLV-closed
   (`∀ x ∈ S, cls (glvRoom x) = cls (room x)`), if a room `r₁` holds `S` field points of class `t`,
   then class `t` MUST absorb at least `⌈S.card / 4⌉` distinct `k = 128` rooms! -/
theorem secp256k1_glv_orbit_class_deg_floor :
    -- (1) Unconditional T-class floor at ANY B (including B = 2^128 and B = 2^256!)
    (∀ {B T : ℕ}, T ≤ 2 ^ 125 →
      ∀ C : GLVCoherentStripCircuit Secp256k1.p B T,
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 252 < T ^ 2 * C.maxDeg) ∧
    (∀ {B : ℕ} (E : GLVCoherentExprCircuit Secp256k1.p B 1),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 252 < E.toPolyCircuit.maxDeg ∧ 253 ≤ E.maxDepth) ∧
    -- (2) Linear-in-T shift-coherent floor (T = 1 -> D > 2^252, T = 2^60 -> D > 2^192)
    (∀ {B T T_tr : ℕ} (C : GLVCoherentStripCircuit Secp256k1.p B T),
      let clsOf : ℕ → Fin T := fun m => C.cls (C.room (j0PtX (b := 7) Secp256k1.G m,
        j0PtY (b := 7) Secp256k1.G m))
      ((Finset.Icc 1 (Secp256k1.n - 2)).image fun m => (clsOf m, clsOf (m + 1))).card ≤ T_tr →
      (∀ pair ∈ (Finset.Icc 1 (Secp256k1.n - 2)).image (fun m => (clsOf m, clsOf (m + 1))),
        ¬ IsZeroOnCurve (7 : ZMod Secp256k1.p)
          (j0CrossShiftPoly 7 (j0PtX (b := 7) Secp256k1.G 1) (j0PtY (b := 7) Secp256k1.G 1)
            C.maxDeg (C.num pair.1) (C.den pair.1) (C.num pair.2) (C.den pair.2) 1)) →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      Secp256k1.n - 2 ≤ T_tr * (12 * C.maxDeg + 2) ∧
      (T_tr = 1 → 2 ^ 252 < C.maxDeg) ∧
      (T_tr = 2 ^ 60 → 2 ^ 192 < C.maxDeg)) ∧
    -- (3) Connected-component collapse (constant cls on B = 2^256 rooms -> D > 2^252!)
    (∀ {B T : ℕ} (C : GLVCoherentStripCircuit Secp256k1.p B T),
      (∀ r₁ r₂ : Fin B, C.cls r₁ = C.cls r₂) →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 252 < C.maxDeg) ∧
    -- (4) GLV-closed class at k = 128 absorbs >= S.card / 4 distinct partner rooms
    (∀ {T : ℕ} (cls : ℕ → Fin T) (r₁ : ℕ) (S : Finset ℕ),
      S ⊆ Finset.range Secp256k1.p → (∀ x ∈ S, x / 2 ^ 128 = r₁) →
      (∀ x ∈ S, cls ((x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128) = cls r₁) →
      S.card ≤ 4 * ((S.image fun x => (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128).filter
        fun r₂ => cls r₂ = cls r₁).card) := by
  have huncond : ∀ {B T : ℕ}, T ≤ 2 ^ 125 →
      ∀ C : GLVCoherentStripCircuit Secp256k1.p B T,
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 252 < T ^ 2 * C.maxDeg := by
    intro B T hT C hC
    let sig : ℕ → Fin T := fun m =>
      C.cls (C.room (j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m))
    have hsig_card : ((Finset.Icc 1 (Secp256k1.n - 1)).image sig).card ≤ T := by
      calc ((Finset.Icc 1 (Secp256k1.n - 1)).image sig).card
          ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = T := Fintype.card_fin T
    have hmatch : ∀ m, 1 ≤ m → m < Secp256k1.n →
        J0RatMatchesAt (b := 7) Secp256k1.G (C.num (sig m)) (C.den (sig m)) m := by
      intro m hm1 hmn
      rcases secp256k1_j0Pt_eq_pt_local hm1 hmn with ⟨hx, hy⟩
      have hev := (C.evalOpt_eq_some_iff _ _ _).mp (hC m hm1 hmn)
      unfold J0RatMatchesAt; dsimp only [sig]; rw [hx, hy]; exact hev
    have hreg := (j0_full_region_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
      (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero_local Secp256k1.n_prime (by decide)
      secp256k1_addOrderOf_G_local Secp256k1.n_ne_p (by decide)
      sig T C.maxDeg hsig_card C.num C.den (fun t _ => C.class_maxDeg_le t) hmatch).2 (by decide)
    exact secp256k1_deg_floor_of_full_region_bound hT hreg
  refine ⟨huncond, ?_, ?_, ?_, ?_⟩
  · intro B E hE
    have hpoly : ∀ m, 1 ≤ m → m < Secp256k1.n →
        E.toPolyCircuit.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
          some (m : ZMod Secp256k1.p) :=
      fun m hm1 hmn => E.evalOpt_eq_some_toPoly (hE m hm1 hmn)
    have hdeg : 2 ^ 252 < E.toPolyCircuit.maxDeg := by
      simpa using huncond (B := B) (T := 1) (by decide) E.toPolyCircuit hpoly
    have hdep : 253 ≤ E.maxDepth := by
      have hpow : 2 ^ 252 < 2 ^ E.maxDepth := lt_of_lt_of_le hdeg E.toPolyCircuit_maxDeg_le
      by_contra hlt; push Not at hlt
      have : 2 ^ E.maxDepth ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hdeg, hdep⟩
  · intro B T T_tr C clsOf hT_tr hnondeg hC
    set S := Finset.Icc 1 (Secp256k1.n - 2)
    have hS_sub : S ⊆ Finset.Icc 1 (Secp256k1.n - 1) := fun m hm => by
      have hi := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨hi.1, by omega⟩
    have hS_shift : ∀ m ∈ S, m + 1 < Secp256k1.n := fun m hm => by
      have hi := Finset.mem_Icc.mp hm; omega
    have hrel : ∀ m ∈ S,
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m]
          (C.den (clsOf m)) ≠ 0 ∧
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G (m + 1), j0PtY (b := 7) Secp256k1.G (m + 1)]
          (C.den (clsOf (m + 1))) ≠ 0 ∧
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G (m + 1), j0PtY (b := 7) Secp256k1.G (m + 1)]
          (C.num (clsOf (m + 1))) /
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G (m + 1), j0PtY (b := 7) Secp256k1.G (m + 1)]
          (C.den (clsOf (m + 1))) -
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m]
          (C.num (clsOf m)) /
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m]
          (C.den (clsOf m)) = ((1 : ℕ) : ZMod Secp256k1.p) := by
      intro m hm
      have hi := Finset.mem_Icc.mp hm
      rcases secp256k1_j0Pt_eq_pt_local hi.1 (by omega) with ⟨hxm, hym⟩
      rcases secp256k1_j0Pt_eq_pt_local (m := m + 1) (by omega) (by omega) with ⟨hxm1, hym1⟩
      have hev1 := (C.evalOpt_eq_some_iff _ _ _).mp (hC m hi.1 (by omega))
      have hev2 := (C.evalOpt_eq_some_iff _ _ _).mp (hC (m + 1) (by omega) (by omega))
      dsimp only [clsOf]
      rw [hxm, hym, hxm1, hym1]
      refine ⟨hev1.1, hev2.1, ?_⟩
      rw [hev1.2, hev2.2]; push_cast; ring
    have hcoh := (cross_strip_coherence_deg_floor (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
      (G := Secp256k1.G) (by decide) Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G_local
      clsOf C.num C.den C.maxDeg (fun t => C.class_maxDeg_le t)
      (s := 1) (T := T_tr) (by decide) (by decide) S hS_sub hS_shift hT_tr
      (by simpa only [Nat.cast_one] using hnondeg) hrel).1
    have hScard : S.card = Secp256k1.n - 2 := by rw [Nat.card_Icc]; omega
    rw [hScard] at hcoh
    exact ⟨hcoh,
      fun h1 => secp256k1_cross_strip_coherence_milestones.1 C.maxDeg (h1 ▸ hcoh),
      fun h60 => (secp256k1_cross_strip_coherence_milestones.2.1 C.maxDeg (h60 ▸ hcoh)).1⟩
  · intro B T C hconst hC
    have hBpos : 0 < B := by
      have r := C.room (AlgebraicFloor.ptX 1, AlgebraicFloor.ptY 1)
      exact Nat.pos_of_ne_zero (Fin.pos r).ne'
    let r0 : Fin B := ⟨0, hBpos⟩
    let t0 : Fin T := C.cls r0
    let C1 : GLVCoherentStripCircuit Secp256k1.p B 1 :=
      { room := C.room
        cls := fun _ => ⟨0, by decide⟩
        num := fun _ => C.num t0
        den := fun _ => C.den t0 }
    have hC1_eval : ∀ m, 1 ≤ m → m < Secp256k1.n →
        C1.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p) := by
      intro m hm1 hmn
      have hev := hC m hm1 hmn
      rw [GLVCoherentStripCircuit.evalOpt_eq_some_iff] at hev ⊢
      have hcl : C.cls (C.room (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m)) = t0 := hconst _ r0
      dsimp only [C1]
      rwa [hcl] at hev
    have hC1_deg : C1.maxDeg ≤ C.maxDeg := by
      unfold GLVCoherentStripCircuit.maxDeg
      rw [Finset.sup_le_iff]
      intro _ _
      exact C.class_maxDeg_le t0
    have hgt : 2 ^ 252 < C1.maxDeg := by simpa using huncond (B := B) (T := 1) (by decide) C1 hC1_eval
    exact lt_of_lt_of_le hgt hC1_deg
  · intro T cls r₁ S hS_range hS_room hS_closed
    have hfilt : ((S.image fun x => (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128).filter
        fun r₂ => cls r₂ = cls r₁) =
        (S.image fun x => (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128) := by
      rw [Finset.filter_eq_self]
      intro r₂ hr₂
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hr₂
      exact hS_closed x hxS
    rw [hfilt]
    exact secp256k1_glv_scatters_every_k128_room.1 r₁ S hS_range hS_room

/-! ### 2B. Exact `×λ` Wrap-Slip Separation vs. Genuine Anomalous `j = 0` (`y² = x³ + 5` over `𝔽_7`, `n = p = 7`) -/

theorem p7_prime : Nat.Prime 7 := by norm_num
instance instFact7Prime : Fact (Nat.Prime 7) := ⟨p7_prime⟩

/-- Genuine anomalous `j = 0` elliptic curve `y² = x³ + 5` over `𝔽_7` (`#E(𝔽_7) = 7 = p`,
`β = 2`, `λ = 4`, `4 · 7 = 1² + 3 · 3²`)! -/
def anomJ0Curve7 : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, 0, 5⟩

theorem anomJ0Curve7_Δ_ne_zero : anomJ0Curve7.Δ ≠ 0 := by
  have hΔ : anomJ0Curve7.Δ = (1 : ZMod 7) := by
    simp [anomJ0Curve7, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    decide
  rw [hΔ]; decide

theorem anomJ0Curve7_equation_iff (x y : ZMod 7) :
    anomJ0Curve7.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 5 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + 5 ↔ y ^ 2 = x ^ 3 + 5
  simp

def anomJ0Curve7PointEquiv :
    anomJ0Curve7.toAffine.Point ≃ Option {xy : ZMod 7 × ZMod 7 // xy.2 ^ 2 = xy.1 ^ 3 + 5} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), (anomJ0Curve7_equation_iff x y).mp h.1⟩
  invFun
    | none => .zero
    | some ⟨(x, y), h⟩ =>
      .some x y ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
        anomJ0Curve7_Δ_ne_zero).mp ((anomJ0Curve7_equation_iff x y).mpr h))
  left_inv P := by cases P <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl

instance instFintypeAnomJ0Curve7Point : Fintype anomJ0Curve7.toAffine.Point :=
  Fintype.ofEquiv _ anomJ0Curve7PointEquiv.symm

/-- Exact anomalous order `#E(𝔽_7) = 7 = p` for `y² = x³ + 5` over `𝔽_7`. -/
theorem anomJ0Curve7_card : Fintype.card anomJ0Curve7.toAffine.Point = 7 := by
  rw [Fintype.card_congr anomJ0Curve7PointEquiv, Fintype.card_option, Fintype.card_subtype]
  have hset : (Finset.univ.filter fun xy : ZMod 7 × ZMod 7 => xy.2 ^ 2 = xy.1 ^ 3 + 5) =
      {((3 : ZMod 7), (2 : ZMod 7)), (3, 5), (5, 2), (5, 5), (6, 2), (6, 5)} := by
    decide
  rw [hset]; decide

theorem anomJ0G7_ns : anomJ0Curve7.toAffine.Nonsingular (3 : ZMod 7) (2 : ZMod 7) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero anomJ0Curve7_Δ_ne_zero).mp
    ((anomJ0Curve7_equation_iff 3 2).mpr (by decide))

theorem anomJ0G7_glv_ns :
    anomJ0Curve7.toAffine.Nonsingular ((2 : ZMod 7) * 3) (2 : ZMod 7) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero anomJ0Curve7_Δ_ne_zero).mp
    ((anomJ0Curve7_equation_iff (2 * 3) 2).mpr (by decide))

/-- Generator `G = (3, 2)` of the anomalous `j = 0` curve `y² = x³ + 5` over `𝔽_7`. -/
def anomJ0G7 : anomJ0Curve7.toAffine.Point := .some 3 2 anomJ0G7_ns

theorem anomJ0G7_ne_zero : anomJ0G7 ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero anomJ0G7_ns

theorem anomJ0G7_addOrderOf : addOrderOf anomJ0G7 = 7 := by
  have hdvd : addOrderOf anomJ0G7 ∣ Fintype.card anomJ0Curve7.toAffine.Point := addOrderOf_dvd_card
  rw [anomJ0Curve7_card] at hdvd
  have hp7 : Nat.Prime 7 := by norm_num
  rcases hp7.eq_one_or_self_of_dvd _ hdvd with h1 | h7
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) anomJ0G7_ne_zero
  · exact h7

/-- Exact GLV endomorphism identity on anomalous `y² = x³ + 5` over `𝔽_7`:
`4 • G = (2 · 3, 2) = (6, 2)` (with `β = 2`, `β² + β + 1 = 0`, `λ = 4`, `λ² + λ + 1 = 0`)! -/
theorem anomJ0G7_glv : (4 : ℕ) • anomJ0G7 = .some ((2 : ZMod 7) * 3) 2 anomJ0G7_glv_ns := by
  have h2G : anomJ0G7 + anomJ0G7 = .some 5 2
      ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero anomJ0Curve7_Δ_ne_zero).mp
        ((anomJ0Curve7_equation_iff 5 2).mpr (by decide))) := by
    unfold anomJ0G7
    have hne : (2 : ZMod 7) ≠ anomJ0Curve7.toAffine.negY 3 2 := by
      simp [anomJ0Curve7, WeierstrassCurve.Affine.negY]; decide
    rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hne]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hsl : anomJ0Curve7.toAffine.slope 3 3 2 2 = (5 : ZMod 7) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
      simp [anomJ0Curve7, WeierstrassCurve.Affine.negY]
      rw [div_eq_iff (by decide : (2 : ZMod 7) + 2 ≠ 0)]; decide
    rw [hsl]
    constructor
    · simp [anomJ0Curve7, WeierstrassCurve.Affine.addX]; decide
    · simp [anomJ0Curve7, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]; decide
  have h4G : (4 : ℕ) • anomJ0G7 = (anomJ0G7 + anomJ0G7) + (anomJ0G7 + anomJ0G7) := by
    have : (4 : ℕ) = 2 + 2 := rfl
    rw [this, add_nsmul, two_nsmul]
  rw [h4G, h2G]
  have hne : (2 : ZMod 7) ≠ anomJ0Curve7.toAffine.negY 5 2 := by
    simp [anomJ0Curve7, WeierstrassCurve.Affine.negY]; decide
  rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hsl : anomJ0Curve7.toAffine.slope 5 5 2 2 = (3 : ZMod 7) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    simp [anomJ0Curve7, WeierstrassCurve.Affine.negY]
    rw [div_eq_iff (by decide : (2 : ZMod 7) + 2 ≠ 0)]; decide
  rw [hsl]
  constructor
  · simp [anomJ0Curve7, WeierstrassCurve.Affine.addX]; decide
  · simp [anomJ0Curve7, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]; decide

/-- Additive homomorphism `ZMod 7 →+ anomJ0Curve7(𝔽_7)`. -/
def anomJ0Curve7FromZMod : ZMod 7 →+ anomJ0Curve7.toAffine.Point where
  toFun k := k.val • anomJ0G7
  map_zero' := by simp
  map_add' a b := by
    rw [ZMod.val_add]
    have hmod := mod_addOrderOf_nsmul anomJ0G7 (a.val + b.val)
    rw [anomJ0G7_addOrderOf] at hmod
    rw [hmod, add_nsmul]

theorem anomJ0Curve7FromZMod_bijective : Function.Bijective anomJ0Curve7FromZMod := by
  rw [Fintype.bijective_iff_injective_and_card, ZMod.card, anomJ0Curve7_card]
  refine ⟨?_, rfl⟩
  intro a b hab
  have hval : a.val = b.val := by
    have hmod : a.val ≡ b.val [MOD addOrderOf anomJ0G7] := nsmul_eq_nsmul_iff_modEq.mp hab
    rw [anomJ0G7_addOrderOf, Nat.ModEq, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hmod
    exact hmod
  exact ZMod.val_injective 7 hval

/-- Explicit additive group isomorphism `anomJ0Curve7(𝔽_7) ≃+ ZMod 7`. -/
noncomputable def anomJ0Curve7Iso : anomJ0Curve7.toAffine.Point ≃+ ZMod 7 :=
  (AddEquiv.mk' (Equiv.ofBijective anomJ0Curve7FromZMod anomJ0Curve7FromZMod_bijective)
    anomJ0Curve7FromZMod.map_add).symm

/-- Explicit `T = 1`, `maxDeg = 1`, `maxDepth = 1` `GLVCoherentExprCircuit 7 B 1` solving exact
anomalous `j = 0` discrete log on the post-isomorphism additive coordinate for ANY `B ≥ 1` rooms! -/
def anomJ0GLVCircuit7 (B : ℕ) (hB : 0 < B) (g : ZMod 7) : GLVCoherentExprCircuit 7 B 1 where
  room := fun _ => ⟨0, hB⟩
  cls := fun _ => ⟨0, by decide⟩
  branch := fun _ => .div .varX (.const g)

/-- **Exact `×λ` Wrap-Slip Separation vs. Anomalous `j = 0` (`n = p`) (`glv_wrap_slip_vs_anomalous_n_eq_p`):**
Passes Paul's `n = p` Loophole Test with razor-sharp algebraic precision:
1. **Anomalous `j = 0` (`y² = x³ + 5` over `𝔽_7`, `n = p = 7`, `β = 2`, `λ = 4`):**
   * `#E(𝔽_7) = 7 = p`, `4 • G = (β · Gx, Gy)`, **ZERO wrap slip**:
     `∀ m : ℕ, ((4 * m % 7 : ℕ) : ZMod 7) = 4 * (m : ZMod 7)`;
   * On the additive coordinate `φ(P) = anomJ0Curve7Iso P`, `φ(4 • P) = 4 * φ(P)` identically, and
     `anomJ0GLVCircuit7 B hB (φ G)` achieves **`T = 1`, `maxDeg = 1`, `maxDepth = 1`** solving
     exact ECDLP for ALL `m`!
2. **Bitcoin `secp256k1` (`n ≠ p`, `3 · λ < n < 4 · λ < 2 n`):**
   * Exact wrap-slip formula: `((lam * m % n : ℕ) : ZMod p) = lam * m - (lam * m / n) * n`;
   * **`100%` failure on `[4, n - 1]` for `c = λ`:** EVERY `m ∈ [4, n - 1]` has nonzero wrap slip
     `((lam * m % n : ℕ) : ZMod p) ≠ (lam : ZMod p) * (m : ZMod p)`;
   * **Exact `≤ 4` fiber bound per wrap-slip constant:** EVERY `w : ZMod p` hits at most `4`
     scalars `m ∈ [1, n - 1]`, forcing **`> 2 ^ 253`** distinct wrap-slip constants across `[1, n - 1]`;
   * **Universal arbitrary-`c` obstruction:** NO constant `c : ZMod p` can satisfy
     `((lam * k % n : ℕ) : ZMod p) = c * (k : ZMod p)` on even TWO consecutive scalars `{m, m + 1}`
     with `4 ≤ m` and `m + 1 < n`! -/
theorem glv_wrap_slip_vs_anomalous_n_eq_p :
    -- (1) Anomalous j = 0 (n = p = 7): ZERO wrap slip, deg = 1, depth = 1
    (anomJ0Curve7.Δ ≠ 0 ∧
      Fintype.card anomJ0Curve7.toAffine.Point = 7 ∧
      (4 : ℕ) • anomJ0G7 = .some ((2 : ZMod 7) * 3) 2 anomJ0G7_glv_ns ∧
      (∀ m : ℕ, ((4 * m % 7 : ℕ) : ZMod 7) = (4 : ZMod 7) * (m : ZMod 7)) ∧
      (∀ (B : ℕ) (hB : 0 < B),
        let g7 := anomJ0Curve7Iso anomJ0G7
        let E := anomJ0GLVCircuit7 B hB g7
        E.toPolyCircuit.maxDeg = 1 ∧ E.maxDepth = 1 ∧
        ∀ (m : ℕ) (y : ZMod 7),
          E.evalOpt (anomJ0Curve7Iso (m • anomJ0G7)) y = some (m : ZMod 7) ∧
          E.evalOpt (anomJ0Curve7Iso ((4 * m % 7) • anomJ0G7)) y =
            some ((4 : ZMod 7) * (m : ZMod 7)))) ∧
    -- (2) Bitcoin secp256k1 (n != p): exact wrap-slip obstruction
    ((∀ m : ℕ, ((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) =
        (Secp256k1.lam : ZMod Secp256k1.p) * (m : ZMod Secp256k1.p) -
        (((Secp256k1.lam * m) / Secp256k1.n : ℕ) : ZMod Secp256k1.p) *
          (Secp256k1.n : ZMod Secp256k1.p)) ∧
      (∀ m : ℕ, 4 ≤ m → m < Secp256k1.n →
        ((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) ≠
          (Secp256k1.lam : ZMod Secp256k1.p) * (m : ZMod Secp256k1.p)) ∧
      (∀ w : ZMod Secp256k1.p,
        ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
          ((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) -
            (Secp256k1.lam : ZMod Secp256k1.p) * (m : ZMod Secp256k1.p) = w).card ≤ 4) ∧
      (2 ^ 253 < ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
          ((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) -
            (Secp256k1.lam : ZMod Secp256k1.p) * (m : ZMod Secp256k1.p)).card) ∧
      (∀ (c : ZMod Secp256k1.p) (m : ℕ), 4 ≤ m → m + 1 < Secp256k1.n →
        ¬ (((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) = c * (m : ZMod Secp256k1.p) ∧
           ((Secp256k1.lam * (m + 1) % Secp256k1.n : ℕ) : ZMod Secp256k1.p) =
             c * ((m + 1 : ℕ) : ZMod Secp256k1.p)))) := by
  have hn_ne0 : (Secp256k1.n : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ Secp256k1.n := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hlt : Secp256k1.n < Secp256k1.p := by decide
    omega
  have hwrap : ∀ m : ℕ, ((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) =
      (Secp256k1.lam : ZMod Secp256k1.p) * (m : ZMod Secp256k1.p) -
      (((Secp256k1.lam * m) / Secp256k1.n : ℕ) : ZMod Secp256k1.p) *
        (Secp256k1.n : ZMod Secp256k1.p) := by
    intro m
    have hdm : Secp256k1.n * (Secp256k1.lam * m / Secp256k1.n) +
        Secp256k1.lam * m % Secp256k1.n = Secp256k1.lam * m :=
      Nat.div_add_mod (Secp256k1.lam * m) Secp256k1.n
    have hdmZ := congrArg (fun k : ℕ => (k : ZMod Secp256k1.p)) hdm
    push_cast at hdmZ
    linear_combination hdmZ
  have h4lam : Secp256k1.n < 4 * Secp256k1.lam := by decide
  have hlam_lt_n : Secp256k1.lam < Secp256k1.n := by decide
  have hn_lt_p : Secp256k1.n < Secp256k1.p := by decide
  have hq_lt_p : ∀ m : ℕ, m < Secp256k1.n → Secp256k1.lam * m / Secp256k1.n < Secp256k1.p := by
    intro m hm
    have hq_lt_lam : Secp256k1.lam * m / Secp256k1.n < Secp256k1.lam := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < Secp256k1.n)).mpr
      have hlam_pos : 0 < Secp256k1.lam := by decide
      nlinarith
    omega
  have hfiber : ∀ w : ZMod Secp256k1.p,
      ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
        ((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) -
          (Secp256k1.lam : ZMod Secp256k1.p) * (m : ZMod Secp256k1.p) = w).card ≤ 4 := by
    intro w
    set A := (Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
      ((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) -
        (Secp256k1.lam : ZMod Secp256k1.p) * (m : ZMod Secp256k1.p) = w
    by_cases hA : A = ∅
    · rw [hA, Finset.card_empty]; exact Nat.zero_le 4
    have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    let m₀ := A.min' hAne
    have hm₀A : m₀ ∈ A := Finset.min'_mem A hAne
    have hsub : A ⊆ Finset.Ico m₀ (m₀ + 4) := by
      intro m hmA
      have hge : m₀ ≤ m := Finset.min'_le A m hmA
      have hm_lt : m < Secp256k1.n := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmA).1).2; omega
      have hm0_lt : m₀ < Secp256k1.n := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₀A).1).2; omega
      have hw1 := (Finset.mem_filter.mp hmA).2
      have hw0 := (Finset.mem_filter.mp hm₀A).2
      rw [hwrap m] at hw1; rw [hwrap m₀] at hw0
      have hqZ : ((Secp256k1.lam * m / Secp256k1.n : ℕ) : ZMod Secp256k1.p) =
          ((Secp256k1.lam * m₀ / Secp256k1.n : ℕ) : ZMod Secp256k1.p) := by
        have heq : (((Secp256k1.lam * m / Secp256k1.n : ℕ) : ZMod Secp256k1.p) -
            ((Secp256k1.lam * m₀ / Secp256k1.n : ℕ) : ZMod Secp256k1.p)) *
            (Secp256k1.n : ZMod Secp256k1.p) = 0 := by linear_combination hw0 - hw1
        exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hn_ne0)
      have hq_eq : Secp256k1.lam * m / Secp256k1.n = Secp256k1.lam * m₀ / Secp256k1.n := by
        have hv := congrArg ZMod.val hqZ
        rwa [ZMod.val_natCast_of_lt (hq_lt_p m hm_lt),
             ZMod.val_natCast_of_lt (hq_lt_p m₀ hm0_lt)] at hv
      have hlt4 : m < m₀ + 4 := by
        by_contra hge4; push Not at hge4
        have h1 : Secp256k1.n * (Secp256k1.lam * m₀ / Secp256k1.n) ≤ Secp256k1.lam * m₀ :=
          Nat.mul_div_le _ _
        have h2 : Secp256k1.lam * m < Secp256k1.n * (Secp256k1.lam * m / Secp256k1.n + 1) := by
          have hdm := Nat.div_add_mod (Secp256k1.lam * m) Secp256k1.n
          have hml := Nat.mod_lt (Secp256k1.lam * m) (by decide : 0 < Secp256k1.n)
          nlinarith
        rw [hq_eq] at h2
        have h3 : Secp256k1.lam * (m₀ + 4) ≤ Secp256k1.lam * m := Nat.mul_le_mul_left _ hge4
        nlinarith
      exact Finset.mem_Ico.mpr ⟨hge, hlt4⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Ico]; omega)
  refine ⟨⟨anomJ0Curve7_Δ_ne_zero, anomJ0Curve7_card, anomJ0G7_glv, ?_, ?_⟩,
          ⟨hwrap, ?_, hfiber, ?_, ?_⟩⟩
  · intro m
    rw [ZMod.natCast_mod, Nat.cast_mul]; rfl
  · intro B hB
    dsimp only
    have hg7_ne : anomJ0Curve7Iso anomJ0G7 ≠ 0 :=
      (WeakCurveEdge.anomalous_group_dlog_via_iso anomJ0Curve7Iso anomJ0G7 anomJ0G7_ne_zero 0 0
        (by simp)).1
    have hdeg1 : (anomJ0GLVCircuit7 B hB (anomJ0Curve7Iso anomJ0G7)).toPolyCircuit.maxDeg = 1 := by
      unfold GLVCoherentStripCircuit.maxDeg GLVCoherentExprCircuit.toPolyCircuit
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro _ _; simp [anomJ0GLVCircuit7, RatExpr.toRat]
      · refine le_trans ?_ (Finset.le_sup
          (f := fun s : Fin 1 =>
            max ((anomJ0GLVCircuit7 B hB (anomJ0Curve7Iso anomJ0G7)).branch s).toRat.1.totalDegree
              ((anomJ0GLVCircuit7 B hB (anomJ0Curve7Iso anomJ0G7)).branch s).toRat.2.totalDegree)
          (Finset.mem_univ ⟨0, by decide⟩))
        simp [anomJ0GLVCircuit7, RatExpr.toRat]
    have hdep1 : (anomJ0GLVCircuit7 B hB (anomJ0Curve7Iso anomJ0G7)).maxDepth = 1 := by
      unfold GLVCoherentExprCircuit.maxDepth
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro _ _; simp [anomJ0GLVCircuit7, RatExpr.depth]
      · exact Finset.le_sup
          (f := fun s : Fin 1 => ((anomJ0GLVCircuit7 B hB (anomJ0Curve7Iso anomJ0G7)).branch s).depth)
          (Finset.mem_univ ⟨0, by decide⟩)
    refine ⟨hdeg1, hdep1, fun m y => ?_⟩
    have hrec := (WeakCurveEdge.anomalous_group_dlog_via_iso anomJ0Curve7Iso anomJ0G7
      anomJ0G7_ne_zero m (m • anomJ0G7) rfl).2
    have hrec4 := (WeakCurveEdge.anomalous_group_dlog_via_iso anomJ0Curve7Iso anomJ0G7
      anomJ0G7_ne_zero (4 * m % 7) ((4 * m % 7) • anomJ0G7) rfl).2
    constructor
    · simp only [GLVCoherentExprCircuit.evalOpt, anomJ0GLVCircuit7, RatExpr.evalOpt, hg7_ne,
        ↓reduceIte, div_eq_mul_inv, hrec]
    · simp only [GLVCoherentExprCircuit.evalOpt, anomJ0GLVCircuit7, RatExpr.evalOpt, hg7_ne,
        ↓reduceIte, div_eq_mul_inv, hrec4]
      rw [ZMod.natCast_mod, Nat.cast_mul]; rfl
  · intro m hm4 hmn heq
    rw [hwrap m] at heq
    have h0 : (((Secp256k1.lam * m) / Secp256k1.n : ℕ) : ZMod Secp256k1.p) *
        (Secp256k1.n : ZMod Secp256k1.p) = 0 := by linear_combination -heq
    have hq0Z : (((Secp256k1.lam * m) / Secp256k1.n : ℕ) : ZMod Secp256k1.p) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hn_ne0
    have hq0 : (Secp256k1.lam * m) / Secp256k1.n = 0 := by
      have hv := congrArg ZMod.val hq0Z
      rwa [ZMod.val_natCast_of_lt (hq_lt_p m hmn), ZMod.val_zero] at hv
    have hge1 : 1 ≤ (Secp256k1.lam * m) / Secp256k1.n :=
      (Nat.le_div_iff_mul_le (by decide : 0 < Secp256k1.n)).mpr (by nlinarith)
    omega
  · set Ω := Finset.Icc 1 (Secp256k1.n - 1)
    let f : ℕ → ZMod Secp256k1.p := fun m =>
      ((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) -
        (Secp256k1.lam : ZMod Secp256k1.p) * (m : ZMod Secp256k1.p)
    have hpart : Ω.card = ∑ w ∈ Ω.image f, (Ω.filter fun m => f m = w).card := by
      have hbi : Ω = (Ω.image f).biUnion fun w => Ω.filter fun m => f m = w := by
        ext m; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hm => ⟨f m, ⟨m, hm, rfl⟩, hm, rfl⟩, fun ⟨_, _, hm, _⟩ => hm⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro a _ b _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro m h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hle : Ω.card ≤ 4 * (Ω.image f).card := by
      rw [hpart]
      calc ∑ w ∈ Ω.image f, (Ω.filter fun m => f m = w).card
          ≤ ∑ _w ∈ Ω.image f, 4 := Finset.sum_le_sum fun w _ => hfiber w
        _ = 4 * (Ω.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hΩ : Ω.card = Secp256k1.n - 1 := by rw [Nat.card_Icc]; omega
    have hbig : 4 * 2 ^ 253 < Secp256k1.n - 1 := by decide
    dsimp only [f] at hle
    omega
  · intro c m hm4 hm1n ⟨heq1, heq2⟩
    rw [hwrap m] at heq1
    rw [hwrap (m + 1)] at heq2
    set q₁ := Secp256k1.lam * m / Secp256k1.n
    set q₂ := Secp256k1.lam * (m + 1) / Secp256k1.n
    have hq_mono : q₁ ≤ q₂ := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ m))
    have hq_step : q₂ ≤ q₁ + 1 := by
      have hdm : Secp256k1.lam * m < (q₁ + 1) * Secp256k1.n := by
        have h1 : Secp256k1.n * q₁ + Secp256k1.lam * m % Secp256k1.n = Secp256k1.lam * m :=
          Nat.div_add_mod (Secp256k1.lam * m) Secp256k1.n
        have h2 := Nat.mod_lt (Secp256k1.lam * m) (by decide : 0 < Secp256k1.n)
        nlinarith
      have hlt : Secp256k1.lam * (m + 1) < (q₁ + 2) * Secp256k1.n := by nlinarith
      have hdiv_lt : q₂ < q₁ + 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < Secp256k1.n)).mpr hlt
      omega
    rcases (show q₂ = q₁ ∨ q₂ = q₁ + 1 by omega) with hqeq | hqsucc
    · have hc : c = (Secp256k1.lam : ZMod Secp256k1.p) := by
        rw [hqeq] at heq2
        push_cast at heq2
        linear_combination heq1 - heq2
      rw [hc] at heq1
      have h0 : (q₁ : ZMod Secp256k1.p) * (Secp256k1.n : ZMod Secp256k1.p) = 0 := by
        linear_combination -heq1
      have hq0Z : (q₁ : ZMod Secp256k1.p) = 0 := (mul_eq_zero.mp h0).resolve_right hn_ne0
      have hq0 : q₁ = 0 := by
        have hv := congrArg ZMod.val hq0Z
        rwa [ZMod.val_natCast_of_lt (hq_lt_p m (by omega)), ZMod.val_zero] at hv
      have hge1 : 1 ≤ q₁ := (Nat.le_div_iff_mul_le (by decide : 0 < Secp256k1.n)).mpr (by nlinarith)
      omega
    · have hc : c = (Secp256k1.lam : ZMod Secp256k1.p) - (Secp256k1.n : ZMod Secp256k1.p) := by
        rw [hqsucc] at heq2
        push_cast at heq2
        linear_combination heq1 - heq2
      rw [hc] at heq1
      have h0 : ((m : ZMod Secp256k1.p) - (q₁ : ZMod Secp256k1.p)) *
          (Secp256k1.n : ZMod Secp256k1.p) = 0 := by
        linear_combination heq1
      have hmqZ : (m : ZMod Secp256k1.p) = (q₁ : ZMod Secp256k1.p) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hn_ne0)
      have hmq : m = q₁ := by
        have hv := congrArg ZMod.val hmqZ
        rwa [ZMod.val_natCast_of_lt (by omega : m < Secp256k1.p),
             ZMod.val_natCast_of_lt (hq_lt_p m (by omega))] at hv
      have hq_lt_m : q₁ < m := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < Secp256k1.n)).mpr
        nlinarith
      omega

end Section2GLVCoherentAndWrapSlip

/-! ## Section 3: Discrete Expander Mixing Lemma, Smart `n = p` Spectral Collapse (`μ₂ → 1`), & Kernel-Certified `p = 349, R = 16` Separation -/

section Section3ExpanderMixingAndSmartCollapse

/-! ### 3A. Regular & Weighted Discrete Expander Mixing Lemma + Cholesky/DiagDom Spectral Certificates -/

/-- **Regular-Matrix Discrete Expander Mixing Lemma (`expander_mixing_lemma_of_opNorm`):**
For ANY symmetric matrix `A : Matrix (Fin R) (Fin R) ℝ` (`R ≥ 2`) with constant row-sum `d`
(`∀ i, ∑ j, A i j = d`) whose centered operator norm on `1⊥` is bounded by `λ₂` (`0 ≤ λ₂`,
`∀ v, ∑ i, v i = 0 → ∑ i, (∑ j, A i j * v j) ^ 2 ≤ λ₂ ^ 2 * ∑ i, (v i) ^ 2`), EVERY pair of
subsets `S, T : Finset (Fin R)` satisfies:
`|∑ i ∈ S, ∑ j ∈ T, A i j - (d / R) * S.card * T.card| ≤ λ₂ * √(S.card * T.card)`. -/
theorem expander_mixing_lemma_of_opNorm {R : ℕ} (hR : 2 ≤ R)
    (A : Matrix (Fin R) (Fin R) ℝ) (hSym : ∀ i j, A i j = A j i)
    (d lam₂ : ℝ) (hrow : ∀ i : Fin R, ∑ j : Fin R, A i j = d)
    (hlam : 0 ≤ lam₂)
    (hop : ∀ v : Fin R → ℝ, (∑ i : Fin R, v i = 0) →
      ∑ i : Fin R, (∑ j : Fin R, A i j * v j) ^ 2 ≤ lam₂ ^ 2 * ∑ i : Fin R, (v i) ^ 2)
    (S T : Finset (Fin R)) :
    |(∑ i ∈ S, ∑ j ∈ T, A i j) - (d / (R : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
      lam₂ * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let indS : Fin R → ℝ := fun i => if i ∈ S then 1 else 0
  let indT : Fin R → ℝ := fun j => if j ∈ T then 1 else 0
  let α : ℝ := (S.card : ℝ) / (R : ℝ)
  let β : ℝ := (T.card : ℝ) / (R : ℝ)
  let u : Fin R → ℝ := fun i => indS i - α
  let v : Fin R → ℝ := fun j => indT j - β
  have hu_sum : ∑ i : Fin R, u i = 0 := by
    simp only [u, indS, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, α]
    field_simp [hRpos.ne']; ring
  have hv_sum : ∑ j : Fin R, v j = 0 := by
    simp only [v, indT, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, β]
    field_simp [hRpos.ne']; ring
  have hST_eq : (∑ i ∈ S, ∑ j ∈ T, A i j) = ∑ i : Fin R, ∑ j : Fin R, A i j * indS i * indT j := by
    have h1 : ∀ i : Fin R, (∑ j : Fin R, A i j * indS i * indT j) =
        if i ∈ S then ∑ j ∈ T, A i j else 0 := fun i => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, indS, mul_one, indT]
        have hf : Finset.univ.filter (fun j : Fin R => j ∈ T) = T := by ext j; simp
        have hstep : (∑ j : Fin R, A i j * if j ∈ T then (1 : ℝ) else 0) =
            ∑ j : Fin R, if j ∈ T then A i j else 0 :=
          Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hstep, ← Finset.sum_filter, hf]
      · simp only [hi, ↓reduceIte, indS, mul_zero, zero_mul, Finset.sum_const_zero]
    simp_rw [h1, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun i : Fin R => i ∈ S) = S := by ext i; simp
    rw [hf]
  have hcol : ∀ j : Fin R, ∑ i : Fin R, A i j = d := fun j => by
    calc ∑ i : Fin R, A i j = ∑ i : Fin R, A j i := Finset.sum_congr rfl fun i _ => hSym i j
      _ = d := hrow j
  have hcent : (∑ i ∈ S, ∑ j ∈ T, A i j) - (d / (R : ℝ)) * (S.card : ℝ) * (T.card : ℝ) =
      ∑ i : Fin R, u i * (∑ j : Fin R, A i j * v j) := by
    rw [hST_eq]
    have hexp : (∑ i : Fin R, u i * (∑ j : Fin R, A i j * v j)) =
        (∑ i : Fin R, ∑ j : Fin R, A i j * indS i * indT j) -
        β * (∑ i : Fin R, indS i * ∑ j : Fin R, A i j) -
        α * (∑ j : Fin R, indT j * ∑ i : Fin R, A i j) +
        α * β * (∑ i : Fin R, ∑ j : Fin R, A i j) := by
      have hL : (∑ i : Fin R, u i * (∑ j : Fin R, A i j * v j)) =
          ∑ i : Fin R, ∑ j : Fin R,
            (A i j * indS i * indT j - β * (indS i * A i j) - α * (indT j * A i j) +
              α * β * A i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [u, v]; ring
      rw [hL]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : (∑ i : Fin R, ∑ j : Fin R, β * (indS i * A i j)) =
          β * ∑ i : Fin R, indS i * ∑ j : Fin R, A i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.mul_sum]
      have hs2 : (∑ i : Fin R, ∑ j : Fin R, α * (indT j * A i j)) =
          α * ∑ j : Fin R, indT j * ∑ i : Fin R, A i j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Finset.mul_sum]
      have hs3 : (∑ i : Fin R, ∑ j : Fin R, α * β * A i j) =
          α * β * ∑ i : Fin R, ∑ j : Fin R, A i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [hs1, hs2, hs3]
    rw [hexp]
    simp_rw [hrow, hcol]
    have hsumS : ∑ i : Fin R, indS i = (S.card : ℝ) := by
      simp [indS]
    have hsumT : ∑ j : Fin R, indT j = (T.card : ℝ) := by
      simp [indT]
    have h1 : (∑ i : Fin R, indS i * d) = (S.card : ℝ) * d := by rw [← Finset.sum_mul, hsumS]
    have h2 : (∑ j : Fin R, indT j * d) = (T.card : ℝ) * d := by rw [← Finset.sum_mul, hsumT]
    have h3 : (∑ _i : Fin R, d) = (R : ℝ) * d := by simp
    rw [h1, h2, h3]
    dsimp only [α, β]
    field_simp [hRpos.ne']
    ring
  rw [hcent]
  have hcs := ExpanderSpectralFloor.abs_innerR_le u (fun i => ∑ j : Fin R, A i j * v j)
  change |ExpanderSpectralFloor.innerR u (fun i => ∑ j : Fin R, A i j * v j)| ≤ _
  have hu_norm : ExpanderSpectralFloor.normSqR u ≤ (S.card : ℝ) := by
    rw [ExpanderSpectralFloor.normSqR_eq_sum_sq]
    have hexp : (∑ i : Fin R, (u i) ^ 2) = (S.card : ℝ) - (S.card : ℝ) ^ 2 / (R : ℝ) := by
      have hsq : ∀ i : Fin R, (u i) ^ 2 = indS i - 2 * α * indS i + α ^ 2 := fun i => by
        dsimp only [u]; by_cases hi : i ∈ S
        · simp [indS, hi]; ring
        · simp [indS, hi]
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsumS : ∑ i : Fin R, indS i = (S.card : ℝ) := by simp [indS]
      rw [hsumS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [α]; field_simp [hRpos.ne']; ring
    rw [hexp]
    have : 0 ≤ (S.card : ℝ) ^ 2 / (R : ℝ) := div_nonneg (sq_nonneg _) hRpos.le
    linarith
  have hv_norm : ExpanderSpectralFloor.normSqR v ≤ (T.card : ℝ) := by
    rw [ExpanderSpectralFloor.normSqR_eq_sum_sq]
    have hexp : (∑ j : Fin R, (v j) ^ 2) = (T.card : ℝ) - (T.card : ℝ) ^ 2 / (R : ℝ) := by
      have hsq : ∀ j : Fin R, (v j) ^ 2 = indT j - 2 * β * indT j + β ^ 2 := fun j => by
        dsimp only [v]; by_cases hj : j ∈ T
        · simp [indT, hj]; ring
        · simp [indT, hj]
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsumT : ∑ j : Fin R, indT j = (T.card : ℝ) := by simp [indT]
      rw [hsumT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [β]; field_simp [hRpos.ne']; ring
    rw [hexp]
    have : 0 ≤ (T.card : ℝ) ^ 2 / (R : ℝ) := div_nonneg (sq_nonneg _) hRpos.le
    linarith
  have hAv_norm : ExpanderSpectralFloor.normSqR (fun i => ∑ j : Fin R, A i j * v j) ≤
      lam₂ ^ 2 * (T.card : ℝ) := by
    rw [ExpanderSpectralFloor.normSqR_eq_sum_sq]
    have h1 := hop v hv_sum
    have h2 : ∑ i : Fin R, (v i) ^ 2 = ExpanderSpectralFloor.normSqR v :=
      (ExpanderSpectralFloor.normSqR_eq_sum_sq v).symm
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hv_norm (sq_nonneg lam₂))
  have hprod : ExpanderSpectralFloor.normSqR u *
      ExpanderSpectralFloor.normSqR (fun i => ∑ j : Fin R, A i j * v j) ≤
      lam₂ ^ 2 * ((S.card : ℝ) * (T.card : ℝ)) := by
    calc ExpanderSpectralFloor.normSqR u *
            ExpanderSpectralFloor.normSqR (fun i => ∑ j : Fin R, A i j * v j)
        ≤ (S.card : ℝ) * (lam₂ ^ 2 * (T.card : ℝ)) :=
          mul_le_mul hu_norm hAv_norm (ExpanderSpectralFloor.normSqR_nonneg _) (Nat.cast_nonneg _)
      _ = lam₂ ^ 2 * ((S.card : ℝ) * (T.card : ℝ)) := by ring
  calc |ExpanderSpectralFloor.innerR u (fun i => ∑ j : Fin R, A i j * v j)|
      ≤ Real.sqrt (ExpanderSpectralFloor.normSqR u *
          ExpanderSpectralFloor.normSqR (fun i => ∑ j : Fin R, A i j * v j)) := hcs
    _ ≤ Real.sqrt (lam₂ ^ 2 * ((S.card : ℝ) * (T.card : ℝ))) := Real.sqrt_le_sqrt hprod
    _ = lam₂ * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
        rw [Real.sqrt_mul (sq_nonneg lam₂), Real.sqrt_sq hlam]

/-- **Polarization Bilinear Bound for Weighted Symmetric Quadratic Forms:**
For ANY symmetric matrix `B` and positive weights `d i > 0`, if `|wᵀ B w| ≤ μ · (wᵀ D w)` for all
`w`, then `|uᵀ B v| ≤ μ · √(uᵀ D u) · √(vᵀ D v)` for ALL vectors `u, v`! -/
theorem weighted_bilinear_le_of_quadForm_le {R : ℕ}
    (B : Fin R → Fin R → ℝ) (hSym : ∀ i j, B i j = B j i)
    (d : Fin R → ℝ) (hd : ∀ i, 0 ≤ d i) (μ : ℝ) (hμ : 0 ≤ μ)
    (hqf : ∀ w : Fin R → ℝ,
      |∑ i : Fin R, ∑ j : Fin R, B i j * w i * w j| ≤ μ * ∑ i : Fin R, d i * (w i) ^ 2)
    (u v : Fin R → ℝ) :
    |∑ i : Fin R, ∑ j : Fin R, B i j * u i * v j| ≤
      μ * Real.sqrt (∑ i : Fin R, d i * (u i) ^ 2) * Real.sqrt (∑ i : Fin R, d i * (v i) ^ 2) := by
  let Q : (Fin R → ℝ) → (Fin R → ℝ) → ℝ := fun a b => ∑ i : Fin R, ∑ j : Fin R, B i j * a i * b j
  let N : (Fin R → ℝ) → ℝ := fun a => ∑ i : Fin R, d i * (a i) ^ 2
  have hN_nn : ∀ a, 0 ≤ N a := fun a => Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _)
  have hQ_symm : ∀ a b, Q a b = Q b a := fun a b => by
    dsimp only [Q]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hSym j i]; ring
  have hpol : ∀ a b : Fin R → ℝ,
      4 * Q a b = Q (fun i => a i + b i) (fun i => a i + b i) -
                  Q (fun i => a i - b i) (fun i => a i - b i) := fun a b => by
    have h1 : Q (fun i => a i + b i) (fun i => a i + b i) = Q a a + 2 * Q a b + Q b b := by
      have : Q (fun i => a i + b i) (fun i => a i + b i) = Q a a + Q a b + Q b a + Q b b := by
        dsimp only [Q]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [this, hQ_symm b a]; ring
    have h2 : Q (fun i => a i - b i) (fun i => a i - b i) = Q a a - 2 * Q a b + Q b b := by
      have : Q (fun i => a i - b i) (fun i => a i - b i) = Q a a - Q a b - Q b a + Q b b := by
        dsimp only [Q]
        calc (∑ i : Fin R, ∑ j : Fin R, B i j * (a i - b i) * (a j - b j))
            = ∑ i : Fin R, ∑ j : Fin R,
                (B i j * a i * a j - B i j * a i * b j - B i j * b i * a j + B i j * b i * b j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ i : Fin R, ∑ j : Fin R, B i j * a i * a j) -
              (∑ i : Fin R, ∑ j : Fin R, B i j * a i * b j) -
              (∑ i : Fin R, ∑ j : Fin R, B i j * b i * a j) +
              (∑ i : Fin R, ∑ j : Fin R, B i j * b i * b j) := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [this, hQ_symm b a]; ring
    linarith
  have hpar : ∀ a b : Fin R → ℝ,
      N (fun i => a i + b i) + N (fun i => a i - b i) = 2 * N a + 2 * N b := fun a b => by
    dsimp only [N]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpol_bound : ∀ a b : Fin R → ℝ, |Q a b| ≤ μ * (N a + N b) / 2 := fun a b => by
    have h4 : 4 * |Q a b| = |Q (fun i => a i + b i) (fun i => a i + b i) -
        Q (fun i => a i - b i) (fun i => a i - b i)| := by
      rw [← hpol a b, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have htri := abs_sub (Q (fun i => a i + b i) (fun i => a i + b i))
                         (Q (fun i => a i - b i) (fun i => a i - b i))
    have h1 : |Q (fun i => a i + b i) (fun i => a i + b i)| ≤ μ * N (fun i => a i + b i) :=
      hqf (fun i => a i + b i)
    have h2 : |Q (fun i => a i - b i) (fun i => a i - b i)| ≤ μ * N (fun i => a i - b i) :=
      hqf (fun i => a i - b i)
    have hp := hpar a b
    have hμp : μ * N (fun i => a i + b i) + μ * N (fun i => a i - b i) = 2 * μ * (N a + N b) := by
      rw [← mul_add, hp]; ring
    linarith
  by_cases hNu : N u = 0
  · have hzero : |Q u v| = 0 := by
      by_contra hne
      have hpos : 0 < |Q u v| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      set t : ℝ := (μ * N v + 1) / |Q u v| + 1
      have hnum_nn : 0 ≤ μ * N v + 1 := by linarith [mul_nonneg hμ (hN_nn v)]
      have ht1 : 1 ≤ t := by dsimp [t]; linarith [div_nonneg hnum_nn hpos.le]
      have ht : 0 < t := by linarith
      have hsc := hpol_bound (fun i => t * u i) (fun i => (1 / t) * v i)
      have hQsc : Q (fun i => t * u i) (fun i => (1 / t) * v i) = Q u v := by
        dsimp only [Q]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        calc B i j * (t * u i) * (1 / t * v j) = B i j * u i * v j * (t * (1 / t)) := by ring
          _ = B i j * u i * v j := by rw [mul_one_div_cancel ht.ne', mul_one]
      have hNa : N (fun i => t * u i) = t ^ 2 * N u := by
        dsimp only [N]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hNb : N (fun i => (1 / t) * v i) = (1 / t ^ 2) * N v := by
        dsimp only [N]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, one_div, inv_pow, ← one_div]; ring
      rw [hQsc, hNa, hNb, hNu, mul_zero, zero_add] at hsc
      have hmul : 2 * t ^ 2 * |Q u v| ≤ μ * N v := by
        have h2 : 0 < 2 * t ^ 2 := by positivity
        have hrew : μ * (1 / t ^ 2 * N v) / 2 = μ * N v / (2 * t ^ 2) := by
          rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        rw [hrew, le_div_iff₀ h2] at hsc; linarith
      have htt : t ≤ t ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_right ht1 ht.le
      have ht_ge : (μ * N v + 1) / |Q u v| ≤ t ^ 2 := le_trans (by dsimp [t]; linarith) htt
      have hcontra : μ * N v + 1 ≤ t ^ 2 * |Q u v| := (div_le_iff₀ hpos).mp ht_ge
      have hq_nn : 0 ≤ t ^ 2 * |Q u v| := mul_nonneg (sq_nonneg t) hpos.le
      linarith
    change |Q u v| ≤ μ * Real.sqrt (N u) * Real.sqrt (N v)
    rw [hzero, hNu, Real.sqrt_zero, mul_zero, zero_mul]
  · by_cases hNv : N v = 0
    · have hzero : |Q u v| = 0 := by
        by_contra hne
        have hpos : 0 < |Q u v| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        set t : ℝ := (μ * N u + 1) / |Q u v| + 1
        have hnum_nn : 0 ≤ μ * N u + 1 := by linarith [mul_nonneg hμ (hN_nn u)]
        have ht1 : 1 ≤ t := by dsimp [t]; linarith [div_nonneg hnum_nn hpos.le]
        have ht : 0 < t := by linarith
        have hsc := hpol_bound (fun i => (1 / t) * u i) (fun i => t * v i)
        have hQsc : Q (fun i => (1 / t) * u i) (fun i => t * v i) = Q u v := by
          dsimp only [Q]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          calc B i j * (1 / t * u i) * (t * v j) = B i j * u i * v j * (t * (1 / t)) := by ring
            _ = B i j * u i * v j := by rw [mul_one_div_cancel ht.ne', mul_one]
        have hNa : N (fun i => (1 / t) * u i) = (1 / t ^ 2) * N u := by
          dsimp only [N]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, one_div, inv_pow, ← one_div]; ring
        have hNb : N (fun i => t * v i) = t ^ 2 * N v := by
          dsimp only [N]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hQsc, hNa, hNb, hNv, mul_zero, add_zero] at hsc
        have hmul : 2 * t ^ 2 * |Q u v| ≤ μ * N u := by
          have h2 : 0 < 2 * t ^ 2 := by positivity
          have hrew : μ * (1 / t ^ 2 * N u) / 2 = μ * N u / (2 * t ^ 2) := by
            rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
          rw [hrew, le_div_iff₀ h2] at hsc; linarith
        have htt : t ≤ t ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_right ht1 ht.le
        have ht_ge : (μ * N u + 1) / |Q u v| ≤ t ^ 2 := le_trans (by dsimp [t]; linarith) htt
        have hcontra : μ * N u + 1 ≤ t ^ 2 * |Q u v| := (div_le_iff₀ hpos).mp ht_ge
        have hq_nn : 0 ≤ t ^ 2 * |Q u v| := mul_nonneg (sq_nonneg t) hpos.le
        linarith
      change |Q u v| ≤ μ * Real.sqrt (N u) * Real.sqrt (N v)
      rw [hzero, hNv, Real.sqrt_zero, mul_zero]
    · have hNu_pos : 0 < N u := lt_of_le_of_ne (hN_nn u) (Ne.symm hNu)
      have hNv_pos : 0 < N v := lt_of_le_of_ne (hN_nn v) (Ne.symm hNv)
      set su : ℝ := Real.sqrt (N u)
      set sv : ℝ := Real.sqrt (N v)
      have hsu : 0 < su := Real.sqrt_pos.mpr hNu_pos
      have hsv : 0 < sv := Real.sqrt_pos.mpr hNv_pos
      have hsc := hpol_bound (fun i => sv * u i) (fun i => su * v i)
      have hQsc : Q (fun i => sv * u i) (fun i => su * v i) = su * sv * Q u v := by
        dsimp only [Q]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hNa : N (fun i => sv * u i) = N v * N u := by
        dsimp only [N]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsqv : sv ^ 2 = N v := Real.sq_sqrt hNv_pos.le
        rw [mul_pow, hsqv]; ring
      have hNb : N (fun i => su * v i) = N u * N v := by
        dsimp only [N]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsqu : su ^ 2 = N u := Real.sq_sqrt hNu_pos.le
        rw [mul_pow, hsqu]; ring
      rw [hQsc, abs_mul, abs_of_pos (mul_pos hsu hsv), hNa, hNb] at hsc
      have hprod : N u * N v = (su * sv) * (su * sv) := by
        have h1 : su * su = N u := Real.mul_self_sqrt hNu_pos.le
        have h2 : sv * sv = N v := Real.mul_self_sqrt hNv_pos.le
        nlinarith
      have hmul_eq : μ * (N v * N u + N u * N v) / 2 = su * sv * (μ * su * sv) := by
        rw [mul_comm (N v) (N u), hprod]; ring
      have hle : su * sv * |Q u v| ≤ su * sv * (μ * su * sv) := by linarith
      exact le_of_mul_le_mul_left hle (mul_pos hsu hsv)

/-- **Weighted General-Degree Expander Mixing Lemma (`weighted_expander_mixing_lemma`):**
For ANY symmetric matrix `S : Fin R → Fin R → ℝ` with nonnegative row-sums `d i = ∑ j, S i j`,
total weight `V`, and centered quadratic spectral bound `μ ≥ 0`:
for EVERY pair of room subsets `A, B : Finset (Fin R)`,
`|∑ i ∈ A, ∑ j ∈ B, S i j - (vol A * vol B) / V| ≤ μ * √(vol A * vol B)`! -/
theorem weighted_expander_mixing_lemma {R : ℕ}
    (S : Fin R → Fin R → ℝ) (hSym : ∀ i j, S i j = S j i)
    (d : Fin R → ℝ) (hd_nn : ∀ i, 0 ≤ d i) (V : ℝ)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hqf : ∀ w : Fin R → ℝ,
      |∑ i : Fin R, ∑ j : Fin R, (S i j - d i * d j / V) * w i * w j| ≤
        μ * ∑ i : Fin R, d i * (w i) ^ 2)
    (A B : Finset (Fin R)) :
    |(∑ i ∈ A, ∑ j ∈ B, S i j) - (∑ i ∈ A, d i) * (∑ j ∈ B, d j) / V| ≤
      μ * Real.sqrt ((∑ i ∈ A, d i) * (∑ j ∈ B, d j)) := by
  let indA : Fin R → ℝ := fun i => if i ∈ A then 1 else 0
  let indB : Fin R → ℝ := fun j => if j ∈ B then 1 else 0
  let M : Fin R → Fin R → ℝ := fun i j => S i j - d i * d j / V
  have hMsym : ∀ i j, M i j = M j i := fun i j => by dsimp only [M]; rw [hSym i j]; ring
  have hbil := weighted_bilinear_le_of_quadForm_le M hMsym d hd_nn μ hμ hqf indA indB
  have hLHS : (∑ i : Fin R, ∑ j : Fin R, M i j * indA i * indB j) =
      (∑ i ∈ A, ∑ j ∈ B, S i j) - (∑ i ∈ A, d i) * (∑ j ∈ B, d j) / V := by
    have hsplit : (∑ i : Fin R, ∑ j : Fin R, M i j * indA i * indB j) =
        (∑ i : Fin R, ∑ j : Fin R, S i j * indA i * indB j) -
        (∑ i : Fin R, ∑ j : Fin R, (d i * d j / V) * indA i * indB j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [M]; ring
    rw [hsplit]
    congr 1
    · have h1 : ∀ i : Fin R, (∑ j : Fin R, S i j * indA i * indB j) =
          if i ∈ A then ∑ j ∈ B, S i j else 0 := fun i => by
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceIte, indA, mul_one, indB]
          have hstep : (∑ j : Fin R, S i j * if j ∈ B then (1 : ℝ) else 0) =
              ∑ j : Fin R, if j ∈ B then S i j else 0 :=
            Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [hstep, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun j : Fin R => j ∈ B) = B := by ext j; simp
          rw [hf]
        · simp only [hi, ↓reduceIte, indA, mul_zero, zero_mul, Finset.sum_const_zero]
      simp_rw [h1, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i : Fin R => i ∈ A) = A := by ext i; simp
      rw [hf]
    · have h1 : (∑ i : Fin R, ∑ j : Fin R, (d i * d j / V) * indA i * indB j) =
          (∑ i : Fin R, d i * indA i) * (∑ j : Fin R, d j * indB j) / V := by
        rw [Finset.sum_mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have hA : (∑ i : Fin R, d i * indA i) = ∑ i ∈ A, d i := by
        have hstep : (∑ i : Fin R, d i * indA i) = ∑ i : Fin R, if i ∈ A then d i else 0 :=
          Finset.sum_congr rfl fun i _ => by dsimp only [indA]; split_ifs <;> ring
        rw [hstep, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun i : Fin R => i ∈ A) = A := by ext i; simp
        rw [hf]
      have hB : (∑ j : Fin R, d j * indB j) = ∑ j ∈ B, d j := by
        have hstep : (∑ j : Fin R, d j * indB j) = ∑ j : Fin R, if j ∈ B then d j else 0 :=
          Finset.sum_congr rfl fun j _ => by dsimp only [indB]; split_ifs <;> ring
        rw [hstep, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun j : Fin R => j ∈ B) = B := by ext j; simp
        rw [hf]
      rw [hA, hB]
  have hvolA : (∑ i : Fin R, d i * (indA i) ^ 2) = ∑ i ∈ A, d i := by
    have hstep : (∑ i : Fin R, d i * (indA i) ^ 2) = ∑ i : Fin R, if i ∈ A then d i else 0 :=
      Finset.sum_congr rfl fun i _ => by dsimp only [indA]; split_ifs <;> ring
    rw [hstep, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun i : Fin R => i ∈ A) = A := by ext i; simp
    rw [hf]
  have hvolB : (∑ j : Fin R, d j * (indB j) ^ 2) = ∑ j ∈ B, d j := by
    have hstep : (∑ j : Fin R, d j * (indB j) ^ 2) = ∑ j : Fin R, if j ∈ B then d j else 0 :=
      Finset.sum_congr rfl fun j _ => by dsimp only [indB]; split_ifs <;> ring
    rw [hstep, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun j : Fin R => j ∈ B) = B := by ext j; simp
    rw [hf]
  rw [hLHS, hvolA, hvolB] at hbil
  have hnnA : 0 ≤ ∑ i ∈ A, d i := Finset.sum_nonneg fun i _ => hd_nn i
  rw [mul_assoc, ← Real.sqrt_mul hnnA] at hbil
  exact hbil

/-- **Exact Integer Cholesky + Symmetric Diagonal Dominance Spectral Certificate Soundness
(`weighted_spectral_bound_of_cholesky_diagDom`):**
Given a symmetric integer matrix `S : Fin R → Fin R → ℤ` with row sums `d : Fin R → ℤ`, total
weight `V > 0`, rational spectral bound `num / den` (`den > 0`), integer scale `K > 0`, and integer
Cholesky matrices `Lp, Lm : Fin R → Fin R → ℤ` such that the residual matrices
`K² · (num · V · D ∓ den · (V · S - d dᵀ)) - L Lᵀ` are diagonally dominant, certifies
`|wᵀ (S - d dᵀ / V) w| ≤ (num / den) · (wᵀ D w)` for EVERY `w : Fin R → ℝ`! -/
theorem weighted_spectral_bound_of_cholesky_diagDom {R : ℕ}
    (S : Fin R → Fin R → ℤ) (hSym : ∀ i j, S i j = S j i)
    (d : Fin R → ℤ) (V num den K : ℤ) (hV : 0 < V) (hden : 0 < den) (hK : 0 < K)
    (Lp Lm : Fin R → Fin R → ℤ)
    (hDomP : ∀ i : Fin R,
      let E : Fin R → Fin R → ℤ := fun a b =>
        K ^ 2 * ((if a = b then num * V * d a else 0) - den * (V * S a b - d a * d b)) -
        ∑ k : Fin R, Lp a k * Lp b k
      ∑ j : Fin R, |E i j| ≤ 2 * E i i)
    (hDomM : ∀ i : Fin R,
      let E : Fin R → Fin R → ℤ := fun a b =>
        K ^ 2 * ((if a = b then num * V * d a else 0) + den * (V * S a b - d a * d b)) -
        ∑ k : Fin R, Lm a k * Lm b k
      ∑ j : Fin R, |E i j| ≤ 2 * E i i)
    (w : Fin R → ℝ) :
    |∑ i : Fin R, ∑ j : Fin R, ((S i j : ℝ) - (d i : ℝ) * (d j : ℝ) / (V : ℝ)) * w i * w j| ≤
      ((num : ℝ) / (den : ℝ)) * ∑ i : Fin R, (d i : ℝ) * (w i) ^ 2 := by
  have hVR : (0 : ℝ) < (V : ℝ) := Int.cast_pos.mpr hV
  have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  have hKR : (0 : ℝ) < (K : ℝ) := Int.cast_pos.mpr hK
  have hK2R : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKR
  have hcert : ∀ (sgn : ℤ) (L : Fin R → Fin R → ℤ),
      (∀ i : Fin R,
        let E : Fin R → Fin R → ℤ := fun a b =>
          K ^ 2 * ((if a = b then num * V * d a else 0) + sgn * den * (V * S a b - d a * d b)) -
          ∑ k : Fin R, L a k * L b k
        ∑ j : Fin R, |E i j| ≤ 2 * E i i) →
      0 ≤ (num : ℝ) * (V : ℝ) * (∑ i : Fin R, (d i : ℝ) * (w i) ^ 2) +
          (sgn : ℝ) * (den : ℝ) *
            (∑ i : Fin R, ∑ j : Fin R, ((V : ℝ) * (S i j : ℝ) - (d i : ℝ) * (d j : ℝ)) * w i * w j) := by
    intro sgn L hDom
    let E : Fin R → Fin R → ℤ := fun a b =>
      K ^ 2 * ((if a = b then num * V * d a else 0) + sgn * den * (V * S a b - d a * d b)) -
      ∑ k : Fin R, L a k * L b k
    let ER : Fin R → Fin R → ℝ := fun a b => (E a b : ℝ)
    have hEsym : ∀ i j, ER i j = ER j i := fun i j => by
      dsimp only [ER, E]
      congr 1
      have h1 : (if i = j then num * V * d i else (0 : ℤ)) = if j = i then num * V * d j else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
      have h2 : V * S i j - d i * d j = V * S j i - d j * d i := by rw [hSym i j]; ring
      have h3 : (∑ k : Fin R, L i k * L j k) = ∑ k : Fin R, L j k * L i k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [h1, h2, h3]
    have hEdom : ∀ i, ∑ j : Fin R, |ER i j| ≤ 2 * ER i i := fun i => by
      have hZ := hDom i
      have hcast : ((∑ j : Fin R, |E i j| : ℤ) : ℝ) ≤ ((2 * E i i : ℤ) : ℝ) := by exact_mod_cast hZ
      simpa only [ER, Int.cast_sum, Int.cast_abs, Int.cast_mul, Int.cast_ofNat] using hcast
    have hqf := symmetric_diagDom_quadForm_nonneg ER hEsym hEdom w
    have hL_nn : 0 ≤ ∑ k : Fin R, (∑ i : Fin R, (L i k : ℝ) * w i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hL_eq : (∑ i : Fin R, ∑ j : Fin R, (∑ k : Fin R, (L i k : ℝ) * (L j k : ℝ)) * w i * w j) =
        ∑ k : Fin R, (∑ i : Fin R, (L i k : ℝ) * w i) ^ 2 := by
      calc (∑ i : Fin R, ∑ j : Fin R, (∑ k : Fin R, (L i k : ℝ) * (L j k : ℝ)) * w i * w j)
          = ∑ i : Fin R, ∑ j : Fin R, ∑ k : Fin R, ((L i k : ℝ) * w i) * ((L j k : ℝ) * w j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin R, ∑ k : Fin R, ∑ j : Fin R, ((L i k : ℝ) * w i) * ((L j k : ℝ) * w j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin R, ∑ i : Fin R, ∑ j : Fin R, ((L i k : ℝ) * w i) * ((L j k : ℝ) * w j) :=
            Finset.sum_comm
        _ = ∑ k : Fin R, (∑ i : Fin R, (L i k : ℝ) * w i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have hD_eq : (∑ i : Fin R, ∑ j : Fin R,
        (if i = j then (num : ℝ) * (V : ℝ) * (d i : ℝ) else 0) * w i * w j) =
        (num : ℝ) * (V : ℝ) * ∑ i : Fin R, (d i : ℝ) * (w i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstep : ∀ j : Fin R,
          (if i = j then (num : ℝ) * (V : ℝ) * (d i : ℝ) else 0) * w i * w j =
          if j = i then (num : ℝ) * (V : ℝ) * ((d i : ℝ) * (w i) ^ 2) else 0 := fun j => by
        by_cases hij : i = j
        · subst hij; simp [sq]; ring
        · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
      simp_rw [hstep]; simp
    have hE_exp : (∑ i : Fin R, ∑ j : Fin R, ER i j * w i * w j) =
        (K : ℝ) ^ 2 * ((num : ℝ) * (V : ℝ) * (∑ i : Fin R, (d i : ℝ) * (w i) ^ 2) +
          (sgn : ℝ) * (den : ℝ) *
            (∑ i : Fin R, ∑ j : Fin R, ((V : ℝ) * (S i j : ℝ) - (d i : ℝ) * (d j : ℝ)) * w i * w j)) -
        ∑ k : Fin R, (∑ i : Fin R, (L i k : ℝ) * w i) ^ 2 := by
      have hterm : ∀ i j : Fin R, ER i j * w i * w j =
          (K : ℝ) ^ 2 * ((if i = j then (num : ℝ) * (V : ℝ) * (d i : ℝ) else 0) * w i * w j +
            (sgn : ℝ) * (den : ℝ) *
              (((V : ℝ) * (S i j : ℝ) - (d i : ℝ) * (d j : ℝ)) * w i * w j)) -
          (∑ k : Fin R, (L i k : ℝ) * (L j k : ℝ)) * w i * w j := fun i j => by
        dsimp only [ER, E]
        by_cases hij : i = j <;> simp [hij] <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hD_eq, hL_eq]
      congr 1
      have hpull : (∑ i : Fin R, ∑ j : Fin R,
          (sgn : ℝ) * (den : ℝ) * (((V : ℝ) * (S i j : ℝ) - (d i : ℝ) * (d j : ℝ)) * w i * w j)) =
          (sgn : ℝ) * (den : ℝ) *
            ∑ i : Fin R, ∑ j : Fin R, ((V : ℝ) * (S i j : ℝ) - (d i : ℝ) * (d j : ℝ)) * w i * w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [hpull]
    rw [hE_exp] at hqf
    exact nonneg_of_mul_nonneg_right (by linarith) hK2R
  have hP := hcert (-1) Lp (by
    intro i; simpa [neg_mul, sub_eq_add_neg] using hDomP i)
  have hM := hcert 1 Lm (by
    intro i; simpa [one_mul] using hDomM i)
  have hscale : (∑ i : Fin R, ∑ j : Fin R,
      ((V : ℝ) * (S i j : ℝ) - (d i : ℝ) * (d j : ℝ)) * w i * w j) =
      (V : ℝ) * ∑ i : Fin R, ∑ j : Fin R,
        ((S i j : ℝ) - (d i : ℝ) * (d j : ℝ) / (V : ℝ)) * w i * w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ((V : ℝ) * (S i j : ℝ) - (d i : ℝ) * (d j : ℝ)) * w i * w j
        = ((V : ℝ) * (S i j : ℝ) - (d i : ℝ) * (d j : ℝ) * ((V : ℝ) / (V : ℝ))) * w i * w j := by
            rw [div_self hVR.ne', mul_one]
      _ = (V : ℝ) * (((S i j : ℝ) - (d i : ℝ) * (d j : ℝ) / (V : ℝ)) * w i * w j) := by ring
  rw [hscale] at hP hM
  have habs_mul : (den : ℝ) * (V : ℝ) *
      |∑ i : Fin R, ∑ j : Fin R, ((S i j : ℝ) - (d i : ℝ) * (d j : ℝ) / (V : ℝ)) * w i * w j| ≤
      (num : ℝ) * (V : ℝ) * (∑ i : Fin R, (d i : ℝ) * (w i) ^ 2) := by
    have h1 : (den : ℝ) * ((V : ℝ) *
        ∑ i : Fin R, ∑ j : Fin R, ((S i j : ℝ) - (d i : ℝ) * (d j : ℝ) / (V : ℝ)) * w i * w j) ≤
        (num : ℝ) * (V : ℝ) * ∑ i : Fin R, (d i : ℝ) * (w i) ^ 2 := by
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hP; linarith
    have h2 : -((num : ℝ) * (V : ℝ) * ∑ i : Fin R, (d i : ℝ) * (w i) ^ 2) ≤
        (den : ℝ) * ((V : ℝ) *
          ∑ i : Fin R, ∑ j : Fin R, ((S i j : ℝ) - (d i : ℝ) * (d j : ℝ) / (V : ℝ)) * w i * w j) := by
      simp only [Int.cast_one, one_mul] at hM; linarith
    have hdenV : 0 < (den : ℝ) * (V : ℝ) := mul_pos hdenR hVR
    rw [← abs_of_pos hdenV, ← abs_mul, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdenV_pos : 0 < (den : ℝ) * (V : ℝ) := mul_pos hdenR hVR
  have hfinal : |∑ i : Fin R, ∑ j : Fin R, ((S i j : ℝ) - (d i : ℝ) * (d j : ℝ) / (V : ℝ)) * w i * w j| ≤
      ((num : ℝ) * (V : ℝ) * (∑ i : Fin R, (d i : ℝ) * (w i) ^ 2)) / ((den : ℝ) * (V : ℝ)) :=
    (le_div_iff₀' hdenV_pos).mpr habs_mul
  have hsimp : ((num : ℝ) * (V : ℝ) * (∑ i : Fin R, (d i : ℝ) * (w i) ^ 2)) / ((den : ℝ) * (V : ℝ)) =
      ((num : ℝ) / (den : ℝ)) * ∑ i : Fin R, (d i : ℝ) * (w i) ^ 2 := by
    rw [mul_div_right_comm, mul_div_mul_right _ _ hVR.ne']
  rwa [hsimp] at hfinal

/-- **Regular Centered Operator-Norm Cholesky + DiagDom Certificate
(`centered_opNorm_le_of_cholesky_diagDom`):**
Direct specialization for any symmetric `d`-regular integer matrix `S : Fin R → Fin R → ℤ`:
if `Lp, Lm` certify `μ = num / den` with `d_i = d` and `V = R · d`, then EVERY mean-zero vector
`v` satisfies BOTH `|vᵀ S v| ≤ (num / den) * d * ‖v‖₂²` AND `‖S *ᵥ v‖₂² ≤ ((num / den) * d)² * ‖v‖₂²`! -/
theorem centered_opNorm_le_of_cholesky_diagDom {R : ℕ} (hR : 1 ≤ R)
    (S : Fin R → Fin R → ℤ) (hSym : ∀ i j, S i j = S j i)
    (d num den K : ℤ) (hd : 0 < d) (hnum : 0 ≤ num) (hden : 0 < den) (hK : 0 < K)
    (Lp Lm : Fin R → Fin R → ℤ)
    (hDomP : ∀ i : Fin R,
      let E : Fin R → Fin R → ℤ := fun a b =>
        K ^ 2 * ((if a = b then num * ((R : ℤ) * d) * d else 0) -
          den * (((R : ℤ) * d) * S a b - d * d)) -
        ∑ k : Fin R, Lp a k * Lp b k
      ∑ j : Fin R, |E i j| ≤ 2 * E i i)
    (hDomM : ∀ i : Fin R,
      let E : Fin R → Fin R → ℤ := fun a b =>
        K ^ 2 * ((if a = b then num * ((R : ℤ) * d) * d else 0) +
          den * (((R : ℤ) * d) * S a b - d * d)) -
        ∑ k : Fin R, Lm a k * Lm b k
      ∑ j : Fin R, |E i j| ≤ 2 * E i i)
    (v : Fin R → ℝ) (hv : ∑ i : Fin R, v i = 0) :
    ∑ i : Fin R, (∑ j : Fin R, (S i j : ℝ) * v j) ^ 2 ≤
      (((num : ℝ) / (den : ℝ)) * (d : ℝ)) ^ 2 * ∑ i : Fin R, (v i) ^ 2 := by
  have hV : (0 : ℤ) < (R : ℤ) * d := mul_pos (by omega) hd
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hμ_nn : 0 ≤ (num : ℝ) / (den : ℝ) := div_nonneg hnumR (Int.cast_pos.mpr hden).le
  have hqf := weighted_spectral_bound_of_cholesky_diagDom S hSym (fun _ => d) ((R : ℤ) * d)
    num den K hV hden hK Lp Lm hDomP hDomM
  let M : Fin R → Fin R → ℝ := fun i j =>
    (S i j : ℝ) - (d : ℝ) * (d : ℝ) / (((R : ℤ) * d : ℤ) : ℝ)
  have hMsym : ∀ i j, M i j = M j i := fun i j => by dsimp only [M]; rw [hSym i j]
  let w : Fin R → ℝ := fun i => ∑ j : Fin R, (S i j : ℝ) * v j
  have hbil := weighted_bilinear_le_of_quadForm_le M hMsym (fun _ => (d : ℝ))
    (fun _ => hdR.le) ((num : ℝ) / (den : ℝ)) hμ_nn hqf w v
  have hLHS : (∑ i : Fin R, ∑ j : Fin R, M i j * w i * v j) = ∑ i : Fin R, (w i) ^ 2 := by
    have hsplit : (∑ i : Fin R, ∑ j : Fin R, M i j * w i * v j) =
        (∑ i : Fin R, ∑ j : Fin R, (S i j : ℝ) * w i * v j) -
        ((d : ℝ) * (d : ℝ) / (((R : ℤ) * d : ℤ) : ℝ)) * (∑ i : Fin R, w i) * (∑ j : Fin R, v j) := by
      have h1 : ∀ i j : Fin R, M i j * w i * v j =
          (S i j : ℝ) * w i * v j - ((d : ℝ) * (d : ℝ) / (((R : ℤ) * d : ℤ) : ℝ)) * (w i * v j) :=
        fun i j => by dsimp only [M]; ring
      simp_rw [h1, Finset.sum_sub_distrib]
      congr 1
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hsplit, hv, mul_zero, sub_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow_w : (∑ j : Fin R, (S i j : ℝ) * w i * v j) = w i * ∑ j : Fin R, (S i j : ℝ) * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrow_w]; dsimp only [w]; ring
  rw [hLHS] at hbil
  have hw_nn : 0 ≤ ∑ i : Fin R, (w i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv_nn : 0 ≤ ∑ i : Fin R, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpullW : ∑ i : Fin R, (d : ℝ) * (w i) ^ 2 = (d : ℝ) * ∑ i : Fin R, (w i) ^ 2 := by
    rw [Finset.mul_sum]
  have hpullV : ∑ i : Fin R, (d : ℝ) * (v i) ^ 2 = (d : ℝ) * ∑ i : Fin R, (v i) ^ 2 := by
    rw [Finset.mul_sum]
  rw [hpullW, hpullV, Real.sqrt_mul hdR.le, Real.sqrt_mul hdR.le, abs_of_nonneg hw_nn] at hbil
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hdR.le
  have hclean : (∑ i : Fin R, (w i) ^ 2) ≤
      (((num : ℝ) / (den : ℝ)) * (d : ℝ)) *
        Real.sqrt (∑ i : Fin R, (w i) ^ 2) * Real.sqrt (∑ i : Fin R, (v i) ^ 2) := by
    have hrearr : (num : ℝ) / (den : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (∑ i : Fin R, (w i) ^ 2)) *
        (Real.sqrt (d : ℝ) * Real.sqrt (∑ i : Fin R, (v i) ^ 2)) =
        ((num : ℝ) / (den : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))) *
          Real.sqrt (∑ i : Fin R, (w i) ^ 2) * Real.sqrt (∑ i : Fin R, (v i) ^ 2) := by ring
    rw [hrearr, hsq] at hbil
    exact hbil
  by_cases hw0 : ∑ i : Fin R, (w i) ^ 2 = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ∑ i : Fin R, (w i) ^ 2 := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    have hsw_pos : 0 < Real.sqrt (∑ i : Fin R, (w i) ^ 2) := Real.sqrt_pos.mpr hw_pos
    have h1 : Real.sqrt (∑ i : Fin R, (w i) ^ 2) * Real.sqrt (∑ i : Fin R, (w i) ^ 2) ≤
        ((((num : ℝ) / (den : ℝ)) * (d : ℝ)) * Real.sqrt (∑ i : Fin R, (v i) ^ 2)) *
          Real.sqrt (∑ i : Fin R, (w i) ^ 2) := by
      rw [Real.mul_self_sqrt hw_nn]; linarith
    have h2 : Real.sqrt (∑ i : Fin R, (w i) ^ 2) ≤
        (((num : ℝ) / (den : ℝ)) * (d : ℝ)) * Real.sqrt (∑ i : Fin R, (v i) ^ 2) :=
      le_of_mul_le_mul_right h1 hsw_pos
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt hw_nn, mul_pow, Real.sq_sqrt hv_nn] at h3
    exact h3

/-! ### 3B. Smart's Anomalous `n = p` Non-Expansion Theorem (`smart_anomalous_shift_rayleigh_ge`) -/

/-- Symmetrized contiguous-room shift operator `T_s` on `Fin R` (`r ↦ (r ± s) % R`), modeling
Smart's lifted `n = p` additive shift `φ(P ± G) = φ(P) ± φ(G)` on `R` contiguous rooms! -/
noncomputable def smartShiftMat (R s : ℕ) : Matrix (Fin R) (Fin R) ℝ :=
  Matrix.of fun i j =>
    (if j.val = (i.val + s) % R then (1 / 2 : ℝ) else 0) +
    (if i.val = (j.val + s) % R then (1 / 2 : ℝ) else 0)

theorem smartShiftMat_symm (R s : ℕ) (i j : Fin R) :
    smartShiftMat R s i j = smartShiftMat R s j i := by
  simp only [smartShiftMat, Matrix.of_apply, add_comm]

theorem smartShiftMat_rowSum {R : ℕ} (hR : 1 ≤ R) (s : ℕ) (i : Fin R) :
    ∑ j : Fin R, smartShiftMat R s i j = 1 := by
  have hRpos : 0 < R := by omega
  simp only [smartShiftMat, Matrix.of_apply, Finset.sum_add_distrib]
  let j₁ : Fin R := ⟨(i.val + s) % R, Nat.mod_lt _ hRpos⟩
  let j₂ : Fin R := ⟨(i.val + (R - s % R)) % R, Nat.mod_lt _ hRpos⟩
  have h1 : (∑ j : Fin R, if j.val = (i.val + s) % R then (1 / 2 : ℝ) else 0) = 1 / 2 := by
    have heq : ∀ j : Fin R, (if j.val = (i.val + s) % R then (1 / 2 : ℝ) else 0) =
        if j = j₁ then (1 / 2 : ℝ) else 0 := fun j => by
      by_cases h : j = j₁
      · subst h; simp [j₁]
      · have hne : j.val ≠ (i.val + s) % R := fun hv => h (Fin.ext hv)
        simp [h, hne]
    simp_rw [heq]; simp
  have h2 : (∑ j : Fin R, if i.val = (j.val + s) % R then (1 / 2 : ℝ) else 0) = 1 / 2 := by
    have hiff : ∀ j : Fin R, i.val = (j.val + s) % R ↔ j = j₂ := fun j => by
      have hi_lt : i.val < R := i.isLt
      have hj_lt : j.val < R := j.isLt
      have hs_lt : s % R < R := Nat.mod_lt s hRpos
      constructor
      · intro h
        apply Fin.ext
        dsimp only [j₂]
        have hstep : (j.val + s % R) % R = i.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h.symm
        have hsum : (i.val + (R - s % R)) % R = ((j.val + s % R) % R + (R - s % R)) % R := by
          rw [hstep]
        rw [hsum, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hadd : j.val + s % R + (R - s % R) = j.val + R := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
      · intro h; subst h
        dsimp only [j₂]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hadd : i.val + (R - s % R) + s = i.val + R + (s - s % R) := by
          have : s % R ≤ s := Nat.mod_le s R
          omega
        have hdiv : R ∣ (s - s % R) := by
          have hdm := Nat.div_add_mod s R
          exact ⟨s / R, by omega⟩
        rcases hdiv with ⟨q, hq⟩
        rw [hadd, hq, show i.val + R + R * q = i.val + R * (1 + q) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi_lt]
    have heq : ∀ j : Fin R, (if i.val = (j.val + s) % R then (1 / 2 : ℝ) else 0) =
        if j = j₂ then (1 / 2 : ℝ) else 0 := fun j => by
      simp only [hiff j]
    simp_rw [heq]; simp
  rw [h1, h2]; norm_num

/-- Fundamental mean-zero cosine wave `cos(2 π r / R)` on `Fin R`. -/
noncomputable def cosWave (R : ℕ) (r : Fin R) : ℝ :=
  Real.cos (2 * Real.pi * (r.val : ℝ) / (R : ℝ))

theorem cosWave_sum_zero {R : ℕ} (hR : 2 ≤ R) : ∑ r : Fin R, cosWave R r = 0 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / (R : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hRpos]
    have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    nlinarith [Real.pi_pos]
  have h2sin_ne : 2 * Real.sin (Real.pi / (R : ℝ)) ≠ 0 := by linarith
  have htel : (∑ r : Fin R, cosWave R r) * (2 * Real.sin (Real.pi / (R : ℝ))) = 0 := by
    unfold cosWave
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.cos (2 * Real.pi * (k : ℝ) / (R : ℝ))),
      Finset.sum_mul]
    have hterm : ∀ k : ℕ,
        Real.cos (2 * Real.pi * (k : ℝ) / (R : ℝ)) * (2 * Real.sin (Real.pi / (R : ℝ))) =
        Real.sin ((2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi / (R : ℝ)) -
        Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (R : ℝ)) := fun k => by
      have h := Real.sin_add (2 * Real.pi * (k : ℝ) / (R : ℝ)) (Real.pi / (R : ℝ))
      have h' := Real.sin_sub (2 * Real.pi * (k : ℝ) / (R : ℝ)) (Real.pi / (R : ℝ))
      have h1 : 2 * Real.pi * (k : ℝ) / (R : ℝ) + Real.pi / (R : ℝ) =
          (2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi / (R : ℝ) := by push_cast; ring
      have h2 : 2 * Real.pi * (k : ℝ) / (R : ℝ) - Real.pi / (R : ℝ) =
          (2 * (k : ℝ) - 1) * Real.pi / (R : ℝ) := by ring
      rw [h1] at h; rw [h2] at h'
      linarith
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k : ℕ => Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (R : ℝ))) R]
    have htop : (2 * (R : ℝ) - 1) * Real.pi / (R : ℝ) =
        (-(Real.pi / (R : ℝ))) + 2 * Real.pi := by field_simp [hRpos.ne']; ring
    have hbot : (2 * ((0 : ℕ) : ℝ) - 1) * Real.pi / (R : ℝ) = -(Real.pi / (R : ℝ)) := by
      simp [neg_div]
    rw [htop, hbot, Real.sin_add_two_pi, sub_self]
  exact (mul_eq_zero.mp htel).resolve_right h2sin_ne

theorem cosWave_normSq_pos {R : ℕ} (hR : 1 ≤ R) : 0 < ∑ r : Fin R, (cosWave R r) ^ 2 := by
  have h0 : (1 : ℝ) ≤ (cosWave R ⟨0, hR⟩) ^ 2 := by simp [cosWave]
  have hle : (cosWave R ⟨0, hR⟩) ^ 2 ≤ ∑ r : Fin R, (cosWave R r) ^ 2 :=
    Finset.single_le_sum (f := fun r : Fin R => (cosWave R r) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨0, hR⟩ : Fin R))
  linarith

/-- Exact eigenvector theorem: `smartShiftMat R s *ᵥ cosWave R = cos(2π s / R) • cosWave R`! -/
theorem smartShiftMat_mulVec_cosWave {R : ℕ} (hR : 1 ≤ R) (s : ℕ) (i : Fin R) :
    ∑ j : Fin R, smartShiftMat R s i j * cosWave R j =
      Real.cos (2 * Real.pi * (s : ℝ) / (R : ℝ)) * cosWave R i := by
  have hRpos : 0 < R := by omega
  have hRposR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hRpos
  let j₁ : Fin R := ⟨(i.val + s) % R, Nat.mod_lt _ hRpos⟩
  let j₂ : Fin R := ⟨(i.val + (R - s % R)) % R, Nat.mod_lt _ hRpos⟩
  have hsplit : (∑ j : Fin R, smartShiftMat R s i j * cosWave R j) =
      (1 / 2 : ℝ) * cosWave R j₁ + (1 / 2 : ℝ) * cosWave R j₂ := by
    simp only [smartShiftMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · have heq : ∀ j : Fin R,
          (if j.val = (i.val + s) % R then (1 / 2 : ℝ) else 0) * cosWave R j =
          if j = j₁ then (1 / 2 : ℝ) * cosWave R j₁ else 0 := fun j => by
        by_cases h : j = j₁
        · subst h; simp [j₁]
        · have hne : j.val ≠ (i.val + s) % R := fun hv => h (Fin.ext hv)
          simp [h, hne]
      simp_rw [heq]; simp
    · have hiff : ∀ j : Fin R, i.val = (j.val + s) % R ↔ j = j₂ := fun j => by
        have hi_lt : i.val < R := i.isLt
        have hj_lt : j.val < R := j.isLt
        have hs_lt : s % R < R := Nat.mod_lt s hRpos
        constructor
        · intro h
          apply Fin.ext; dsimp only [j₂]
          have hstep : (j.val + s % R) % R = i.val := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h.symm
          have hsum : (i.val + (R - s % R)) % R = ((j.val + s % R) % R + (R - s % R)) % R := by
            rw [hstep]
          rw [hsum, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hadd : j.val + s % R + (R - s % R) = j.val + R := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
        · intro h; subst h; dsimp only [j₂]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hadd : i.val + (R - s % R) + s = i.val + R + (s - s % R) := by
            have : s % R ≤ s := Nat.mod_le s R; omega
          have hdiv : R ∣ (s - s % R) := ⟨s / R, by have := Nat.div_add_mod s R; omega⟩
          rcases hdiv with ⟨q, hq⟩
          rw [hadd, hq, show i.val + R + R * q = i.val + R * (1 + q) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi_lt]
      have heq : ∀ j : Fin R,
          (if i.val = (j.val + s) % R then (1 / 2 : ℝ) else 0) * cosWave R j =
          if j = j₂ then (1 / 2 : ℝ) * cosWave R j₂ else 0 := fun j => by
        simp only [hiff j]; by_cases h : j = j₂ <;> simp [h]
      simp_rw [heq]; simp
  rw [hsplit]
  have hcos_mod : ∀ (a : ℕ) (z : ℤ), (a : ℤ) ≡ z [ZMOD (R : ℤ)] →
      Real.cos (2 * Real.pi * (a : ℝ) / (R : ℝ)) = Real.cos (2 * Real.pi * (z : ℝ) / (R : ℝ)) := by
    intro a z hmod
    rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨k, hk⟩
    have ha : (a : ℝ) = (z : ℝ) + (R : ℝ) * (k : ℝ) := by
      have : (a : ℤ) = z + (R : ℤ) * k := by linarith
      exact_mod_cast this
    have hang : 2 * Real.pi * (a : ℝ) / (R : ℝ) =
        2 * Real.pi * (z : ℝ) / (R : ℝ) + (k : ℤ) * (2 * Real.pi) := by
      rw [ha]; field_simp [hRposR.ne']
    rw [hang, Real.cos_add_int_mul_two_pi]
  have h1 : cosWave R j₁ =
      Real.cos (2 * Real.pi * (i.val : ℝ) / (R : ℝ) + 2 * Real.pi * (s : ℝ) / (R : ℝ)) := by
    unfold cosWave; dsimp only [j₁]
    have hmod : (((i.val + s) % R : ℕ) : ℤ) ≡ ((i.val : ℤ) + (s : ℤ)) [ZMOD (R : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨((i.val + s) / R : ℕ), ?_⟩
      have hdm := Nat.div_add_mod (i.val + s) R
      have hdmZ : (R : ℤ) * (((i.val + s) / R : ℕ) : ℤ) + (((i.val + s) % R : ℕ) : ℤ) =
          (i.val : ℤ) + (s : ℤ) := by exact_mod_cast hdm
      linarith
    rw [hcos_mod _ _ hmod]
    congr 1; push_cast; ring
  have h2 : cosWave R j₂ =
      Real.cos (2 * Real.pi * (i.val : ℝ) / (R : ℝ) - 2 * Real.pi * (s : ℝ) / (R : ℝ)) := by
    unfold cosWave; dsimp only [j₂]
    have hmod : (((i.val + (R - s % R)) % R : ℕ) : ℤ) ≡ ((i.val : ℤ) - (s : ℤ)) [ZMOD (R : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hdm1 := Nat.div_add_mod (i.val + (R - s % R)) R
      have hdm2 := Nat.div_add_mod s R
      have hs_le : s % R ≤ R := (Nat.mod_lt s hRpos).le
      refine ⟨(((i.val + (R - s % R)) / R : ℕ) : ℤ) - (s / R : ℕ) - 1, ?_⟩
      have h1z : (R : ℤ) * (((i.val + (R - s % R)) / R : ℕ) : ℤ) +
          (((i.val + (R - s % R)) % R : ℕ) : ℤ) = (i.val : ℤ) + ((R : ℤ) - ((s % R : ℕ) : ℤ)) := by
        have hsub : ((R - s % R : ℕ) : ℤ) = (R : ℤ) - ((s % R : ℕ) : ℤ) := by exact_mod_cast Int.ofNat_sub hs_le
        have h1' : (R : ℤ) * (((i.val + (R - s % R)) / R : ℕ) : ℤ) +
            (((i.val + (R - s % R)) % R : ℕ) : ℤ) = (i.val : ℤ) + ((R - s % R : ℕ) : ℤ) := by
          exact_mod_cast hdm1
        linarith
      have h2z : (R : ℤ) * ((s / R : ℕ) : ℤ) + ((s % R : ℕ) : ℤ) = (s : ℤ) := by exact_mod_cast hdm2
      linarith
    rw [hcos_mod _ _ hmod]
    congr 1; push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  unfold cosWave; ring

/-- **Smart's Anomalous `n = p` Non-Expansion Theorem (`smart_anomalous_shift_rayleigh_ge`):**
On `R ≥ 2` contiguous rooms, the symmetrized Smart shift operator `smartShiftMat R 1` has
exact mean-zero Rayleigh quotient `cos(2π / R) ≥ 1 - 2π² / R²`:
* Every centered spectral bound `μ₂` MUST satisfy `1 - 2π² / R² ≤ cos(2π / R) ≤ μ₂`;
* At `R = 16`: **`9 / 10 < cos(2π / 16) ≤ μ₂`** (spectral gap `< 1/10`);
* At `R = 256`: **`99 / 100 < cos(2π / 256) ≤ μ₂`** (spectral gap `< 1/100`, matching Sketch 16's `0.9901`)! -/
theorem smart_anomalous_shift_rayleigh_ge :
    (∀ (R : ℕ), 2 ≤ R →
      1 - 2 * Real.pi ^ 2 / (R : ℝ) ^ 2 ≤ Real.cos (2 * Real.pi / (R : ℝ)) ∧
      (∑ i : Fin R, ∑ j : Fin R, smartShiftMat R 1 i j * cosWave R i * cosWave R j) =
        Real.cos (2 * Real.pi / (R : ℝ)) * ∑ i : Fin R, (cosWave R i) ^ 2 ∧
      (∀ μ₂ : ℝ,
        (∀ v : Fin R → ℝ, ∑ i : Fin R, v i = 0 →
          |∑ i : Fin R, ∑ j : Fin R, smartShiftMat R 1 i j * v i * v j| ≤
            μ₂ * ∑ i : Fin R, (v i) ^ 2) →
        Real.cos (2 * Real.pi / (R : ℝ)) ≤ μ₂)) ∧
    ((9 / 10 : ℝ) < Real.cos (2 * Real.pi / (16 : ℝ))) ∧
    ((99 / 100 : ℝ) < Real.cos (2 * Real.pi / (256 : ℝ))) := by
  have hcos_lb : ∀ (R : ℕ), 2 ≤ R →
      1 - 2 * Real.pi ^ 2 / (R : ℝ) ^ 2 ≤ Real.cos (2 * Real.pi / (R : ℝ)) := by
    intro R hR
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / (R : ℝ))
    have heq : 1 - (2 * Real.pi / (R : ℝ)) ^ 2 / 2 = 1 - 2 * Real.pi ^ 2 / (R : ℝ) ^ 2 := by
      field_simp [hRpos.ne']
    linarith
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  refine ⟨fun R hR => ?_, ?_, ?_⟩
  · have hray : (∑ i : Fin R, ∑ j : Fin R, smartShiftMat R 1 i j * cosWave R i * cosWave R j) =
        Real.cos (2 * Real.pi / (R : ℝ)) * ∑ i : Fin R, (cosWave R i) ^ 2 := by
      have h1 : ∀ i : Fin R,
          (∑ j : Fin R, smartShiftMat R 1 i j * cosWave R i * cosWave R j) =
          cosWave R i * (∑ j : Fin R, smartShiftMat R 1 i j * cosWave R j) := fun i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, smartShiftMat_mulVec_cosWave (by omega : 1 ≤ R) 1, Nat.cast_one, mul_one]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    refine ⟨hcos_lb R hR, hray, fun μ₂ hμ => ?_⟩
    have hbound := hμ (cosWave R) (cosWave_sum_zero hR)
    rw [hray] at hbound
    have hnorm_pos := cosWave_normSq_pos (R := R) (by omega)
    have hle : Real.cos (2 * Real.pi / (R : ℝ)) * (∑ i : Fin R, (cosWave R i) ^ 2) ≤
        μ₂ * (∑ i : Fin R, (cosWave R i) ^ 2) :=
      le_trans (le_abs_self _) hbound
    exact le_of_mul_le_mul_right hle hnorm_pos
  · have h1 := hcos_lb 16 (by decide)
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    have h2 : (9 / 10 : ℝ) < 1 - 2 * Real.pi ^ 2 / (16 : ℝ) ^ 2 := by nlinarith
    exact lt_of_lt_of_le h2 h1
  · have h1 := hcos_lb 256 (by decide)
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    have h2 : (99 / 100 : ℝ) < 1 - 2 * Real.pi ^ 2 / (256 : ℝ) ^ 2 := by nlinarith
    exact lt_of_lt_of_le h2 h1

/-! ### 3C. Kernel-Certified `p = 349, n = 313, R = 16` `GLV ∪ +1G` Expander vs. Smart `n = p` Separation -/

/-- Genuine Bitcoin-shaped `j = 0` elliptic curve `y² = x³ + 7` over `𝔽_{349}` (Sketch 16's exact
`b = 8` curve: `p = 349 ≡ 1 (mod 3)`, prime order `n = 313 ≠ 349`, `β = 226`, `λ = 98`,
`G = (2, 240)`). -/
def toyCurve349 : WeierstrassCurve (ZMod 349) := ⟨0, 0, 0, 0, 7⟩

theorem toyP349_prime : Nat.Prime 349 := by norm_num
theorem toyN313_prime : Nat.Prime 313 := by norm_num
instance instFact349Prime : Fact (Nat.Prime 349) := ⟨toyP349_prime⟩

theorem toyCurve349_Δ_ne_zero : toyCurve349.Δ ≠ 0 := by
  have hΔ : toyCurve349.Δ = -(21168 : ZMod 349) := by
    simp [toyCurve349, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  rw [hΔ]; decide

theorem toyCurve349_equation_iff (x y : ZMod 349) :
    toyCurve349.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 7 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + 7 ↔ y ^ 2 = x ^ 3 + 7
  simp

theorem toyG349_ns : toyCurve349.toAffine.Nonsingular (2 : ZMod 349) (240 : ZMod 349) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero toyCurve349_Δ_ne_zero).mp
    ((toyCurve349_equation_iff 2 240).mpr (by decide))

/-- Base point `G = (2, 240)` on `y² = x³ + 7` over `𝔽_{349}`. -/
def toyG349 : toyCurve349.toAffine.Point := .some 2 240 toyG349_ns

/-- Pure-`ℕ` modular inverse modulo `349` via Fermat's little theorem (`a^347 mod 349`). -/
def inv349 (a : ℕ) : ℕ := powModFuel 9 a 347 349

private theorem powModFuel_lt_349 (fuel b e : ℕ) : powModFuel fuel b e 349 < 349 := by
  induction fuel generalizing b e with
  | zero => simp [powModFuel]
  | succ f _ =>
    unfold powModFuel
    split_ifs <;> first | decide | exact Nat.mod_lt _ (by decide)

private theorem inv349_mul_eq_one_fin :
    ∀ a : Fin 349, a.val ≠ 0 → (a.val * inv349 a.val) % 349 = 1 := by decide

private theorem inv349_cast {a : ℕ} (ha : (a : ZMod 349) ≠ 0) :
    ((inv349 a : ℕ) : ZMod 349) = (a : ZMod 349)⁻¹ := by
  have hmod_ne : a % 349 ≠ 0 := by
    intro h0; exact ha ((ZMod.natCast_eq_zero_iff a 349).mpr (Nat.dvd_of_mod_eq_zero h0))
  have hlt : a % 349 < 349 := Nat.mod_lt a (by decide)
  have h1 := inv349_mul_eq_one_fin ⟨a % 349, hlt⟩ hmod_ne
  have hinv_mod : inv349 a = inv349 (a % 349) := by
    unfold inv349
    have hc1 := powModFuel_cast_zmod (fuel := 9) (a := a) (e := 347) (m := 349) (by decide) (dvd_refl 349)
    have hc2 := powModFuel_cast_zmod (fuel := 9) (a := a % 349) (e := 347) (m := 349) (by decide) (dvd_refl 349)
    rw [ZMod.natCast_mod] at hc2
    have hlt1 : powModFuel 9 a 347 349 < 349 := powModFuel_lt_349 9 a 347
    have hlt2 : powModFuel 9 (a % 349) 347 349 < 349 := powModFuel_lt_349 9 (a % 349) 347
    have hv := congrArg ZMod.val (hc1.trans hc2.symm)
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  rw [hinv_mod]
  have hmul : ((a % 349 : ℕ) : ZMod 349) * ((inv349 (a % 349) : ℕ) : ZMod 349) = 1 := by
    have hz : (((a % 349 * inv349 (a % 349) : ℕ) : ZMod 349)) = (1 : ZMod 349) := by
      rw [← ZMod.natCast_mod, h1]; rfl
    simpa only [Nat.cast_mul] using hz
  rw [ZMod.natCast_mod] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- Pure-`ℕ` affine point addition on `y² = x³ + 7 (mod 349)`. -/
def ecAdd349 (P Q : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match P, Q with
  | none, Q => Q
  | P, none => P
  | some (x1, y1), some (x2, y2) =>
    if x1 % 349 = x2 % 349 then
      if (y1 + y2) % 349 = 0 then none
      else
        let s := (3 * x1 * x1 * inv349 (2 * y1)) % 349
        let x3 := (s * s + 698 - x1 % 349 - x2 % 349) % 349
        let y3 := (s * (x1 % 349 + 349 - x3) + 349 - y1 % 349) % 349
        some (x3, y3)
    else
      let dx := (x2 % 349 + 349 - x1 % 349) % 349
      let dy := (y2 % 349 + 349 - y1 % 349) % 349
      let s := (dy * inv349 dx) % 349
      let x3 := (s * s + 698 - x1 % 349 - x2 % 349) % 349
      let y3 := (s * (x1 % 349 + 349 - x3) + 349 - y1 % 349) % 349
      some (x3, y3)

/-- Representation relation tying pure-`ℕ` `ecAdd349` outputs to Mathlib's `toyCurve349.toAffine.Point`. -/
def ToyRep349 : Option (ℕ × ℕ) → toyCurve349.toAffine.Point → Prop
  | none, P => P = 0
  | some (x, y), P =>
    x < 349 ∧ y < 349 ∧
    ∃ hns : toyCurve349.toAffine.Nonsingular (x : ZMod 349) (y : ZMod 349),
      P = .some (x : ZMod 349) (y : ZMod 349) hns

private theorem zmod349_sub_cast (a b : ℕ) :
    (((a % 349 + 349 - b % 349) % 349 : ℕ) : ZMod 349) = (a : ZMod 349) - (b : ZMod 349) := by
  have hb : b % 349 ≤ a % 349 + 349 := by have := Nat.mod_lt b (by decide : 0 < 349); omega
  rw [ZMod.natCast_mod, Nat.cast_sub hb, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod]
  have h349 : ((349 : ℕ) : ZMod 349) = 0 := rfl
  rw [h349, add_zero]

private theorem toyRep349_add {o1 o2 : Option (ℕ × ℕ)} {P1 P2 : toyCurve349.toAffine.Point}
    (h1 : ToyRep349 o1 P1) (h2 : ToyRep349 o2 P2) :
    ToyRep349 (ecAdd349 o1 o2) (P1 + P2) := by
  cases o1 with
  | none => subst h1; simpa [ecAdd349] using h2
  | some p1 =>
    rcases p1 with ⟨x1, y1⟩
    rcases h1 with ⟨hx1_lt, hy1_lt, hns1, rfl⟩
    cases o2 with
    | none => subst h2; simpa [ecAdd349] using ⟨hx1_lt, hy1_lt, hns1, rfl⟩
    | some p2 =>
      rcases p2 with ⟨x2, y2⟩
      rcases h2 with ⟨hx2_lt, hy2_lt, hns2, rfl⟩
      have hnegY : ∀ x y : ZMod 349, toyCurve349.toAffine.negY x y = -y := fun x y => by
        simp [toyCurve349, WeierstrassCurve.Affine.negY]
      have haddX : ∀ x₁ x₂ ℓ : ZMod 349, toyCurve349.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ :=
        fun x₁ x₂ ℓ => by simp [toyCurve349, WeierstrassCurve.Affine.addX]
      have haddY : ∀ x₁ x₂ y₁ ℓ : ZMod 349,
          toyCurve349.toAffine.addY x₁ x₂ y₁ ℓ = ℓ * (x₁ - (ℓ ^ 2 - x₁ - x₂)) - y₁ :=
        fun x₁ x₂ y₁ ℓ => by
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hnegY, haddX]; ring
      have h349_0 : ((349 : ℕ) : ZMod 349) = 0 := rfl
      have h698_0 : ((698 : ℕ) : ZMod 349) = 0 := by decide
      have hx1m : x1 % 349 = x1 := Nat.mod_eq_of_lt hx1_lt
      have hx2m : x2 % 349 = x2 := Nat.mod_eq_of_lt hx2_lt
      have hy1m : y1 % 349 = y1 := Nat.mod_eq_of_lt hy1_lt
      unfold ecAdd349
      dsimp only
      split_ifs with hx hy0
      · have hx_eq : (x1 : ZMod 349) = (x2 : ZMod 349) := by rw [hx1m, hx2m] at hx; rw [hx]
        change WeierstrassCurve.Affine.Point.some (x1 : ZMod 349) (y1 : ZMod 349) hns1 +
               WeierstrassCurve.Affine.Point.some (x2 : ZMod 349) (y2 : ZMod 349) hns2 = 0
        apply WeierstrassCurve.Affine.Point.add_of_Y_eq hx_eq
        rw [hnegY]
        have hsum0 : (y1 : ZMod 349) + (y2 : ZMod 349) = 0 := by
          have := (ZMod.natCast_eq_zero_iff (y1 + y2) 349).mpr (Nat.dvd_of_mod_eq_zero hy0)
          simpa only [Nat.cast_add] using this
        linear_combination hsum0
      · have hx_eq : (x1 : ZMod 349) = (x2 : ZMod 349) := by rw [hx1m, hx2m] at hx; rw [hx]
        have hy_ne : (y1 : ZMod 349) ≠ toyCurve349.toAffine.negY (x2 : ZMod 349) (y2 : ZMod 349) := by
          rw [hnegY]; intro heq
          apply hy0
          have hsum0 : ((y1 + y2 : ℕ) : ZMod 349) = 0 := by push_cast; linear_combination heq
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hsum0)
        have hy_eq : (y1 : ZMod 349) = (y2 : ZMod 349) := by
          rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hns1.1 hns2.1 hx_eq with heq | hneg
          · exact heq
          · exact absurd hneg hy_ne
        have h2y1_ne : ((2 * y1 : ℕ) : ZMod 349) ≠ 0 := by
          intro h0
          apply hy_ne; rw [hnegY, ← hy_eq]
          push_cast at h0; linear_combination h0
        set s := (3 * x1 * x1 * inv349 (2 * y1)) % 349
        set x3 := (s * s + 698 - x1 % 349 - x2 % 349) % 349
        set y3 := (s * (x1 % 349 + 349 - x3) + 349 - y1 % 349) % 349
        have hs_cast : (s : ZMod 349) =
            toyCurve349.toAffine.slope (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349) (y2 : ZMod 349) := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne hx_eq hy_ne, hnegY]
          simp only [toyCurve349, s, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
            inv349_cast h2y1_ne]
          field_simp [show (2 : ZMod 349) * (y1 : ZMod 349) ≠ 0 by simpa using h2y1_ne]
          ring
        have hx3_cast : (x3 : ZMod 349) = toyCurve349.toAffine.addX (x1 : ZMod 349) (x2 : ZMod 349) (s : ZMod 349) := by
          rw [haddX]
          have hle2 : x1 ≤ s * s + 698 := by omega
          have hle3 : x2 ≤ s * s + 698 - x1 := by omega
          dsimp only [x3]
          rw [hx1m, hx2m, ZMod.natCast_mod, Nat.cast_sub hle3, Nat.cast_sub hle2, Nat.cast_add,
            Nat.cast_mul, h698_0]
          ring
        have hy3_cast : (y3 : ZMod 349) =
            toyCurve349.toAffine.addY (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349) (s : ZMod 349) := by
          rw [haddY]
          have hx3_lt : x3 < 349 := Nat.mod_lt _ (by decide)
          have hle1 : x3 ≤ x1 + 349 := by omega
          have hle2 : y1 ≤ s * (x1 + 349 - x3) + 349 := by omega
          dsimp only [y3]
          rw [hx1m, hy1m, ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_mul,
            Nat.cast_sub hle1, Nat.cast_add, h349_0, hx3_cast, haddX]
          ring
        refine ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), ?_⟩
        have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hy_ne (h₁ := hns1) (h₂ := hns2)
        have hx3_eq : toyCurve349.toAffine.addX (x1 : ZMod 349) (x2 : ZMod 349)
            (toyCurve349.toAffine.slope (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349) (y2 : ZMod 349)) =
            (x3 : ZMod 349) := by rw [← hs_cast, hx3_cast]
        have hy3_eq : toyCurve349.toAffine.addY (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349)
            (toyCurve349.toAffine.slope (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349) (y2 : ZMod 349)) =
            (y3 : ZMod 349) := by rw [← hs_cast, hy3_cast]
        refine ⟨by rw [← hx3_eq, ← hy3_eq]; exact toyCurve349.toAffine.nonsingular_add hns1 hns2 (fun h => hy_ne h.2), ?_⟩
        rw [hadd]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx3_eq, hy3_eq⟩
      · have hx_ne : (x1 : ZMod 349) ≠ (x2 : ZMod 349) := by
          intro heq
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt hx1_lt, ZMod.val_natCast_of_lt hx2_lt] at hv
          rw [hx1m, hx2m] at hx; exact hx hv
        set dx := (x2 % 349 + 349 - x1 % 349) % 349
        set dy := (y2 % 349 + 349 - y1 % 349) % 349
        set s := (dy * inv349 dx) % 349
        set x3 := (s * s + 698 - x1 % 349 - x2 % 349) % 349
        set y3 := (s * (x1 % 349 + 349 - x3) + 349 - y1 % 349) % 349
        have hdx_cast : (dx : ZMod 349) = (x2 : ZMod 349) - (x1 : ZMod 349) := zmod349_sub_cast x2 x1
        have hdy_cast : (dy : ZMod 349) = (y2 : ZMod 349) - (y1 : ZMod 349) := zmod349_sub_cast y2 y1
        have hdx_ne : (dx : ZMod 349) ≠ 0 := by rw [hdx_cast]; exact sub_ne_zero.mpr hx_ne.symm
        have hs_cast : (s : ZMod 349) =
            toyCurve349.toAffine.slope (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349) (y2 : ZMod 349) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
          simp only [s, ZMod.natCast_mod, Nat.cast_mul, inv349_cast hdx_ne, hdx_cast, hdy_cast]
          have h12 : (x1 : ZMod 349) - (x2 : ZMod 349) ≠ 0 := sub_ne_zero.mpr hx_ne
          have h21 : (x2 : ZMod 349) - (x1 : ZMod 349) ≠ 0 := sub_ne_zero.mpr hx_ne.symm
          field_simp [h12, h21]; ring
        have hx3_cast : (x3 : ZMod 349) = toyCurve349.toAffine.addX (x1 : ZMod 349) (x2 : ZMod 349) (s : ZMod 349) := by
          rw [haddX]
          have hle2 : x1 ≤ s * s + 698 := by omega
          have hle3 : x2 ≤ s * s + 698 - x1 := by omega
          dsimp only [x3]
          rw [hx1m, hx2m, ZMod.natCast_mod, Nat.cast_sub hle3, Nat.cast_sub hle2, Nat.cast_add,
            Nat.cast_mul, h698_0]; ring
        have hy3_cast : (y3 : ZMod 349) =
            toyCurve349.toAffine.addY (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349) (s : ZMod 349) := by
          rw [haddY]
          have hx3_lt : x3 < 349 := Nat.mod_lt _ (by decide)
          have hle1 : x3 ≤ x1 + 349 := by omega
          have hle2 : y1 ≤ s * (x1 + 349 - x3) + 349 := by omega
          dsimp only [y3]
          rw [hx1m, hy1m, ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_mul,
            Nat.cast_sub hle1, Nat.cast_add, h349_0, hx3_cast, haddX]; ring
        refine ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), ?_⟩
        have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne (h₁ := hns1) (h₂ := hns2)
        have hx3_eq : toyCurve349.toAffine.addX (x1 : ZMod 349) (x2 : ZMod 349)
            (toyCurve349.toAffine.slope (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349) (y2 : ZMod 349)) =
            (x3 : ZMod 349) := by rw [← hs_cast, hx3_cast]
        have hy3_eq : toyCurve349.toAffine.addY (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349)
            (toyCurve349.toAffine.slope (x1 : ZMod 349) (x2 : ZMod 349) (y1 : ZMod 349) (y2 : ZMod 349)) =
            (y3 : ZMod 349) := by rw [← hs_cast, hy3_cast]
        refine ⟨by rw [← hx3_eq, ← hy3_eq]; exact toyCurve349.toAffine.nonsingular_add hns1 hns2 (fun h => hx_ne h.1), ?_⟩
        rw [hadd]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx3_eq, hy3_eq⟩

/-- Linear-time `O(k)` walk accumulator generating `[cur, cur + G, ..., cur + (k-1) G]`. -/
def toyWalkAcc349 : ℕ → Option (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, cur =>
    match cur with
    | none => []
    | some p => p :: toyWalkAcc349 k (ecAdd349 (some p) (some (2, 240)))

private theorem toyWalkAcc349_sound :
    ∀ (m : ℕ) (cur : Option (ℕ × ℕ)) (P : toyCurve349.toAffine.Point),
      ToyRep349 cur P →
      ∀ (j : ℕ) (hj : j < (toyWalkAcc349 m cur).length),
        ToyRep349 (some ((toyWalkAcc349 m cur)[j]'hj)) (P + j • toyG349)
  | 0, _, _, _, _, hj => by simp [toyWalkAcc349] at hj
  | m + 1, none, _, _, _, hj => by simp [toyWalkAcc349] at hj
  | m + 1, some p, P, hP, 0, _ => by simpa [toyWalkAcc349] using hP
  | m + 1, some p, P, hP, j + 1, hj => by
      have hG : ToyRep349 (some (2, 240)) toyG349 := ⟨by decide, by decide, toyG349_ns, rfl⟩
      have hnext := toyRep349_add hP hG
      have hrec := toyWalkAcc349_sound m (ecAdd349 (some p) (some (2, 240))) (P + toyG349) hnext j
        (by simpa [toyWalkAcc349] using hj)
      have heq : (P + toyG349) + j • toyG349 = P + (j + 1) • toyG349 := by
        rw [succ_nsmul', add_assoc]
      rw [heq] at hrec
      simpa [toyWalkAcc349] using hrec

/-- All `312` nonzero affine points `[1•G, 2•G, ..., 312•G]` of `y² = x³ + 7 (mod 349)`
(`n = 313`), kernel-verified equal to `toyWalkAcc349 312 (some (2, 240))`! -/
def toyPts349List : List (ℕ × ℕ) := [
  (2, 240), (138, 315), (168, 310), (85, 74), (266, 288), (32, 167), (274, 259), (70, 17), (291, 97), (207, 173), (325, 29), (13, 60),
  (247, 57), (105, 213), (74, 33), (254, 310), (92, 84), (182, 72), (276, 39), (86, 191), (288, 334), (331, 57), (221, 77), (256, 161),
  (334, 226), (33, 104), (34, 58), (284, 186), (264, 226), (78, 177), (77, 38), (65, 167), (25, 324), (82, 181), (120, 292), (307, 16),
  (14, 270), (252, 182), (211, 258), (67, 242), (16, 173), (345, 180), (102, 156), (129, 104), (97, 186), (162, 53), (143, 180), (253, 97),
  (99, 28), (79, 83), (126, 176), (7, 348), (304, 147), (100, 123), (259, 106), (181, 129), (154, 252), (215, 83), (262, 86), (151, 259),
  (320, 38), (283, 68), (39, 77), (190, 60), (296, 190), (222, 258), (273, 90), (119, 233), (251, 106), (187, 245), (328, 336), (140, 336),
  (317, 163), (94, 147), (268, 82), (146, 289), (232, 181), (141, 131), (15, 74), (303, 33), (263, 314), (241, 191), (249, 275), (53, 301),
  (280, 16), (89, 272), (239, 82), (186, 348), (210, 169), (95, 129), (21, 233), (301, 311), (312, 270), (112, 301), (321, 316), (217, 72),
  (332, 237), (103, 240), (244, 109), (20, 237), (201, 84), (22, 158), (101, 131), (66, 324), (265, 91), (205, 86), (38, 28), (55, 266),
  (147, 242), (237, 190), (35, 168), (236, 334), (108, 314), (299, 277), (84, 315), (346, 237), (127, 34), (56, 265), (327, 314), (347, 213),
  (111, 333), (324, 68), (178, 177), (188, 243), (229, 156), (316, 53), (300, 202), (171, 161), (91, 68), (23, 79), (344, 288), (107, 131),
  (174, 15), (246, 136), (184, 301), (88, 61), (258, 25), (165, 190), (160, 29), (156, 1), (220, 53), (6, 58), (230, 13), (309, 58),
  (18, 156), (73, 220), (164, 17), (231, 86), (135, 107), (213, 320), (191, 82), (271, 188), (93, 172), (209, 233), (115, 332), (212, 321),
  (212, 28), (115, 17), (209, 116), (93, 177), (271, 161), (191, 267), (213, 29), (135, 242), (231, 263), (164, 332), (73, 129), (18, 193),
  (309, 291), (230, 336), (6, 291), (220, 296), (156, 348), (160, 320), (165, 159), (258, 324), (88, 288), (184, 48), (246, 213), (174, 334),
  (107, 218), (344, 61), (23, 270), (91, 281), (171, 188), (300, 147), (316, 296), (229, 193), (188, 106), (178, 172), (324, 281), (111, 16),
  (347, 136), (327, 35), (56, 84), (127, 315), (346, 112), (84, 34), (299, 72), (108, 35), (236, 15), (35, 181), (237, 159), (147, 107),
  (55, 83), (38, 321), (205, 263), (265, 258), (66, 25), (101, 218), (22, 191), (201, 265), (20, 112), (244, 240), (103, 109), (332, 112),
  (217, 277), (321, 33), (112, 48), (312, 79), (301, 38), (21, 116), (95, 220), (210, 180), (186, 1), (239, 267), (89, 77), (280, 333),
  (53, 48), (249, 74), (241, 158), (263, 35), (303, 316), (15, 275), (141, 218), (232, 168), (146, 60), (268, 267), (94, 202), (317, 186),
  (140, 13), (328, 13), (187, 104), (251, 243), (119, 116), (273, 259), (222, 91), (296, 159), (190, 289), (39, 272), (283, 281), (320, 311),
  (151, 90), (262, 263), (215, 266), (154, 97), (181, 220), (259, 243), (100, 226), (304, 202), (7, 1), (126, 173), (79, 266), (99, 321),
  (253, 252), (143, 169), (162, 296), (97, 163), (129, 245), (102, 193), (345, 169), (16, 176), (67, 107), (211, 91), (252, 167), (14, 79),
  (307, 333), (120, 57), (82, 168), (25, 25), (65, 182), (77, 311), (78, 172), (264, 123), (284, 163), (34, 291), (33, 245), (334, 123),
  (256, 188), (221, 272), (331, 292), (288, 15), (86, 158), (276, 310), (182, 277), (92, 265), (254, 39), (74, 316), (105, 136), (247, 292),
  (13, 289), (325, 320), (207, 176), (291, 252), (70, 332), (274, 90), (32, 182), (266, 61), (85, 275), (168, 39), (138, 34), (2, 109)
]

private theorem toyWalk349_eq_list :
    toyWalkAcc349 312 (some (2, 240)) = toyPts349List := by decide

theorem toyPts349List_len : toyPts349List.length = 312 := by decide

/-- Indexed `(x, y)` coordinates of `(k + 1) • toyG349` for `k : Fin 312`. -/
def toyPt349 (k : Fin 312) : ℕ × ℕ :=
  toyPts349List[k.val]'(by rw [toyPts349List_len]; exact k.isLt)

/-- **Kernel-Verified Full-Group Soundness of `toyPts349List` (`toyPt349_sound`):**
Every single one of the `312` points `toyPt349 k` lies on `y² = x³ + 7 (mod 349)`, equals
Mathlib's exact `(k.val + 1) • toyG349`, satisfies `313 • toyG349 = 0`, AND satisfies the exact
`×λ` GLV identity `(98 * (k + 1) % 313) • toyG349 = (226 * x_k, y_k)` on ALL `312` points! -/
theorem toyPt349_sound :
    (313 : ℕ) • toyG349 = 0 ∧
    (∀ k : Fin 312,
      ToyRep349 (some (toyPt349 k)) ((k.val + 1) • toyG349) ∧
      (toyPt349 k).2 ^ 2 % 349 = ((toyPt349 k).1 ^ 3 + 7) % 349) ∧
    (∀ k : Fin 312,
      let lk := (98 * (k.val + 1)) % 313
      ∃ hlk : lk - 1 < 312,
        toyPt349 ⟨lk - 1, hlk⟩ = ((226 * (toyPt349 k).1) % 349, (toyPt349 k).2)) := by
  have hG : ToyRep349 (some (2, 240)) toyG349 := ⟨by decide, by decide, toyG349_ns, rfl⟩
  have hrep_all : ∀ k : Fin 312, ToyRep349 (some (toyPt349 k)) ((k.val + 1) • toyG349) := fun k => by
    have hj : k.val < (toyWalkAcc349 312 (some (2, 240))).length := by
      rw [toyWalk349_eq_list, toyPts349List_len]; exact k.isLt
    have hs := toyWalkAcc349_sound 312 (some (2, 240)) toyG349 hG k.val hj
    have heq : (toyWalkAcc349 312 (some (2, 240)))[k.val]'hj = toyPt349 k := by
      unfold toyPt349; simp [toyWalk349_eq_list]
    rw [heq] at hs
    have hadd : toyG349 + k.val • toyG349 = (k.val + 1) • toyG349 := by
      rw [succ_nsmul']
    rwa [hadd] at hs
  have hord : (313 : ℕ) • toyG349 = 0 := by
    have h312 := hrep_all ⟨311, by decide⟩
    have h313 := toyRep349_add h312 hG
    have hnone : ecAdd349 (some (toyPt349 ⟨311, by decide⟩)) (some (2, 240)) = none := by decide
    rw [hnone] at h313
    change (312 • toyG349) + toyG349 = 0 at h313
    rwa [← succ_nsmul] at h313
  have heq_all : ∀ k : Fin 312, (toyPt349 k).2 ^ 2 % 349 = ((toyPt349 k).1 ^ 3 + 7) % 349 := by
    decide
  have hglv_all : ∀ k : Fin 312,
      if h : (98 * (k.val + 1)) % 313 - 1 < 312 then
        toyPt349 ⟨(98 * (k.val + 1)) % 313 - 1, h⟩ = ((226 * (toyPt349 k).1) % 349, (toyPt349 k).2)
      else False := by
    decide
  refine ⟨hord, fun k => ⟨hrep_all k, heq_all k⟩, fun k => ?_⟩
  have hk := hglv_all k
  split_ifs at hk with hlt
  exact ⟨hlt, hk⟩

/-- Exact `R = 16` `LSB` room-transition matrix of `GLV ∪ +1G` directly summed over ALL `312`
verified Mathlib curve points of `y² = x³ + 7 (mod 349)`! -/
def toyGLVPlusGMat (i j : Fin 16) : ℤ :=
  (∑ k : Fin 312,
    ((if (toyPt349 k).1 % 16 = i.val ∧ ((226 * (toyPt349 k).1) % 349) % 16 = j.val then (1 : ℤ) else 0) +
     (if ((226 * (toyPt349 k).1) % 349) % 16 = i.val ∧ (toyPt349 k).1 % 16 = j.val then (1 : ℤ) else 0))) +
  (∑ k : Fin 311,
    if (toyPt349 ⟨k.val, by have := k.isLt; omega⟩).1 % 16 = i.val ∧
       (toyPt349 ⟨k.val + 1, by have := k.isLt; omega⟩).1 % 16 = j.val
    then (1 : ℤ) else 0)

/-- Exact precomputed `16 × 16` table of `toyGLVPlusGMat` (proved identical entry-by-entry below). -/
def toyS349Table : Array (Array ℤ) := #[
  #[0, 3, 1, 1, 1, 7, 1, 2, 3, 1, 1, 4, 7, 5, 7, 4],
  #[3, 6, 4, 1, 0, 2, 5, 6, 0, 3, 2, 4, 4, 4, 2, 2],
  #[1, 4, 4, 2, 3, 7, 5, 4, 5, 9, 2, 0, 7, 4, 4, 4],
  #[1, 1, 2, 6, 6, 1, 5, 5, 5, 2, 2, 2, 4, 5, 3, 4],
  #[1, 0, 3, 6, 3, 0, 6, 4, 4, 2, 5, 5, 2, 0, 4, 3],
  #[7, 2, 7, 1, 0, 4, 6, 3, 6, 5, 2, 2, 2, 6, 0, 7],
  #[1, 5, 5, 5, 6, 6, 6, 5, 3, 6, 0, 4, 4, 3, 1, 0],
  #[2, 6, 4, 5, 4, 3, 5, 10, 6, 3, 3, 6, 7, 5, 4, 5],
  #[3, 0, 5, 5, 4, 6, 3, 6, 6, 3, 5, 4, 6, 4, 9, 3],
  #[1, 3, 9, 2, 2, 5, 6, 3, 3, 0, 1, 4, 3, 3, 2, 7],
  #[1, 2, 2, 2, 5, 2, 0, 3, 5, 1, 0, 0, 4, 2, 1, 6],
  #[4, 4, 0, 2, 5, 2, 4, 6, 4, 4, 0, 8, 4, 3, 1, 3],
  #[7, 4, 7, 4, 2, 2, 4, 7, 6, 3, 4, 4, 10, 3, 7, 4],
  #[5, 4, 4, 5, 0, 6, 3, 5, 4, 3, 2, 3, 3, 4, 6, 3],
  #[7, 2, 4, 3, 4, 0, 1, 4, 9, 2, 1, 1, 7, 6, 0, 3],
  #[4, 2, 4, 4, 3, 7, 0, 5, 3, 7, 6, 3, 4, 3, 3, 8]
]

def toyS349Fast (i j : Fin 16) : ℤ :=
  (toyS349Table.getD i.val #[]).getD j.val 0

/-- Exact integer Cholesky factor `Lp` (`K = 4, μ = 1/4`) certifying `1/4 · D - (S - d dᵀ / V) ⪰ 0`. -/
private def toyLp349 : Array (Array ℤ) := #[
  #[911, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-35, 685, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[154, -50, 970, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[116, 161, 98, 742, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[96, 220, 17, -326, 697, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-258, 81, -130, 239, 389, 745, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[137, -161, -81, -100, -263, 48, 775, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[132, -168, 58, -32, 19, 236, -64, 901, 0, 0, 0, 0, 0, 0, 0, 0],
  #[46, 325, 10, -147, -204, 25, 96, 53, 911, 0, 0, 0, 0, 0, 0, 0],
  #[116, -14, -343, 120, 119, -242, -184, 155, 142, 813, 0, 0, 0, 0, 0, 0],
  #[56, -10, 22, -3, -277, 195, 62, -52, -217, 241, 596, 0, 0, 0, 0, 0],
  #[-81, -111, 239, 96, -106, 168, -59, -166, 55, 105, 71, 552, 0, 0, 0, 0],
  #[-197, -10, -67, 83, 243, 10, 196, 8, 61, 98, -7, 82, 868, 0, 0, 0],
  #[-126, -87, 26, -89, 267, -314, 171, 86, 109, -54, 318, 169, -6, 685, 0, 0],
  #[-278, 53, 32, 37, -67, 205, 223, 47, -364, 307, -240, 151, -295, -50, 617, 0],
  #[-40, 119, 49, -41, -19, -217, 366, 140, 44, -213, -205, 299, 19, -95, -41, 583]
]

/-- Exact integer Cholesky factor `Lm` (`K = 4, μ = 1/4`) certifying `1/4 · D + (S - d dᵀ / V) ⪰ 0`. -/
private def toyLm349 : Array (Array ℤ) := #[
  #[742, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[43, 952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-189, 50, 939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-143, -105, -135, 954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-118, -149, -37, 163, 816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[316, -82, 248, -81, -168, 826, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-168, 128, 12, 87, 197, 277, 915, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-162, 133, -130, 3, -6, -32, -36, 1137, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-56, -230, 1, 19, -32, 94, -108, 18, 1003, 0, 0, 0, 0, 0, 0, 0],
  #[-143, 21, 304, -46, -50, 62, 129, -61, -64, 674, 0, 0, 0, 0, 0, 0],
  #[-68, 13, -46, -20, 226, 63, -230, -21, 109, -27, 554, 0, 0, 0, 0, 0],
  #[99, 73, -223, -79, 197, -38, 23, 60, 26, 214, -294, 911, 0, 0, 0, 0],
  #[242, -11, 150, 24, -112, -377, 114, 71, 53, -132, 273, 99, 998, 0, 0, 0],
  #[155, 51, 17, 128, -219, 64, -19, 18, -34, -29, 71, 44, -188, 863, 0, 0],
  #[341, -64, 88, 49, 122, -385, -5, 29, 331, 18, -136, -247, -34, 198, 277, 0],
  #[49, -89, -23, 6, -40, 172, -299, -17, -191, 326, 306, -5, -34, -148, 456, 753]
]

private def toyLp349Fn (i j : Fin 16) : ℤ := (toyLp349.getD i.val #[]).getD j.val 0
private def toyLm349Fn (i j : Fin 16) : ℤ := (toyLm349.getD i.val #[]).getD j.val 0
def toyDeg349 (i : Fin 16) : ℤ := ∑ j : Fin 16, toyS349Fast i j

/-- Non-dependent 4-way tuple for `O(1)` depth-4 kernel tallying of `16 × 16` room matrices. -/
structure Q4 (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α
  deriving DecidableEq

def Q4.get {α : Type} (q : Q4 α) (k : ℕ) : α :=
  match k with
  | 0 => q.c0
  | 1 => q.c1
  | 2 => q.c2
  | _ => q.c3

def Q4.upd {α : Type} (q : Q4 α) (k : ℕ) (f : α → α) : Q4 α :=
  match k with
  | 0 => ⟨f q.c0, q.c1, q.c2, q.c3⟩
  | 1 => ⟨q.c0, f q.c1, q.c2, q.c3⟩
  | 2 => ⟨q.c0, q.c1, f q.c2, q.c3⟩
  | _ => ⟨q.c0, q.c1, q.c2, f q.c3⟩

private theorem Q4.get_const {α : Type} (x : α) (k : ℕ) : (⟨x, x, x, x⟩ : Q4 α).get k = x := by
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ k => cases k <;> rfl

private theorem Q4.get_upd {α : Type} (q : Q4 α) (k idx : ℕ) (hk : k < 4) (hidx : idx < 4)
    (f : α → α) :
    (q.upd k f).get idx = if k = idx then f (q.get idx) else q.get idx := by
  interval_cases k <;> interval_cases idx <;> rfl

abbrev Row16 := Q4 (Q4 ℤ)
abbrev Mat16 := Q4 (Q4 Row16)

def Row16.zero : Row16 := let z : Q4 ℤ := ⟨0, 0, 0, 0⟩; ⟨z, z, z, z⟩
def Mat16.zero : Mat16 := let r : Q4 Row16 := ⟨Row16.zero, Row16.zero, Row16.zero, Row16.zero⟩; ⟨r, r, r, r⟩

def Row16.get (r : Row16) (j : ℕ) : ℤ := Q4.get (Q4.get r (j / 4)) (j % 4)
def Mat16.get (m : Mat16) (i j : ℕ) : ℤ := Row16.get (Q4.get (Q4.get m (i / 4)) (i % 4)) j

def Row16.inc (r : Row16) (j : ℕ) : Row16 := Q4.upd r (j / 4) fun q => Q4.upd q (j % 4) (· + 1)
def Mat16.inc (m : Mat16) (p : ℕ × ℕ) : Mat16 :=
  Q4.upd m (p.1 / 4) fun r => Q4.upd r (p.1 % 4) fun row => Row16.inc row p.2

private theorem Mat16.get_zero (i j : ℕ) : Mat16.zero.get i j = 0 := by
  simp [Mat16.zero, Row16.zero, Mat16.get, Row16.get, Q4.get_const]

private theorem Row16.get_inc (r : Row16) (k j : ℕ) (hk : k < 16) (hj : j < 16) :
    (r.inc k).get j = r.get j + if k = j then 1 else 0 := by
  unfold Row16.inc Row16.get
  rw [Q4.get_upd _ _ _ (by omega) (by omega)]
  by_cases hdiv : k / 4 = j / 4
  · simp only [hdiv, ↓reduceIte]
    rw [Q4.get_upd _ _ _ (by omega) (by omega)]
    by_cases hmod : k % 4 = j % 4
    · have heq : k = j := by omega
      simp [heq]
    · have hne : k ≠ j := by omega
      simp [hmod, hne]
  · have hne : k ≠ j := by omega
    simp [hdiv, hne]

private theorem Mat16.get_inc (m : Mat16) (p : ℕ × ℕ) (i j : ℕ)
    (hp1 : p.1 < 16) (hp2 : p.2 < 16) (hi : i < 16) (hj : j < 16) :
    (m.inc p).get i j = m.get i j + if p.1 = i ∧ p.2 = j then 1 else 0 := by
  unfold Mat16.inc Mat16.get
  rw [Q4.get_upd _ _ _ (by omega) (by omega)]
  by_cases hdiv : p.1 / 4 = i / 4
  · simp only [hdiv, ↓reduceIte]
    rw [Q4.get_upd _ _ _ (by omega) (by omega)]
    by_cases hmod : p.1 % 4 = i % 4
    · have h1 : p.1 = i := by omega
      simp only [hmod, ↓reduceIte]
      rw [Row16.get_inc _ _ _ hp2 hj]
      simp [h1]
    · have hne : p.1 ≠ i := by omega
      simp [hmod, hne]
  · have hne : p.1 ≠ i := by omega
    simp [hdiv, hne]

private theorem Mat16.get_foldl_inc (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < 16 ∧ p.2 < 16)
    (m : Mat16) (i j : ℕ) (hi : i < 16) (hj : j < 16) :
    (l.foldl Mat16.inc m).get i j =
      m.get i j +
      ∑ k : Fin l.length, if (l[k.val]'k.isLt).1 = i ∧ (l[k.val]'k.isLt).2 = j then (1 : ℤ) else 0 := by
  induction l generalizing m with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.length_cons, Fin.sum_univ_succ]
    have ha := hl a (List.mem_cons_self ..)
    rw [ih (fun p hp => hl p (List.mem_cons_of_mem a hp)) (m.inc a),
      Mat16.get_inc m a i j ha.1 ha.2 hi hj]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    omega

private def toyGLVPairs : List (ℕ × ℕ) :=
  toyPts349List.map fun p => (p.1 % 16, ((226 * p.1) % 349) % 16)

private def toyPlusGPairs : List (ℕ × ℕ) :=
  (toyPts349List.zip toyPts349List.tail).map fun pq => (pq.1.1 % 16, pq.2.1 % 16)

private def toyGLVExpected : Mat16 := ⟨
  ⟨
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨4, 2, 4, 2⟩⟩,
    ⟨⟨2, 2, 2, 0⟩, ⟨0, 0, 2, 2⟩, ⟨0, 0, 0, 2⟩, ⟨2, 0, 0, 2⟩⟩,
    ⟨⟨0, 0, 2, 2⟩, ⟨0, 2, 2, 4⟩, ⟨0, 4, 0, 0⟩, ⟨2, 2, 2, 0⟩⟩,
    ⟨⟨0, 0, 0, 2⟩, ⟨2, 0, 2, 2⟩, ⟨4, 0, 2, 2⟩, ⟨0, 0, 2, 0⟩⟩
  ⟩,
  ⟨
    ⟨⟨0, 0, 2, 2⟩, ⟨0, 0, 2, 0⟩, ⟨2, 0, 2, 2⟩, ⟨2, 0, 2, 0⟩⟩,
    ⟨⟨4, 2, 2, 0⟩, ⟨0, 2, 2, 0⟩, ⟨2, 2, 0, 0⟩, ⟨0, 2, 0, 2⟩⟩,
    ⟨⟨0, 2, 2, 2⟩, ⟨2, 2, 2, 2⟩, ⟨2, 2, 0, 2⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 2, 0, 2⟩, ⟨2, 2, 0, 4⟩, ⟨2, 2, 2, 2⟩, ⟨2, 2, 0, 2⟩⟩
  ⟩,
  ⟨
    ⟨⟨0, 0, 2, 0⟩, ⟨2, 2, 0, 2⟩, ⟨2, 0, 2, 0⟩, ⟨4, 2, 4, 2⟩⟩,
    ⟨⟨0, 0, 2, 2⟩, ⟨0, 2, 2, 0⟩, ⟨2, 0, 0, 2⟩, ⟨0, 2, 0, 4⟩⟩,
    ⟨⟨0, 2, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨2, 2, 0, 2⟩⟩,
    ⟨⟨2, 2, 0, 0⟩, ⟨2, 2, 2, 0⟩, ⟨2, 2, 0, 2⟩, ⟨2, 0, 0, 0⟩⟩
  ⟩,
  ⟨
    ⟨⟨2, 2, 2, 2⟩, ⟨0, 0, 2, 4⟩, ⟨0, 2, 2, 0⟩, ⟨2, 2, 2, 2⟩⟩,
    ⟨⟨2, 2, 2, 2⟩, ⟨0, 2, 2, 2⟩, ⟨0, 0, 0, 2⟩, ⟨0, 2, 2, 0⟩⟩,
    ⟨⟨2, 0, 2, 0⟩, ⟨2, 0, 0, 2⟩, ⟨2, 2, 0, 0⟩, ⟨2, 2, 0, 2⟩⟩,
    ⟨⟨2, 0, 2, 2⟩, ⟨2, 2, 0, 2⟩, ⟨0, 2, 2, 2⟩, ⟨2, 0, 0, 2⟩⟩
  ⟩
⟩

private def toyPlusGExpected : Mat16 := ⟨
  ⟨
    ⟨⟨0, 1, 1, 1⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 1, 0⟩⟩,
    ⟨⟨1, 2, 2, 1⟩, ⟨0, 0, 1, 2⟩, ⟨0, 3, 0, 0⟩, ⟨0, 2, 2, 0⟩⟩,
    ⟨⟨1, 2, 0, 0⟩, ⟨1, 3, 1, 0⟩, ⟨3, 3, 2, 0⟩, ⟨3, 0, 0, 2⟩⟩,
    ⟨⟨1, 1, 0, 2⟩, ⟨2, 1, 1, 1⟩, ⟨1, 0, 0, 0⟩, ⟨2, 3, 1, 2⟩⟩
  ⟩,
  ⟨
    ⟨⟨1, 0, 1, 2⟩, ⟨3, 0, 2, 2⟩, ⟨0, 2, 1, 1⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨1, 0, 3, 1⟩, ⟨0, 0, 2, 1⟩, ⟨2, 1, 2, 0⟩, ⟨2, 2, 0, 3⟩⟩,
    ⟨⟨1, 1, 1, 1⟩, ⟨2, 2, 2, 3⟩, ⟨1, 2, 0, 0⟩, ⟨2, 1, 1, 0⟩⟩,
    ⟨⟨2, 2, 0, 1⟩, ⟨2, 1, 3, 2⟩, ⟨2, 1, 1, 4⟩, ⟨1, 1, 2, 1⟩⟩
  ⟩,
  ⟨
    ⟨⟨1, 0, 3, 1⟩, ⟨0, 2, 1, 2⟩, ⟨2, 1, 1, 2⟩, ⟨2, 2, 3, 1⟩⟩,
    ⟨⟨1, 3, 3, 0⟩, ⟨2, 1, 2, 1⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, 0, 1⟩⟩,
    ⟨⟨1, 0, 2, 0⟩, ⟨1, 2, 0, 1⟩, ⟨1, 1, 0, 0⟩, ⟨0, 0, 1, 2⟩⟩,
    ⟨⟨2, 0, 0, 0⟩, ⟨1, 0, 0, 4⟩, ⟨2, 0, 0, 4⟩, ⟨2, 1, 1, 1⟩⟩
  ⟩,
  ⟨
    ⟨⟨1, 0, 3, 2⟩, ⟨0, 2, 2, 1⟩, ⟨2, 1, 0, 2⟩, ⟨6, 1, 3, 0⟩⟩,
    ⟨⟨1, 2, 0, 3⟩, ⟨0, 2, 1, 1⟩, ⟨2, 1, 0, 1⟩, ⟨1, 0, 2, 3⟩⟩,
    ⟨⟨1, 2, 0, 1⟩, ⟨0, 0, 1, 2⟩, ⟨3, 0, 1, 1⟩, ⟨3, 2, 0, 1⟩⟩,
    ⟨⟨0, 0, 2, 2⟩, ⟨1, 3, 0, 1⟩, ⟨1, 1, 2, 1⟩, ⟨0, 3, 1, 4⟩⟩
  ⟩
⟩

private theorem toyGLVPairs_tally_eq :
    toyGLVPairs.foldl Mat16.inc Mat16.zero = toyGLVExpected := by decide

private theorem toyPlusGPairs_tally_eq :
    toyPlusGPairs.foldl Mat16.inc Mat16.zero = toyPlusGExpected := by decide

private theorem toyExpected_sum_eq : ∀ i j : Fin 16,
    toyGLVExpected.get i.val j.val + toyGLVExpected.get j.val i.val +
      toyPlusGExpected.get i.val j.val = toyS349Fast i j := by decide

private theorem toyGLVPlusGMat_eq_fast : ∀ i j : Fin 16, toyGLVPlusGMat i j = toyS349Fast i j := by
  have hl1 : ∀ p ∈ toyGLVPairs, p.1 < 16 ∧ p.2 < 16 := by
    intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; omega
  have hl2 : ∀ p ∈ toyPlusGPairs, p.1 < 16 ∧ p.2 < 16 := by
    intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; omega
  have hlen1 : toyGLVPairs.length = 312 := by simp [toyGLVPairs, toyPts349List_len]
  have hlen2 : toyPlusGPairs.length = 311 := by decide
  intro i j
  rw [← toyExpected_sum_eq i j]
  have hglv_ij : toyGLVExpected.get i.val j.val =
      ∑ k : Fin 312,
        if (toyPt349 k).1 % 16 = i.val ∧ ((226 * (toyPt349 k).1) % 349) % 16 = j.val
        then (1 : ℤ) else 0 := by
    rw [← toyGLVPairs_tally_eq, Mat16.get_foldl_inc toyGLVPairs hl1 _ _ _ i.isLt j.isLt,
      Mat16.get_zero, zero_add]
    refine Finset.sum_bij (fun k _ => ⟨k.val, by rw [← hlen1]; exact k.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by rw [hlen1]; exact b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => by
        simp only [toyGLVPairs, toyPt349, List.getElem_map]
        exact if_congr Iff.rfl rfl rfl)
  have hglv_ji : toyGLVExpected.get j.val i.val =
      ∑ k : Fin 312,
        if ((226 * (toyPt349 k).1) % 349) % 16 = i.val ∧ (toyPt349 k).1 % 16 = j.val
        then (1 : ℤ) else 0 := by
    rw [← toyGLVPairs_tally_eq, Mat16.get_foldl_inc toyGLVPairs hl1 _ _ _ j.isLt i.isLt,
      Mat16.get_zero, zero_add]
    refine Finset.sum_bij (fun k _ => ⟨k.val, by rw [← hlen1]; exact k.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by rw [hlen1]; exact b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => by
        simp only [toyGLVPairs, toyPt349, List.getElem_map]
        exact if_congr and_comm rfl rfl)
  have hpg_ij : toyPlusGExpected.get i.val j.val =
      ∑ k : Fin 311,
        if (toyPt349 ⟨k.val, by have := k.isLt; omega⟩).1 % 16 = i.val ∧
           (toyPt349 ⟨k.val + 1, by have := k.isLt; omega⟩).1 % 16 = j.val
        then (1 : ℤ) else 0 := by
    rw [← toyPlusGPairs_tally_eq, Mat16.get_foldl_inc toyPlusGPairs hl2 _ _ _ i.isLt j.isLt,
      Mat16.get_zero, zero_add]
    refine Finset.sum_bij (fun k _ => ⟨k.val, by rw [← hlen2]; exact k.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by rw [hlen2]; exact b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => by
        simp only [toyPlusGPairs, toyPt349, List.getElem_map, List.getElem_zip, List.getElem_tail]
        exact if_congr Iff.rfl rfl rfl)
  rw [hglv_ij, hglv_ji, hpg_ij]
  unfold toyGLVPlusGMat
  rw [Finset.sum_add_distrib]

private theorem toyS349Fast_symm : ∀ i j : Fin 16, toyS349Fast i j = toyS349Fast j i := by decide
private theorem toyS349Fast_vol : (∑ i : Fin 16, toyDeg349 i) = 935 := by decide
private theorem toyDeg349_pos : ∀ i : Fin 16, 0 < toyDeg349 i := by decide

private theorem toyCholeskyP_ok : ∀ i : Fin 16,
    let E : Fin 16 → Fin 16 → ℤ := fun a b =>
      4 ^ 2 * ((if a = b then 1 * 935 * toyDeg349 a else 0) -
        4 * (935 * toyS349Fast a b - toyDeg349 a * toyDeg349 b)) -
      ∑ k : Fin 16, toyLp349Fn a k * toyLp349Fn b k
    ∑ j : Fin 16, |E i j| ≤ 2 * E i i := by decide

private theorem toyCholeskyM_ok : ∀ i : Fin 16,
    let E : Fin 16 → Fin 16 → ℤ := fun a b =>
      4 ^ 2 * ((if a = b then 1 * 935 * toyDeg349 a else 0) +
        4 * (935 * toyS349Fast a b - toyDeg349 a * toyDeg349 b)) -
      ∑ k : Fin 16, toyLm349Fn a k * toyLm349Fn b k
    ∑ j : Fin 16, |E i j| ≤ 2 * E i i := by decide

/-- **Kernel-Certified Concrete Same-Prime `n ≠ p` vs. Smart `n = p` Spectral Gap Separation
(`glv_plusG_vs_smart_spectral_gap_separation`):**
On `R = 16` rooms for Sketch 16's genuine `b = 8` Bitcoin-shaped curve `y² = x³ + 7` over `𝔽_{349}`
(`p = 349 ≡ 1 (mod 3)` prime, `n = 313 ≠ 349` prime, `β = 226`, `λ = 98`, ALL `312` points and
`GLV ∪ +1G` transitions kernel-verified against Mathlib's `WeierstrassCurve`):
1. **`GLV ∪ +1G` (`n ≠ p`) Spectral Gap `≥ 3/4` (`μ₂ ≤ 1/4 ≤ 1/2`):**
   Every test vector `w : Fin 16 → ℝ` obeys
   `|wᵀ (toyGLVPlusGMat - d dᵀ / 935) w| ≤ (1 / 4) · wᵀ D w` (hence `≤ (1 / 2) · wᵀ D w`),
   and EVERY pair of room subsets `A, B : Finset (Fin 16)` obeys the exact Weighted Expander Mixing
   Lemma with `μ = 1 / 4`!
2. **Smart Anomalous `n = p` Collapse (`μ₂ > 9/10`, spectral gap `< 1/10`):**
   On the SAME `R = 16` rooms, Smart's shift `smartShiftMat 16 1` has exact mean-zero eigenvalue
   `cos(2π / 16) > 9 / 10` — a kernel-certified **`> 7.5×` spectral-gap separation**! -/
theorem glv_plusG_vs_smart_spectral_gap_separation :
    (Nat.Prime 349 ∧ Nat.Prime 313 ∧ 349 % 3 = 1 ∧ 313 ≠ 349 ∧ (313 : ℕ) • toyG349 = 0) ∧
    (∀ w : Fin 16 → ℝ,
      |∑ i : Fin 16, ∑ j : Fin 16,
        ((toyGLVPlusGMat i j : ℝ) - (toyDeg349 i : ℝ) * (toyDeg349 j : ℝ) / (935 : ℝ)) * w i * w j| ≤
      (1 / 4 : ℝ) * ∑ i : Fin 16, (toyDeg349 i : ℝ) * (w i) ^ 2) ∧
    (∀ w : Fin 16 → ℝ,
      |∑ i : Fin 16, ∑ j : Fin 16,
        ((toyGLVPlusGMat i j : ℝ) - (toyDeg349 i : ℝ) * (toyDeg349 j : ℝ) / (935 : ℝ)) * w i * w j| ≤
      (1 / 2 : ℝ) * ∑ i : Fin 16, (toyDeg349 i : ℝ) * (w i) ^ 2) ∧
    (∀ A B : Finset (Fin 16),
      |(∑ i ∈ A, ∑ j ∈ B, (toyGLVPlusGMat i j : ℝ)) -
          (∑ i ∈ A, (toyDeg349 i : ℝ)) * (∑ j ∈ B, (toyDeg349 j : ℝ)) / (935 : ℝ)| ≤
        (1 / 4 : ℝ) * Real.sqrt ((∑ i ∈ A, (toyDeg349 i : ℝ)) * (∑ j ∈ B, (toyDeg349 j : ℝ)))) ∧
    ((9 / 10 : ℝ) < Real.cos (2 * Real.pi / (16 : ℝ)) ∧
      ∀ μ₂ : ℝ,
        (∀ v : Fin 16 → ℝ, ∑ i : Fin 16, v i = 0 →
          |∑ i : Fin 16, ∑ j : Fin 16, smartShiftMat 16 1 i j * v i * v j| ≤
            μ₂ * ∑ i : Fin 16, (v i) ^ 2) →
        (9 / 10 : ℝ) < μ₂) := by
  have h14 : ∀ w : Fin 16 → ℝ,
      |∑ i : Fin 16, ∑ j : Fin 16,
        ((toyGLVPlusGMat i j : ℝ) - (toyDeg349 i : ℝ) * (toyDeg349 j : ℝ) / (935 : ℝ)) * w i * w j| ≤
      (1 / 4 : ℝ) * ∑ i : Fin 16, (toyDeg349 i : ℝ) * (w i) ^ 2 := by
    intro w
    have h := weighted_spectral_bound_of_cholesky_diagDom toyS349Fast toyS349Fast_symm
      toyDeg349 935 1 4 4 (by decide) (by decide) (by decide)
      toyLp349Fn toyLm349Fn toyCholeskyP_ok toyCholeskyM_ok w
    simpa only [toyGLVPlusGMat_eq_fast, Int.cast_one, Int.cast_ofNat] using h
  have h12 : ∀ w : Fin 16 → ℝ,
      |∑ i : Fin 16, ∑ j : Fin 16,
        ((toyGLVPlusGMat i j : ℝ) - (toyDeg349 i : ℝ) * (toyDeg349 j : ℝ) / (935 : ℝ)) * w i * w j| ≤
      (1 / 2 : ℝ) * ∑ i : Fin 16, (toyDeg349 i : ℝ) * (w i) ^ 2 := by
    intro w
    have hnn : 0 ≤ ∑ i : Fin 16, (toyDeg349 i : ℝ) * (w i) ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (by exact_mod_cast (toyDeg349_pos i).le) (sq_nonneg _)
    linarith [h14 w]
  have hmix : ∀ A B : Finset (Fin 16),
      |(∑ i ∈ A, ∑ j ∈ B, (toyGLVPlusGMat i j : ℝ)) -
          (∑ i ∈ A, (toyDeg349 i : ℝ)) * (∑ j ∈ B, (toyDeg349 j : ℝ)) / (935 : ℝ)| ≤
        (1 / 4 : ℝ) * Real.sqrt ((∑ i ∈ A, (toyDeg349 i : ℝ)) * (∑ j ∈ B, (toyDeg349 j : ℝ))) := by
    intro A B
    have hsym : ∀ i j : Fin 16, (toyGLVPlusGMat i j : ℝ) = (toyGLVPlusGMat j i : ℝ) := fun i j => by
      simp only [toyGLVPlusGMat_eq_fast]; exact_mod_cast toyS349Fast_symm i j
    exact weighted_expander_mixing_lemma (fun i j => (toyGLVPlusGMat i j : ℝ)) hsym
      (fun i => (toyDeg349 i : ℝ)) (fun i => by exact_mod_cast (toyDeg349_pos i).le)
      935 (1 / 4) (by norm_num) h14 A B
  refine ⟨⟨toyP349_prime, toyN313_prime, by decide, by decide, toyPt349_sound.1⟩,
    h14, h12, hmix, smart_anomalous_shift_rayleigh_ge.2.1, fun μ₂ hμ => ?_⟩
  exact lt_of_lt_of_le smart_anomalous_shift_rayleigh_ge.2.1
    ((smart_anomalous_shift_rayleigh_ge.1 16 (by decide)).2.2 μ₂ hμ)

end Section3ExpanderMixingAndSmartCollapse

/-! ## Section 4: Formalizing Sketch 16's Exact 3-Line Rosenbaum Walsh 2-Adic Parity Ceiling -/

section Section4RosenbaumParityCeiling

/-- Every Walsh–Hadamard coefficient `boolWalshCoeff n f a` (`n ≥ 1`) is EVEN (`2 ∣ Ŵ_f(a)`). -/
theorem two_dvd_boolWalshCoeff {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    (2 : ℤ) ∣ boolWalshCoeff n f a := by
  rw [boolWalshCoeff_eq_popcount]
  exact dvd_sub (dvd_pow_self (2 : ℤ) (by omega)) (dvd_mul_right (2 : ℤ) _)

/-- Exact bridge between the top-degree ANF coefficient `f2MonomialCoeff f Finset.univ` and
`boolPopcount f (mod 2)`. -/
theorem f2MonomialCoeff_univ_eq_boolPopcount {n : ℕ} (f : (Fin n → Bool) → Bool) :
    f2MonomialCoeff f Finset.univ = (boolPopcount f : ZMod 2) := by
  unfold f2MonomialCoeff boolPopcount
  have hcube : f2Cube (Finset.univ : Finset (Fin n)) = Finset.univ := by
    ext x; simp [f2Cube]
  rw [hcube]
  have hterm : ∀ x : Fin n → Bool, boolToZ2 (f x) = if f x = true then (1 : ZMod 2) else 0 :=
    fun x => by cases f x <;> rfl
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact characterization (`n ≥ 1`): `f2Degree f < n` if and only if `boolPopcount f` is EVEN (`2 ∣ popcount`). -/
theorem f2Degree_lt_iff_even_boolPopcount {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool) :
    f2Degree f < n ↔ 2 ∣ boolPopcount f := by
  have hle_n : f2Degree f ≤ n := by
    rw [f2Degree_le_iff]
    intro S _
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  constructor
  · intro hlt
    have hzero : f2MonomialCoeff f Finset.univ = 0 := by
      by_contra hne
      have hge : (Finset.univ : Finset (Fin n)).card ≤ f2Degree f :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [Finset.card_univ, Fintype.card_fin] at hge
      omega
    rw [f2MonomialCoeff_univ_eq_boolPopcount] at hzero
    exact (ZMod.natCast_eq_zero_iff (boolPopcount f) 2).mp hzero
  · intro heven
    have hzero : f2MonomialCoeff f Finset.univ = 0 := by
      rw [f2MonomialCoeff_univ_eq_boolPopcount]
      exact (ZMod.natCast_eq_zero_iff (boolPopcount f) 2).mpr heven
    by_contra hnot
    have heq : f2Degree f = n := by omega
    have hne_exists : ∃ S : Finset (Fin n), f2MonomialCoeff f S ≠ 0 ∧ S.card = n := by
      by_contra hno
      push Not at hno
      have hlt' : f2Degree f ≤ n - 1 := by
        rw [f2Degree_le_iff]
        intro S hS
        have hSc : S.card ≤ n := by
          calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
            _ = n := Fintype.card_fin n
        have hne_n : S.card ≠ n := hno S hS
        omega
      omega
    obtain ⟨S, hSne, hScard⟩ := hne_exists
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
    rw [hSuniv] at hSne
    exact hSne hzero

/-- **Even-Popcount `4 ∣ Ŵ_f(a)` Theorem (`four_dvd_boolWalshCoeff_of_even_popcount`):**
Whenever `n ≥ 2` and `boolPopcount f` is EVEN (`2 ∣ boolPopcount f`, equivalently `f2Degree f < n`),
**`(4 : ℤ) ∣ boolWalshCoeff n f a`** for EVERY linear mask `a : Fin n → Bool`! -/
theorem four_dvd_boolWalshCoeff_of_even_popcount {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → Bool) → Bool) (heven : 2 ∣ boolPopcount f) (a : Fin n → Bool) :
    (4 : ℤ) ∣ boolWalshCoeff n f a := by
  rw [boolWalshCoeff_eq_popcount]
  have h4pow : (4 : ℤ) ∣ (2 : ℤ) ^ n := by
    have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by decide
    rw [h4]
    exact pow_dvd_pow (2 : ℤ) hn
  have hpop_even : 2 ∣ boolPopcount (fun x => xor (f x) (GoldreichLevin.innerProdMod2 a x)) := by
    rw [← ZMod.natCast_eq_zero_iff, ← f2MonomialCoeff_univ_eq_boolPopcount, f2MonomialCoeff_xor]
    have hf0 : f2MonomialCoeff f Finset.univ = 0 := by
      rw [f2MonomialCoeff_univ_eq_boolPopcount]
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr heven
    have hlin0 : f2MonomialCoeff (fun x => GoldreichLevin.innerProdMod2 a x) Finset.univ = 0 := by
      let L : MCAffine n := ⟨false, a⟩
      have hLeval : L.eval = fun x => GoldreichLevin.innerProdMod2 a x := by
        funext x; rw [mcAffine_eval_eq_xor_innerProd]; simp [L]
      rw [← hLeval]
      exact f2MonomialCoeff_mcAffine_eq_zero L Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
    rw [hf0, hlin0, add_zero]
  rcases hpop_even with ⟨k, hk⟩
  have h4mul : (4 : ℤ) ∣ 2 * (boolPopcount (fun x => xor (f x) (GoldreichLevin.innerProdMod2 a x)) : ℤ) := by
    refine ⟨(k : ℤ), ?_⟩
    have hkz : (boolPopcount (fun x => xor (f x) (GoldreichLevin.innerProdMod2 a x)) : ℤ) = 2 * (k : ℤ) := by
      exact_mod_cast hk
    linarith
  exact dvd_sub h4pow h4mul

/-- Exact equivalence (`n ≥ 2`): `f2Degree f < n ↔ ∀ a, (4 : ℤ) ∣ boolWalshCoeff n f a`. -/
theorem f2Degree_lt_iff_four_dvd_all_walsh {n : ℕ} (hn : 2 ≤ n) (f : (Fin n → Bool) → Bool) :
    f2Degree f < n ↔ ∀ a : Fin n → Bool, (4 : ℤ) ∣ boolWalshCoeff n f a := by
  constructor
  · intro hlt a
    exact four_dvd_boolWalshCoeff_of_even_popcount hn f ((f2Degree_lt_iff_even_boolPopcount (by omega) f).mp hlt) a
  · intro hall
    rw [f2Degree_lt_iff_even_boolPopcount (by omega)]
    have h0 := hall (fun _ => false)
    rw [boolWalshCoeff_zero] at h0
    have h4pow : (4 : ℤ) ∣ (2 : ℤ) ^ n := by
      have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by decide
      rw [h4]; exact pow_dvd_pow (2 : ℤ) hn
    have h4pop : (4 : ℤ) ∣ 2 * (boolPopcount f : ℤ) := by
      have := dvd_sub h4pow h0; simpa only [sub_sub_cancel] using this
    rcases h4pop with ⟨k, hk⟩
    have hk2 : (2 : ℤ) ∣ (boolPopcount f : ℤ) := ⟨k, by linarith⟩
    exact Int.ofNat_dvd.mp (by simpa using hk2)

/-- **Sketch 16 Headline Theorem — Rosenbaum Walsh 2-Adic Parity Ceiling
(`rosenbaum_walsh_cannot_beat_anfDeg_of_high_deg`):**
For EVERY `n ≥ 2`, EVERY Boolean function `f : (Fin n → Bool) → Bool`, EVERY linear mask
`a : Fin n → Bool`, and EVERY non-divisibility witness `(2 : ℤ) ^ r ∤ boolWalshCoeff n f a`
(from which `WalshDivisibilityMCFloor.mc_ge_of_walsh_not_dvd` extracts `n + 1 - r ≤ C.mcSize`):
1. If `f2Degree f = n`, then `2 ∣ boolWalshCoeff n f a`, so `2 ≤ r` and
   **`n + 1 - r ≤ n - 1 = f2Degree f - 1`**;
2. If `f2Degree f = n - 1`, then `4 ∣ boolWalshCoeff n f a`, so `3 ≤ r` and
   **`n + 1 - r ≤ n - 2 = f2Degree f - 1`**;
3. Combined: whenever `n - 1 ≤ f2Degree f` (which holds on ALL `277 / 277` real `secp256k1`
   `Low16..Low24` slices in Sketch 16!), Rosenbaum's Walsh 2-adic bound `n + 1 - r` can **NEVER**
   strictly exceed `f2Degree f - 1`! -/
theorem rosenbaum_walsh_cannot_beat_anfDeg_of_high_deg {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    (f2Degree f = n →
      (2 : ℤ) ∣ boolWalshCoeff n f a ∧
      ∀ r : ℕ, ¬ ((2 : ℤ) ^ r ∣ boolWalshCoeff n f a) → 2 ≤ r ∧ n + 1 - r ≤ f2Degree f - 1) ∧
    (f2Degree f = n - 1 →
      (4 : ℤ) ∣ boolWalshCoeff n f a ∧
      ∀ r : ℕ, ¬ ((2 : ℤ) ^ r ∣ boolWalshCoeff n f a) → 3 ≤ r ∧ n + 1 - r ≤ f2Degree f - 1) ∧
    (n - 1 ≤ f2Degree f →
      ∀ r : ℕ, ¬ ((2 : ℤ) ^ r ∣ boolWalshCoeff n f a) → n + 1 - r ≤ f2Degree f - 1) := by
  have h2 : (2 : ℤ) ∣ boolWalshCoeff n f a := two_dvd_boolWalshCoeff (by omega) f a
  have hcase_n : f2Degree f = n →
      (2 : ℤ) ∣ boolWalshCoeff n f a ∧
      ∀ r : ℕ, ¬ ((2 : ℤ) ^ r ∣ boolWalshCoeff n f a) → 2 ≤ r ∧ n + 1 - r ≤ f2Degree f - 1 := by
    intro hdeg
    refine ⟨h2, fun r hndvd => ?_⟩
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hcases : r = 0 ∨ r = 1 := by omega
      rcases hcases with rfl | rfl
      · exact hndvd (by simp)
      · exact hndvd (by simpa using h2)
    exact ⟨hr2, by omega⟩
  have hcase_nm1 : f2Degree f = n - 1 →
      (4 : ℤ) ∣ boolWalshCoeff n f a ∧
      ∀ r : ℕ, ¬ ((2 : ℤ) ^ r ∣ boolWalshCoeff n f a) → 3 ≤ r ∧ n + 1 - r ≤ f2Degree f - 1 := by
    intro hdeg
    have hlt : f2Degree f < n := by omega
    have h4 : (4 : ℤ) ∣ boolWalshCoeff n f a :=
      (f2Degree_lt_iff_four_dvd_all_walsh hn f).mp hlt a
    refine ⟨h4, fun r hndvd => ?_⟩
    have hr3 : 3 ≤ r := by
      by_contra hlt3
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hndvd (by simp)
      · exact hndvd (by simpa using h2)
      · exact hndvd (by simpa using h4)
    exact ⟨hr3, by omega⟩
  refine ⟨hcase_n, hcase_nm1, fun hge r hndvd => ?_⟩
  have hle_n : f2Degree f ≤ n := by
    rw [f2Degree_le_iff]
    intro S _
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  rcases (show f2Degree f = n ∨ f2Degree f = n - 1 by omega) with hEq | hEq
  · exact ((hcase_n hEq).2 r hndvd).2
  · exact ((hcase_nm1 hEq).2 r hndvd).2

end Section4RosenbaumParityCeiling

/-! ## Unified Capstone: Wave 25A Master Theorem -/

/-- **Wave 25A Unified Capstone (`wave25a_glv_crossRoom_expander_master`):**
Unites all four pillars of Sketch 16 and the `×λ` GLV Cross-Room Middle-Waist attack into one
kernel-verified master theorem:
1. **Section 1 (Hexagonal `A_2` Eisenstein Lattice & `k = 128` / `k = 192` Cross-Room Non-Collapse):**
   * Exact Gauss-reduced `A_2` Eisenstein basis for Bitcoin `secp256k1` (`det = p`,
     `eisensteinNorm = p`, shortest Euclidean squared norm `> 2^{255}`);
   * Exact **`≤ 4`** `k = 128` room-pair non-collapse for BOTH `MSB` AND `LSB` rooms (and full
     5-bit waist `{126..130}` non-collapse + `S.card ≤ 4 · partnerRooms.card` room scattering!);
   * Exact Gauss-reduced `A_2` Eisenstein bases and `k = 192` `≤ 4` `MSB`/`LSB` non-collapse across
     ALL FIVE 384-bit `secp384k1` candidates!
2. **Section 2 (`×λ` GLV-Coherent Cross-Room Algebraic Floor at `B = 2^{256}` & Wrap-Slip Test):**
   * Unconditional `2^{252} < T^2 · D` (`T ≤ 2^{125}`) even at `B = 2^{128}` or `B = 2^{256}` rooms,
     connected-component collapse `T = 1 → 2^{252} < D, 253 ≤ depth`, and shift-coherent
     `T = 2^{60} → 2^{192} < D`;
   * Sharp `n = p` vs. `n ≠ p` wrap-slip separation: zero wrap slip (`deg = 1, depth = 1`) on
     anomalous `y² = x³ + 5 (mod 7)` (`n = p = 7`), vs. `100%` failure on `[4, n - 1]`, `≤ 4` fiber
     bound (`> 2^{253}` distinct wrap slips), and zero consecutive wrap-free pairs for ANY `c` on
     Bitcoin `secp256k1`!
3. **Section 3 (Expander Mixing, Smart `n = p` Collapse, & `p = 349, R = 16` Spectral Separation):**
   * Smart `n = p` contiguous shift collapses to `μ₂ ≥ cos(2π / R) ≥ 1 - 2π² / R²` (`> 9/10` at
     `R = 16`, `> 99/100` at `R = 256`);
   * Kernel-certified `p = 349, n = 313, R = 16` `GLV ∪ +1G` expander has **`μ₂ ≤ 1/4`**
     (`≤ 1/2`, spectral gap `≥ 3/4`) and satisfies Weighted Expander Mixing, separating genuine
     `j = 0` (`n ≠ p`) from Smart `n = p` (`μ₂ > 9/10`) by **`> 7.5×`**!
4. **Section 4 (Rosenbaum Walsh 2-Adic Parity Ceiling):**
   * For EVERY `n ≥ 2` and EVERY `f` with `n - 1 ≤ f2Degree f`, Rosenbaum's Walsh 2-adic bound
     `n + 1 - r` is strictly capped at `≤ f2Degree f - 1`! -/
theorem wave25a_glv_crossRoom_expander_master :
    -- Section 1: secp256k1 & all five secp384k1 A_2 Eisenstein lattice & k=128/k=192 non-collapse
    ((secp256k1GlvA1 * secp256k1GlvB2 - secp256k1GlvB1 * secp256k1GlvA2 = (Secp256k1.p : ℤ) ∧
      eisensteinNorm secp256k1GlvA1 secp256k1GlvB1 = (Secp256k1.p : ℤ) ∧
      (2 : ℤ) ^ 255 < euclidNormSq secp256k1GlvA1 secp256k1GlvB1 ∧
      (∀ r₁ r₂ : ℕ,
        ((Finset.range Secp256k1.p).filter fun x =>
          x / 2 ^ 128 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) / 2 ^ 128 = r₂).card ≤ 4) ∧
      (∀ r₁ r₂ : ℕ,
        ((Finset.range Secp256k1.p).filter fun x =>
          x % 2 ^ 128 = r₁ ∧ (x * Secp256k1.beta % Secp256k1.p) % 2 ^ 128 = r₂).card ≤ 4)) ∧
      (GLV384BasisCertValid callebtc384k1 glvCallebtc384k1 basisCallebtc384k1 ∧
       GLV384BasisCertValid roasbeefMain384k1 glvRoasbeefMain384k1 basisRoasbeefMain384k1 ∧
       GLV384BasisCertValid roasbeefSmallC384k1 glvRoasbeefSmallC384k1 basisRoasbeefSmallC384k1 ∧
       GLV384BasisCertValid roasbeefTwistOptB11 glvRoasbeefTwistOptB11 basisRoasbeefTwistOptB11 ∧
       GLV384BasisCertValid roasbeefLeanCert384k1 glvRoasbeefLeanCert384k1 basisRoasbeefLeanCert384k1)) ∧
    -- Section 2: GLV-coherent cross-room algebraic floor at B = 2^256 & n = p wrap-slip separation
    ((∀ {B T : ℕ}, T ≤ 2 ^ 125 →
        ∀ C : GLVCoherentStripCircuit Secp256k1.p B T,
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
          2 ^ 252 < T ^ 2 * C.maxDeg) ∧
      (Fintype.card anomJ0Curve7.toAffine.Point = 7 ∧
        (∀ m : ℕ, ((4 * m % 7 : ℕ) : ZMod 7) = (4 : ZMod 7) * (m : ZMod 7))) ∧
      (2 ^ 253 < ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
          ((Secp256k1.lam * m % Secp256k1.n : ℕ) : ZMod Secp256k1.p) -
            (Secp256k1.lam : ZMod Secp256k1.p) * (m : ZMod Secp256k1.p)).card)) ∧
    -- Section 3: Kernel-certified p=349, R=16 GLV u +1G (mu2 <= 1/4) vs Smart n=p (mu2 > 9/10)
    ((∀ w : Fin 16 → ℝ,
        |∑ i : Fin 16, ∑ j : Fin 16,
          ((toyGLVPlusGMat i j : ℝ) - (toyDeg349 i : ℝ) * (toyDeg349 j : ℝ) / (935 : ℝ)) * w i * w j| ≤
        (1 / 4 : ℝ) * ∑ i : Fin 16, (toyDeg349 i : ℝ) * (w i) ^ 2) ∧
      (9 / 10 : ℝ) < Real.cos (2 * Real.pi / (16 : ℝ)) ∧
      (99 / 100 : ℝ) < Real.cos (2 * Real.pi / (256 : ℝ))) ∧
    -- Section 4: Sketch 16 Rosenbaum Walsh 2-adic parity ceiling
    (∀ {n : ℕ}, 2 ≤ n → ∀ (f : (Fin n → Bool) → Bool) (a : Fin n → Bool) (r : ℕ),
      n - 1 ≤ f2Degree f → ¬ ((2 : ℤ) ^ r ∣ boolWalshCoeff n f a) →
      n + 1 - r ≤ f2Degree f - 1) := by
  refine ⟨⟨⟨secp256k1_glv_lattice_det.1, secp256k1_glv_eisenstein_norm.1,
      secp256k1_glv_lattice_min_norm.1, secp256k1_glv_msb128_roomPair_card_le,
      secp256k1_glv_lsb128_roomPair_card_le⟩,
      all_five_secp384k1_glv_roomPair_card_le⟩,
    ⟨secp256k1_glv_orbit_class_deg_floor.1,
      ⟨glv_wrap_slip_vs_anomalous_n_eq_p.1.2.1, glv_wrap_slip_vs_anomalous_n_eq_p.1.2.2.2.1⟩,
      glv_wrap_slip_vs_anomalous_n_eq_p.2.2.2.2.1⟩,
    ⟨glv_plusG_vs_smart_spectral_gap_separation.2.1,
      smart_anomalous_shift_rayleigh_ge.2.1,
      smart_anomalous_shift_rayleigh_ge.2.2⟩,
    fun hn f a r hdeg hndvd => (rosenbaum_walsh_cannot_beat_anfDeg_of_high_deg hn f a).2.2 hdeg r hndvd⟩

end RhoFloor.GLVCrossRoomExpanderFloor
