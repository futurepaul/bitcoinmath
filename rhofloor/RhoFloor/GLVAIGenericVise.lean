module

public import RhoFloor.AIGenericFloor
public import RhoFloor.CircuitCeilings
public import RhoFloor.GLVGenericVise

/-!
# Order-6 GLV-Equivariant Auxiliary-Input Generic Group Model (`GLV-AI-GGM`) Vise on `secp256k1`

This module seals the **GLV-Equivariant Auxiliary-Input Generic Group Model (`GLV-AI-GGM`)**
from **both sides** on Bitcoin's exact curve `Secp256k1.Subgroup`, closing the final corner of the
generic / preprocessing continent (`GenericFloor`, `GLVGenericVise`, `AIGenericFloor`,
`CircuitCeilings`).

## Model (Labeled `G₆`-Equivariant AI-GGM: `GLVAIGenericAdversary`)

For a prime-order cyclic group `ZMod N` equipped with an order-6 GLV automorphism subgroup
`G₆ = {±1, ±ω, ±ω²} ≤ (ZMod N)ˣ` (`ω² + ω + 1 = 0`, `2 ≠ 0`, `3 ≠ 0`), `G₆` acts freely on
`(ZMod N) \ {0}`, partitioning the `N - 1` nonzero scalars into `M = (N - 1) / 6` disjoint orbits
(`GLVOrbit N ω`).

1. **Random `G₆`-Equivariant Encoding (`GLVEquiv N ω L`):**
   Given an orbit-label space `L` of cardinality `M = (N - 1) / 6`, a GLV-equivariant random
   labeling `σ = (π, ρ) : GLVEquiv N ω L` consists of a uniform bijection `π : GLVOrbit N ω ≃ L`
   labeling the `M` nonzero `G₆`-orbits together with an independent uniform orientation
   `ρ : GLVOrbit N ω → Fin 6` inside each orbit (`|GLVEquiv N ω L| = M! · 6^M`).
   Evaluating `σ` on a scalar `z : ZMod N` yields:
   * `none` if `z = 0`,
   * `some (π (orb z), glvMul (mult z) (ρ (orb z)))` if `z ≠ 0`.
   This is a genuine bijection `ZMod N ≃ Option (L × Fin 6)` that is **strictly `G₆`-equivariant**
   (`σ.apply (glvElem ω h * z) = actGLVLabel h (σ.apply z)`), so the adversary computes all 6
   free curve symmetries `{±P, ±φ(P), ±φ²(P)}` on labels with **zero** oracle queries.

2. **Unbounded Offline Preprocessing + Adaptive Online Queries (`GLVAIGenericAdversary`):**
   * `preprocess : GLVEquiv N ω L → Fin (2 ^ S)` inspects the entire `G₆`-equivariant encoding `σ`
     and outputs an `S`-bit cheat sheet `a`.
   * `online : Fin (2 ^ S) → Option (L × Fin 6) → Option (L × Fin 6) → GenericTree N (Option (L × Fin 6)) (ZMod N) 2 T`
     receives `a`, `σ(1)`, and `σ(x)`, performs at most `T` adaptive affine group operations, and
     outputs its discrete-log guess `x̂ : ZMod N`.

Both the **lower bound** (Part 2) and the **matching constructive upper bounds** (Part 3) are proved
in this **exact same** `GLVAIGenericAdversary` model. Note that this is an AI-GGM / RAM
preprocessing model (cheat-sheet bits `S` + adaptive online oracle queries `T`), distinct from
single-instance combinational DAG `BoolCircuit` size.

## Main Results (Zero `sorry`, Zero `native_decide`, Pure Exact `ℕ` Counting)

1. **Zero-Log-Factor GLV-AI-GGM Lower Bound (`glv_ai_ggm_tradeoff`, `glv_ai_ggm_orbit_frac_tradeoff`):**
   Via Shannon advice amplification (`Compression.advice_amplification_bound`) and exact
   subspace-rank Pascal backward induction tracking the `6`-fold orbit collisions (`(M - s)! · 6^(M - s)`
   extensions, `6 · (M - s)` fresh orbit-orientation branches canceling the factor of `6` identically,
   and `≤ 6 · B + 1` rank-increasing collision branches):
   $$\mathrm{glvAiTotalWinCount}(A) \le \big(72 (S + 1)(T + 1)^2 + 12 (T + 1)\big) \cdot |\mathrm{GLVEquiv}|,$$
   equivalently in terms of the orbit count `M = (N - 1) / 6`:
   $$\Pr_{\sigma, x}[\mathrm{win}] \le \frac{12 (S + 1)(T + 1)^2 + 2 (T + 1)}{M}.$$
   On Bitcoin's `secp256k1` (`M = glvOrbitCount = (n - 1) / 6`):
   * Balanced `S ≤ T`, `Pr ≥ 1/2`: `T ≥ glvAiBalancedThreshold = 9299054633987895591914832 > 2 ^ 82`
     (strictly `6^(1/3) ≈ 1.817×` below `AIGenericFloor.aiBalancedThreshold > 2 ^ 83`).
   * Balanced `S ≤ T`, `Pr ≥ 1/129`: `T ≥ glvAiBalanced129Threshold = 2318740927735361664735907 > 2 ^ 80`.
   * Zero-advice `S = 0`, `Pr ≥ 1/2`: `T ≥ glvAiOnlineHalfThreshold > 2 ^ 124`.

2. **Matching Constructive GLV-AI-GGM Upper Bounds (`glv_chain_merge_ceiling`, `glv_bsgs_ceiling`):**
   Using the cyclic quotient-group isomorphism `(ZMod N)ˣ ⧸ G₆ ≃ ZMod M` (`glvOrbitEquivZMod`),
   any simple affine adversary over `ZMod M` (including both `CircuitCeilings.chainMergeAdversary`
   and `CircuitCeilings.bsgsAdversary`) lifts directly into a `GLVAIGenericAdversary N ω L S (T + 1)`
   with the **exact same `S` advice bits** and **exact `6×` orbit compression**:
   * **GLV Chain-Merge Ceiling (`glv_chain_merge_ceiling`):** for `40 * K * T^2 ≤ M` and
     `M ^ (2 * K) ≤ 2 ^ S`, achieves `Pr[win] ≥ (6 * K * T^2 + 2) / (2 * N) > 6 * (K * T^2 / (2 * N))`
     in `2 * T + 1` online queries. On `secp256k1` at matched `Pr ≥ 1/129`, balanced
     `S = T = glvAiBalancedUpper129 = 84715694626683832026398001` strictly beats plain
     `CircuitCeilings`'s `2 ^ 87` ceiling by more than the `6^(1/3)` GLV factor
     (`6 * glvAiBalancedUpper129 ^ 3 < (2 ^ 87) ^ 3`), and sits within `37×` of the matched
     `Pr ≥ 1/129` lower bound `glvAiBalanced129Threshold`. At `S = T = glvAiBalancedUpper81 < 2 ^ 87`,
     it simultaneously beats both the `2 ^ 87` cost and the `1/129` probability (`Pr ≥ 1/81`).
   * **GLV Zero-Advice BSGS Ceiling (`glv_bsgs_ceiling`):** achieves 100% win rate on `secp256k1`
     with `S = 0` and `T = glvBsgsQueryCount < 2 ^ 128 < GenericFloor.genericHalfThreshold`.

3. **Headline Two-Sided GLV-AI-GGM Vise (`secp256k1_glv_ai_ggm_vise`):**
   Bundles the lower floor, matching upper ceiling, zero-advice online vise, and exact `6×` /
   `6^(1/3)` orbit-compression separation on Bitcoin's `secp256k1`.
-/

@[expose] public section

namespace RhoFloor.GLVAIGenericVise

open RhoFloor.Secp256k1
open RhoFloor.Compression
open RhoFloor.AIGenericFloor
open RhoFloor.CircuitCeilings
open RhoFloor.GLVGenericVise

/-! ## Part 1: GLV Orbit Space, `G₆`-Equivariant Bijections, and `GLVAIGenericAdversary` -/

section Fin6GroupLaws

theorem glvMul_assoc (a b c : Fin 6) : glvMul (glvMul a b) c = glvMul a (glvMul b c) := by
  revert a b c; decide

theorem glvMul_comm (a b : Fin 6) : glvMul a b = glvMul b a := by
  revert a b; decide

theorem glvMul_zero (a : Fin 6) : glvMul a 0 = a := by
  revert a; decide

theorem zero_glvMul (a : Fin 6) : glvMul 0 a = a := by
  revert a; decide

theorem glvMul_inv_self (a : Fin 6) : glvMul a (glvInv a) = 0 := by
  revert a; decide

theorem glvMul_self_inv (a : Fin 6) : glvMul (glvInv a) a = 0 := by
  revert a; decide

theorem glvInv_glvInv (a : Fin 6) : glvInv (glvInv a) = a := by
  revert a; decide

theorem glvInv_glvMul (a b : Fin 6) : glvInv (glvMul a b) = glvMul (glvInv a) (glvInv b) := by
  revert a b; decide

theorem glvMul_left_cancel {a b c : Fin 6} (h : glvMul a b = glvMul a c) : b = c := by
  have hall : ∀ x y z : Fin 6, glvMul x y = glvMul x z → y = z := by decide
  exact hall a b c h

theorem glvMul_right_cancel {a b c : Fin 6} (h : glvMul a c = glvMul b c) : a = b := by
  have hall : ∀ x y z : Fin 6, glvMul x z = glvMul y z → x = y := by decide
  exact hall a b c h

end Fin6GroupLaws

section OrbitModel

/-- The finite type of nonzero `G₆`-orbits in `(ZMod N) \ {0}` (`(N - 1) / 6` elements). -/
abbrev GLVOrbit (N : ℕ) [NeZero N] (ω : ZMod N) : Type :=
  {O : Finset (ZMod N) // O ∈ glvOrbits ω}

theorem card_glvOrbitSpace {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    Fintype.card (GLVOrbit N ω) = (N - 1) / 6 := by
  rw [Fintype.card_coe, card_glvOrbits_eq hω h2 h3]

theorem glv_orbitCount_pos {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    0 < (N - 1) / 6 := by
  have hp : N.Prime := Fact.out
  have hN2 : N ≠ 2 := by
    intro h; subst h
    have h0 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
    exact h2 (by simpa using h0)
  have hN3 : N ≠ 3 := by
    intro h; subst h
    have h0 : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
    exact h3 (by simpa using h0)
  have hge5 : 5 ≤ N := by
    have h2le : 2 ≤ N := hp.two_le
    by_contra hlt
    have h4 : N = 4 := by omega
    subst h4
    exact absurd hp (by decide)
  have hdvd : 6 ∣ (N - 1) := six_dvd_sub_one_of_glv hω h2 h3
  rcases hdvd with ⟨k, hk⟩
  omega

/-- Canonical nonzero representative of a `G₆`-orbit `O : GLVOrbit N ω`. -/
noncomputable def glvOrbitRep {N : ℕ} [NeZero N] {ω : ZMod N} (O : GLVOrbit N ω) : ZMod N :=
  Classical.choose (Finset.mem_image.mp O.2)

theorem glvOrbitRep_ne_zero {N : ℕ} [NeZero N] {ω : ZMod N} (O : GLVOrbit N ω) :
    glvOrbitRep O ≠ 0 :=
  (Finset.mem_erase.mp (Classical.choose_spec (Finset.mem_image.mp O.2)).1).1

theorem glvOrbit_glvOrbitRep {N : ℕ} [NeZero N] {ω : ZMod N} (O : GLVOrbit N ω) :
    glvOrbit ω (glvOrbitRep O) = O.1 :=
  (Classical.choose_spec (Finset.mem_image.mp O.2)).2

theorem glvOrbitRep_mem {N : ℕ} [NeZero N] {ω : ZMod N} (O : GLVOrbit N ω) :
    glvOrbitRep O ∈ O.1 := by
  rw [← glvOrbit_glvOrbitRep O]
  exact mem_glvOrbit_self ω (glvOrbitRep O)

/-- Map any nonzero scalar `z : ZMod N` to its `G₆`-orbit in `GLVOrbit N ω`. -/
def glvOrbitOf {N : ℕ} [NeZero N] (ω : ZMod N) (z : ZMod N) (hz : z ≠ 0) : GLVOrbit N ω :=
  ⟨glvOrbit ω z, Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩, rfl⟩⟩

theorem glvOrbitOf_rep {N : ℕ} [NeZero N] {ω : ZMod N} (O : GLVOrbit N ω) :
    glvOrbitOf ω (glvOrbitRep O) (glvOrbitRep_ne_zero O) = O := by
  ext1
  exact glvOrbit_glvOrbitRep O

/-- The unique `G₆` multiplier relating a nonzero scalar `z` to its canonical orbit representative:
`glvElem ω (glvMultOf ω z hz) * glvOrbitRep (glvOrbitOf ω z hz) = z`. -/
noncomputable def glvMultOf {N : ℕ} [NeZero N] (ω : ZMod N) (z : ZMod N) (hz : z ≠ 0) : Fin 6 :=
  Classical.choose ((mem_glvOrbit_iff ω (glvOrbitRep (glvOrbitOf ω z hz)) z).mp (by
    rw [glvOrbit_glvOrbitRep]
    exact mem_glvOrbit_self ω z))

theorem glvElem_glvMultOf_mul_rep {N : ℕ} [NeZero N] (ω : ZMod N) (z : ZMod N) (hz : z ≠ 0) :
    glvElem ω (glvMultOf ω z hz) * glvOrbitRep (glvOrbitOf ω z hz) = z :=
  Classical.choose_spec ((mem_glvOrbit_iff ω (glvOrbitRep (glvOrbitOf ω z hz)) z).mp (by
    rw [glvOrbit_glvOrbitRep]
    exact mem_glvOrbit_self ω z))

theorem glvMultOf_unique {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {z : ZMod N} (hz : z ≠ 0) {g : Fin 6}
    (hg : glvElem ω g * glvOrbitRep (glvOrbitOf ω z hz) = z) :
    g = glvMultOf ω z hz := by
  have hrep : glvOrbitRep (glvOrbitOf ω z hz) ≠ 0 := glvOrbitRep_ne_zero _
  have heq : glvElem ω g * glvOrbitRep (glvOrbitOf ω z hz) =
      glvElem ω (glvMultOf ω z hz) * glvOrbitRep (glvOrbitOf ω z hz) :=
    hg.trans (glvElem_glvMultOf_mul_rep ω z hz).symm
  exact glvElem_injective hω h2 h3 (mul_right_cancel₀ hrep heq)

theorem glvOrbitOf_glvMul {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h : Fin 6) {z : ZMod N} (hz : z ≠ 0) :
    glvOrbitOf ω (glvElem ω h * z) (mul_ne_zero (glvElem_ne_zero hω h) hz) =
      glvOrbitOf ω z hz := by
  ext1
  exact glvOrbit_eq_of_mem hω ((mem_glvOrbit_iff ω z _).mpr ⟨h, rfl⟩)

theorem glvMultOf_glvMul {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    (h : Fin 6) {z : ZMod N} (hz : z ≠ 0) :
    glvMultOf ω (glvElem ω h * z) (mul_ne_zero (glvElem_ne_zero hω h) hz) =
      glvMul h (glvMultOf ω z hz) := by
  symm
  apply glvMultOf_unique hω h2 h3 (mul_ne_zero (glvElem_ne_zero hω h) hz)
  rw [glvOrbitOf_glvMul hω h hz, glvElem_mul hω, mul_assoc, glvElem_glvMultOf_mul_rep]

/-- A `G₆`-equivariant random labeling of `(ZMod N, G₆)` into `Option (L × Fin 6)`:
a bijection `orbitPerm` labeling the `(N - 1) / 6` nonzero `G₆`-orbits, paired with an independent
random orientation `orient` in `Fin 6` for each orbit. -/
@[ext]
structure GLVEquiv (N : ℕ) [NeZero N] (ω : ZMod N) (L : Type) where
  orbitPerm : GLVOrbit N ω ≃ L
  orient : GLVOrbit N ω → Fin 6

/-- Explicit equivalence `GLVEquiv N ω L ≃ (GLVOrbit N ω ≃ L) × (GLVOrbit N ω → Fin 6)`. -/
def glvEquivProdEquiv (N : ℕ) [NeZero N] (ω : ZMod N) (L : Type) :
    GLVEquiv N ω L ≃ (GLVOrbit N ω ≃ L) × (GLVOrbit N ω → Fin 6) where
  toFun σ := (σ.orbitPerm, σ.orient)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeGLVEquiv {N : ℕ} [NeZero N] {ω : ZMod N}
    {L : Type} [Fintype L] [DecidableEq L] : Fintype (GLVEquiv N ω L) :=
  Fintype.ofEquiv _ (glvEquivProdEquiv N ω L).symm

/-- Exact cardinality of the GLV-equivariant labeling space: `M! · 6^M` where `M = (N - 1) / 6`. -/
theorem card_glvEquiv {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6) :
    Fintype.card (GLVEquiv N ω L) =
      ((N - 1) / 6).factorial * 6 ^ ((N - 1) / 6) := by
  have hcardO : Fintype.card (GLVOrbit N ω) = (N - 1) / 6 := card_glvOrbitSpace hω h2 h3
  have heqOL : Fintype.card (GLVOrbit N ω) = Fintype.card L := hcardO.trans hcardL.symm
  obtain ⟨e₀⟩ := Fintype.card_eq.mp heqOL
  rw [Fintype.card_congr (glvEquivProdEquiv N ω L), Fintype.card_prod]
  have hcard1 : Fintype.card (GLVOrbit N ω ≃ L) = ((N - 1) / 6).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (GLVOrbit N ω)) e₀.symm),
      Fintype.card_perm, hcardO]
  have hcard2 : Fintype.card (GLVOrbit N ω → Fin 6) = 6 ^ ((N - 1) / 6) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardO]
  rw [hcard1, hcard2]

/-- Free `G₆`-action on GLV labels `Option (L × Fin 6)`: `0` stays `none`, while multiplying a
nonzero point by `glvElem ω h` shifts only its orientation component by `glvMul h`. -/
def actGLVLabel {L : Type} (h : Fin 6) : Option (L × Fin 6) → Option (L × Fin 6)
  | none => none
  | some (ℓ, g) => some (ℓ, glvMul h g)

/-- Evaluate a GLV-equivariant labeling `σ : GLVEquiv N ω L` at a scalar `z : ZMod N`. -/
noncomputable def GLVEquiv.apply {N : ℕ} [NeZero N] {ω : ZMod N} {L : Type}
    (σ : GLVEquiv N ω L) (z : ZMod N) : Option (L × Fin 6) :=
  if hz : z = 0 then none
  else
    let O := glvOrbitOf ω z hz
    some (σ.orbitPerm O, glvMul (glvMultOf ω z hz) (σ.orient O))

@[simp]
theorem GLVEquiv.apply_zero {N : ℕ} [NeZero N] {ω : ZMod N} {L : Type}
    (σ : GLVEquiv N ω L) : σ.apply 0 = none := by
  simp [GLVEquiv.apply]

theorem GLVEquiv.apply_eq_none_iff {N : ℕ} [NeZero N] {ω : ZMod N} {L : Type}
    (σ : GLVEquiv N ω L) (z : ZMod N) : σ.apply z = none ↔ z = 0 := by
  unfold GLVEquiv.apply
  split_ifs with hz
  · exact ⟨fun _ => hz, fun _ => rfl⟩
  · simp [hz]

/-- **Exact `G₆`-Equivariance of `GLVEquiv.apply`:** applying any of the 6 free curve symmetries
`{±1, ±ω, ±ω²}` to `z` transforms its label purely via the query-free map `actGLVLabel h`. -/
theorem GLVEquiv.apply_glvElem_mul {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} (σ : GLVEquiv N ω L) (h : Fin 6) (z : ZMod N) :
    σ.apply (glvElem ω h * z) = actGLVLabel h (σ.apply z) := by
  by_cases hz : z = 0
  · subst hz; simp [actGLVLabel]
  · have hhz : glvElem ω h * z ≠ 0 := mul_ne_zero (glvElem_ne_zero hω h) hz
    simp only [GLVEquiv.apply, hz, hhz, ↓reduceDIte, actGLVLabel]
    rw [glvOrbitOf_glvMul hω h hz, glvMultOf_glvMul hω h2 h3 h hz, glvMul_assoc]

/-- **Same-Orbit-Label Relation Recovery:** if `z₁, z₂` receive the same orbit label `ℓ` with
orientations `g₁, g₂`, then `z₁ = glvElem ω (glvMul g₁ (glvInv g₂)) * z₂`. -/
theorem GLVEquiv.eq_glvMul_of_apply_orbit_eq {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) {L : Type} (σ : GLVEquiv N ω L)
    {z₁ z₂ : ZMod N} {ℓ : L} {g₁ g₂ : Fin 6}
    (h₁ : σ.apply z₁ = some (ℓ, g₁)) (h₂ : σ.apply z₂ = some (ℓ, g₂)) :
    z₁ = glvElem ω (glvMul g₁ (glvInv g₂)) * z₂ := by
  have hz₁ : z₁ ≠ 0 := by
    intro h0; rw [h0, GLVEquiv.apply_zero] at h₁; cases h₁
  have hz₂ : z₂ ≠ 0 := by
    intro h0; rw [h0, GLVEquiv.apply_zero] at h₂; cases h₂
  simp only [GLVEquiv.apply, hz₁, hz₂, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨hO₁, hg₁⟩
  rcases h₂ with ⟨hO₂, hg₂⟩
  have hO : glvOrbitOf ω z₁ hz₁ = glvOrbitOf ω z₂ hz₂ :=
    σ.orbitPerm.injective (hO₁.trans hO₂.symm)
  set m₁ := glvMultOf ω z₁ hz₁
  set m₂ := glvMultOf ω z₂ hz₂
  set ρ := σ.orient (glvOrbitOf ω z₂ hz₂)
  have hg₁' : glvMul m₁ ρ = g₁ := by dsimp only [ρ]; rw [← hO]; exact hg₁
  have hm_eq : m₁ = glvMul (glvMul g₁ (glvInv g₂)) m₂ := by
    apply glvMul_right_cancel (c := ρ)
    calc glvMul m₁ ρ = g₁ := hg₁'
      _ = glvMul g₁ 0 := (glvMul_zero g₁).symm
      _ = glvMul g₁ (glvMul (glvInv g₂) g₂) := by rw [glvMul_self_inv]
      _ = glvMul (glvMul g₁ (glvInv g₂)) g₂ := (glvMul_assoc _ _ _).symm
      _ = glvMul (glvMul g₁ (glvInv g₂)) (glvMul m₂ ρ) := by rw [← hg₂]
      _ = glvMul (glvMul (glvMul g₁ (glvInv g₂)) m₂) ρ := (glvMul_assoc _ _ _).symm
  calc z₁ = glvElem ω m₁ * glvOrbitRep (glvOrbitOf ω z₁ hz₁) :=
        (glvElem_glvMultOf_mul_rep ω z₁ hz₁).symm
    _ = glvElem ω (glvMul (glvMul g₁ (glvInv g₂)) m₂) * glvOrbitRep (glvOrbitOf ω z₂ hz₂) := by
        rw [hm_eq, hO]
    _ = glvElem ω (glvMul g₁ (glvInv g₂)) * (glvElem ω m₂ * glvOrbitRep (glvOrbitOf ω z₂ hz₂)) := by
        rw [glvElem_mul hω, mul_assoc]
    _ = glvElem ω (glvMul g₁ (glvInv g₂)) * z₂ := by
        rw [glvElem_glvMultOf_mul_rep]

/-- Converse: scaling `z₂` (with label `some (ℓ, g₂)`) by `glvElem ω (glvMul g₁ (glvInv g₂))`
always yields label `some (ℓ, g₁)`. -/
theorem GLVEquiv.apply_of_eq_glvMul {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} (σ : GLVEquiv N ω L) {z₁ z₂ : ZMod N} {ℓ : L} {g₁ g₂ : Fin 6}
    (h₂ : σ.apply z₂ = some (ℓ, g₂))
    (heq : z₁ = glvElem ω (glvMul g₁ (glvInv g₂)) * z₂) :
    σ.apply z₁ = some (ℓ, g₁) := by
  rw [heq, σ.apply_glvElem_mul hω h2 h3, h₂]
  simp only [actGLVLabel, glvMul_assoc, glvMul_self_inv, glvMul_zero]

theorem GLVEquiv.apply_injective {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) {L : Type} (σ : GLVEquiv N ω L) :
    Function.Injective σ.apply := by
  intro z₁ z₂ h
  cases h₁ : σ.apply z₁ with
  | none =>
      have hz₁ : z₁ = 0 := (σ.apply_eq_none_iff z₁).mp h₁
      have hz₂ : z₂ = 0 := (σ.apply_eq_none_iff z₂).mp (h.symm.trans h₁)
      exact hz₁.trans hz₂.symm
  | some p =>
      rcases p with ⟨ℓ, g⟩
      have h₂ : σ.apply z₂ = some (ℓ, g) := h.symm.trans h₁
      have hmul := σ.eq_glvMul_of_apply_orbit_eq hω h₁ h₂
      rw [glvMul_inv_self] at hmul
      simpa [glvElem] using hmul

theorem card_option_glvLabel {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] (hcardL : Fintype.card L = (N - 1) / 6) :
    Fintype.card (Option (L × Fin 6)) = N := by
  have h6 : 6 * ((N - 1) / 6) = N - 1 := by
    have h := six_mul_card_glvOrbits hω h2 h3
    rw [card_glvOrbits_eq hω h2 h3] at h
    exact h
  have hNpos : 0 < N := (Fact.out : N.Prime).pos
  rw [Fintype.card_option, Fintype.card_prod, hcardL, Fintype.card_fin]
  omega

/-- Every `σ : GLVEquiv N ω L` induces a genuine bijection `ZMod N ≃ Option (L × Fin 6)`. -/
noncomputable def GLVEquiv.toEquiv {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] (hcardL : Fintype.card L = (N - 1) / 6)
    (σ : GLVEquiv N ω L) : ZMod N ≃ Option (L × Fin 6) :=
  Equiv.ofBijective σ.apply
    ((Fintype.bijective_iff_injective_and_card σ.apply).mpr
      ⟨σ.apply_injective hω, by rw [ZMod.card, card_option_glvLabel hω h2 h3 hcardL]⟩)

@[simp]
theorem GLVEquiv.toEquiv_apply {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] (hcardL : Fintype.card L = (N - 1) / 6)
    (σ : GLVEquiv N ω L) (z : ZMod N) :
    σ.toEquiv hω h2 h3 hcardL z = σ.apply z := rfl

/-- Execute a `GenericTree` against an arbitrary labeling function `f : ZMod N → L'`. -/
def runTreeWith {N : ℕ} {L' Out : Type} {k rem : ℕ}
    (f : ZMod N → L') (vals : Fin k → ZMod N) : GenericTree N L' Out k rem → Out
  | .done out => out
  | .step c₀ coeffs next =>
      let v : ZMod N := c₀ + ∑ j : Fin k, coeffs j * vals j
      runTreeWith f (Fin.snoc vals v) (next (f v))

theorem runTreeWith_eq_run {N : ℕ} {L' Out : Type} {k rem : ℕ}
    (e : ZMod N ≃ L') (vals : Fin k → ZMod N) (t : GenericTree N L' Out k rem) :
    runTreeWith e vals t = t.run e vals := by
  induction t with
  | done _ => rfl
  | step c₀ coeffs next ih =>
      simp only [runTreeWith, GenericTree.run]
      exact ih _ _

/-- **GLV-Equivariant Auxiliary-Input Generic Group Model (`GLV-AI-GGM`) Adversary** with `S`-bit
preprocessing advice and `T` adaptive online affine group queries over `(ZMod N, G₆)` with orbit
label space `L` (`|L| = (N - 1) / 6`). -/
structure GLVAIGenericAdversary (N : ℕ) [NeZero N] (ω : ZMod N) (L : Type) (S T : ℕ) where
  /-- Unbounded offline preprocessing inspecting the entire GLV-equivariant encoding `σ`. -/
  preprocess : GLVEquiv N ω L → Fin (2 ^ S)
  /-- Adaptive `T`-query online solver given advice `a`, generator label `σ(1)`, and target `σ(x)`. -/
  online : Fin (2 ^ S) → Option (L × Fin 6) → Option (L × Fin 6) →
    GenericTree N (Option (L × Fin 6)) (ZMod N) 2 T

/-- Run the online phase of a `GLVAIGenericAdversary` with fixed advice `a` on `(σ, x)`. -/
noncomputable def glvRunOnline {N : ℕ} [NeZero N] {ω : ZMod N} {L : Type} {S T : ℕ}
    (A : GLVAIGenericAdversary N ω L S T) (a : Fin (2 ^ S)) (σ : GLVEquiv N ω L) (x : ZMod N) :
    ZMod N :=
  runTreeWith σ.apply ![1, x] (A.online a (σ.apply 1) (σ.apply x))

/-- Number of challenges `x : ZMod N` solved by `A.online a` under GLV encoding `σ`. -/
noncomputable def glvOnlineWinCount {N : ℕ} [NeZero N] {ω : ZMod N} {L : Type} {S T : ℕ}
    (A : GLVAIGenericAdversary N ω L S T) (a : Fin (2 ^ S)) (σ : GLVEquiv N ω L) : ℕ :=
  open Classical in
  (Finset.univ.filter fun x : ZMod N => glvRunOnline A a σ x = x).card

/-- Total winning `(σ, x)` pairs across all `|GLVEquiv N ω L| * N` GLV-equivariant encodings `σ`
and challenges `x : ZMod N`. -/
noncomputable def glvAiTotalWinCount {N : ℕ} [NeZero N] {ω : ZMod N}
    {L : Type} [Fintype L] [DecidableEq L] {S T : ℕ}
    (A : GLVAIGenericAdversary N ω L S T) : ℕ :=
  ∑ σ : GLVEquiv N ω L, glvOnlineWinCount A (A.preprocess σ) σ

end OrbitModel

/-! ## Part 2: Exact Zero-Log-Factor GLV-AI-GGM Lower Bound (`ε ≤ (12(S+1)(T+1)² + 2(T+1)) / M`) -/

section GLVLowerBound

/-- Exact number of `GLVEquiv N ω L` labelings agreeing with `(fPerm, fOri)` on a subset
`S : Finset (GLVOrbit N ω)` of orbits: equals `(M - |S|)! · 6^(M - |S|)` where `M = (N - 1) / 6`. -/
theorem card_glvEquiv_extending {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    (S : Finset (GLVOrbit N ω)) (fPerm : GLVOrbit N ω → L) (hf : Set.InjOn fPerm S)
    (fOri : GLVOrbit N ω → Fin 6) :
    (Finset.univ.filter fun σ : GLVEquiv N ω L =>
      ∀ O ∈ S, σ.orbitPerm O = fPerm O ∧ σ.orient O = fOri O).card =
      ((N - 1) / 6 - S.card).factorial * 6 ^ ((N - 1) / 6 - S.card) := by
  classical
  let Aset : Finset (GLVOrbit N ω ≃ L) :=
    Finset.univ.filter fun π => ∀ O ∈ S, π O = fPerm O
  let Bset : Finset (GLVOrbit N ω → Fin 6) :=
    Finset.univ.filter fun ρ => ∀ O ∈ S, ρ O = fOri O
  have hcardO : Fintype.card (GLVOrbit N ω) = (N - 1) / 6 := card_glvOrbitSpace hω h2 h3
  have hA : Aset.card = ((N - 1) / 6 - S.card).factorial := by
    have h := card_equiv_extending (hcardO.trans hcardL.symm) S fPerm hf
    simpa only [Aset, hcardO] using h
  have hB : Bset.card = 6 ^ ((N - 1) / 6 - S.card) := by
    let F : GLVOrbit N ω → Finset (Fin 6) := fun O =>
      if O ∈ S then {fOri O} else Finset.univ
    have hBeq : Bset = Fintype.piFinset F := by
      ext ρ
      simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, F]
      constructor
      · intro h O
        by_cases hO : O ∈ S
        · simp [hO, h O hO]
        · simp [hO]
      · intro h O hO
        have h' := h O
        simpa [hO] using h'
    rw [hBeq, Fintype.card_piFinset]
    have hFcard : ∀ O : GLVOrbit N ω, (F O).card = if O ∈ S then 1 else 6 := by
      intro O
      dsimp only [F]
      split_ifs <;> simp
    simp_rw [hFcard]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardO]
    have hfilt : (Finset.univ.filter fun O : GLVOrbit N ω => O ∈ S) = S := by
      ext O; simp
    rw [hfilt]
  have himg : (Finset.univ.filter fun σ : GLVEquiv N ω L =>
      ∀ O ∈ S, σ.orbitPerm O = fPerm O ∧ σ.orient O = fOri O).image (glvEquivProdEquiv N ω L) =
      Aset ×ˢ Bset := by
    ext ⟨π, ρ⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Aset, Bset, glvEquivProdEquiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨σ, hσ, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨fun O hO => (hσ O hO).1, fun O hO => (hσ O hO).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨π, ρ⟩, fun O hO => ⟨h1 O hO, h2 O hO⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ (glvEquivProdEquiv N ω L).injective, himg,
    Finset.card_product, hA, hB]

/-- Distinct orbit labels `ℓ : L` appearing in a GLV transcript `hist`. -/
def glvSeenOrbits {N u : ℕ} {L : Type} [DecidableEq L]
    (hist : List (AffineForm N u × Option (L × Fin 6))) : Finset L :=
  (hist.filterMap fun p => p.2.map Prod.fst).toFinset

theorem mem_glvSeenOrbits_iff {N u : ℕ} {L : Type} [DecidableEq L]
    {hist : List (AffineForm N u × Option (L × Fin 6))} {ℓ : L} :
    ℓ ∈ glvSeenOrbits hist ↔ ∃ q ∈ hist, ∃ g : Fin 6, q.2 = some (ℓ, g) := by
  simp only [glvSeenOrbits, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, hmap⟩
    cases hq2 : q.2 with
    | none => rw [hq2] at hmap; simp at hmap
    | some p =>
        rcases p with ⟨ℓ', g⟩
        rw [hq2] at hmap
        simp only [Option.map_some, Option.some.injEq] at hmap
        subst hmap
        exact ⟨q, hq, g, hq2⟩
  · rintro ⟨q, hq, g, hq2⟩
    exact ⟨q, hq, by simp [hq2]⟩

theorem card_glvSeenOrbits_le_length {N u : ℕ} {L : Type} [DecidableEq L]
    (hist : List (AffineForm N u × Option (L × Fin 6))) :
    (glvSeenOrbits hist).card ≤ hist.length := by
  unfold glvSeenOrbits
  exact le_trans (List.toFinset_card_le _) (List.length_filterMap_le _ _)

/-- A pair `(σ, x)` is consistent with GLV transcript `hist` if `σ.apply (f.eval x) = res` for
every `(f, res) ∈ hist`. -/
def GLVConsistent {N u : ℕ} [NeZero N] {ω : ZMod N} {L : Type}
    (hist : List (AffineForm N u × Option (L × Fin 6)))
    (σ : GLVEquiv N ω L) (x : Fin u → ZMod N) : Prop :=
  ∀ p ∈ hist, σ.apply (p.1.eval x) = p.2

/-- Linear subspace of `Fin u → ZMod N` spanned by all linear relations imposed by `hist`:
1. Zero hits `(f, none) ∈ hist` impose `f.lin`.
2. Same-orbit collisions `(f, some (ℓ, g₁))` and `(h, some (ℓ, g₂))` in `hist` impose
   `f.lin - glvElem ω (glvMul g₁ (glvInv g₂)) • h.lin`. -/
noncomputable def glvConstraintSubspace {N u : ℕ} [Fact N.Prime] (ω : ZMod N) {L : Type}
    (hist : List (AffineForm N u × Option (L × Fin 6))) : Submodule (ZMod N) (Fin u → ZMod N) :=
  Submodule.span (ZMod N)
    ({v : Fin u → ZMod N | ∃ f : AffineForm N u, (f, none) ∈ hist ∧ v = f.lin} ∪
     {v : Fin u → ZMod N |
       ∃ p ∈ hist, ∃ q ∈ hist, ∃ (ℓ : L) (g₁ g₂ : Fin 6),
         p.2 = some (ℓ, g₁) ∧ q.2 = some (ℓ, g₂) ∧
         v = p.1.lin - glvElem ω (glvMul g₁ (glvInv g₂)) • q.1.lin})

/-- Key linear-algebra invariance lemma for `glvConstraintSubspace`: every `v` in the subspace
has the exact same dot product `∑ i, v i * x i` on any two consistent points `x₁, x₂`. -/
private theorem glv_dot_eq_of_mem_constraintSubspace {N u : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) {L : Type}
    {hist : List (AffineForm N u × Option (L × Fin 6))}
    {σ₁ σ₂ : GLVEquiv N ω L} {x₁ x₂ : Fin u → ZMod N}
    (h₁ : GLVConsistent hist σ₁ x₁) (h₂ : GLVConsistent hist σ₂ x₂)
    {v : Fin u → ZMod N} (hv : v ∈ glvConstraintSubspace ω hist) :
    ∑ i : Fin u, v i * x₁ i = ∑ i : Fin u, v i * x₂ i := by
  let S : Submodule (ZMod N) (Fin u → ZMod N) :=
    { carrier := {w | ∑ i : Fin u, w i * x₁ i = ∑ i : Fin u, w i * x₂ i}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change ∑ i : Fin u, (a i + b i) * x₁ i = ∑ i : Fin u, (a i + b i) * x₂ i
        simp only [add_mul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) ha hb
      smul_mem' := fun c {a} ha => by
        change ∑ i : Fin u, (c * a i) * x₁ i = ∑ i : Fin u, (c * a i) * x₂ i
        simp only [mul_assoc, ← Finset.mul_sum]
        exact congrArg (c * ·) ha }
  have hle : glvConstraintSubspace ω hist ≤ S := by
    rw [glvConstraintSubspace, Submodule.span_le]
    rintro w (⟨f, hf, rfl⟩ | ⟨p, hp, q, hq, ℓ, g₁, g₂, hp2, hq2, rfl⟩)
    · change ∑ i : Fin u, f.lin i * x₁ i = ∑ i : Fin u, f.lin i * x₂ i
      have hz₁ : f.eval x₁ = 0 := (σ₁.apply_eq_none_iff _).mp (h₁ (f, none) hf)
      have hz₂ : f.eval x₂ = 0 := (σ₂.apply_eq_none_iff _).mp (h₂ (f, none) hf)
      unfold AffineForm.eval at hz₁ hz₂
      have e1 : ∑ i : Fin u, f.lin i * x₁ i = -f.const := by linear_combination hz₁
      have e2 : ∑ i : Fin u, f.lin i * x₂ i = -f.const := by linear_combination hz₂
      exact e1.trans e2.symm
    · set c : ZMod N := glvElem ω (glvMul g₁ (glvInv g₂))
      change ∑ i : Fin u, (p.1.lin i - c * q.1.lin i) * x₁ i =
        ∑ i : Fin u, (p.1.lin i - c * q.1.lin i) * x₂ i
      have heq₁ : p.1.eval x₁ = c * q.1.eval x₁ :=
        σ₁.eq_glvMul_of_apply_orbit_eq hω ((h₁ p hp).trans hp2) ((h₁ q hq).trans hq2)
      have heq₂ : p.1.eval x₂ = c * q.1.eval x₂ :=
        σ₂.eq_glvMul_of_apply_orbit_eq hω ((h₂ p hp).trans hp2) ((h₂ q hq).trans hq2)
      unfold AffineForm.eval at heq₁ heq₂
      have hrewrite : ∀ x : Fin u → ZMod N,
          p.1.const + ∑ i : Fin u, p.1.lin i * x i =
            c * (q.1.const + ∑ i : Fin u, q.1.lin i * x i) →
          ∑ i : Fin u, (p.1.lin i - c * q.1.lin i) * x i = c * q.1.const - p.1.const := by
        intro x hx
        simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        linear_combination hx
      exact (hrewrite x₁ heq₁).trans (hrewrite x₂ heq₂).symm
  exact hle hv

private theorem glv_eval_eq_of_mem_constraintSubspace {N u : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) {L : Type}
    {hist : List (AffineForm N u × Option (L × Fin 6))}
    {σ₁ σ₂ : GLVEquiv N ω L} {x₁ x₂ : Fin u → ZMod N}
    (h₁ : GLVConsistent hist σ₁ x₁) (h₂ : GLVConsistent hist σ₂ x₂)
    {f : AffineForm N u} (hv : f.lin ∈ glvConstraintSubspace ω hist) :
    f.eval x₁ = f.eval x₂ := by
  have hdot := glv_dot_eq_of_mem_constraintSubspace hω h₁ h₂ hv
  unfold AffineForm.eval
  rw [hdot]

private theorem glv_eval_sub_scale_eq_of_mem_constraintSubspace {N u : ℕ} [Fact N.Prime]
    {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) {L : Type}
    {hist : List (AffineForm N u × Option (L × Fin 6))}
    {σ₁ σ₂ : GLVEquiv N ω L} {x₁ x₂ : Fin u → ZMod N}
    (h₁ : GLVConsistent hist σ₁ x₁) (h₂ : GLVConsistent hist σ₂ x₂)
    {f g : AffineForm N u} {c : ZMod N}
    (hv : f.lin - c • g.lin ∈ glvConstraintSubspace ω hist) :
    f.eval x₁ - c * g.eval x₁ = f.eval x₂ - c * g.eval x₂ := by
  have hdot := glv_dot_eq_of_mem_constraintSubspace hω h₁ h₂ hv
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum] at hdot
  unfold AffineForm.eval
  linear_combination hdot

private theorem glvConstraintSubspace_cons_ge {N u : ℕ} [Fact N.Prime] (ω : ZMod N) {L : Type}
    (p : AffineForm N u × Option (L × Fin 6))
    (hist : List (AffineForm N u × Option (L × Fin 6))) :
    glvConstraintSubspace ω hist ≤ glvConstraintSubspace ω (p :: hist) := by
  apply Submodule.span_mono
  rintro v (⟨f, hf, rfl⟩ | ⟨a, ha, b, hb, ℓ, g₁, g₂, ha2, hb2, rfl⟩)
  · exact Or.inl ⟨f, List.mem_cons_of_mem p hf, rfl⟩
  · exact Or.inr ⟨a, List.mem_cons_of_mem p ha, b, List.mem_cons_of_mem p hb, ℓ, g₁, g₂, ha2, hb2, rfl⟩

private theorem finrank_glvConstraintSubspace_le {N u : ℕ} [Fact N.Prime] (ω : ZMod N) {L : Type}
    (hist : List (AffineForm N u × Option (L × Fin 6))) :
    Module.finrank (ZMod N) (glvConstraintSubspace ω hist) ≤ u :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun (ZMod N))

/-- Execute a `MultiTree` against an arbitrary labeling function `f : ZMod N → L'`. -/
def runMultiTreeWith {N u : ℕ} {L' Out : Type} {rem : ℕ}
    (f : ZMod N → L') (x : Fin u → ZMod N) : MultiTree N u L' Out rem → Out
  | .done out => out
  | .step form next => runMultiTreeWith f x (next (f (form.eval x)))

theorem runMultiTreeWith_eq_run {N u : ℕ} {L' Out : Type} {rem : ℕ}
    (e : ZMod N ≃ L') (x : Fin u → ZMod N) (t : MultiTree N u L' Out rem) :
    runMultiTreeWith e x t = t.run e x := by
  induction t with
  | done _ => rfl
  | step form next ih =>
      simp only [runMultiTreeWith, MultiTree.run]
      exact ih _

/-- Set of winning `(σ, x)` pairs extending GLV transcript `hist` for a `MultiTree`. -/
noncomputable def glvGoodPairs {N u : ℕ} [NeZero N] {ω : ZMod N}
    {L : Type} [Fintype L] [DecidableEq L] {rem : ℕ}
    (tree : MultiTree N u (Option (L × Fin 6)) (Fin u → ZMod N) rem)
    (hist : List (AffineForm N u × Option (L × Fin 6))) :
    Finset (GLVEquiv N ω L × (Fin u → ZMod N)) :=
  open Classical in
  Finset.univ.filter fun p => GLVConsistent hist p.1 p.2 ∧ runMultiTreeWith p.1.apply p.2 tree = p.2

theorem mem_glvGoodPairs {N u : ℕ} [NeZero N] {ω : ZMod N}
    {L : Type} [Fintype L] [DecidableEq L] {rem : ℕ}
    {tree : MultiTree N u (Option (L × Fin 6)) (Fin u → ZMod N) rem}
    {hist : List (AffineForm N u × Option (L × Fin 6))}
    {p : GLVEquiv N ω L × (Fin u → ZMod N)} :
    p ∈ glvGoodPairs tree hist ↔
      GLVConsistent hist p.1 p.2 ∧ runMultiTreeWith p.1.apply p.2 tree = p.2 := by
  classical
  simp [glvGoodPairs]

/-- **Core GLV Backward-Induction Counting Theorem (Exact Orbit Compression + Subspace Rank):**
For any `rem`-step `MultiTree` over GLV labels `Option (L × Fin 6)`, any history `hist` with
`s = (glvSeenOrbits hist).card`, `r = finrank (glvConstraintSubspace ω hist)`, and step budget `B`
satisfying `hist.length + rem ≤ B + 1`, with `M = (N - 1) / 6`:
`|(glvGoodPairs tree hist)| ≤ (M - s)! · 6^(M - s) · treeBound (6 * B + 1) rem (u - r)`. -/
theorem glvMultiTree_goodPairs_card_le {N u : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6) (B : ℕ) :
    ∀ {rem : ℕ} (tree : MultiTree N u (Option (L × Fin 6)) (Fin u → ZMod N) rem)
      (hist : List (AffineForm N u × Option (L × Fin 6))),
      hist.length + rem ≤ B + 1 →
      (glvGoodPairs (ω := ω) tree hist).card ≤
        ((N - 1) / 6 - (glvSeenOrbits hist).card).factorial *
          6 ^ ((N - 1) / 6 - (glvSeenOrbits hist).card) *
          treeBound (6 * B + 1) rem (u - Module.finrank (ZMod N) (glvConstraintSubspace ω hist))
  | 0, .done out, hist, _ => by
      classical
      set M := (N - 1) / 6
      have htb : 1 ≤ treeBound (6 * B + 1) 0
          (u - Module.finrank (ZMod N) (glvConstraintSubspace ω hist)) := by
        unfold treeBound
        rw [Finset.sum_range_succ']
        simp
      by_cases hne : (glvGoodPairs (ω := ω) (.done out) hist).Nonempty
      · obtain ⟨⟨σ₀, x₀⟩, h₀⟩ := hne
        rw [mem_glvGoodPairs] at h₀
        rcases h₀ with ⟨hcons₀, hx₀⟩
        dsimp only [runMultiTreeWith] at hx₀
        subst hx₀
        -- Collect the set `S` of nonzero orbits determined by `hist` at `out`.
        let S : Finset (GLVOrbit N ω) :=
          (hist.filterMap fun p =>
            if hz : p.1.eval out = 0 then none else some (glvOrbitOf ω (p.1.eval out) hz)).toFinset
        have hScard : S.card = (glvSeenOrbits hist).card := by
          have hmap : glvSeenOrbits hist = S.image σ₀.orbitPerm := by
            ext ℓ
            rw [mem_glvSeenOrbits_iff, Finset.mem_image]
            constructor
            · rintro ⟨q, hq, g, hq2⟩
              have hq_app : σ₀.apply (q.1.eval out) = some (ℓ, g) := (hcons₀ q hq).trans hq2
              have hne0 : q.1.eval out ≠ 0 := by
                intro h0; rw [h0, GLVEquiv.apply_zero] at hq_app; cases hq_app
              simp only [GLVEquiv.apply, hne0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hq_app
              refine ⟨glvOrbitOf ω (q.1.eval out) hne0, ?_, hq_app.1⟩
              simp only [S, List.mem_toFinset, List.mem_filterMap]
              exact ⟨q, hq, by simp [hne0]⟩
            · rintro ⟨O, hO, rfl⟩
              simp only [S, List.mem_toFinset, List.mem_filterMap] at hO
              rcases hO with ⟨q, hq, hmap⟩
              by_cases hz : q.1.eval out = 0
              · simp [hz] at hmap
              · simp only [hz, ↓reduceDIte, Option.some.injEq] at hmap
                subst hmap
                have hq_app : σ₀.apply (q.1.eval out) = q.2 := hcons₀ q hq
                simp only [GLVEquiv.apply, hz, ↓reduceDIte] at hq_app
                exact ⟨q, hq, _, hq_app.symm⟩
          rw [hmap, Finset.card_image_of_injective _ σ₀.orbitPerm.injective]
        have hsub : (glvGoodPairs (ω := ω) (.done out) hist).card ≤
            (Finset.univ.filter fun σ : GLVEquiv N ω L =>
              ∀ O ∈ S, σ.orbitPerm O = σ₀.orbitPerm O ∧ σ.orient O = σ₀.orient O).card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro ⟨σ, x⟩ hx
            simp only [Finset.mem_coe, mem_glvGoodPairs, Finset.mem_filter, Finset.mem_univ,
              true_and, runMultiTreeWith] at hx ⊢
            rcases hx with ⟨hcons, rfl⟩
            intro O hO
            simp only [S, List.mem_toFinset, List.mem_filterMap] at hO
            rcases hO with ⟨q, hq, hmap⟩
            by_cases hz : q.1.eval out = 0
            · simp [hz] at hmap
            · simp only [hz, ↓reduceDIte, Option.some.injEq] at hmap
              subst hmap
              have heq_app : σ.apply (q.1.eval out) = σ₀.apply (q.1.eval out) :=
                (hcons q hq).trans (hcons₀ q hq).symm
              simp only [GLVEquiv.apply, hz, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at heq_app
              exact ⟨heq_app.1, glvMul_left_cancel heq_app.2⟩
          · intro ⟨σ₁, x₁⟩ h₁ ⟨σ₂, x₂⟩ h₂ hfst
            simp only [Finset.mem_coe, mem_glvGoodPairs, runMultiTreeWith] at h₁ h₂
            exact Prod.ext hfst (h₁.2.symm.trans h₂.2)
        have hext := card_glvEquiv_extending hω h2 h3 hcardL S σ₀.orbitPerm
          σ₀.orbitPerm.injective.injOn σ₀.orient
        rw [hScard] at hext
        calc (glvGoodPairs (ω := ω) (.done out) hist).card
            ≤ (M - (glvSeenOrbits hist).card).factorial * 6 ^ (M - (glvSeenOrbits hist).card) :=
              hext ▸ hsub
          _ = (M - (glvSeenOrbits hist).card).factorial * 6 ^ (M - (glvSeenOrbits hist).card) * 1 :=
              (mul_one _).symm
          _ ≤ (M - (glvSeenOrbits hist).card).factorial * 6 ^ (M - (glvSeenOrbits hist).card) *
                treeBound (6 * B + 1) 0 (u - Module.finrank (ZMod N) (glvConstraintSubspace ω hist)) :=
              Nat.mul_le_mul_left _ htb
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
  | rem + 1, .step form next, hist, hlen => by
      classical
      set M := (N - 1) / 6
      set D := 6 * B + 1
      set s := (glvSeenOrbits hist).card
      set W := glvConstraintSubspace ω hist
      set r := Module.finrank (ZMod N) W
      have hr_le : r ≤ u := finrank_glvConstraintSubspace_le ω hist
      have hlen_next : ∀ res : Option (L × Fin 6), ((form, res) :: hist).length + rem ≤ B + 1 :=
        fun _ => by simp only [List.length_cons]; omega
      have hstep_mem : ∀ p ∈ glvGoodPairs (ω := ω) (.step form next) hist,
          p ∈ glvGoodPairs (ω := ω) (next (p.1.apply (form.eval p.2)))
                ((form, p.1.apply (form.eval p.2)) :: hist) := by
        intro ⟨σ, x⟩ hp
        rw [mem_glvGoodPairs] at hp ⊢
        refine ⟨?_, hp.2⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exact hp.1 q hq'
      -- Case 1: Forced zero collision (`form.lin ∈ W` realized by some good pair with `form.eval = 0`).
      by_cases hforced0 : form.lin ∈ W ∧
          ∃ p₀ ∈ glvGoodPairs (ω := ω) (.step form next) hist, form.eval p₀.2 = 0
      · rcases hforced0 with ⟨hlin_mem, ⟨σ₀, x₀⟩, hp₀, heval₀⟩
        rw [mem_glvGoodPairs] at hp₀
        have hsub : glvGoodPairs (ω := ω) (.step form next) hist ⊆
            glvGoodPairs (ω := ω) (next none) ((form, none) :: hist) := by
          intro ⟨σ, x⟩ hp
          have hmem := hstep_mem ⟨σ, x⟩ hp
          rw [mem_glvGoodPairs] at hp
          have hev : form.eval x = 0 :=
            (glv_eval_eq_of_mem_constraintSubspace hω hp.1 hp₀.1 hlin_mem).trans heval₀
          have happ : σ.apply (form.eval x) = none := by rw [hev, GLVEquiv.apply_zero]
          simpa only [happ] using hmem
        have hseen_eq : glvSeenOrbits ((form, none) :: hist) = glvSeenOrbits hist := by
          ext ℓ; simp [glvSeenOrbits]
        have hr_ge : r ≤ Module.finrank (ZMod N) (glvConstraintSubspace ω ((form, none) :: hist)) :=
          Submodule.finrank_mono (glvConstraintSubspace_cons_ge ω (form, none) hist)
        have hih := glvMultiTree_goodPairs_card_le hω h2 h3 hcardL B (next none)
          ((form, none) :: hist) (hlen_next none)
        rw [hseen_eq] at hih
        calc (glvGoodPairs (ω := ω) (.step form next) hist).card
            ≤ (glvGoodPairs (ω := ω) (next none) ((form, none) :: hist)).card :=
              Finset.card_le_card hsub
          _ ≤ (M - s).factorial * 6 ^ (M - s) *
                treeBound D rem (u - Module.finrank (ZMod N) (glvConstraintSubspace ω ((form, none) :: hist))) := hih
          _ ≤ (M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - r) :=
              Nat.mul_le_mul_left _ (treeBound_mono_k (by omega))
          _ ≤ (M - s).factorial * 6 ^ (M - s) * treeBound D (rem + 1) (u - r) :=
              Nat.mul_le_mul_left _ (treeBound_mono_rem (Nat.le_succ rem))
      -- Case 2: Forced orbit collision (`form.lin - c • q.lin ∈ W` realized by some good pair).
      · by_cases hforcedOrb :
            ∃ q ∈ hist, ∃ (ℓ : L) (gq g : Fin 6), q.2 = some (ℓ, gq) ∧
              form.lin - glvElem ω (glvMul g (glvInv gq)) • q.1.lin ∈ W ∧
              ∃ p₀ ∈ glvGoodPairs (ω := ω) (.step form next) hist,
                form.eval p₀.2 = glvElem ω (glvMul g (glvInv gq)) * q.1.eval p₀.2
        · rcases hforcedOrb with ⟨q, hq_mem, ℓ, gq, g, hq2, hlin_mem, ⟨σ₀, x₀⟩, hp₀, heval₀⟩
          rw [mem_glvGoodPairs] at hp₀
          have hsub : glvGoodPairs (ω := ω) (.step form next) hist ⊆
              glvGoodPairs (ω := ω) (next (some (ℓ, g))) ((form, some (ℓ, g)) :: hist) := by
            intro ⟨σ, x⟩ hp
            have hmem := hstep_mem ⟨σ, x⟩ hp
            rw [mem_glvGoodPairs] at hp
            have hdiff := glv_eval_sub_scale_eq_of_mem_constraintSubspace hω hp.1 hp₀.1 hlin_mem
            have hev : form.eval x = glvElem ω (glvMul g (glvInv gq)) * q.1.eval x :=
              sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr heval₀))
            have hq_app : σ.apply (q.1.eval x) = some (ℓ, gq) := (hp.1 q hq_mem).trans hq2
            have happ : σ.apply (form.eval x) = some (ℓ, g) :=
              σ.apply_of_eq_glvMul hω h2 h3 hq_app hev
            simpa only [happ] using hmem
          have hℓ_seen : ℓ ∈ glvSeenOrbits hist :=
            mem_glvSeenOrbits_iff.mpr ⟨q, hq_mem, gq, hq2⟩
          have hseen_eq : glvSeenOrbits ((form, some (ℓ, g)) :: hist) = glvSeenOrbits hist := by
            ext y
            simp only [glvSeenOrbits, List.filterMap_cons, Option.map_some, List.toFinset_cons,
              Finset.mem_insert]
            exact ⟨fun h => h.elim (fun hy => hy ▸ hℓ_seen) id, Or.inr⟩
          have hr_ge : r ≤ Module.finrank (ZMod N)
              (glvConstraintSubspace ω ((form, some (ℓ, g)) :: hist)) :=
            Submodule.finrank_mono (glvConstraintSubspace_cons_ge ω (form, some (ℓ, g)) hist)
          have hih := glvMultiTree_goodPairs_card_le hω h2 h3 hcardL B (next (some (ℓ, g)))
            ((form, some (ℓ, g)) :: hist) (hlen_next (some (ℓ, g)))
          rw [hseen_eq] at hih
          calc (glvGoodPairs (ω := ω) (.step form next) hist).card
              ≤ (glvGoodPairs (ω := ω) (next (some (ℓ, g))) ((form, some (ℓ, g)) :: hist)).card :=
                Finset.card_le_card hsub
            _ ≤ (M - s).factorial * 6 ^ (M - s) *
                  treeBound D rem (u - Module.finrank (ZMod N)
                    (glvConstraintSubspace ω ((form, some (ℓ, g)) :: hist))) := hih
            _ ≤ (M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - r) :=
                Nat.mul_le_mul_left _ (treeBound_mono_k (by omega))
            _ ≤ (M - s).factorial * 6 ^ (M - s) * treeBound D (rem + 1) (u - r) :=
                Nat.mul_le_mul_left _ (treeBound_mono_rem (Nat.le_succ rem))
        -- Case 3: Unforced step — partition all outcomes `res : Option (L × Fin 6)` into:
        --   (i) fresh orbit outcomes `some (ℓ, g)` (`ℓ ∉ glvSeenOrbits hist`, `6 * (M - s)` branches)
        --   (ii) collision outcomes `{none} ∪ {some (ℓ, g) | ℓ ∈ glvSeenOrbits hist}` (`≤ 6 * B + 1 = D` branches).
        · push Not at hforced0 hforcedOrb
          have hcover : glvGoodPairs (ω := ω) (.step form next) hist ⊆
              (Finset.univ : Finset (Option (L × Fin 6))).biUnion fun res =>
                glvGoodPairs (ω := ω) (next res) ((form, res) :: hist) := by
            intro p hp
            rw [Finset.mem_biUnion]
            exact ⟨p.1.apply (form.eval p.2), Finset.mem_univ _, hstep_mem p hp⟩
          have hpart : (glvGoodPairs (ω := ω) (.step form next) hist).card ≤
              ∑ res : Option (L × Fin 6),
                (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card :=
            le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
          let freshOrbs : Finset L := Finset.univ \ glvSeenOrbits hist
          let freshRes : Finset (Option (L × Fin 6)) :=
            (freshOrbs ×ˢ (Finset.univ : Finset (Fin 6))).image some
          let collRes : Finset (Option (L × Fin 6)) :=
            insert none (((glvSeenOrbits hist) ×ˢ (Finset.univ : Finset (Fin 6))).image some)
          have hdisj_fc : Disjoint freshRes collRes := by
            rw [Finset.disjoint_left]
            intro res hf hc
            simp only [freshRes, Finset.mem_image, Finset.mem_product, freshOrbs, Finset.mem_sdiff,
              Finset.mem_univ, true_and, and_true] at hf
            rcases hf with ⟨⟨ℓ, g⟩, hnot, rfl⟩
            simp only [collRes, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, and_true, reduceCtorEq, false_or] at hc
            rcases hc with ⟨⟨ℓ', g'⟩, hseen, heq⟩
            cases heq
            exact hnot hseen
          have hunion_fc : freshRes ∪ collRes = Finset.univ := by
            ext res
            simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            cases res with
            | none => exact Or.inr (Finset.mem_insert_self _ _)
            | some p =>
                rcases p with ⟨ℓ, g⟩
                by_cases hℓ : ℓ ∈ glvSeenOrbits hist
                · exact Or.inr (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨(ℓ, g), Finset.mem_product.mpr ⟨hℓ, Finset.mem_univ _⟩, rfl⟩))
                · exact Or.inl (Finset.mem_image.mpr ⟨(ℓ, g),
                    Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hℓ⟩, Finset.mem_univ _⟩, rfl⟩)
          have hsplit : ∑ res : Option (L × Fin 6),
                (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card =
              (∑ res ∈ freshRes, (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card) +
              (∑ res ∈ collRes, (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card) := by
            rw [← Finset.sum_union hdisj_fc, hunion_fc]
          -- Sub-part 3a: Fresh outcomes cancel the factor of `6 * (M - s)` identically!
          have hfresh_card : freshRes.card = 6 * (M - s) := by
            have h1 : freshOrbs.card = M - s := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardL]
            rw [Finset.card_image_of_injective _ (Option.some_injective (L × Fin 6)),
              Finset.card_product, h1, Finset.card_univ, Fintype.card_fin, mul_comm]
          have hfresh_bound :
              ∑ res ∈ freshRes, (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card ≤
                (M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - r) := by
            by_cases hsM : M ≤ s
            · have h0 : freshRes.card = 0 := by rw [hfresh_card]; omega
              rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
              exact Nat.zero_le _
            · have hs_lt : s < M := by omega
              have hterm : ∀ res ∈ freshRes,
                  (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card ≤
                    (M - (s + 1)).factorial * 6 ^ (M - (s + 1)) * treeBound D rem (u - r) := by
                intro res hres
                simp only [freshRes, Finset.mem_image, Finset.mem_product, freshOrbs,
                  Finset.mem_sdiff, Finset.mem_univ, true_and, and_true] at hres
                rcases hres with ⟨⟨ℓ, g⟩, hnotmem, rfl⟩
                have hseen_succ : (glvSeenOrbits ((form, some (ℓ, g)) :: hist)).card = s + 1 := by
                  have heq : glvSeenOrbits ((form, some (ℓ, g)) :: hist) =
                      insert ℓ (glvSeenOrbits hist) := by
                    ext y; simp [glvSeenOrbits]
                  rw [heq, Finset.card_insert_of_notMem hnotmem]
                have hr_ge : r ≤ Module.finrank (ZMod N)
                    (glvConstraintSubspace ω ((form, some (ℓ, g)) :: hist)) :=
                  Submodule.finrank_mono (glvConstraintSubspace_cons_ge ω (form, some (ℓ, g)) hist)
                have hih := glvMultiTree_goodPairs_card_le hω h2 h3 hcardL B (next (some (ℓ, g)))
                  ((form, some (ℓ, g)) :: hist) (hlen_next (some (ℓ, g)))
                rw [hseen_succ] at hih
                exact le_trans hih (Nat.mul_le_mul_left _ (treeBound_mono_k (by omega)))
              have hsub_eq : M - s = (M - (s + 1)) + 1 := by omega
              have hfac6 : 6 * (M - s) * ((M - (s + 1)).factorial * 6 ^ (M - (s + 1))) =
                  (M - s).factorial * 6 ^ (M - s) := by
                conv_rhs => rw [hsub_eq, Nat.factorial_succ, pow_succ']
                rw [← hsub_eq]
                ring
              calc ∑ res ∈ freshRes, (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card
                  ≤ ∑ _res ∈ freshRes,
                      ((M - (s + 1)).factorial * 6 ^ (M - (s + 1)) * treeBound D rem (u - r)) :=
                    Finset.sum_le_sum hterm
                _ = freshRes.card *
                      ((M - (s + 1)).factorial * 6 ^ (M - (s + 1)) * treeBound D rem (u - r)) := by
                    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
                _ = (6 * (M - s) * ((M - (s + 1)).factorial * 6 ^ (M - (s + 1)))) *
                      treeBound D rem (u - r) := by
                    rw [hfresh_card]; ring
                _ = (M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - r) := by
                    rw [hfac6]
          -- Sub-part 3b: Collision outcomes (`collRes`, card `≤ 6 * B + 1 = D`) strictly raise `r`!
          have hs_le_B : s ≤ B := by
            have := card_glvSeenOrbits_le_length hist
            omega
          have hcoll_card : collRes.card ≤ D := by
            have h1 : collRes.card ≤
                (((glvSeenOrbits hist) ×ˢ (Finset.univ : Finset (Fin 6))).image some).card + 1 :=
              Finset.card_insert_le none
                (((glvSeenOrbits hist) ×ˢ (Finset.univ : Finset (Fin 6))).image some)
            have h2 : (((glvSeenOrbits hist) ×ˢ (Finset.univ : Finset (Fin 6))).image some).card = 6 * s := by
              rw [Finset.card_image_of_injective _ (Option.some_injective (L × Fin 6)),
                Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
            omega
          -- Helper: any `(σ, x)` in a collision branch provides a witness vector `v ∉ W` lying in `W'`.
          have hcoll_witness : ∀ res ∈ collRes,
              ∀ p ∈ glvGoodPairs (ω := ω) (next res) ((form, res) :: hist),
                ∃ v : Fin u → ZMod N,
                  v ∉ W ∧ v ∈ glvConstraintSubspace ω ((form, res) :: hist) := by
            intro res hres ⟨σ, x⟩ hp
            rw [mem_glvGoodPairs] at hp
            have hcons_hist : GLVConsistent hist σ x :=
              fun a ha => hp.1 a (List.mem_cons_of_mem _ ha)
            have hform_eq : σ.apply (form.eval x) = res := hp.1 (form, res) (List.mem_cons_self ..)
            have hgood_cur : (σ, x) ∈ glvGoodPairs (ω := ω) (.step form next) hist := by
              rw [mem_glvGoodPairs]
              exact ⟨hcons_hist, by dsimp only [runMultiTreeWith]; rw [hform_eq]; exact hp.2⟩
            simp only [collRes, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, and_true] at hres
            rcases hres with rfl | ⟨⟨ℓ, g⟩, hℓ_seen, rfl⟩
            · -- `res = none`: `form.eval x = 0`, so `form.lin ∉ W` and `form.lin ∈ W'`.
              have hev0 : form.eval x = 0 := (σ.apply_eq_none_iff _).mp hform_eq
              refine ⟨form.lin, fun hmemW => hforced0 hmemW (σ, x) hgood_cur hev0, ?_⟩
              apply Submodule.subset_span
              exact Or.inl ⟨form, List.mem_cons_self .., rfl⟩
            · -- `res = some (ℓ, g)` with `ℓ ∈ glvSeenOrbits hist`.
              obtain ⟨q, hq_mem, gq, hq2⟩ := mem_glvSeenOrbits_iff.mp hℓ_seen
              have hq_app : σ.apply (q.1.eval x) = some (ℓ, gq) := (hcons_hist q hq_mem).trans hq2
              have hev_eq : form.eval x = glvElem ω (glvMul g (glvInv gq)) * q.1.eval x :=
                σ.eq_glvMul_of_apply_orbit_eq hω hform_eq hq_app
              refine ⟨form.lin - glvElem ω (glvMul g (glvInv gq)) • q.1.lin,
                fun hmemW => hforcedOrb q hq_mem ℓ gq g hq2 hmemW (σ, x) hgood_cur hev_eq, ?_⟩
              apply Submodule.subset_span
              exact Or.inr ⟨(form, some (ℓ, g)), List.mem_cons_self ..,
                q, List.mem_cons_of_mem _ hq_mem, ℓ, g, gq, rfl, hq2, rfl⟩
          have hcoll_seen_eq : ∀ res ∈ collRes,
              glvSeenOrbits ((form, res) :: hist) = glvSeenOrbits hist := by
            intro res hres
            simp only [collRes, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, and_true] at hres
            rcases hres with rfl | ⟨⟨ℓ, g⟩, hℓ_seen, rfl⟩
            · ext y; simp [glvSeenOrbits]
            · ext y
              simp only [glvSeenOrbits, List.filterMap_cons, Option.map_some, List.toFinset_cons,
                Finset.mem_insert]
              exact ⟨fun h => h.elim (fun hy => hy ▸ hℓ_seen) id, Or.inr⟩
          by_cases hru : r = u
          · -- Rank maxed out (`r = u`, `W = ⊤`): EVERY collision branch is empty!
            have hWtop : W = ⊤ :=
              (Submodule.eq_top_iff_finrank_eq).mpr (hru.trans (Module.finrank_fin_fun (ZMod N)).symm)
            have hcoll_zero : ∀ res ∈ collRes,
                (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card = 0 := by
              intro res hres
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro p hp
              obtain ⟨v, hv_not, _⟩ := hcoll_witness res hres p hp
              exact hv_not (hWtop.symm ▸ Submodule.mem_top)
            rw [hsplit, Finset.sum_eq_zero hcoll_zero, add_zero] at hpart
            exact le_trans hpart (le_trans hfresh_bound
              (Nat.mul_le_mul_left _ (treeBound_mono_rem (Nat.le_succ rem))))
          · -- Rank `r < u`: every nonempty collision branch raises `finrank W'` to `≥ r + 1`.
            have hr_lt : r < u := lt_of_le_of_ne hr_le hru
            have hcoll_term : ∀ res ∈ collRes,
                (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card ≤
                  (M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - (r + 1)) := by
              intro res hres
              by_cases hne : (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).Nonempty
              · obtain ⟨p, hp⟩ := hne
                obtain ⟨v, hv_not, hv_in⟩ := hcoll_witness res hres p hp
                have hsup_le : W ⊔ Submodule.span (ZMod N) {v} ≤
                    glvConstraintSubspace ω ((form, res) :: hist) :=
                  sup_le (glvConstraintSubspace_cons_ge ω (form, res) hist)
                    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_in)
                have hr_succ : r + 1 ≤
                    Module.finrank (ZMod N) (glvConstraintSubspace ω ((form, res) :: hist)) := by
                  rw [← Submodule.finrank_sup_span_singleton hv_not]
                  exact Submodule.finrank_mono hsup_le
                have hih := glvMultiTree_goodPairs_card_le hω h2 h3 hcardL B (next res)
                  ((form, res) :: hist) (hlen_next res)
                rw [hcoll_seen_eq res hres] at hih
                exact le_trans hih (Nat.mul_le_mul_left _ (treeBound_mono_k (by omega)))
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
                exact Nat.zero_le _
            have hcoll_bound :
                ∑ res ∈ collRes, (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card ≤
                  D * ((M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - (r + 1))) := by
              calc ∑ res ∈ collRes, (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card
                  ≤ ∑ _res ∈ collRes,
                      ((M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - (r + 1))) :=
                    Finset.sum_le_sum hcoll_term
                _ = collRes.card *
                      ((M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - (r + 1))) := by
                    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
                _ ≤ D * ((M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - (r + 1))) :=
                    Nat.mul_le_mul_right _ hcoll_card
            have hk_eq : u - r = (u - (r + 1)) + 1 := by omega
            calc (glvGoodPairs (ω := ω) (.step form next) hist).card
                ≤ (∑ res ∈ freshRes, (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card) +
                    (∑ res ∈ collRes, (glvGoodPairs (ω := ω) (next res) ((form, res) :: hist)).card) :=
                  hsplit ▸ hpart
              _ ≤ (M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - r) +
                    D * ((M - s).factorial * 6 ^ (M - s) * treeBound D rem (u - (r + 1))) :=
                  Nat.add_le_add hfresh_bound hcoll_bound
              _ = (M - s).factorial * 6 ^ (M - s) *
                    (treeBound D rem (u - r) + D * treeBound D rem (u - (r + 1))) := by ring
              _ = (M - s).factorial * 6 ^ (M - s) * treeBound D (rem + 1) (u - r) := by
                  rw [hk_eq, treeBound_pascal]

/-- **Fixed-Advice `u`-Instance GLV Generic Group Bound:**
For any family of depth-`B` `MultiTree`s (one per initial generator label `res₀ : Option (L × Fin 6)`),
the total number of winning `(σ, x⃗)` pairs across all `|GLVEquiv| · N^u` instances is at most
`|GLVEquiv| · treeBound (6 * B + 1) B u`. -/
theorem glvMultiTree_total_win_le {N u B : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    (trees : Option (L × Fin 6) → MultiTree N u (Option (L × Fin 6)) (Fin u → ZMod N) B) :
    (Finset.univ.filter fun p : GLVEquiv N ω L × (Fin u → ZMod N) =>
      runMultiTreeWith p.1.apply p.2 (trees (p.1.apply 1)) = p.2).card ≤
      Fintype.card (GLVEquiv N ω L) * treeBound (6 * B + 1) B u := by
  classical
  set M := (N - 1) / 6
  have hM_pos : 0 < M := glv_orbitCount_pos hω h2 h3
  have hcover : (Finset.univ.filter fun p : GLVEquiv N ω L × (Fin u → ZMod N) =>
      runMultiTreeWith p.1.apply p.2 (trees (p.1.apply 1)) = p.2) ⊆
      (Finset.univ : Finset (L × Fin 6)).biUnion fun lg =>
        glvGoodPairs (ω := ω) (trees (some lg)) [(AffineForm.constForm 1, some lg)] := by
    intro ⟨σ, x⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1_ne0 : (1 : ZMod N) ≠ 0 := one_ne_zero
    cases h1 : σ.apply 1 with
    | none => exact absurd ((σ.apply_eq_none_iff 1).mp h1) h1_ne0
    | some lg =>
        rw [Finset.mem_biUnion]
        refine ⟨lg, Finset.mem_univ _, ?_⟩
        rw [mem_glvGoodPairs]
        refine ⟨?_, by rw [← h1]; exact hp⟩
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        simpa [AffineForm.eval_constForm] using h1
  have hbound_each : ∀ lg : L × Fin 6,
      (glvGoodPairs (ω := ω) (trees (some lg)) [(AffineForm.constForm 1, some lg)]).card ≤
        (M - 1).factorial * 6 ^ (M - 1) * treeBound (6 * B + 1) B u := by
    intro ⟨ℓ₀, g₀⟩
    have h := glvMultiTree_goodPairs_card_le hω h2 h3 hcardL B (trees (some (ℓ₀, g₀)))
      [(AffineForm.constForm 1, some (ℓ₀, g₀))] (by simp; omega)
    have hseen : (glvSeenOrbits [(AffineForm.constForm (N := N) (u := u) 1, some (ℓ₀, g₀))]).card = 1 := by
      simp [glvSeenOrbits]
    rw [hseen] at h
    exact le_trans h (Nat.mul_le_mul_left _ (treeBound_mono_k (Nat.sub_le _ _)))
  have hfac6 : 6 * M * ((M - 1).factorial * 6 ^ (M - 1)) = M.factorial * 6 ^ M := by
    have hM : M = (M - 1) + 1 := by omega
    conv_rhs => rw [hM, Nat.factorial_succ, pow_succ']
    rw [← hM]
    ring
  calc (Finset.univ.filter fun p : GLVEquiv N ω L × (Fin u → ZMod N) =>
        runMultiTreeWith p.1.apply p.2 (trees (p.1.apply 1)) = p.2).card
      ≤ ∑ lg : L × Fin 6,
          (glvGoodPairs (ω := ω) (trees (some lg)) [(AffineForm.constForm 1, some lg)]).card :=
        le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    _ ≤ ∑ _lg : L × Fin 6, ((M - 1).factorial * 6 ^ (M - 1) * treeBound (6 * B + 1) B u) :=
        Finset.sum_le_sum fun lg _ => hbound_each lg
    _ = (6 * M) * ((M - 1).factorial * 6 ^ (M - 1) * treeBound (6 * B + 1) B u) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcardL, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_id, mul_comm M 6]
    _ = (6 * M * ((M - 1).factorial * 6 ^ (M - 1))) * treeBound (6 * B + 1) B u := by ring
    _ = (M.factorial * 6 ^ M) * treeBound (6 * B + 1) B u := by rw [hfac6]
    _ = Fintype.card (GLVEquiv N ω L) * treeBound (6 * B + 1) B u := by
        rw [card_glvEquiv hω h2 h3 hcardL]

/-- Elementary pure-`ℕ` ceiling on `treeBound D B u` for distinct branching/depth parameters
whenever `1 ≤ u`, `u ≤ B`, and `1 ≤ D`: `u! * treeBound D B u ≤ (u + 1) * (B * D) ^ u`. -/
private theorem factorial_mul_treeBound_general_le {D B u : ℕ} (hB : u ≤ B)
    (hD : 1 ≤ D) :
    u.factorial * treeBound D B u ≤ (u + 1) * (B * D) ^ u := by
  unfold treeBound
  rw [Finset.mul_sum]
  have hterm : ∀ d ∈ Finset.range (u + 1),
      u.factorial * (B.choose d * D ^ d) ≤ (B * D) ^ u := by
    intro d hd
    rw [Finset.mem_range] at hd
    have hdu : d ≤ u := by omega
    have hdiv : d.factorial ∣ u.factorial := Nat.factorial_dvd_factorial hdu
    have hquot : u.factorial / d.factorial ≤ u ^ (u - d) := by
      have hfact_le : ∀ k : ℕ, (d + k).factorial ≤ (d + k) ^ k * d.factorial := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.add_succ, Nat.factorial_succ, pow_succ']
          calc (d + k + 1) * (d + k).factorial
              ≤ (d + k + 1) * ((d + k) ^ k * d.factorial) := Nat.mul_le_mul_left _ ih
            _ ≤ (d + k + 1) * ((d + k + 1) ^ k * d.factorial) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) k))
            _ = (d + k + 1) * (d + k + 1) ^ k * d.factorial := by ring
      have hle := hfact_le (u - d)
      rw [Nat.add_sub_of_le hdu] at hle
      exact Nat.div_le_of_le_mul (by rwa [mul_comm])
    have hchoose : d.factorial * B.choose d ≤ B ^ d := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow B d
    have hu_le_BD : u ≤ B * D := le_trans hB (Nat.le_mul_of_pos_right B hD)
    have hBD : u ^ (u - d) ≤ (B * D) ^ (u - d) := Nat.pow_le_pow_left hu_le_BD (u - d)
    have hcancel : u.factorial / d.factorial * d.factorial = u.factorial :=
      Nat.div_mul_cancel hdiv
    calc u.factorial * (B.choose d * D ^ d)
        = (u.factorial / d.factorial * d.factorial) * (B.choose d * D ^ d) := by rw [hcancel]
      _ = (u.factorial / d.factorial) * (d.factorial * B.choose d) * D ^ d := by ring
      _ ≤ (B * D) ^ (u - d) * B ^ d * D ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_trans hquot hBD) hchoose)
      _ = (B * D) ^ (u - d) * (B * D) ^ d := by rw [mul_pow]; ring
      _ = (B * D) ^ (u - d + d) := (pow_add (B * D) (u - d) d).symm
      _ = (B * D) ^ u := by congr 1; omega
  calc ∑ d ∈ Finset.range (u + 1), u.factorial * (B.choose d * D ^ d)
      ≤ ∑ _d ∈ Finset.range (u + 1), (B * D) ^ u := Finset.sum_le_sum hterm
    _ = (u + 1) * (B * D) ^ u := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]

private theorem pow_mul_treeBound_general_le {D B u : ℕ} (hB : u ≤ B) (hD : 1 ≤ D) :
    u ^ u * treeBound D B u ≤ (u + 1) * (3 * B * D) ^ u := by
  calc u ^ u * treeBound D B u
      ≤ (3 ^ u * u.factorial) * treeBound D B u :=
        Nat.mul_le_mul_right _ (pow_self_le_three_pow_mul_factorial u)
    _ = 3 ^ u * (u.factorial * treeBound D B u) := by ring
    _ ≤ 3 ^ u * ((u + 1) * (B * D) ^ u) :=
        Nat.mul_le_mul_left _ (factorial_mul_treeBound_general_le hB hD)
    _ = (u + 1) * (3 ^ u * (B * D) ^ u) := by ring
    _ = (u + 1) * (3 * B * D) ^ u := by rw [← mul_pow, mul_assoc]

/-- **Main GLV-AI-GGM Preprocessing Tradeoff (General Prime-Order Group `(ZMod N, G₆)`):**
For every prime `N` with order-6 GLV multiplier `ω`, orbit label space `L` of size
`M = (N - 1) / 6`, advice budget `S` bits, online query budget `T`, and GLV-AI-GGM adversary
`A : GLVAIGenericAdversary N ω L S T`, its total winning `(σ, x)` count satisfies:

$$\mathrm{glvAiTotalWinCount}(A) \le \big(72 (S + 1)(T + 1)^2 + 12 (T + 1)\big) \cdot |\mathrm{GLVEquiv}|.$$

Dividing by `|GLVEquiv| · N` (`N = 6 · M + 1`) yields the zero-log-factor GLV preprocessing bound:
$$\Pr_{\sigma, x}[A \text{ solves } x] \le \frac{72 (S + 1)(T + 1)^2 + 12 (T + 1)}{N}
  < \frac{12 (S + 1)(T + 1)^2 + 2 (T + 1)}{M}.$$ -/
theorem glv_ai_ggm_tradeoff {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    {S T : ℕ} (A : GLVAIGenericAdversary N ω L S T) :
    glvAiTotalWinCount A ≤
      (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1)) * Fintype.card (GLVEquiv N ω L) := by
  classical
  set u := S + 1 with hu_def
  set B := u * (T + 1) with hB_def
  set D := 6 * B + 1 with hD_def
  set C := Fintype.card (GLVEquiv N ω L) with hC_def
  have hu_pos : 1 ≤ u := by omega
  have hB_ge_u : u ≤ B := Nat.le_mul_of_pos_right u (Nat.succ_pos T)
  have hD_pos : 1 ≤ D := by omega
  -- Step 1: Shannon Advice Amplification (`Compression.advice_amplification_bound`).
  obtain ⟨aStar, haStar⟩ :=
    advice_amplification_bound A.preprocess (fun a σ => glvOnlineWinCount A a σ) u hu_pos
  change (glvAiTotalWinCount A) ^ u ≤
    C ^ (u - 1) * Fintype.card (Fin (2 ^ S)) *
      ∑ σ : GLVEquiv N ω L, (glvOnlineWinCount A aStar σ) ^ u at haStar
  rw [Fintype.card_fin] at haStar
  -- Step 2: Compile `u` parallel instances of `A.online aStar` into a depth-`B` `MultiTree`.
  let trees : Option (L × Fin 6) → MultiTree N u (Option (L × Fin 6)) (Fin u → ZMod N) B :=
    fun res₀ => compileParallel (A.online aStar) res₀ u id
  have hparallel_eq :
      ∑ σ : GLVEquiv N ω L, (glvOnlineWinCount A aStar σ) ^ u =
        (Finset.univ.filter fun p : GLVEquiv N ω L × (Fin u → ZMod N) =>
          runMultiTreeWith p.1.apply p.2 (trees (p.1.apply 1)) = p.2).card := by
    have hfiber : ∀ σ : GLVEquiv N ω L,
        (glvOnlineWinCount A aStar σ) ^ u =
          (Finset.univ.filter fun x : Fin u → ZMod N =>
            runMultiTreeWith σ.apply x (trees (σ.apply 1)) = x).card := by
      intro σ
      let eσ : ZMod N ≃ Option (L × Fin 6) := σ.toEquiv hω h2 h3 hcardL
      let Wσ : Finset (ZMod N) :=
        Finset.univ.filter fun x : ZMod N => glvRunOnline A aStar σ x = x
      have hset : (Finset.univ.filter fun x : Fin u → ZMod N =>
          runMultiTreeWith σ.apply x (trees (σ.apply 1)) = x) =
          Fintype.piFinset (fun _ : Fin u => Wσ) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          trees, funext_iff]
        refine forall_congr' fun j => ?_
        have hrun_eq : runMultiTreeWith σ.apply x (compileParallel (A.online aStar) (σ.apply 1) u id) =
            (compileParallel (A.online aStar) (eσ 1) u id).run eσ x :=
          runMultiTreeWith_eq_run eσ x _
        rw [hrun_eq, run_compileParallel]
        dsimp only [Wσ, id]
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, glvRunOnline]
        rw [← runTreeWith_eq_run eσ]
        rfl
      rw [hset, Fintype.card_piFinset]
      simp [glvOnlineWinCount, Wσ]
    simp_rw [hfiber]
    have hprod :
        (Finset.univ.filter fun p : GLVEquiv N ω L × (Fin u → ZMod N) =>
          runMultiTreeWith p.1.apply p.2 (trees (p.1.apply 1)) = p.2) =
        (Finset.univ : Finset (GLVEquiv N ω L)).biUnion fun σ =>
          (Finset.univ.filter fun x : Fin u → ZMod N =>
            runMultiTreeWith σ.apply x (trees (σ.apply 1)) = x).image (fun x => (σ, x)) := by
      ext ⟨σ, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h; exact ⟨σ, x, h, rfl⟩
      · rintro ⟨σ', x', hx', hEq⟩; cases hEq; exact hx'
    rw [hprod, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.card_image_of_injective]
      intro x₁ x₂ h; exact (Prod.mk.inj h).2
    · intro σ₁ _ σ₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨σ, x⟩ h₁ h₂
      simp only [Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨_, _, h1⟩
      rcases h₂ with ⟨_, _, h2⟩
      exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  -- Step 3: Apply the exact GLV backward-induction counting bound.
  have hmulti := glvMultiTree_total_win_le hω h2 h3 hcardL trees
  rw [← hparallel_eq] at hmulti
  -- Step 4: Multiply by `u ^ u` and simplify cleanly in pure `ℕ`.
  have hpow_ineq : (u * glvAiTotalWinCount A) ^ u ≤
      (u * ((72 * u * (T + 1) ^ 2 + 12 * (T + 1)) * C)) ^ u := by
    have hCpow : C ^ (u - 1) * C = C ^ u := by
      rw [← pow_succ, Nat.sub_add_cancel hu_pos]
    have h4pow : 2 ^ S * (u + 1) ≤ 4 ^ u := by
      simpa only [hu_def] using two_pow_mul_add_two_le_four_pow_succ S
    have h12BD : 4 * (3 * B * D) = u * (72 * u * (T + 1) ^ 2 + 12 * (T + 1)) := by
      rw [hD_def, hB_def]; ring
    calc (u * glvAiTotalWinCount A) ^ u
        = u ^ u * (glvAiTotalWinCount A) ^ u := mul_pow _ _ _
      _ ≤ u ^ u * (C ^ (u - 1) * 2 ^ S * (C * treeBound D B u)) :=
          Nat.mul_le_mul_left _ (le_trans haStar (Nat.mul_le_mul_left _ hmulti))
      _ = (C ^ (u - 1) * C) * 2 ^ S * (u ^ u * treeBound D B u) := by ring
      _ ≤ C ^ u * 2 ^ S * ((u + 1) * (3 * B * D) ^ u) := by
          rw [hCpow]
          exact Nat.mul_le_mul_left _ (pow_mul_treeBound_general_le hB_ge_u hD_pos)
      _ = (2 ^ S * (u + 1)) * (3 * B * D) ^ u * C ^ u := by ring
      _ ≤ 4 ^ u * (3 * B * D) ^ u * C ^ u :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4pow)
      _ = (4 * (3 * B * D) * C) ^ u := by rw [← mul_pow, ← mul_pow]
      _ = (u * ((72 * u * (T + 1) ^ 2 + 12 * (T + 1)) * C)) ^ u := by
          rw [h12BD]; congr 1; ring
  -- Step 5: Take the `u`-th root and cancel `u > 0`.
  have hroot : u * glvAiTotalWinCount A ≤
      u * ((72 * u * (T + 1) ^ 2 + 12 * (T + 1)) * C) := by
    by_contra hlt
    push Not at hlt
    have hstrict := Nat.pow_lt_pow_left hlt (by omega : u ≠ 0)
    omega
  exact Nat.le_of_mul_le_mul_left hroot (by omega)

/-- General fractional GLV-AI-GGM tradeoff over `(ZMod N, G₆)`. -/
theorem glv_ai_ggm_frac_tradeoff {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    {S T pNum pDen : ℕ} (A : GLVAIGenericAdversary N ω L S T)
    (hprob : pNum * (Fintype.card (GLVEquiv N ω L) * N) ≤ pDen * glvAiTotalWinCount A) :
    pNum * N ≤ pDen * (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1)) := by
  have hbound := glv_ai_ggm_tradeoff hω h2 h3 hcardL A
  set C := Fintype.card (GLVEquiv N ω L)
  have hC_pos : 0 < C := by
    change 0 < Fintype.card (GLVEquiv N ω L)
    rw [card_glvEquiv hω h2 h3 hcardL]
    exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by decide) _)
  have h1 : pNum * (C * N) ≤
      pDen * ((72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1)) * C) :=
    le_trans hprob (Nat.mul_le_mul_left pDen hbound)
  have h2' : C * (pNum * N) ≤
      C * (pDen * (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1))) := by
    calc C * (pNum * N) = pNum * (C * N) := mul_left_comm _ _ _
      _ ≤ pDen * ((72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1)) * C) := h1
      _ = C * (pDen * (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1))) := by ring
  exact Nat.le_of_mul_le_mul_left h2' hC_pos

/-- Orbit-form GLV-AI-GGM fractional tradeoff: expressed directly in terms of the orbit count
`M = (N - 1) / 6`, matching `AIGenericFloor.ai_ggm_frac_tradeoff` with `N` replaced by `M`! -/
theorem glv_ai_ggm_orbit_frac_tradeoff {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    {S T pNum pDen : ℕ} (A : GLVAIGenericAdversary N ω L S T)
    (hprob : pNum * (Fintype.card (GLVEquiv N ω L) * N) ≤ pDen * glvAiTotalWinCount A) :
    pNum * ((N - 1) / 6) ≤ pDen * (12 * (S + 1) * (T + 1) ^ 2 + 2 * (T + 1)) := by
  have h := glv_ai_ggm_frac_tradeoff hω h2 h3 hcardL A hprob
  have h6 : 6 * ((N - 1) / 6) ≤ N := by
    have hmul := six_mul_card_glvOrbits hω h2 h3
    rw [card_glvOrbits_eq hω h2 h3] at hmul
    omega
  have hmul6 : 6 * (pNum * ((N - 1) / 6)) ≤
      6 * (pDen * (12 * (S + 1) * (T + 1) ^ 2 + 2 * (T + 1))) := by
    calc 6 * (pNum * ((N - 1) / 6))
        = pNum * (6 * ((N - 1) / 6)) := by ring
      _ ≤ pNum * N := Nat.mul_le_mul_left pNum h6
      _ ≤ pDen * (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1)) := h
      _ = 6 * (pDen * (12 * (S + 1) * (T + 1) ^ 2 + 2 * (T + 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hmul6 (by decide)

/-- General unit-fraction (`1 / pDen`) GLV-AI-GGM tradeoff. -/
theorem glv_ai_ggm_unit_frac_tradeoff {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    {S T pDen : ℕ} (A : GLVAIGenericAdversary N ω L S T)
    (hprob : Fintype.card (GLVEquiv N ω L) * N ≤ pDen * glvAiTotalWinCount A) :
    N ≤ pDen * (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1)) := by
  have h := glv_ai_ggm_frac_tradeoff hω h2 h3 hcardL A (pNum := 1) (pDen := pDen)
    (by rw [one_mul]; exact hprob)
  rwa [one_mul] at h

/-- General half-probability (`Pr ≥ 1/2`) GLV-AI-GGM tradeoff. -/
theorem glv_ai_ggm_half_tradeoff {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    {S T : ℕ} (A : GLVAIGenericAdversary N ω L S T)
    (hprob : Fintype.card (GLVEquiv N ω L) * N ≤ 2 * glvAiTotalWinCount A) :
    N ≤ 144 * (S + 1) * (T + 1) ^ 2 + 24 * (T + 1) := by
  have h := glv_ai_ggm_unit_frac_tradeoff hω h2 h3 hcardL A hprob
  calc N ≤ 2 * (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1)) := h
    _ = 144 * (S + 1) * (T + 1) ^ 2 + 24 * (T + 1) := by ring

end GLVLowerBound

/-! ### Concrete Bitcoin `secp256k1` GLV-AI-GGM Lower Bounds -/

/-- Exact GLV-AI-GGM tradeoff on Bitcoin's `secp256k1`. -/
theorem secp256k1_glv_ai_ggm_tradeoff
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = glvOrbitCount)
    {S T pNum pDen : ℕ} (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T)
    (hprob : pNum * (Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n) ≤
      pDen * glvAiTotalWinCount A) :
    pNum * Secp256k1.n ≤ pDen * (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1)) :=
  glv_ai_ggm_frac_tradeoff lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n
    hcardL A hprob

/-- Orbit-form GLV-AI-GGM tradeoff on Bitcoin's `secp256k1` (`M = glvOrbitCount = (n - 1) / 6`). -/
theorem secp256k1_glv_ai_ggm_orbit_tradeoff
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = glvOrbitCount)
    {S T pNum pDen : ℕ} (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T)
    (hprob : pNum * (Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n) ≤
      pDen * glvAiTotalWinCount A) :
    pNum * glvOrbitCount ≤ pDen * (12 * (S + 1) * (T + 1) ^ 2 + 2 * (T + 1)) :=
  glv_ai_ggm_orbit_frac_tradeoff lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n
    hcardL A hprob

/-- Half-probability GLV-AI-GGM tradeoff on Bitcoin's `secp256k1`. -/
theorem secp256k1_glv_ai_ggm_half_tradeoff
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = glvOrbitCount)
    {S T : ℕ} (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T)
    (hprob : Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
      2 * glvAiTotalWinCount A) :
    Secp256k1.n ≤ 144 * (S + 1) * (T + 1) ^ 2 + 24 * (T + 1) :=
  glv_ai_ggm_half_tradeoff lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n
    hcardL A hprob

/-- Concrete balanced (`S ≤ T`, `Pr ≥ 1/2`) GLV-AI-GGM lower threshold on `secp256k1`:
`9299054633987895591914832 ≈ (n / 144)^(1/3) > 2 ^ 82`, a `6^(1/3) ≈ 1.817×` shift below
`AIGenericFloor.aiBalancedThreshold`. -/
def glvAiBalancedThreshold : ℕ := 9299054633987895591914832

theorem glvAiBalancedThreshold_gt_2pow82 : 2 ^ 82 < glvAiBalancedThreshold := by decide

theorem glvAiBalancedThreshold_ratio_plain :
    181 * glvAiBalancedThreshold ≤ 100 * AIGenericFloor.aiBalancedThreshold ∧
    100 * AIGenericFloor.aiBalancedThreshold ≤ 182 * glvAiBalancedThreshold := by decide

private theorem glv_balanced_half_of_tradeoff {S T : ℕ} (hST : S ≤ T)
    (h : Secp256k1.n ≤ 144 * (S + 1) * (T + 1) ^ 2 + 24 * (T + 1)) :
    glvAiBalancedThreshold ≤ T := by
  have hcube : Secp256k1.n ≤ 144 * (T + 1) ^ 3 + 24 * (T + 1) := by
    calc Secp256k1.n
        ≤ 144 * (S + 1) * (T + 1) ^ 2 + 24 * (T + 1) := h
      _ ≤ 144 * (T + 1) * (T + 1) ^ 2 + 24 * (T + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 144 (by omega))) _
      _ = 144 * (T + 1) ^ 3 + 24 * (T + 1) := by ring
  by_contra hlt
  push Not at hlt
  have hle : T + 1 ≤ glvAiBalancedThreshold := by omega
  have hmono : 144 * (T + 1) ^ 3 + 24 * (T + 1) ≤
      144 * glvAiBalancedThreshold ^ 3 + 24 * glvAiBalancedThreshold :=
    Nat.add_le_add (Nat.mul_le_mul_left 144 (Nat.pow_le_pow_left hle 3))
      (Nat.mul_le_mul_left 24 hle)
  have htoo_small :
      144 * glvAiBalancedThreshold ^ 3 + 24 * glvAiBalancedThreshold < Secp256k1.n := by decide
  omega

/-- Balanced (`S ≤ T`, `Pr ≥ 1/2`) GLV-AI-GGM floor on Bitcoin's `secp256k1`. -/
theorem secp256k1_glv_ai_ggm_balanced_threshold
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = glvOrbitCount)
    {S T : ℕ} (hST : S ≤ T)
    (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T)
    (hprob : Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
      2 * glvAiTotalWinCount A) :
    glvAiBalancedThreshold ≤ T :=
  glv_balanced_half_of_tradeoff hST (secp256k1_glv_ai_ggm_half_tradeoff hcardL A hprob)

theorem secp256k1_glv_ai_ggm_balanced_gt_2pow82
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = glvOrbitCount)
    {S T : ℕ} (hST : S ≤ T)
    (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T)
    (hprob : Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
      2 * glvAiTotalWinCount A) :
    2 ^ 82 < T :=
  lt_of_lt_of_le glvAiBalancedThreshold_gt_2pow82
    (secp256k1_glv_ai_ggm_balanced_threshold hcardL hST A hprob)

/-- Concrete balanced (`S ≤ T`, matched `Pr ≥ 1/129`) GLV-AI-GGM lower threshold on `secp256k1`:
`2318740927735361664735907 > 2 ^ 80`. -/
def glvAiBalanced129Threshold : ℕ := 2318740927735361664735907

theorem glvAiBalanced129Threshold_gt_2pow80 : 2 ^ 80 < glvAiBalanced129Threshold := by decide

private theorem glv_balanced_129_of_tradeoff {S T : ℕ} (hST : S ≤ T)
    (h : Secp256k1.n ≤ 129 * (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1))) :
    glvAiBalanced129Threshold ≤ T := by
  have hcube : Secp256k1.n ≤ 9288 * (T + 1) ^ 3 + 1548 * (T + 1) := by
    calc Secp256k1.n
        ≤ 129 * (72 * (S + 1) * (T + 1) ^ 2 + 12 * (T + 1)) := h
      _ = 9288 * (S + 1) * (T + 1) ^ 2 + 1548 * (T + 1) := by ring
      _ ≤ 9288 * (T + 1) * (T + 1) ^ 2 + 1548 * (T + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9288 (by omega))) _
      _ = 9288 * (T + 1) ^ 3 + 1548 * (T + 1) := by ring
  by_contra hlt
  push Not at hlt
  have hle : T + 1 ≤ glvAiBalanced129Threshold := by omega
  have hmono : 9288 * (T + 1) ^ 3 + 1548 * (T + 1) ≤
      9288 * glvAiBalanced129Threshold ^ 3 + 1548 * glvAiBalanced129Threshold :=
    Nat.add_le_add (Nat.mul_le_mul_left 9288 (Nat.pow_le_pow_left hle 3))
      (Nat.mul_le_mul_left 1548 hle)
  have htoo_small :
      9288 * glvAiBalanced129Threshold ^ 3 + 1548 * glvAiBalanced129Threshold < Secp256k1.n := by
    decide
  omega

/-- Matched-probability (`Pr ≥ 1/129`) balanced (`S ≤ T`) GLV-AI-GGM floor on `secp256k1`. -/
theorem secp256k1_glv_ai_ggm_balanced_129_threshold
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = glvOrbitCount)
    {S T : ℕ} (hST : S ≤ T)
    (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T)
    (hprob : Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
      129 * glvAiTotalWinCount A) :
    glvAiBalanced129Threshold ≤ T :=
  glv_balanced_129_of_tradeoff hST
    (glv_ai_ggm_unit_frac_tradeoff lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n
      hcardL A hprob)

theorem secp256k1_glv_ai_ggm_balanced_129_gt_2pow80
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = glvOrbitCount)
    {S T : ℕ} (hST : S ≤ T)
    (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T)
    (hprob : Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
      129 * glvAiTotalWinCount A) :
    2 ^ 80 < T :=
  lt_of_lt_of_le glvAiBalanced129Threshold_gt_2pow80
    (secp256k1_glv_ai_ggm_balanced_129_threshold hcardL hST A hprob)

/-- Concrete zero-advice (`S = 0`, `Pr ≥ 1/2`) GLV-AI-GGM online floor on `secp256k1`:
`28356863910078205288614550619314017621 > 2 ^ 124`. -/
def glvAiOnlineHalfThreshold : ℕ := 28356863910078205288614550619314017621

theorem glvAiOnlineHalfThreshold_gt_2pow124 : 2 ^ 124 < glvAiOnlineHalfThreshold := by decide

private theorem glv_online_half_of_tradeoff {T : ℕ}
    (h : Secp256k1.n ≤ 144 * (0 + 1) * (T + 1) ^ 2 + 24 * (T + 1)) :
    glvAiOnlineHalfThreshold ≤ T := by
  by_contra hlt
  push Not at hlt
  have hle : T + 1 ≤ glvAiOnlineHalfThreshold := by omega
  have hmono : 144 * (0 + 1) * (T + 1) ^ 2 + 24 * (T + 1) ≤
      144 * glvAiOnlineHalfThreshold ^ 2 + 24 * glvAiOnlineHalfThreshold := by
    have hp : (T + 1) ^ 2 ≤ glvAiOnlineHalfThreshold ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have htoo_small :
      144 * glvAiOnlineHalfThreshold ^ 2 + 24 * glvAiOnlineHalfThreshold < Secp256k1.n := by
    decide
  omega

/-- Zero-advice (`S = 0`, `Pr ≥ 1/2`) labeled GLV-AI-GGM online floor on `secp256k1`. -/
theorem secp256k1_glv_ai_ggm_online_threshold
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = glvOrbitCount)
    {T : ℕ} (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L 0 T)
    (hprob : Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
      2 * glvAiTotalWinCount A) :
    glvAiOnlineHalfThreshold ≤ T :=
  glv_online_half_of_tradeoff (secp256k1_glv_ai_ggm_half_tradeoff hcardL A hprob)

theorem secp256k1_glv_ai_ggm_online_gt_2pow124
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = glvOrbitCount)
    {T : ℕ} (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L 0 T)
    (hprob : Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
      2 * glvAiTotalWinCount A) :
    2 ^ 124 < T :=
  lt_of_lt_of_le glvAiOnlineHalfThreshold_gt_2pow124
    (secp256k1_glv_ai_ggm_online_threshold hcardL A hprob)

/-! ## Part 3: Matching Constructive GLV-AI-GGM Upper Bounds (Quotient-Group Lifting) -/

section QuotientGroupLifting

/-- Explicit bijection between the `M = (N - 1) / 6` GLV orbits `GLVOrbit N ω` and the
multiplicative quotient group `(ZMod N)ˣ ⧸ glvSubgroup hω`. -/
noncomputable def glvOrbitEquivQuotient {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) :
    GLVOrbit N ω ≃ ((ZMod N)ˣ ⧸ glvSubgroup hω) :=
  let toQ : GLVOrbit N ω → ((ZMod N)ˣ ⧸ glvSubgroup hω) := fun O =>
    QuotientGroup.mk (Units.mk0 (glvOrbitRep O) (glvOrbitRep_ne_zero O))
  have htoQ_of : ∀ (z : ZMod N) (hz : z ≠ 0),
      toQ (glvOrbitOf ω z hz) = QuotientGroup.mk (Units.mk0 z hz) := by
    intro z hz
    dsimp only [toQ]
    rw [QuotientGroup.eq]
    refine ⟨glvMultOf ω z hz, ?_⟩
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, glvUnit]
    have hrep : glvOrbitRep (glvOrbitOf ω z hz) ≠ 0 := glvOrbitRep_ne_zero _
    have hmul := glvElem_glvMultOf_mul_rep ω z hz
    rw [inv_mul_eq_iff_eq_mul₀ hrep, mul_comm]
    exact hmul.symm
  have hinj : Function.Injective toQ := by
    intro O₁ O₂ h
    dsimp only [toQ] at h
    rw [QuotientGroup.eq] at h
    rcases h with ⟨g, hg⟩
    have hval : (glvOrbitRep O₁)⁻¹ * glvOrbitRep O₂ = glvElem ω g := by
      have := congrArg Units.val hg
      simpa [glvUnit] using this
    have hmul : glvOrbitRep O₂ = glvElem ω g * glvOrbitRep O₁ := by
      have h1 : glvOrbitRep O₁ ≠ 0 := glvOrbitRep_ne_zero O₁
      rw [inv_mul_eq_iff_eq_mul₀ h1] at hval
      rw [hval, mul_comm]
    have hmem : glvOrbitRep O₂ ∈ glvOrbit ω (glvOrbitRep O₁) :=
      (mem_glvOrbit_iff ω _ _).mpr ⟨g, hmul.symm⟩
    have heq := glvOrbit_eq_of_mem hω hmem
    rw [glvOrbit_glvOrbitRep O₁, glvOrbit_glvOrbitRep O₂] at heq
    exact Subtype.ext heq.symm
  have hsurj : Function.Surjective toQ := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H u =>
        refine ⟨glvOrbitOf ω u.val u.ne_zero, ?_⟩
        rw [htoQ_of u.val u.ne_zero]
        congr 1
        ext; simp
  Equiv.ofBijective toQ ⟨hinj, hsurj⟩

theorem glvOrbitEquivQuotient_orbitOf {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (z : ZMod N) (hz : z ≠ 0) :
    glvOrbitEquivQuotient hω (glvOrbitOf ω z hz) = QuotientGroup.mk (Units.mk0 z hz) := by
  change QuotientGroup.mk (Units.mk0 (glvOrbitRep (glvOrbitOf ω z hz)) _) =
    QuotientGroup.mk (Units.mk0 z hz)
  rw [QuotientGroup.eq]
  refine ⟨glvMultOf ω z hz, ?_⟩
  ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, glvUnit]
  have hrep : glvOrbitRep (glvOrbitOf ω z hz) ≠ 0 := glvOrbitRep_ne_zero _
  rw [inv_mul_eq_iff_eq_mul₀ hrep, mul_comm]
  exact (glvElem_glvMultOf_mul_rep ω z hz).symm

/-- Multiplicative-to-additive cyclic group isomorphism
`GLVOrbit N ω ≃ ((ZMod N)ˣ ⧸ G₆) ≃ ZMod ((N - 1) / 6)`, turning scalar multiplication of nonzero
elements in `ZMod N` into addition in `ZMod ((N - 1) / 6)`! -/
noncomputable def glvOrbitEquivZMod {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    GLVOrbit N ω ≃ ZMod ((N - 1) / 6) :=
  let M := (N - 1) / 6
  haveI : NeZero M := ⟨Nat.ne_of_gt (glv_orbitCount_pos hω h2 h3)⟩
  let Q := (ZMod N)ˣ ⧸ glvSubgroup hω
  let eOQ : GLVOrbit N ω ≃ Q := glvOrbitEquivQuotient hω
  letI : Fintype Q := Fintype.ofEquiv (GLVOrbit N ω) eOQ
  have hcardQ : Fintype.card Q = M := by
    rw [Fintype.card_congr eOQ.symm, card_glvOrbitSpace hω h2 h3]
  haveI : IsCyclic Q :=
    isCyclic_of_surjective (QuotientGroup.mk' (glvSubgroup hω))
      (QuotientGroup.mk'_surjective (glvSubgroup hω))
  let g : Q := Classical.choose (IsCyclic.exists_generator (α := Q))
  have hg : ∀ q : Q, q ∈ _root_.Subgroup.zpowers g :=
    Classical.choose_spec (IsCyclic.exists_generator (α := Q))
  have hord : orderOf g = M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardQ]
  let f : ZMod M → Q := fun k => g ^ k.val
  have hfinj : Function.Injective f := by
    intro a b hab
    have hmod : a.val ≡ b.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    rw [hord] at hmod
    have ha : a.val < M := ZMod.val_lt a
    have hb : b.val < M := ZMod.val_lt b
    have hval : a.val = b.val := by
      have := hmod
      change a.val % M = b.val % M at this
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact ZMod.val_injective M hval
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [ZMod.card, hcardQ]⟩
  eOQ.trans (Equiv.ofBijective f hfbij).symm

/-- Homomorphism law of `glvOrbitEquivZMod`: multiplying nonzero scalars in `ZMod N` adds their
orbit coordinates in `ZMod ((N - 1) / 6)`. -/
theorem glvOrbitEquivZMod_mul {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {x y : ZMod N} (hx : x ≠ 0) (hy : y ≠ 0) :
    glvOrbitEquivZMod hω h2 h3 (glvOrbitOf ω (x * y) (mul_ne_zero hx hy)) =
      glvOrbitEquivZMod hω h2 h3 (glvOrbitOf ω x hx) +
      glvOrbitEquivZMod hω h2 h3 (glvOrbitOf ω y hy) := by
  set M := (N - 1) / 6
  have : NeZero M := ⟨Nat.ne_of_gt (glv_orbitCount_pos hω h2 h3)⟩
  unfold glvOrbitEquivZMod
  dsimp only [Equiv.trans_apply]
  set Q := (ZMod N)ˣ ⧸ glvSubgroup hω
  set eOQ : GLVOrbit N ω ≃ Q := glvOrbitEquivQuotient hω
  let : Fintype Q := Fintype.ofEquiv (GLVOrbit N ω) eOQ
  have hcardQ : Fintype.card Q = M := by
    rw [Fintype.card_congr eOQ.symm, card_glvOrbitSpace hω h2 h3]
  have : IsCyclic Q :=
    isCyclic_of_surjective (QuotientGroup.mk' (glvSubgroup hω))
      (QuotientGroup.mk'_surjective (glvSubgroup hω))
  set g : Q := Classical.choose (IsCyclic.exists_generator (α := Q))
  have hg : ∀ q : Q, q ∈ _root_.Subgroup.zpowers g :=
    Classical.choose_spec (IsCyclic.exists_generator (α := Q))
  have hord : orderOf g = M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardQ]
  let f : ZMod M → Q := fun k => g ^ k.val
  have hfinj : Function.Injective f := by
    intro a b hab
    have hmod : a.val ≡ b.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    rw [hord] at hmod
    have ha : a.val < M := ZMod.val_lt a
    have hb : b.val < M := ZMod.val_lt b
    change a.val % M = b.val % M at hmod
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact ZMod.val_injective M hmod
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [ZMod.card, hcardQ]⟩
  set eQZ : Q ≃ ZMod M := (Equiv.ofBijective f hfbij).symm
  have hf_add : ∀ a b : ZMod M, f (a + b) = f a * f b := by
    intro a b
    dsimp only [f]
    rw [ZMod.val_add]
    have hmod : (a.val + b.val) % M = (a.val + b.val) % orderOf g := by rw [hord]
    rw [hmod, pow_mod_orderOf, pow_add]
  have heQZ_mul : ∀ q₁ q₂ : Q, eQZ (q₁ * q₂) = eQZ q₁ + eQZ q₂ := by
    intro q₁ q₂
    apply eQZ.symm.injective
    rw [Equiv.symm_apply_apply]
    change q₁ * q₂ = f (eQZ q₁ + eQZ q₂)
    rw [hf_add]
    change q₁ * q₂ = eQZ.symm (eQZ q₁) * eQZ.symm (eQZ q₂)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hq_mul : eOQ (glvOrbitOf ω (x * y) (mul_ne_zero hx hy)) =
      eOQ (glvOrbitOf ω x hx) * eOQ (glvOrbitOf ω y hy) := by
    change glvOrbitEquivQuotient hω (glvOrbitOf ω (x * y) (mul_ne_zero hx hy)) =
      glvOrbitEquivQuotient hω (glvOrbitOf ω x hx) * glvOrbitEquivQuotient hω (glvOrbitOf ω y hy)
    rw [glvOrbitEquivQuotient_orbitOf, glvOrbitEquivQuotient_orbitOf,
      glvOrbitEquivQuotient_orbitOf, ← QuotientGroup.mk_mul]
    congr 1
    ext; simp
  change eQZ (eOQ (glvOrbitOf ω (x * y) (mul_ne_zero hx hy))) =
    eQZ (eOQ (glvOrbitOf ω x hx)) + eQZ (eOQ (glvOrbitOf ω y hy))
  rw [hq_mul, heQZ_mul]

/-- A `GenericTree M L Out k rem` is **simple** if every query is either a pure constant `c₀`
(`coeffs = 0`) or a shifted target `c₀ + X` (`coeffs = Pi.single ⟨1, hk⟩ 1`). Both BSGS and
Bernstein–Lange / Hellman chain-merge walks satisfy `IsSimpleTree`. -/
def IsSimpleTree {M : ℕ} {L Out : Type} :
    ∀ {k rem : ℕ}, GenericTree M L Out k rem → Prop
  | _, 0, .done _ => True
  | k, _ + 1, .step _ coeffs next =>
      (coeffs = 0 ∨ ∃ hk : 1 < k, coeffs = Pi.single ⟨1, hk⟩ 1) ∧
      ∀ ℓ : L, IsSimpleTree (next ℓ)

/-- Dummy `rem`-step tree always outputting `0` (used for the trivial `x = 0` branch). -/
def constZeroTree {N : ℕ} {L' : Type} :
    ∀ {k : ℕ} (rem : ℕ), GenericTree N L' (ZMod N) k rem
  | _, 0 => .done 0
  | _, rem + 1 => .step 0 0 fun _ => constZeroTree rem

private theorem runTreeWith_constZeroTree {N : ℕ} {L' : Type} (f : ZMod N → L') :
    ∀ {k : ℕ} (rem : ℕ) (vals : Fin k → ZMod N),
      runTreeWith f vals (constZeroTree rem) = 0
  | _, 0, _ => rfl
  | _, rem + 1, _ => runTreeWith_constZeroTree f rem _

/-- Compile any simple `rem`-step `GenericTree` over `ZMod M` (`M = (N - 1) / 6`) into a
`(rem + 1)`-step GLV `GenericTree` over `(ZMod N, G₆)` via a section `lift : ZMod M → ZMod N`:
* Constant query `c₀` lifts to constant query `lift c₀`.
* Shifted-target query `c₀ + y` lifts to multiplicative query `lift c₀ * x` (1 affine query!).
* Terminal guess `yHat` performs 1 final query `lift yHat` to recover the exact orientation in `G₆`
  and returns `glvElem ω (glvMul gx (glvInv gHat)) * lift yHat`. -/
noncomputable def liftSimpleTree {N : ℕ} [NeZero N] (ω : ZMod N) {L : Type}
    (lift : ZMod ((N - 1) / 6) → ZMod N) (gx : Fin 6) (defaultL : L) :
    ∀ {k rem : ℕ}, 1 < k →
      GenericTree ((N - 1) / 6) L (ZMod ((N - 1) / 6)) k rem →
      GenericTree N (Option (L × Fin 6)) (ZMod N) k (rem + 1)
  | _, 0, _, .done yHat =>
      .step (lift yHat) 0 fun res =>
        match res with
        | some (_, gHat) => .done (glvElem ω (glvMul gx (glvInv gHat)) * lift yHat)
        | none => .done 0
  | k, _ + 1, hk, .step c₀ coeffs next =>
      open Classical in
      if coeffs = 0 then
        .step (lift c₀) 0 fun res =>
          let ℓ := match res with | some (ℓ', _) => ℓ' | none => defaultL
          liftSimpleTree ω lift gx defaultL (by omega) (next ℓ)
      else
        .step 0 (Pi.single ⟨1, hk⟩ (lift c₀)) fun res =>
          let ℓ := match res with | some (ℓ', _) => ℓ' | none => defaultL
          liftSimpleTree ω lift gx defaultL (by omega) (next ℓ)

private theorem eval_single_val {N k : ℕ} (hk : 1 < k) (c : ZMod N) (vals : Fin k → ZMod N) :
    ∑ j : Fin k, (Pi.single ⟨1, hk⟩ c : Fin k → ZMod N) j * vals j = c * vals ⟨1, hk⟩ := by
  have hterm : ∀ j : Fin k,
      (Pi.single ⟨1, hk⟩ c : Fin k → ZMod N) j * vals j =
        if j = ⟨1, hk⟩ then c * vals ⟨1, hk⟩ else 0 := by
    intro j
    by_cases hj : j = ⟨1, hk⟩
    · subst hj; simp [Pi.single_eq_same]
    · simp [hj]
  simp_rw [hterm]
  simp

private theorem run_liftSimpleTree_eq {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} (σ : GLVEquiv N ω L) {x : ZMod N} (hx : x ≠ 0)
    {ℓx : L} {gx : Fin 6} (hx_app : σ.apply x = some (ℓx, gx)) (defaultL : L) :
    let iso := glvOrbitEquivZMod hω h2 h3
    let lift : ZMod ((N - 1) / 6) → ZMod N := fun y => glvOrbitRep (iso.symm y)
    let σM : ZMod ((N - 1) / 6) ≃ L := iso.symm.trans σ.orbitPerm
    let y : ZMod ((N - 1) / 6) := iso (glvOrbitOf ω x hx)
    ∀ {k rem : ℕ} (hk : 1 < k) (t : GenericTree ((N - 1) / 6) L (ZMod ((N - 1) / 6)) k rem)
      (valsN : Fin k → ZMod N) (valsM : Fin k → ZMod ((N - 1) / 6)),
      IsSimpleTree t →
      valsN ⟨1, hk⟩ = x →
      valsM ⟨1, hk⟩ = y →
      t.run σM valsM = y →
      runTreeWith σ.apply valsN (liftSimpleTree ω lift gx defaultL hk t) = x := by
  intro iso lift σM y k rem hk t
  have hlift_ne : ∀ z : ZMod ((N - 1) / 6), lift z ≠ 0 := fun z => glvOrbitRep_ne_zero _
  have hiso_lift : ∀ z : ZMod ((N - 1) / 6), iso (glvOrbitOf ω (lift z) (hlift_ne z)) = z := by
    intro z
    dsimp only [lift]
    rw [glvOrbitOf_rep]
    exact iso.apply_symm_apply z
  have hσ_apply_fst : ∀ (z : ZMod N) (hz : z ≠ 0),
      ∃ g : Fin 6, σ.apply z = some (σM (iso (glvOrbitOf ω z hz)), g) := by
    intro z hz
    refine ⟨glvMul (glvMultOf ω z hz) (σ.orient (glvOrbitOf ω z hz)), ?_⟩
    simp only [GLVEquiv.apply, hz, ↓reduceDIte, σM, Equiv.trans_apply, iso.symm_apply_apply]
  induction t with
  | @done k' yHat =>
      intro valsN valsM _ _ _ hwin
      dsimp only [GenericTree.run] at hwin
      simp only [liftSimpleTree, runTreeWith, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
      have hne : lift yHat ≠ 0 := hlift_ne yHat
      obtain ⟨gHat, hHat⟩ := hσ_apply_fst (lift yHat) hne
      rw [hHat]
      dsimp only [runTreeWith]
      have hℓ_eq : σM (iso (glvOrbitOf ω (lift yHat) hne)) = ℓx := by
        rw [hiso_lift, hwin]
        obtain ⟨gx', hgx'⟩ := hσ_apply_fst x hx
        have h1 := hx_app.symm.trans hgx'
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        exact h1.1.symm
      rw [hℓ_eq] at hHat
      exact (σ.eq_glvMul_of_apply_orbit_eq hω hx_app hHat).symm
  | @step k' rem' c₀ coeffs next ih =>
      intro valsN valsM hsimp hvalsN hvalsM hwin
      rcases hsimp with ⟨hcoeffs, hnext_simp⟩
      simp only [liftSimpleTree]
      by_cases hc0 : coeffs = 0
      · simp only [hc0, ↓reduceIte, runTreeWith, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          add_zero]
        have hne : lift c₀ ≠ 0 := hlift_ne c₀
        obtain ⟨g', hg'⟩ := hσ_apply_fst (lift c₀) hne
        rw [hiso_lift c₀] at hg'
        rw [hg']
        dsimp only
        have hwin' : (next (σM c₀)).run σM (Fin.snoc valsM c₀) = y := by
          simpa only [GenericTree.run, hc0, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
            add_zero] using hwin
        have hsnocN : (Fin.snoc valsN (lift c₀) : Fin (k' + 1) → ZMod N) ⟨1, by omega⟩ = x := by
          have h1 : (⟨1, by omega⟩ : Fin (k' + 1)) = Fin.castSucc ⟨1, hk⟩ := rfl
          rw [h1, Fin.snoc_castSucc, hvalsN]
        have hsnocM : (Fin.snoc valsM c₀ : Fin (k' + 1) → ZMod ((N - 1) / 6)) ⟨1, by omega⟩ = y := by
          have h1 : (⟨1, by omega⟩ : Fin (k' + 1)) = Fin.castSucc ⟨1, hk⟩ := rfl
          rw [h1, Fin.snoc_castSucc, hvalsM]
        exact ih (σM c₀) (by omega) _ _ (hnext_simp _) hsnocN hsnocM hwin'
      · simp only [hc0, ↓reduceIte, runTreeWith, zero_add, eval_single_val hk, hvalsN]
        have hsingle : coeffs = Pi.single ⟨1, hk⟩ 1 := by
          rcases hcoeffs with h0 | ⟨hk', hEq⟩
          · exact absurd h0 hc0
          · exact hEq
        have hne : lift c₀ * x ≠ 0 := mul_ne_zero (hlift_ne c₀) hx
        obtain ⟨g', hg'⟩ := hσ_apply_fst (lift c₀ * x) hne
        have hiso_mul : iso (glvOrbitOf ω (lift c₀ * x) hne) = c₀ + y := by
          rw [glvOrbitEquivZMod_mul hω h2 h3 (hlift_ne c₀) hx, hiso_lift c₀]
        rw [hiso_mul] at hg'
        rw [hg']
        dsimp only
        have hsumM : ∑ j : Fin k', coeffs j * valsM j = y := by
          rw [hsingle, eval_single_val hk, one_mul, hvalsM]
        have hwin' : (next (σM (c₀ + y))).run σM (Fin.snoc valsM (c₀ + y)) = y := by
          simpa only [GenericTree.run, hsumM] using hwin
        have hsnocN : (Fin.snoc valsN (lift c₀ * x) : Fin (k' + 1) → ZMod N) ⟨1, by omega⟩ = x := by
          have h1 : (⟨1, by omega⟩ : Fin (k' + 1)) = Fin.castSucc ⟨1, hk⟩ := rfl
          rw [h1, Fin.snoc_castSucc, hvalsN]
        have hsnocM : (Fin.snoc valsM (c₀ + y) : Fin (k' + 1) → ZMod ((N - 1) / 6))
            ⟨1, by omega⟩ = y := by
          have h1 : (⟨1, by omega⟩ : Fin (k' + 1)) = Fin.castSucc ⟨1, hk⟩ := rfl
          rw [h1, Fin.snoc_castSucc, hvalsM]
        exact ih (σM (c₀ + y)) (by omega) _ _ (hnext_simp _) hsnocN hsnocM hwin'

/-- **General Orbit-Lifting Compiler (`liftSimpleAdversary`):**
Converts any simple `AIGenericAdversary ((N - 1) / 6) L S T` (whose online trees ignore their
generator-label argument) into a `GLVAIGenericAdversary N ω L S (T + 1)` using the **exact same
`S` advice bits** and `T + 1` online queries. -/
noncomputable def liftSimpleAdversary {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} {S T : ℕ} (A : AIGenericAdversary ((N - 1) / 6) L S T) :
    GLVAIGenericAdversary N ω L S (T + 1) :=
  let iso := glvOrbitEquivZMod hω h2 h3
  let lift : ZMod ((N - 1) / 6) → ZMod N := fun y => glvOrbitRep (iso.symm y)
  { preprocess := fun σ => A.preprocess (iso.symm.trans σ.orbitPerm)
    online := fun a _ resX =>
      match resX with
      | none => constZeroTree (T + 1)
      | some (ℓx, gx) => liftSimpleTree ω lift gx ℓx (by decide) (A.online a ℓx ℓx) }

/-- **Exact `6×` Orbit-Compression Lifting Theorem:**
Whenever `A : AIGenericAdversary M L S T` (`M = (N - 1) / 6`) is simple and ignores its generator
label, `liftSimpleAdversary hω h2 h3 A` solves `x = 0` AND all `6` scalars of every winning orbit
of `A`, yielding:
$$6^M \cdot \big(6 \cdot \mathrm{aiTotalWinCount}(A) + M!\big) \le \mathrm{glvAiTotalWinCount}(A_{\mathrm{GLV}}).$$ -/
theorem glv_lift_simple_adversary_wins {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    [NeZero ((N - 1) / 6)]
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    {S T : ℕ} (A : AIGenericAdversary ((N - 1) / 6) L S T)
    (hsimp : ∀ a ℓ₁ ℓ₂, IsSimpleTree (A.online a ℓ₁ ℓ₂))
    (hign : ∀ a ℓ₁ ℓ₂ ℓx, A.online a ℓ₁ ℓx = A.online a ℓ₂ ℓx) :
    6 ^ ((N - 1) / 6) * (6 * aiTotalWinCount A + ((N - 1) / 6).factorial) ≤
      glvAiTotalWinCount (liftSimpleAdversary hω h2 h3 A) := by
  classical
  let M := (N - 1) / 6
  set iso := glvOrbitEquivZMod hω h2 h3
  set AGLV := liftSimpleAdversary hω h2 h3 A
  -- Per-encoding lower bound: for every `σ`, `6 * onlineWinCount A (A.preprocess σM) σM + 1 ≤ glvOnlineWinCount`.
  have hper_σ : ∀ σ : GLVEquiv N ω L,
      let σM : ZMod M ≃ L := iso.symm.trans σ.orbitPerm
      6 * onlineWinCount A (A.preprocess σM) σM + 1 ≤
        glvOnlineWinCount AGLV (AGLV.preprocess σ) σ := by
    intro σ σM
    set a := A.preprocess σM
    have hpre : AGLV.preprocess σ = a := rfl
    let WinM : Finset (ZMod M) :=
      Finset.univ.filter fun y : ZMod M => runOnline A a σM y = y
    let WinGLV : Finset (ZMod N) :=
      Finset.univ.filter fun x : ZMod N => glvRunOnline AGLV a σ x = x
    have h0_mem : (0 : ZMod N) ∈ WinGLV := by
      simp only [WinGLV, Finset.mem_filter, Finset.mem_univ, true_and, glvRunOnline, AGLV,
        liftSimpleAdversary, GLVEquiv.apply_zero]
      exact runTreeWith_constZeroTree σ.apply (T + 1) ![1, 0]
    let OrbsWin : Finset (ZMod N) := WinM.biUnion fun y => (iso.symm y).1
    have hOrbs_sub : OrbsWin ⊆ WinGLV := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨y, hyM, hxO⟩
      simp only [WinM, Finset.mem_filter, Finset.mem_univ, true_and] at hyM
      have hx_ne0 : x ≠ 0 := by
        intro h0
        subst h0
        have hmem_rep : (0 : ZMod N) ∈ glvOrbit ω (glvOrbitRep (iso.symm y)) := by
          rw [glvOrbit_glvOrbitRep]; exact hxO
        exact zero_notMem_glvOrbit hω (glvOrbitRep_ne_zero _) hmem_rep
      have horb_eq : glvOrbitOf ω x hx_ne0 = iso.symm y := by
        ext1
        have hx' : x ∈ glvOrbit ω (glvOrbitRep (iso.symm y)) := by
          rw [glvOrbit_glvOrbitRep]; exact hxO
        exact (glvOrbit_eq_of_mem hω hx').trans (glvOrbit_glvOrbitRep _)
      have hiso_x : iso (glvOrbitOf ω x hx_ne0) = y := by
        rw [horb_eq]; exact iso.apply_symm_apply y
      cases hx_app : σ.apply x with
      | none => exact absurd ((σ.apply_eq_none_iff x).mp hx_app) hx_ne0
      | some p =>
          rcases p with ⟨ℓx, gx⟩
          have hℓx_eq : ℓx = σM y := by
            have h1 := hx_app
            simp only [GLVEquiv.apply, hx_ne0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h1
            rw [← h1.1, horb_eq]; rfl
          simp only [WinGLV, Finset.mem_filter, Finset.mem_univ, true_and, glvRunOnline, AGLV,
            liftSimpleAdversary, hx_app]
          have hign' : A.online a ℓx ℓx = A.online a (σM 1) (σM y) := by
            rw [hℓx_eq]; exact hign a (σM y) (σM 1) (σM y)
          rw [hign']
          have hwin_y : (A.online a (σM 1) (σM y)).run σM ![1, y] = y := hyM
          apply run_liftSimpleTree_eq hω h2 h3 σ hx_ne0 hx_app ℓx (by decide : 1 < 2)
            (A.online a (σM 1) (σM y)) ![1, x] ![1, y] (hsimp a (σM 1) (σM y))
          · rfl
          · exact hiso_x.symm
          · exact hwin_y.trans hiso_x.symm
    have h0_not_Orbs : (0 : ZMod N) ∉ OrbsWin := by
      intro h0
      rcases Finset.mem_biUnion.mp h0 with ⟨y, _, h0O⟩
      rw [← glvOrbit_glvOrbitRep] at h0O
      exact zero_notMem_glvOrbit hω (glvOrbitRep_ne_zero _) h0O
    have hOrbs_disj : (WinM : Set (ZMod M)).PairwiseDisjoint fun y => (iso.symm y).1 := by
      intro y₁ _ y₂ _ hne
      simp only [Function.onFun]
      have hneO : (iso.symm y₁).1 ≠ (iso.symm y₂).1 := fun h =>
        hne (iso.symm.injective (Subtype.ext h))
      rw [← glvOrbit_glvOrbitRep (iso.symm y₁), ← glvOrbit_glvOrbitRep (iso.symm y₂)] at hneO ⊢
      rcases glvOrbit_eq_or_disjoint hω (glvOrbitRep (iso.symm y₁)) (glvOrbitRep (iso.symm y₂)) with
        heq | hd
      · exact absurd heq hneO
      · exact hd
    have hOrbs_card : OrbsWin.card = 6 * WinM.card := by
      rw [Finset.card_biUnion hOrbs_disj]
      have heach : ∀ y ∈ WinM, (iso.symm y).1.card = 6 := by
        intro y _
        rw [← glvOrbit_glvOrbitRep]
        exact card_glvOrbit hω h2 h3 (glvOrbitRep_ne_zero _)
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsub_ins : insert (0 : ZMod N) OrbsWin ⊆ WinGLV :=
      Finset.insert_subset h0_mem hOrbs_sub
    have hcard_ins : (insert (0 : ZMod N) OrbsWin).card = 6 * WinM.card + 1 := by
      rw [Finset.card_insert_of_notMem h0_not_Orbs, hOrbs_card]
    change 6 * WinM.card + 1 ≤ glvOnlineWinCount AGLV (AGLV.preprocess σ) σ
    rw [hpre]
    change 6 * WinM.card + 1 ≤ WinGLV.card
    rw [← hcard_ins]
    exact Finset.card_le_card hsub_ins
  -- Re-index `GLVEquiv N ω L` as `(ZMod M ≃ L) × (GLVOrbit N ω → Fin 6)` and sum!
  let eAll : GLVEquiv N ω L ≃ (ZMod M ≃ L) × (GLVOrbit N ω → Fin 6) :=
    (glvEquivProdEquiv N ω L).trans
      (Equiv.prodCongr (Equiv.equivCongr iso (Equiv.refl L)) (Equiv.refl _))
  have hcard_permM : Fintype.card (ZMod M ≃ L) = M.factorial := by
    obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (ZMod M) = Fintype.card L by
      rw [ZMod.card, hcardL])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (ZMod M)) e₀.symm),
      Fintype.card_perm, ZMod.card]
  have hcard_ori : Fintype.card (GLVOrbit N ω → Fin 6) = 6 ^ M := by
    rw [Fintype.card_fun, Fintype.card_fin, card_glvOrbitSpace hω h2 h3]
  have hsum_le :
      ∑ σ : GLVEquiv N ω L,
        (6 * onlineWinCount A (A.preprocess (iso.symm.trans σ.orbitPerm))
          (iso.symm.trans σ.orbitPerm) + 1) ≤
      glvAiTotalWinCount AGLV :=
    Finset.sum_le_sum fun σ _ => hper_σ σ
  have hsum_eval :
      ∑ σ : GLVEquiv N ω L,
        (6 * onlineWinCount A (A.preprocess (iso.symm.trans σ.orbitPerm))
          (iso.symm.trans σ.orbitPerm) + 1) =
      6 ^ M * (6 * aiTotalWinCount A + M.factorial) := by
    have hcomp :
        ∑ σ : GLVEquiv N ω L,
          (6 * onlineWinCount A (A.preprocess (iso.symm.trans σ.orbitPerm))
            (iso.symm.trans σ.orbitPerm) + 1) =
        ∑ p : (ZMod M ≃ L) × (GLVOrbit N ω → Fin 6),
          (6 * onlineWinCount A (A.preprocess p.1) p.1 + 1) := by
      rw [← Equiv.sum_comp eAll]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rfl
    rw [hcomp, Fintype.sum_prod_type]
    have hinner : ∀ σM : ZMod M ≃ L,
        ∑ _ρ : GLVOrbit N ω → Fin 6, (6 * onlineWinCount A (A.preprocess σM) σM + 1) =
          6 ^ M * (6 * onlineWinCount A (A.preprocess σM) σM + 1) := fun σM => by
      rw [Finset.sum_const, Finset.card_univ, hcard_ori, smul_eq_mul]
    simp_rw [hinner]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, hcard_permM, smul_eq_mul, mul_one]
    rfl
  exact hsum_eval ▸ hsum_le

/-! ### Instantiation of the Lifting Theorem on Chain-Merge and BSGS -/

private theorem chainMergeWalk_isSimple {M : ℕ} {L : Type} [DecidableEq L] {K : ℕ}
    (h : L ≃ ZMod M) (table : Fin K → L × ZMod M) :
    ∀ {rem k : ℕ} (hk : 1 < k) (curLabel : L) (delta best : ZMod M),
      IsSimpleTree (chainMergeWalk M h table curLabel delta best hk rem)
  | 0, _, _, _, _, _ => trivial
  | rem + 1, _, hk, _, _, _ =>
      ⟨Or.inr ⟨hk, rfl⟩, fun _ => chainMergeWalk_isSimple h table (by omega) _ _ _⟩

private theorem bsgsGiantSteps_isSimple {M : ℕ} {L : Type} [DecidableEq L] (m : ℕ)
    (table : List (L × ℕ)) :
    ∀ {rem q k : ℕ} (hk : 1 < k) (best : ZMod M),
      IsSimpleTree (bsgsGiantSteps M L m table q best hk rem)
  | 0, _, _, _, _ => trivial
  | rem + 1, _, _, hk, _ =>
      ⟨Or.inr ⟨hk, rfl⟩, fun _ => bsgsGiantSteps_isSimple m table (by omega) _⟩

private theorem bsgsBabySteps_isSimple {M : ℕ} {L : Type} [DecidableEq L] (m : ℕ) :
    ∀ {rem_baby i k : ℕ} (hk : 1 < k) (table : List (L × ℕ)),
      IsSimpleTree (bsgsBabySteps M L m i table hk rem_baby)
  | 0, _, _, hk, table => bsgsGiantSteps_isSimple m table hk 0
  | rem_baby + 1, _, _, hk, _ =>
      ⟨Or.inl rfl, fun _ => bsgsBabySteps_isSimple m (by omega) _⟩

/-- **GLV Chain-Merge / Hellman Preprocessing Ceiling (`Pr ≥ (6 K T² + 2) / (2 N)`):**
For any prime `N` with order-6 GLV multiplier `ω` (`M = (N - 1) / 6`), any `K, T ≥ 1` with
`40 * K * T² ≤ M`, and any advice budget `S` storing `K` orbit-endpoint pairs (`M ^ (2 * K) ≤ 2 ^ S`),
there exists an explicit `GLVAIGenericAdversary N ω L S (2 * T + 1)` achieving:
$$(6 \cdot K \cdot T^2 + 2) \cdot |\mathrm{GLVEquiv}| \le 2 \cdot \mathrm{glvAiTotalWinCount}(A)$$
— a strict **`> 6×` success-probability boost** over plain `CircuitCeilings.chainMergeAdversary`
at the same `(K, T)` (and with strictly smaller advice `M ^ (2 * K) < N ^ (2 * K)`). -/
theorem glv_chain_merge_ceiling {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    {K T S : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hKT : 40 * K * T ^ 2 ≤ (N - 1) / 6) (hS : ((N - 1) / 6) ^ (2 * K) ≤ 2 ^ S) :
    ∃ A : GLVAIGenericAdversary N ω L S (2 * T + 1),
      (6 * K * T ^ 2 + 2) * Fintype.card (GLVEquiv N ω L) ≤ 2 * glvAiTotalWinCount A := by
  set M := (N - 1) / 6
  have : NeZero M := ⟨Nat.ne_of_gt (glv_orbitCount_pos hω h2 h3)⟩
  let Aplain := chainMergeAdversary M hcardL K T S hS
  refine ⟨liftSimpleAdversary hω h2 h3 Aplain, ?_⟩
  have hceil := bernstein_lange_chain_merge_ceiling M hcardL hK hT hKT hS
  have hcard_permM : Fintype.card (ZMod M ≃ L) = M.factorial := by
    obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (ZMod M) = Fintype.card L by
      rw [ZMod.card, hcardL])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (ZMod M)) e₀.symm),
      Fintype.card_perm, ZMod.card]
  rw [hcard_permM] at hceil
  have hlift := glv_lift_simple_adversary_wins hω h2 h3 hcardL Aplain
    (fun _ _ _ => chainMergeWalk_isSimple _ _ (by decide) _ _ _)
    (fun _ _ _ _ => rfl)
  rw [card_glvEquiv hω h2 h3 hcardL]
  calc (6 * K * T ^ 2 + 2) * (M.factorial * 6 ^ M)
      = 6 ^ M * (6 * (K * T ^ 2 * M.factorial) + 2 * M.factorial) := by ring
    _ ≤ 6 ^ M * (6 * (2 * aiTotalWinCount Aplain) + 2 * M.factorial) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hceil) _)
    _ = 2 * (6 ^ M * (6 * aiTotalWinCount Aplain + M.factorial)) := by ring
    _ ≤ 2 * glvAiTotalWinCount (liftSimpleAdversary hω h2 h3 Aplain) :=
        Nat.mul_le_mul_left 2 hlift

/-- Unit-fraction corollary: whenever `2 * M ≤ pDen * (K * T ^ 2)` (`1 ≤ pDen`), the lifted GLV
chain-merge adversary achieves `Pr[win] ≥ 1 / pDen` over ALL `|GLVEquiv| * N` pairs `(σ, x)` with
zero loss from the `+ 1` in `N = 6 * M + 1`. -/
theorem glv_chain_merge_unit_frac_ceiling {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    {K T S pDen : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (hpDen : 1 ≤ pDen)
    (hKT : 40 * K * T ^ 2 ≤ (N - 1) / 6) (hS : ((N - 1) / 6) ^ (2 * K) ≤ 2 ^ S)
    (hprob : 2 * ((N - 1) / 6) ≤ pDen * (K * T ^ 2)) :
    ∃ A : GLVAIGenericAdversary N ω L S (2 * T + 1),
      Fintype.card (GLVEquiv N ω L) * N ≤ pDen * glvAiTotalWinCount A := by
  obtain ⟨A, hA⟩ := glv_chain_merge_ceiling hω h2 h3 hcardL hK hT hKT hS
  refine ⟨A, ?_⟩
  have hN : N = 6 * ((N - 1) / 6) + 1 := by
    have h6 := six_mul_card_glvOrbits hω h2 h3
    rw [card_glvOrbits_eq hω h2 h3] at h6
    have hpos : 0 < N := (Fact.out : N.Prime).pos
    omega
  have h2N : 2 * N ≤ pDen * (6 * K * T ^ 2 + 2) := by
    calc 2 * N = 2 * (6 * ((N - 1) / 6) + 1) := congrArg (2 * ·) hN
      _ = 6 * (2 * ((N - 1) / 6)) + 2 := by ring
      _ ≤ 6 * (pDen * (K * T ^ 2)) + 2 * pDen :=
          Nat.add_le_add (Nat.mul_le_mul_left 6 hprob) (by omega)
      _ = pDen * (6 * K * T ^ 2 + 2) := by ring
  set C := Fintype.card (GLVEquiv N ω L)
  have hscaled : 2 * (C * N) ≤ 2 * (pDen * glvAiTotalWinCount A) := by
    calc 2 * (C * N) = C * (2 * N) := by ring
      _ ≤ C * (pDen * (6 * K * T ^ 2 + 2)) := Nat.mul_le_mul_left C h2N
      _ = pDen * ((6 * K * T ^ 2 + 2) * C) := by ring
      _ ≤ pDen * (2 * glvAiTotalWinCount A) := Nat.mul_le_mul_left pDen hA
      _ = 2 * (pDen * glvAiTotalWinCount A) := by ring
  omega

/-- **GLV Zero-Advice BSGS Ceiling (100% Exact Win Count):**
Whenever `1 ≤ m` and `(N - 1) / 6 ≤ m * m`, there exists an explicit zero-advice (`S = 0`)
`GLVAIGenericAdversary` making `m + m + 1` online queries that breaks **100%** of all
`|GLVEquiv| * N` instances `(σ, x)`. -/
theorem glv_bsgs_ceiling {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = (N - 1) / 6)
    {m : ℕ} (hm : 1 ≤ m) (hM : (N - 1) / 6 ≤ m * m) :
    ∃ A : GLVAIGenericAdversary N ω L 0 (m + m + 1),
      glvAiTotalWinCount A = Fintype.card (GLVEquiv N ω L) * N := by
  set M := (N - 1) / 6
  have : NeZero M := ⟨Nat.ne_of_gt (glv_orbitCount_pos hω h2 h3)⟩
  let Aplain := bsgsAdversary M L m
  refine ⟨liftSimpleAdversary hω h2 h3 Aplain, ?_⟩
  have hge : Fintype.card (GLVEquiv N ω L) * N ≤
      glvAiTotalWinCount (liftSimpleAdversary hω h2 h3 Aplain) := by
    have hbsgs := bsgs_exact_wins M L hm hM
    have hcard_permM : Fintype.card (ZMod M ≃ L) = M.factorial := by
      obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (ZMod M) = Fintype.card L by
        rw [ZMod.card, hcardL])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (ZMod M)) e₀.symm),
        Fintype.card_perm, ZMod.card]
    rw [hcard_permM] at hbsgs
    have hlift := glv_lift_simple_adversary_wins hω h2 h3 hcardL Aplain
      (fun _ _ _ => bsgsBabySteps_isSimple m (by decide) [])
      (fun _ _ _ _ => rfl)
    have hN : N = 6 * M + 1 := by
      have h6 := six_mul_card_glvOrbits hω h2 h3
      rw [card_glvOrbits_eq hω h2 h3] at h6
      have hpos : 0 < N := (Fact.out : N.Prime).pos
      omega
    rw [card_glvEquiv hω h2 h3 hcardL]
    calc (M.factorial * 6 ^ M) * N
        = (M.factorial * 6 ^ M) * (6 * M + 1) := by rw [hN]
      _ = 6 ^ M * (6 * (M.factorial * M) + M.factorial) := by ring
      _ = 6 ^ M * (6 * aiTotalWinCount Aplain + M.factorial) := by rw [hbsgs]
      _ ≤ glvAiTotalWinCount (liftSimpleAdversary hω h2 h3 Aplain) := hlift
  have hle : glvAiTotalWinCount (liftSimpleAdversary hω h2 h3 Aplain) ≤
      Fintype.card (GLVEquiv N ω L) * N := by
    unfold glvAiTotalWinCount glvOnlineWinCount
    calc ∑ σ : GLVEquiv N ω L,
          (open Classical in
            (Finset.univ.filter fun x : ZMod N =>
              glvRunOnline (liftSimpleAdversary hω h2 h3 Aplain)
                ((liftSimpleAdversary hω h2 h3 Aplain).preprocess σ) σ x = x).card)
        ≤ ∑ _σ : GLVEquiv N ω L, N := by
          refine Finset.sum_le_sum fun σ _ => ?_
          calc (open Classical in
                (Finset.univ.filter fun x : ZMod N =>
                  glvRunOnline (liftSimpleAdversary hω h2 h3 Aplain)
                    ((liftSimpleAdversary hω h2 h3 Aplain).preprocess σ) σ x = x).card)
              ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_filter_le _ _
            _ = N := by rw [Finset.card_univ, ZMod.card]
      _ = Fintype.card (GLVEquiv N ω L) * N := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact le_antisymm hle hge

end QuotientGroupLifting

/-! ### Concrete Bitcoin `secp256k1` Upper Bounds & Speedup Comparisons -/

private theorem pow_le_two_pow_budget_glv {M b K S : ℕ} (hM : M ≤ 2 ^ b) (hbK : 2 * b * K ≤ S) :
    M ^ (2 * K) ≤ 2 ^ S := by
  calc M ^ (2 * K)
      ≤ (2 ^ b) ^ (2 * K) := Nat.pow_le_pow_left hM (2 * K)
    _ = 2 ^ (b * (2 * K)) := (pow_mul 2 b (2 * K)).symm
    _ = 2 ^ (2 * b * K) := by ring_nf
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hbK

/-- Balanced GLV chain-merge upper cost (`S = T_online`) achieving matched `Pr ≥ 1/129` on
Bitcoin's `secp256k1`: `84715694626683832026398001` (`> 1.826×` smaller than plain
`CircuitCeilings`'s `2 ^ 87`, beating the exact `6^(1/3)` GLV factor!). -/
def glvAiBalancedUpper129 : ℕ := 84715694626683832026398001

/-- Balanced GLV chain-merge upper cost (`S = T_online < 2 ^ 87`) achieving `Pr ≥ 1/81` on
Bitcoin's `secp256k1` (strictly better in BOTH cost and probability than plain `CircuitCeilings`). -/
def glvAiBalancedUpper81 : ℕ := 98930933413146056032390061

/-- Zero-advice (`S = 0`) GLV-BSGS query count achieving 100% win rate on Bitcoin's `secp256k1`:
`277839389140940196080662962564803128741 < 2 ^ 128 < GenericFloor.genericHalfThreshold`. -/
def glvBsgsQueryCount : ℕ := 277839389140940196080662962564803128741

private theorem cast_glv_adv_T {N : ℕ} [NeZero N] {ω : ZMod N} {L : Type} [Fintype L]
    [DecidableEq L] {S T₁ T₂ : ℕ} (hT : T₁ = T₂) (A : GLVAIGenericAdversary N ω L S T₁) :
    ∃ A' : GLVAIGenericAdversary N ω L S T₂, glvAiTotalWinCount A' = glvAiTotalWinCount A := by
  subst hT; exact ⟨A, rfl⟩

/-- **Bitcoin `secp256k1` Balanced GLV Chain-Merge Ceiling at Matched `Pr ≥ 1/129`:**
There exists an explicit `GLVAIGenericAdversary` with balanced `S = T = glvAiBalancedUpper129`
achieving unconditional success probability `≥ 1 / 129` on `secp256k1`. -/
theorem secp256k1_glv_chain_merge_ceiling_129 (L : Type) [Fintype L] [DecidableEq L]
    (hcardL : Fintype.card L = glvOrbitCount) :
    ∃ A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L
        glvAiBalancedUpper129 glvAiBalancedUpper129,
      Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
        129 * glvAiTotalWinCount A := by
  let K : ℕ := 166763178398983921311807
  let T : ℕ := 42357847313341916013199000
  have hS : ((Secp256k1.n - 1) / 6) ^ (2 * K) ≤ 2 ^ glvAiBalancedUpper129 :=
    pow_le_two_pow_budget_glv (M := (Secp256k1.n - 1) / 6) (b := 254) (K := K)
      (S := glvAiBalancedUpper129) (by decide) (by decide)
  have hTeq : 2 * T + 1 = glvAiBalancedUpper129 := by decide
  obtain ⟨A, hA⟩ := glv_chain_merge_unit_frac_ceiling
    lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n hcardL
    (K := K) (T := T) (S := glvAiBalancedUpper129) (pDen := 129)
    (by decide) (by decide) (by decide) (by decide) hS (by decide)
  obtain ⟨A', hA'⟩ := cast_glv_adv_T hTeq A
  refine ⟨A', ?_⟩
  rw [hA']
  exact hA

/-- **Bitcoin `secp256k1` Balanced GLV Chain-Merge Ceiling at `Pr ≥ 1/81` (`S = T < 2 ^ 87`):**
Simultaneously achieves strictly smaller balanced cost (`glvAiBalancedUpper81 < 2 ^ 87`) AND
strictly higher constant success probability (`1/81 > 1/129`) than plain `CircuitCeilings`. -/
theorem secp256k1_glv_chain_merge_ceiling_81 (L : Type) [Fintype L] [DecidableEq L]
    (hcardL : Fintype.card L = glvOrbitCount) :
    ∃ A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L
        glvAiBalancedUpper81 glvAiBalancedUpper81,
      Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
        81 * glvAiTotalWinCount A := by
  let K : ℕ := 194745931915641842583445
  let T : ℕ := 49465466706573028016195030
  have hS : ((Secp256k1.n - 1) / 6) ^ (2 * K) ≤ 2 ^ glvAiBalancedUpper81 :=
    pow_le_two_pow_budget_glv (M := (Secp256k1.n - 1) / 6) (b := 254) (K := K)
      (S := glvAiBalancedUpper81) (by decide) (by decide)
  have hTeq : 2 * T + 1 = glvAiBalancedUpper81 := by decide
  obtain ⟨A, hA⟩ := glv_chain_merge_unit_frac_ceiling
    lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n hcardL
    (K := K) (T := T) (S := glvAiBalancedUpper81) (pDen := 81)
    (by decide) (by decide) (by decide) (by decide) hS (by decide)
  obtain ⟨A', hA'⟩ := cast_glv_adv_T hTeq A
  refine ⟨A', ?_⟩
  rw [hA']
  exact hA

/-- **Bitcoin `secp256k1` Zero-Advice GLV-BSGS Ceiling (100% Win Rate, `< 2 ^ 128` Queries):**
With `S = 0` advice bits and `glvBsgsQueryCount ≈ 2.778 × 10^38 < 2 ^ 128` online queries, solves
100% of all `secp256k1` `(σ, x)` instances — strictly piercing plain `GenericFloor`'s 50%-win
lower bound `genericHalfThreshold ≈ 3.403 × 10^38`! -/
theorem secp256k1_glv_bsgs_ceiling (L : Type) [Fintype L] [DecidableEq L]
    (hcardL : Fintype.card L = glvOrbitCount) :
    ∃ A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L 0 glvBsgsQueryCount,
      glvAiTotalWinCount A =
        Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n := by
  let m : ℕ := 138919694570470098040331481282401564370
  have hmeq : m + m + 1 = glvBsgsQueryCount := by decide
  obtain ⟨A, hA⟩ := glv_bsgs_ceiling
    lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n hcardL
    (m := m) (by decide) (by decide)
  obtain ⟨A', hA'⟩ := cast_glv_adv_T hmeq A
  exact ⟨A', hA'.trans hA⟩

/-- **Explicit `> 6×` Probability Advantage on `secp256k1`:**
For any `(K, T, S)` satisfying `40 * K * T^2 ≤ glvOrbitCount` and `glvOrbitCount ^ (2 * K) ≤ 2 ^ S`,
GLV chain-merge achieves `(6 * K * T^2 + 2) / (2 * n)` win probability (strictly more than `6×`
plain chain-merge's `K * T^2 / (2 * n)` ceiling!). -/
theorem secp256k1_glv_six_fold_prob_advantage (L : Type) [Fintype L] [DecidableEq L]
    (hcardL : Fintype.card L = glvOrbitCount)
    {K T S : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hKT : 40 * K * T ^ 2 ≤ glvOrbitCount) (hS : glvOrbitCount ^ (2 * K) ≤ 2 ^ S) :
    ∃ A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S (2 * T + 1),
      (6 * K * T ^ 2 + 2) *
          Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) ≤
        2 * glvAiTotalWinCount A :=
  glv_chain_merge_ceiling lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n
    hcardL hK hT hKT hS

/-! ## Part 4: Headline Two-Sided GLV-AI-GGM Vise Theorem on Bitcoin's `secp256k1` -/

theorem glvAi_vise_129_comparison :
    2 ^ 80 < glvAiBalanced129Threshold ∧
    glvAiBalanced129Threshold < glvAiBalancedUpper129 ∧
    glvAiBalancedUpper129 ≤ 37 * glvAiBalanced129Threshold ∧
    6 * glvAiBalancedUpper129 ^ 3 < (2 ^ 87) ^ 3 ∧
    glvAiBalancedUpper81 < 2 ^ 87 := by decide

theorem glvAi_online_comparison :
    2 ^ 124 < glvAiOnlineHalfThreshold ∧
    glvAiOnlineHalfThreshold < glvBsgsQueryCount ∧
    glvBsgsQueryCount < 2 ^ 128 ∧
    glvBsgsQueryCount < GenericFloor.genericHalfThreshold := by decide

/-- **Complete Two-Sided Order-6 GLV-AI-GGM Vise on Bitcoin's `secp256k1`:**
Simultaneously establishes in the **identical** labeled `G₆`-equivariant AI-GGM model
(`GLVAIGenericAdversary`) on Bitcoin's exact curve `Secp256k1`:
1. **Exact Orbit-Compressed Preprocessing Floor:**
   `pNum * glvOrbitCount ≤ pDen * (12 * (S + 1) * (T + 1)^2 + 2 * (T + 1))`
   for every `S`-bit, `T`-query adversary winning with probability `≥ pNum / pDen`.
2. **Balanced `Pr ≥ 1/2` Floor (`> 2 ^ 82`):**
   `S ≤ T` and `Pr ≥ 1/2` imply `T ≥ glvAiBalancedThreshold > 2 ^ 82` (`6^(1/3) ≈ 1.817×` below
   plain `AIGenericFloor.aiBalancedThreshold > 2 ^ 83`).
3. **Matched-Probability `Pr ≥ 1/129` Balanced Vise (`2^80 < lower < upper < 2^87`):**
   * Lower bound: `S ≤ T` and `Pr ≥ 1/129` imply `T ≥ glvAiBalanced129Threshold > 2 ^ 80`.
   * Matching constructive upper bound: `∃ A` with balanced `S = T = glvAiBalancedUpper129`
     achieving `Pr ≥ 1/129`, within `37×` of the matched lower bound and beating plain
     `CircuitCeilings`'s `2 ^ 87` ceiling by more than the exact `6^(1/3)` GLV factor
     (`6 * glvAiBalancedUpper129 ^ 3 < (2 ^ 87) ^ 3`).
4. **Zero-Advice (`S = 0`) Online Vise (`2^124 < lower < upper < 2^128`):**
   `S = 0`, `Pr ≥ 1/2` requires `T ≥ glvAiOnlineHalfThreshold > 2 ^ 124`, while GLV-BSGS solves
   100% of instances with `S = 0` and `T = glvBsgsQueryCount < 2 ^ 128` (strictly below plain
   `GenericFloor.genericHalfThreshold`).
5. **Exact Order-6 Orbit Compression Identity:** `6 * glvOrbitCount = Secp256k1.n - 1`. -/
theorem secp256k1_glv_ai_ggm_vise (L : Type) [Fintype L] [DecidableEq L]
    (hcardL : Fintype.card L = glvOrbitCount) :
    (∀ S T pNum pDen (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T),
      pNum * (Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n) ≤
        pDen * glvAiTotalWinCount A →
      pNum * glvOrbitCount ≤ pDen * (12 * (S + 1) * (T + 1) ^ 2 + 2 * (T + 1))) ∧
    (∀ S T (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T),
      S ≤ T →
      Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
        2 * glvAiTotalWinCount A →
      glvAiBalancedThreshold ≤ T) ∧
    (∀ S T (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L S T),
      S ≤ T →
      Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
        129 * glvAiTotalWinCount A →
      glvAiBalanced129Threshold ≤ T) ∧
    (∃ A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L
        glvAiBalancedUpper129 glvAiBalancedUpper129,
      Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
        129 * glvAiTotalWinCount A) ∧
    (∀ T (A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L 0 T),
      Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n ≤
        2 * glvAiTotalWinCount A →
      glvAiOnlineHalfThreshold ≤ T) ∧
    (∃ A : GLVAIGenericAdversary Secp256k1.n (lam : ZMod Secp256k1.n) L 0 glvBsgsQueryCount,
      glvAiTotalWinCount A =
        Fintype.card (GLVEquiv Secp256k1.n (lam : ZMod Secp256k1.n) L) * Secp256k1.n) ∧
    (6 * glvOrbitCount = Secp256k1.n - 1 ∧
      2 ^ 82 < glvAiBalancedThreshold ∧
      2 ^ 80 < glvAiBalanced129Threshold ∧
      glvAiBalanced129Threshold < glvAiBalancedUpper129 ∧
      glvAiBalancedUpper129 ≤ 37 * glvAiBalanced129Threshold ∧
      6 * glvAiBalancedUpper129 ^ 3 < (2 ^ 87) ^ 3 ∧
      2 ^ 124 < glvAiOnlineHalfThreshold ∧
      glvBsgsQueryCount < 2 ^ 128 ∧
      glvBsgsQueryCount < GenericFloor.genericHalfThreshold) :=
  ⟨fun _ _ _ _ A h => secp256k1_glv_ai_ggm_orbit_tradeoff hcardL A h,
   fun _ _ A hST h => secp256k1_glv_ai_ggm_balanced_threshold hcardL hST A h,
   fun _ _ A hST h => secp256k1_glv_ai_ggm_balanced_129_threshold hcardL hST A h,
   secp256k1_glv_chain_merge_ceiling_129 L hcardL,
   fun _ A h => secp256k1_glv_ai_ggm_online_threshold hcardL A h,
   secp256k1_glv_bsgs_ceiling L hcardL,
   ⟨six_mul_glvOrbitCount,
    glvAiBalancedThreshold_gt_2pow82,
    glvAi_vise_129_comparison.1,
    glvAi_vise_129_comparison.2.1,
    glvAi_vise_129_comparison.2.2.1,
    glvAi_vise_129_comparison.2.2.2.1,
    glvAi_online_comparison.1,
    glvAi_online_comparison.2.2.1,
    glvAi_online_comparison.2.2.2⟩⟩

end RhoFloor.GLVAIGenericVise
