module

public import Mathlib
public import RhoFloor.FixedGenWeilTransferFloor

/-!
# Track 16 Frontier Formalization (`Track 11B` / `Track 6C`): Twisted Elliptic
Bombieri–Stepanov Character Sum (`Artin–Schreier on E`), Concrete `secp256k1` Wiring,
& Complete Resolution of the `n ∣ m` Lang-Cocycle Gap in Lean 4

This module formalizes in Lean 4 (zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Self-Contained Bombieri (1973) Engine, Genus-1 Elliptic Coordinate Ring,
   Galois-Twist Cancellation, & Step 3 Power-Sum Descent:**
   - `BombieriCurveRing.bombieri_stepanov_point_bound_any_genus`: arbitrary-genus Bombieri (1973)
     auxiliary-function upper bound `S.card ≤ Q² + (2g + 1) Q - 1` (`Q > g² + 3g + 1`).
   - `EllipticCoordRing.bombieri_twisted_elliptic_affine_le` and
     `EllipticCoordRing.bombieri_elliptic_affine_lower`: unconditional genus-1 Bombieri upper and
     quadratic-twist lower bounds on `E_aff(𝔽_{p^{2k}})` (`p ≥ 5`, `p^k ≥ 6`).
   - `galois_twist_upper_to_charSum_and_lower`, `norm_le_sqrt_of_power_sum_arithProg_bound`, and
     `bombieri_stepanov_langSheaf_master_assembly`.

2. **Section 2 (Front 1A) — Concrete `ArtinSchreierEllipticRing` (`y² = x³ + a x + b`,
   `t^p - t = ξ x + η y + c`) & Exact Genus `g = 2p - 1` `BombieriCurveRing` Instance:**
   - Concrete coordinate ring `R_c = AdjoinRoot (T^p - T - C (ξ X + η Y + c))` over
     `E₀ = EllipticCoordRing F 1 a b` (`p ≥ 5` prime, `η ≠ 0`, ANY constant `c ∈ F`).
   - Unique-residue ultrametric valuation `degInf`, proving `degInf (u * v) = degInf u + degInf v`,
     geometric irreducibility `IsDomain R_c`, `degInf_cancel`, exact Weierstrass gap set `asEllGaps p`
     of cardinality `g = 2p - 1` (both directions proved: `asEll_nonGaps_eq_sdiff`), largest gap
     `4p - 3 = 2g - 1` (`asEllGaps_max_eq`), Riemann–Roch lower bound `finrank F (L m) ≥ m + 1 - (2p - 1)`
     (`asEll_finrank_ge`), and exact eventual equality `finrank F (L m) = m + 1 - (2p - 1)` for all
     `m ≥ 4p - 3` (`asEll_finrank_eq_of_ge`).

3. **Section 3 (Front 1B) — Artin–Schreier Galois Norm, Formal `PowerSeries F` Bézout
   Zero-Counting, & Unconditional Bombieri Upper Bound `|C_c(𝔽_{p^{2k}})| ≤ p^{2k} + (4p - 1) p^k - 1`.**

4. **Section 4 (Front 1C) — All-`m` Additive Hilbert 90 (Including `p ∣ m`!), Complete
   Unconditional Discharge of Track 11 Fence 2 for `S_m(ξ, η)` (`‖S_{2k}(ξ, η)‖ ≤ (4p + 2) p^k`
   for ALL `k ≥ 3`), Reduction of Sharp `m = 1` `≤ 4 √p` Solely to Fence 1 (`L`-Polynomiality
   `D ≤ 4`), & Concrete Bitcoin `secp256k1` Wiring.**

5. **Section 5 (Front 2) — Elementary `2q < 2q + 1` Proof of `Frob_q - id` Surjectivity over
   `AlgebraicClosure K`, Complete Resolution of the `n ∣ m` Lang-Cocycle Gap (`lang_exact_sequence_all_m`
   for EVERY `m ≥ 1`), All-`m` Lang-Character Fourier Identity, & Concrete `secp256k1` Specialization.**

6. **Section 6 — `#print axioms` Audit.**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option linter.concreteInstances false

namespace RhoFloor.Frontier.Track16

open scoped BigOperators Polynomial
open Finset Polynomial
open RhoFloor.WeilCharSumEngine
open RhoFloor.FixedGenWeilTransferFloor
open RhoFloor.Secp256k1

/-! ## Section 1: Self-Contained Bombieri (1973) Engine, Genus-1 Elliptic Coordinate Ring,
    Galois-Twist Cancellation, & Step 3 Power-Sum Root Descent -/

section Section1BombieriCore

open scoped Classical

/-- Short Weierstrass curve `y² = x³ + a x + b` over any commutative ring `R`. -/
def shortWeierstrass {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Affine `x`-coordinate of a point on `W.toAffine.Point` (`0` at the point at infinity). -/
def affPointX {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} : W.Point → R
  | .zero => 0
  | .some x _ _ => x

/-- Affine `y`-coordinate of a point on `W.toAffine.Point` (`0` at the point at infinity). -/
def affPointY {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} : W.Point → R
  | .zero => 0
  | .some _ y _ => y

/-- Explicit equivalence between `W.Point` and `Option { xy : R × R // W.Nonsingular xy.1 xy.2 }`. -/
def affPointEquivOption {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R) :
    W.Point ≃ Option { xy : R × R // W.Nonsingular xy.1 xy.2 } where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun
    | none => .zero
    | some ⟨xy, h⟩ => .some xy.1 xy.2 h
  left_inv P := by cases P <;> rfl
  right_inv o := by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl

/-- Noncomputable `Fintype` instance on `W.Point` over any finite commutative ring `R`. -/
noncomputable scoped instance affPointFintype {R : Type*} [CommRing R] [Fintype R]
    (W : WeierstrassCurve.Affine R) : Fintype W.Point :=
  Fintype.ofEquiv (Option { xy : R × R // W.Nonsingular xy.1 xy.2 }) (affPointEquivOption W).symm

lemma shortWeierstrass_Δ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrass a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma shortWeierstrass_equation_iff {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrass a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + a * x + b ↔ _
  constructor <;> intro h <;> linear_combination h

lemma shortWeierstrass_negY {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrass a b).toAffine.negY x y = -y := by
  change -y - 0 * x - 0 = -y; ring

lemma shortWeierstrass_addX {R : Type*} [CommRing R] (a b x₁ x₂ ℓ : R) :
    (shortWeierstrass a b).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = ℓ ^ 2 - x₁ - x₂; ring

lemma shortWeierstrass_addY {R : Type*} [CommRing R] (a b x₁ x₂ y₁ ℓ : R) :
    (shortWeierstrass a b).toAffine.addY x₁ x₂ y₁ ℓ =
      -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    shortWeierstrass_negY, shortWeierstrass_addX]

/-- Helper: smoothness `Δ ≠ 0` implies `H(x) = x³ + ax + b` and `H'(x) = 3x² + a` never vanish
simultaneously. -/
lemma smooth_cubic_deriv_ne_zero {F : Type*} [Field F]
    {a b : F} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {x : F}
    (hx : x ^ 3 + a * x + b = 0) : 3 * x ^ 2 + a ≠ 0 := by
  intro hd
  have h4a27b : 4 * a ^ 3 + 27 * b ^ 2 = 0 := by
    have ha : a = -3 * x ^ 2 := by linear_combination hd
    have hb : b = 2 * x ^ 3 := by linear_combination hx - x * hd
    rw [ha, hb]; ring
  have hΔ0 : (shortWeierstrass a b).Δ = 0 := by rw [shortWeierstrass_Δ, h4a27b, mul_zero]
  exact hΔ hΔ0

lemma card_sq_eq_one_add_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (u : F) :
    ((Finset.univ.filter fun y : F => y ^ 2 = u).card : ℤ) = 1 + (quadraticChar F u : ℤ) := by
  by_cases hu : u = 0
  · subst hu
    have hset : (Finset.univ.filter fun y : F => y ^ 2 = 0) = {0} := by ext y; simp
    rw [hset, Finset.card_singleton, MulChar.map_zero]; simp
  · by_cases hsq : IsSquare u
    · rcases hsq with ⟨r, hr⟩
      have hr2 : r ^ 2 = u := by rw [sq, ← hr]
      have hr0 : r ≠ 0 := fun h0 => hu (by rw [← hr2, h0, zero_pow two_ne_zero])
      have hne : r ≠ -r := fun heq => by
        have : (2 : F) * r = 0 := by linear_combination heq
        rcases mul_eq_zero.mp this with h20 | hr0'
        · exact h2 h20
        · exact hr0 hr0'
      have hset : (Finset.univ.filter fun y : F => y ^ 2 = u) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hr2, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hne, (quadraticChar_one_iff_isSquare hu).mpr ⟨r, hr⟩]; norm_num
    · have hset : (Finset.univ.filter fun y : F => y ^ 2 = u) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hset, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num

lemma cubic_monic_deg3_not_isSquare {F : Type*} [Field F] (a b : F) :
    (X ^ 3 + C a * X + C b : F[X]).Monic ∧
    (X ^ 3 + C a * X + C b : F[X]).natDegree = 3 ∧
    ¬ IsSquare (X ^ 3 + C a * X + C b : F[X]) := by
  have hlow_deg : (C a * X + C b : F[X]).degree < ((X ^ 3 : F[X])).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · calc (C a * X : F[X]).degree ≤ (C a : F[X]).degree + X.degree := degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + (1 : ℕ) := add_le_add degree_C_le (by rw [degree_X]; exact le_rfl)
        _ = (1 : ℕ) := zero_add _
        _ < (3 : ℕ) := WithBot.coe_lt_coe.mpr (by decide)
    · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have hrew : (X ^ 3 + C a * X + C b : F[X]) = X ^ 3 + (C a * X + C b) := by ring
  have hmon : (X ^ 3 + C a * X + C b : F[X]).Monic := by
    rw [hrew]; exact (monic_X_pow 3).add_of_left hlow_deg
  have hdeg : (X ^ 3 + C a * X + C b : F[X]).natDegree = 3 := by
    rw [hrew]
    exact natDegree_eq_of_degree_eq_some
      (by rw [degree_add_eq_left_of_degree_lt hlow_deg, degree_X_pow])
  refine ⟨hmon, hdeg, ?_⟩
  rintro ⟨g, hg⟩
  have hg_ne : g ≠ 0 := fun h0 => hmon.ne_zero (by rw [hg, h0, mul_zero])
  have hd := congrArg natDegree hg
  rw [hdeg, natDegree_mul hg_ne hg_ne] at hd
  omega

/-- Minimal algebraic structure for Bombieri's (1973) elementary Stepanov upper bound on any
algebraic curve over a finite field `F`: an `F`-algebra integral domain `R` equipped with a
pole-order degree function `degInf : R → WithBot ℕ` having degree-1 residue field at `∞`. -/
structure BombieriCurveRing (F : Type*) [Field F]
    (R : Type*) [CommRing R] [IsDomain R] [Algebra F R] where
  degInf : R → WithBot ℕ
  degInf_zero : degInf 0 = ⊥
  degInf_eq_bot_iff : ∀ a, degInf a = ⊥ ↔ a = 0
  degInf_add_le : ∀ a b, degInf (a + b) ≤ max (degInf a) (degInf b)
  degInf_mul : ∀ a b, degInf (a * b) = degInf a + degInf b
  degInf_algebraMap : ∀ c : F, c ≠ 0 → degInf (algebraMap F R c) = 0
  degInf_cancel : ∀ a b : R, ∀ n : ℕ, degInf a = (n : ℕ) → degInf b = (n : ℕ) →
    ∃ c : F, degInf (a - c • b) < (n : ℕ)

namespace BombieriCurveRing

variable {F R : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]

lemma degInf_smul (B : BombieriCurveRing F R) {c : F} (hc : c ≠ 0) (a : R) :
    B.degInf (c • a) = B.degInf a := by
  rw [Algebra.smul_def, B.degInf_mul, B.degInf_algebraMap c hc, zero_add]

lemma degInf_smul_le (B : BombieriCurveRing F R) (c : F) (a : R) :
    B.degInf (c • a) ≤ B.degInf a := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, B.degInf_zero]; exact bot_le
  · rw [B.degInf_smul hc]

lemma degInf_neg (B : BombieriCurveRing F R) (a : R) : B.degInf (-a) = B.degInf a := by
  have h : -a = (-1 : F) • a := by simp
  rw [h, B.degInf_smul (by norm_num : (-1 : F) ≠ 0)]

lemma degInf_sub_le (B : BombieriCurveRing F R) (a b : R) :
    B.degInf (a - b) ≤ max (B.degInf a) (B.degInf b) := by
  rw [sub_eq_add_neg]; exact (B.degInf_add_le a (-b)).trans (by rw [B.degInf_neg])

lemma degInf_add_eq_left_of_lt (B : BombieriCurveRing F R) {a b : R}
    (h : B.degInf b < B.degInf a) : B.degInf (a + b) = B.degInf a := by
  apply le_antisymm
  · exact (B.degInf_add_le a b).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have hle := B.degInf_sub_le (a + b) b
    rw [add_sub_cancel_right] at hle
    exact (lt_of_le_of_lt hle (max_lt hlt h)).false

lemma degInf_pow_nat (B : BombieriCurveRing F R) {a : R} {d : ℕ}
    (ha : B.degInf a = (d : ℕ)) : ∀ m : ℕ, B.degInf (a ^ m) = ((m * d : ℕ) : WithBot ℕ)
  | 0 => by
    rw [pow_zero, zero_mul]
    have h1 : (1 : R) = algebraMap F R 1 := (map_one _).symm
    rw [h1, B.degInf_algebraMap 1 one_ne_zero]; rfl
  | m + 1 => by
    rw [pow_succ, B.degInf_mul, degInf_pow_nat B ha m, ha]; norm_cast; ring

lemma degInf_sum_le {ι : Type*} (B : BombieriCurveRing F R) (s : Finset ι) (f : ι → R)
    (M : WithBot ℕ) (h : ∀ i ∈ s, B.degInf (f i) ≤ M) :
    B.degInf (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => simp [B.degInf_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (B.degInf_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a t))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def space (B : BombieriCurveRing F R) (m : ℕ) : Submodule F R where
  carrier := {a : R | B.degInf a ≤ (m : ℕ)}
  add_mem' ha hb := (B.degInf_add_le _ _).trans (max_le ha hb)
  zero_mem' := by simp [B.degInf_zero]
  smul_mem' c _ ha := (B.degInf_smul_le c _).trans ha

noncomputable def natDegInf (B : BombieriCurveRing F R) (a : R) : ℕ :=
  (B.degInf a).unbotD 0

lemma degInf_eq_natDegInf (B : BombieriCurveRing F R) {a : R} (ha : a ≠ 0) :
    B.degInf a = (B.natDegInf a : ℕ) := by
  unfold natDegInf
  cases h : B.degInf a with
  | bot => exact absurd ((B.degInf_eq_bot_iff a).mp h) ha
  | coe n => rfl

lemma sum_ne_zero_of_unique_max_degInf {ι : Type*} (B : BombieriCurveRing F R) (s : Finset ι)
    (f : ι → R) {i₀ : ι} (hi₀ : i₀ ∈ s) (hfi₀ : f i₀ ≠ 0)
    (hmax : ∀ i ∈ s, i ≠ i₀ → B.degInf (f i) < B.degInf (f i₀)) :
    ∑ i ∈ s, f i ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  have hlt : B.degInf (∑ i ∈ s.erase i₀, f i) < B.degInf (f i₀) := by
    have hsub : ∀ t : Finset ι, (∀ i ∈ t, B.degInf (f i) < B.degInf (f i₀)) →
        B.degInf (∑ i ∈ t, f i) < B.degInf (f i₀) := by
      intro t ht
      induction t using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, B.degInf_zero, B.degInf_eq_natDegInf hfi₀]
        exact WithBot.bot_lt_coe _
      | insert a u hau ih =>
        rw [Finset.sum_insert hau]
        exact (B.degInf_add_le _ _).trans_lt
          (max_lt (ht a (Finset.mem_insert_self a u))
            (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)))
    exact hsub (s.erase i₀) fun i hi => hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have heq := B.degInf_add_eq_left_of_lt hlt
  intro h0
  rw [h0, B.degInf_zero] at heq
  exact hfi₀ ((B.degInf_eq_bot_iff _).mp heq.symm)

noncomputable def nonGaps (B : BombieriCurveRing F R) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (m + 1)).filter fun d => ∃ a : R, B.degInf a = (d : ℕ)

theorem exists_distinct_degInf_basis (B : BombieriCurveRing F R) (m : ℕ) :
    ∃ (u : (B.nonGaps m) → B.space m),
      (∀ d : B.nonGaps m, B.degInf (u d : R) = ((d : ℕ) : WithBot ℕ)) ∧
      LinearIndependent F u ∧
      Submodule.span F (Set.range u) = ⊤ := by
  classical
  have hex : ∀ d : B.nonGaps m, ∃ a : R, B.degInf a = ((d : ℕ) : WithBot ℕ) := fun d =>
    (Finset.mem_filter.mp d.2).2
  choose raw hraw using hex
  let u : (B.nonGaps m) → B.space m := fun d =>
    ⟨raw d, by
      change B.degInf (raw d) ≤ (m : ℕ)
      rw [hraw d]
      have hlt : d.val < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp d.2).1
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hlt)⟩
  have hu_deg : ∀ d : B.nonGaps m, B.degInf (u d : R) = ((d : ℕ) : WithBot ℕ) := hraw
  have hli : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    obtain ⟨d_nz, hd_nz⟩ := hnot
    let T : Finset (B.nonGaps m) := Finset.univ.filter fun d => c d ≠ 0
    have hT_ne : T.Nonempty := ⟨d_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_nz⟩⟩
    obtain ⟨d₀, hd₀_T, hd₀_max⟩ := Finset.exists_max_image T (fun d => (d : ℕ)) hT_ne
    have hsum0 : (∑ d ∈ T, c d • (u d : R)) = 0 := by
      have hval := congrArg (B.space m).subtype hc
      rw [map_sum, map_zero] at hval
      simp only [Submodule.coe_subtype, SetLike.val_smul] at hval
      rw [← hval]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd_not => ?_
      have hc0 : c d = 0 := by
        by_contra hne; exact hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hc0, zero_smul]
    have hd₀_ne : c d₀ • (u d₀ : R) ≠ 0 := by
      intro h0
      have hd := B.degInf_smul (Finset.mem_filter.mp hd₀_T).2 (u d₀ : R)
      rw [h0, B.degInf_zero, hu_deg d₀] at hd
      exact WithBot.bot_ne_coe hd
    exact B.sum_ne_zero_of_unique_max_degInf T (fun d => c d • (u d : R)) hd₀_T hd₀_ne
      (fun d hd hne => by
        rw [B.degInf_smul (Finset.mem_filter.mp hd).2, B.degInf_smul (Finset.mem_filter.mp hd₀_T).2,
          hu_deg d, hu_deg d₀]
        have hle := hd₀_max d hd
        have hval_ne : (d : ℕ) ≠ (d₀ : ℕ) := fun e => hne (Subtype.ext e)
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne)) hsum0
  have hspan : Submodule.span F (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    have hind : ∀ n : ℕ, ∀ x : B.space m, B.degInf (x : R) ≤ (n : ℕ) →
        x ∈ Submodule.span F (Set.range u) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hx
        by_cases hx0 : (x : R) = 0
        · rw [show x = 0 from Subtype.ext hx0]; exact Submodule.zero_mem _
        · have hdegx : B.degInf (x : R) = (B.natDegInf (x : R) : ℕ) := B.degInf_eq_natDegInf hx0
          set d := B.natDegInf (x : R)
          have hd_le_n : d ≤ n := by rw [hdegx] at hx; exact_mod_cast hx
          have hd_le_m : d ≤ m := by
            have hx2 : B.degInf (x : R) ≤ (m : ℕ) := x.2
            rw [hdegx] at hx2; exact_mod_cast hx2
          have hd_mem : d ∈ B.nonGaps m :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨(x : R), hdegx⟩⟩
          let d_sub : B.nonGaps m := ⟨d, hd_mem⟩
          obtain ⟨c, hc_lt⟩ := B.degInf_cancel (x : R) (u d_sub : R) d hdegx (hu_deg d_sub)
          let y : B.space m := x - c • u d_sub
          have hy_lt : B.degInf (y : R) < (d : ℕ) := hc_lt
          have hy_mem : y ∈ Submodule.span F (Set.range u) := by
            by_cases hy0 : (y : R) = 0
            · rw [show y = 0 from Subtype.ext hy0]; exact Submodule.zero_mem _
            · have hdegy : B.degInf (y : R) = (B.natDegInf (y : R) : ℕ) := B.degInf_eq_natDegInf hy0
              have hlt_nat : B.natDegInf (y : R) < d := by rw [hdegy] at hy_lt; exact_mod_cast hy_lt
              exact ih (B.natDegInf (y : R)) (by omega) y (by rw [hdegy])
          have hx_eq : x = y + c • u d_sub := by dsimp only [y]; abel
          rw [hx_eq]
          exact Submodule.add_mem _ hy_mem
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨d_sub, rfl⟩))
    intro x _; exact hind m x x.2
  exact ⟨u, hu_deg, hli, hspan⟩

lemma space_finite_and_finrank (B : BombieriCurveRing F R) (m : ℕ) :
    Module.Finite F (B.space m) ∧
    Module.finrank F (B.space m) = (B.nonGaps m).card ∧
    Module.finrank F (B.space m) ≤ m + 1 := by
  obtain ⟨u, _, hli, hspan⟩ := B.exists_distinct_degInf_basis m
  let b : Module.Basis (B.nonGaps m) F (B.space m) := Module.Basis.mk hli (by rw [hspan])
  have hfin : Module.Finite F (B.space m) := Module.Finite.of_basis b
  have hrank : Module.finrank F (B.space m) = (B.nonGaps m).card := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
  have hle : (B.nonGaps m).card ≤ m + 1 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range (m + 1))
  exact ⟨hfin, hrank, hrank ▸ hle⟩

theorem bombieri_frob_linIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : BombieriCurveRing F R) {Q : ℕ}
    (u : ι → R) (d : ι → ℕ) (hu : ∀ i, B.degInf (u i) = (d i : ℕ))
    (hd_inj : Function.Injective d) (hd_lt : ∀ i, d i < Q)
    (g : ι → R) (hsum : ∑ i : ι, u i * (g i) ^ Q = 0) :
    ∀ i : ι, g i = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i_nz, hi_nz⟩ := hnot
  let T : Finset ι := Finset.univ.filter fun i => g i ≠ 0
  have hT_ne : T.Nonempty := ⟨i_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_nz⟩⟩
  let wdeg : ι → ℕ := fun i => d i + Q * B.natDegInf (g i)
  have hterm_deg : ∀ i ∈ T, B.degInf (u i * (g i) ^ Q) = (wdeg i : ℕ) := fun i hi => by
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [B.degInf_mul, hu i, B.degInf_pow_nat (B.degInf_eq_natDegInf hgi) Q]; norm_cast
  have hwdeg_inj : Set.InjOn wdeg (T : Set ι) := by
    intro i _ j _ hij
    dsimp only [wdeg] at hij
    have hmod := congrArg (· % Q) hij
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hd_lt i), Nat.mod_eq_of_lt (hd_lt j)] at hmod
    exact hd_inj hmod
  obtain ⟨i₀, hi₀_T, hi₀_max⟩ := Finset.exists_max_image T wdeg hT_ne
  have hsumT : ∑ i ∈ T, u i * (g i) ^ Q = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not => ?_
    have hgi0 : g i = 0 := by
      by_contra hne; exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hQ_pos : Q ≠ 0 := by have := hd_lt i; omega
    rw [hgi0, zero_pow hQ_pos, mul_zero]
  have hti₀_ne : u i₀ * (g i₀) ^ Q ≠ 0 := by
    intro h0
    have h := hterm_deg i₀ hi₀_T
    rw [h0, B.degInf_zero] at h
    exact WithBot.bot_ne_coe h
  exact B.sum_ne_zero_of_unique_max_degInf T (fun i => u i * (g i) ^ Q) hi₀_T hti₀_ne
    (fun i hi hne => by
      rw [hterm_deg i hi, hterm_deg i₀ hi₀_T]
      have hle := hi₀_max i hi
      have hval_ne : wdeg i ≠ wdeg i₀ := fun e => hne (hwdeg_inj hi hi₀_T e)
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne)) hsumT

theorem bombieri_stepanov_point_bound_any_genus
    {p k g : ℕ} [hp : Fact p.Prime] [Fintype F] [CharP F p]
    (_hk : 1 ≤ k) (hcard : Fintype.card F = (p ^ k) ^ 2)
    (B : BombieriCurveRing F R)
    (hQ_big : g ^ 2 + 3 * g + 1 < p ^ k)
    (hRR1 : p ^ k - g ≤ Module.finrank F (B.space (p ^ k - 1)))
    (hRR2 : p ^ k + g + 1 ≤ Module.finrank F (B.space (p ^ k + 2 * g)))
    (S : Finset (R →ₐ[F] F))
    (hbezout : ∀ W : R, W ≠ 0 → ∀ d : ℕ, B.degInf W ≤ (d : ℕ) →
      (S.filter fun P => P W = 0).card ≤ d) :
    (∃ W : R, W ≠ 0 ∧
      B.degInf W ≤ (((p ^ k) ^ 2 + (2 * g + 1) * (p ^ k) - 1 : ℕ) : WithBot ℕ) ∧
      ∀ P ∈ S, P W = 0) ∧
    S.card ≤ (p ^ k) ^ 2 + (2 * g + 1) * (p ^ k) - 1 := by
  classical
  set Q := p ^ k
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow k p hp.out.pos
  set D := Q - 1
  set L := Q + 2 * g
  set M := Q * D + L
  have hM_eq : M = Q ^ 2 + 2 * g := by
    dsimp only [M, D, L]
    have h1 : Q * (Q - 1) + Q = Q * Q := by
      calc Q * (Q - 1) + Q = Q * (Q - 1) + Q * 1 := by ring
        _ = Q * (Q - 1 + 1) := (mul_add Q (Q - 1) 1).symm
        _ = Q * Q := by rw [Nat.sub_add_cancel hQ_pos]
    rw [sq]; omega
  obtain ⟨u, hu_deg, hu_li, hu_span⟩ := B.exists_distinct_degInf_basis D
  obtain ⟨v, hv_deg, hv_li, hv_span⟩ := B.exists_distinct_degInf_basis L
  have hfinD := B.space_finite_and_finrank D
  have hfinL := B.space_finite_and_finrank L
  have hfinM := B.space_finite_and_finrank M
  have : Module.Finite F (B.space M) := hfinM.1
  have hmemM : ∀ (i : B.nonGaps D) (j : B.nonGaps L),
      (u i : R) ^ Q * (v j : R) ∈ B.space M := fun i j => by
    change B.degInf ((u i : R) ^ Q * (v j : R)) ≤ (M : ℕ)
    rw [B.degInf_mul, B.degInf_pow_nat (hu_deg i) Q, hv_deg j]
    have hi_le : (i : ℕ) ≤ D := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega
    have hj_le : (j : ℕ) ≤ L := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp j.2).1; omega
    norm_cast
    exact Nat.add_le_add (Nat.mul_le_mul_left Q hi_le) hj_le
  let Φ : (B.nonGaps D × B.nonGaps L → F) →ₗ[F] B.space M :=
    { toFun := fun a =>
        ∑ ij : B.nonGaps D × B.nonGaps L,
          a ij • ⟨(u ij.1 : R) ^ Q * (v ij.2 : R), hmemM ij.1 ij.2⟩
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hrank_lt : Module.finrank F (B.space M) <
      Module.finrank F (B.nonGaps D × B.nonGaps L → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe, Module.finrank_self, smul_eq_mul, mul_one]
    have hD_ge : Q - g ≤ (B.nonGaps D).card := hfinD.2.1 ▸ hRR1
    have hL_ge : Q + g + 1 ≤ (B.nonGaps L).card := hfinL.2.1 ▸ hRR2
    have hM_le : Module.finrank F (B.space M) ≤ Q ^ 2 + 2 * g + 1 := hM_eq ▸ hfinM.2.2
    have hprod_gt : Q ^ 2 + 2 * g + 1 < (Q - g) * (Q + g + 1) := by
      have hg_le : g ≤ Q := by nlinarith
      zify [hg_le]; nlinarith
    have hmono : (Q - g) * (Q + g + 1) ≤ (B.nonGaps D).card * (B.nonGaps L).card :=
      Nat.mul_le_mul hD_ge hL_ge
    omega
  have hker_nontriv : ∃ a : B.nonGaps D × B.nonGaps L → F, a ≠ 0 ∧ Φ a = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective Φ := (LinearMap.ker_eq_bot).mp (by
      rw [Submodule.eq_bot_iff]; intro a ha; by_contra ha0; exact h a ha0 ha)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨a, ha_ne0, hΦa⟩ := hker_nontriv
  have ha_sum0 : ∑ i : B.nonGaps D, ∑ j : B.nonGaps L,
      algebraMap F R (a (i, j)) * (u i : R) ^ Q * (v j : R) = 0 := by
    have hval := congrArg (B.space M).subtype hΦa
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zero, Submodule.coe_subtype,
      SetLike.val_smul, Fintype.sum_prod_type] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]; ring
  let gfn : B.nonGaps D → R := fun i => ∑ j : B.nonGaps L, (a (i, j)) • (v j : R)
  let W : R := ∑ i : B.nonGaps D, (u i : R) * (gfn i) ^ Q
  have hW_ne0 : W ≠ 0 := by
    intro hW0
    have hg0 : ∀ i : B.nonGaps D, gfn i = 0 :=
      B.bombieri_frob_linIndep (fun i => (u i : R)) (fun i => (i : ℕ)) hu_deg
        (fun i₁ i₂ h => Subtype.ext h)
        (fun i => by have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega)
        gfn hW0
    apply ha_ne0; ext ⟨i, j⟩
    have hlin : ∑ j' : B.nonGaps L, a (i, j') • v j' = 0 := by
      apply Subtype.ext
      change (B.space L).subtype (∑ j' : B.nonGaps L, a (i, j') • v j') = 0
      rw [map_sum]; simpa only [Submodule.coe_subtype, SetLike.val_smul] using hg0 i
    exact Fintype.linearIndependent_iff.mp hv_li (fun j' => a (i, j')) hlin j
  have hbound_eq : D + Q * L = Q ^ 2 + (2 * g + 1) * Q - 1 := by
    dsimp only [D, L]
    have h1 : Q * (Q + 2 * g) = Q ^ 2 + 2 * g * Q := by ring
    have h2 : (2 * g + 1) * Q = 2 * g * Q + Q := by ring
    omega
  have hW_deg : B.degInf W ≤ ((Q ^ 2 + (2 * g + 1) * Q - 1 : ℕ) : WithBot ℕ) := by
    rw [← hbound_eq]
    refine B.degInf_sum_le Finset.univ _ _ fun i _ => ?_
    by_cases hgi0 : gfn i = 0
    · rw [hgi0, zero_pow (by omega : Q ≠ 0), mul_zero, B.degInf_zero]; exact bot_le
    · have hgi_le : B.degInf (gfn i) ≤ (L : ℕ) :=
        B.degInf_sum_le Finset.univ _ _ fun j _ => (B.degInf_smul_le _ _).trans (v j).2
      have hgi_nat : B.natDegInf (gfn i) ≤ L := by
        rw [B.degInf_eq_natDegInf hgi0] at hgi_le; exact_mod_cast hgi_le
      rw [B.degInf_mul, hu_deg i, B.degInf_pow_nat (B.degInf_eq_natDegInf hgi0) Q]
      have hi_le : (i : ℕ) ≤ D := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega
      norm_cast
      exact Nat.add_le_add hi_le (Nat.mul_le_mul_left Q hgi_nat)
  have hsum_pow_Q : ∀ (s : Finset (B.nonGaps D)) (f : B.nonGaps D → F),
      (∑ x ∈ s, f x) ^ Q = ∑ x ∈ s, (f x) ^ Q := fun s f => by
    induction s using Finset.induction with
    | empty => simp [zero_pow (by omega : Q ≠ 0)]
    | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_pow_char_pow, ih]
  have hpow_Q2 : ∀ x : F, (x ^ Q) ^ Q = x := fun x => by
    rw [← pow_mul, ← sq, ← hcard, FiniteField.pow_card]
  have hW_vanish : ∀ P ∈ S, P W = 0 := by
    intro P _
    have hPQ : (P W) ^ Q = 0 := by
      have hPW : P W = ∑ i : B.nonGaps D, P (u i : R) * (∑ j : B.nonGaps L, a (i, j) * P (v j : R)) ^ Q := by
        dsimp only [W, gfn]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, map_sum]; congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      rw [hPW, hsum_pow_Q]
      have hstep :
          ∑ i : B.nonGaps D, (P (u i : R) * (∑ j : B.nonGaps L, a (i, j) * P (v j : R)) ^ Q) ^ Q =
          ∑ i : B.nonGaps D, ∑ j : B.nonGaps L, a (i, j) * (P (u i : R)) ^ Q * P (v j : R) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, hpow_Q2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hstep]
      have hmap0 := congrArg P ha_sum0
      rw [map_zero, map_sum] at hmap0
      rw [← hmap0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_pow, AlgHom.commutes]; rfl
    exact eq_zero_of_pow_eq_zero hPQ
  have hfilt_eq : (S.filter fun P => P W = 0) = S := Finset.filter_true_of_mem hW_vanish
  have hcard_le := hbezout W hW_ne0 (Q ^ 2 + (2 * g + 1) * Q - 1) hW_deg
  rw [hfilt_eq] at hcard_le
  exact ⟨⟨W, hW_ne0, hW_deg, hW_vanish⟩, hcard_le⟩

end BombieriCurveRing

/-! ### 1B. Concrete Genus-1 `EllipticCoordRing` (`y² = c_lead (x³ + a x + b)`) -/

@[ext]
structure EllipticCoordRing (F : Type*) [Field F] (c_lead a b : F) where
  fst : F[X]
  snd : F[X]

namespace EllipticCoordRing

variable {F : Type*} [Field F] {c_lead a b : F}

noncomputable def H (c_lead a b : F) : F[X] :=
  C c_lead * (X ^ 3 + C a * X + C b)

lemma H_natDegree (hc : c_lead ≠ 0) : (H c_lead a b).natDegree = 3 := by
  obtain ⟨_, hdeg, _⟩ := cubic_monic_deg3_not_isSquare a b
  unfold H; rw [natDegree_C_mul hc, hdeg]

lemma H_ne_zero (hc : c_lead ≠ 0) : H c_lead a b ≠ 0 := by
  obtain ⟨hmon, _, _⟩ := cubic_monic_deg3_not_isSquare a b
  unfold H; exact mul_ne_zero (C_ne_zero.mpr hc) hmon.ne_zero

noncomputable instance : Zero (EllipticCoordRing F c_lead a b) := ⟨⟨0, 0⟩⟩
noncomputable instance : One (EllipticCoordRing F c_lead a b) := ⟨⟨1, 0⟩⟩
noncomputable instance : Add (EllipticCoordRing F c_lead a b) :=
  ⟨fun u v => ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
noncomputable instance : Neg (EllipticCoordRing F c_lead a b) :=
  ⟨fun u => ⟨-u.fst, -u.snd⟩⟩
noncomputable instance : Sub (EllipticCoordRing F c_lead a b) :=
  ⟨fun u v => ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
noncomputable instance : Mul (EllipticCoordRing F c_lead a b) :=
  ⟨fun u v => ⟨u.fst * v.fst + H c_lead a b * u.snd * v.snd, u.fst * v.snd + u.snd * v.fst⟩⟩
noncomputable instance : SMul F (EllipticCoordRing F c_lead a b) :=
  ⟨fun r u => ⟨C r * u.fst, C r * u.snd⟩⟩

noncomputable instance : CommRing (EllipticCoordRing F c_lead a b) where
  add_assoc u v w := by
    apply EllipticCoordRing.ext
    · change u.fst + v.fst + w.fst = u.fst + (v.fst + w.fst); ring
    · change u.snd + v.snd + w.snd = u.snd + (v.snd + w.snd); ring
  zero_add u := by
    apply EllipticCoordRing.ext
    · change 0 + u.fst = u.fst; ring
    · change 0 + u.snd = u.snd; ring
  add_zero u := by
    apply EllipticCoordRing.ext
    · change u.fst + 0 = u.fst; ring
    · change u.snd + 0 = u.snd; ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by
    apply EllipticCoordRing.ext
    · change -u.fst + u.fst = 0; ring
    · change -u.snd + u.snd = 0; ring
  add_comm u v := by
    apply EllipticCoordRing.ext
    · change u.fst + v.fst = v.fst + u.fst; ring
    · change u.snd + v.snd = v.snd + u.snd; ring
  sub_eq_add_neg u v := by
    apply EllipticCoordRing.ext
    · change u.fst - v.fst = u.fst + -v.fst; ring
    · change u.snd - v.snd = u.snd + -v.snd; ring
  mul_assoc u v w := by
    apply EllipticCoordRing.ext
    · change (u.fst * v.fst + H c_lead a b * u.snd * v.snd) * w.fst +
        H c_lead a b * (u.fst * v.snd + u.snd * v.fst) * w.snd =
        u.fst * (v.fst * w.fst + H c_lead a b * v.snd * w.snd) +
        H c_lead a b * u.snd * (v.fst * w.snd + v.snd * w.fst); ring
    · change (u.fst * v.fst + H c_lead a b * u.snd * v.snd) * w.snd +
        (u.fst * v.snd + u.snd * v.fst) * w.fst =
        u.fst * (v.fst * w.snd + v.snd * w.fst) +
        u.snd * (v.fst * w.fst + H c_lead a b * v.snd * w.snd); ring
  one_mul u := by
    apply EllipticCoordRing.ext
    · change 1 * u.fst + H c_lead a b * 0 * u.snd = u.fst; ring
    · change 1 * u.snd + 0 * u.fst = u.snd; ring
  mul_one u := by
    apply EllipticCoordRing.ext
    · change u.fst * 1 + H c_lead a b * u.snd * 0 = u.fst; ring
    · change u.fst * 0 + u.snd * 1 = u.snd; ring
  left_distrib u v w := by
    apply EllipticCoordRing.ext
    · change u.fst * (v.fst + w.fst) + H c_lead a b * u.snd * (v.snd + w.snd) =
        (u.fst * v.fst + H c_lead a b * u.snd * v.snd) +
        (u.fst * w.fst + H c_lead a b * u.snd * w.snd); ring
    · change u.fst * (v.snd + w.snd) + u.snd * (v.fst + w.fst) =
        (u.fst * v.snd + u.snd * v.fst) + (u.fst * w.snd + u.snd * w.fst); ring
  right_distrib u v w := by
    apply EllipticCoordRing.ext
    · change (u.fst + v.fst) * w.fst + H c_lead a b * (u.snd + v.snd) * w.snd =
        (u.fst * w.fst + H c_lead a b * u.snd * w.snd) +
        (v.fst * w.fst + H c_lead a b * v.snd * w.snd); ring
    · change (u.fst + v.fst) * w.snd + (u.snd + v.snd) * w.fst =
        (u.fst * w.snd + u.snd * w.fst) + (v.fst * w.snd + v.snd * w.fst); ring
  zero_mul u := by
    apply EllipticCoordRing.ext
    · change 0 * u.fst + H c_lead a b * 0 * u.snd = 0; ring
    · change 0 * u.snd + 0 * u.fst = 0; ring
  mul_zero u := by
    apply EllipticCoordRing.ext
    · change u.fst * 0 + H c_lead a b * u.snd * 0 = 0; ring
    · change u.fst * 0 + u.snd * 0 = 0; ring
  mul_comm u v := by
    apply EllipticCoordRing.ext
    · change u.fst * v.fst + H c_lead a b * u.snd * v.snd =
        v.fst * u.fst + H c_lead a b * v.snd * u.snd; ring
    · change u.fst * v.snd + u.snd * v.fst = v.fst * u.snd + v.snd * u.fst; ring

noncomputable instance : Algebra F (EllipticCoordRing F c_lead a b) where
  algebraMap :=
    { toFun := fun r => ⟨C r, 0⟩
      map_one' := by apply EllipticCoordRing.ext <;> [change C (1 : F) = 1; change (0 : F[X]) = 0] <;> simp
      map_mul' := fun r s => by
        apply EllipticCoordRing.ext
        · change C (r * s) = C r * C s + H c_lead a b * 0 * 0; simp
        · change (0 : F[X]) = C r * 0 + 0 * C s; ring
      map_zero' := by apply EllipticCoordRing.ext <;> [change C (0 : F) = 0; change (0 : F[X]) = 0] <;> simp
      map_add' := fun r s => by
        apply EllipticCoordRing.ext
        · change C (r + s) = C r + C s; simp
        · change (0 : F[X]) = 0 + 0; ring }
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := fun r u => by
    apply EllipticCoordRing.ext
    · change C r * u.fst = C r * u.fst + H c_lead a b * 0 * u.snd; ring
    · change C r * u.snd = C r * u.snd + 0 * u.fst; ring

noncomputable def normPoly (u : EllipticCoordRing F c_lead a b) : F[X] :=
  u.fst ^ 2 - H c_lead a b * u.snd ^ 2

lemma normPoly_zero : normPoly (0 : EllipticCoordRing F c_lead a b) = 0 := by
  unfold normPoly; change (0 : F[X]) ^ 2 - H c_lead a b * 0 ^ 2 = 0; ring

lemma normPoly_mul (u v : EllipticCoordRing F c_lead a b) :
    normPoly (u * v) = normPoly u * normPoly v := by
  unfold normPoly
  change (u.fst * v.fst + H c_lead a b * u.snd * v.snd) ^ 2 -
      H c_lead a b * (u.fst * v.snd + u.snd * v.fst) ^ 2 =
    (u.fst ^ 2 - H c_lead a b * u.snd ^ 2) * (v.fst ^ 2 - H c_lead a b * v.snd ^ 2)
  ring

lemma normPoly_algebraMap (r : F) :
    normPoly (algebraMap F (EllipticCoordRing F c_lead a b) r) = C (r ^ 2) := by
  unfold normPoly; change (C r : F[X]) ^ 2 - H c_lead a b * 0 ^ 2 = C (r ^ 2); simp

lemma normPoly_degree_eq_max (hc : c_lead ≠ 0) (u : EllipticCoordRing F c_lead a b) :
    (normPoly u).degree =
      max (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) := by
  unfold normPoly
  have hH_ne : H c_lead a b ≠ 0 := H_ne_zero hc
  have hH_deg : (H c_lead a b).natDegree = 3 := H_natDegree hc
  by_cases hf : u.fst = 0
  · by_cases hg : u.snd = 0
    · simp [hf, hg]
    · simp only [hf, hg, ↓reduceIte, zero_pow two_ne_zero, zero_sub, degree_neg, bot_le, max_eq_right]
      have hne : H c_lead a b * u.snd ^ 2 ≠ 0 := mul_ne_zero hH_ne (pow_ne_zero 2 hg)
      rw [degree_eq_natDegree hne, natDegree_mul hH_ne (pow_ne_zero 2 hg), hH_deg, natDegree_pow]
      congr 1; omega
  · by_cases hg : u.snd = 0
    · simp only [hf, hg, ↓reduceIte, zero_pow two_ne_zero, mul_zero, sub_zero, bot_le, max_eq_left]
      rw [degree_eq_natDegree (pow_ne_zero 2 hf), natDegree_pow]
    · simp only [hf, hg, ↓reduceIte]
      have hd1 : (u.fst ^ 2).degree = ((2 * u.fst.natDegree : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (pow_ne_zero 2 hf), natDegree_pow]
      have hd2 : (H c_lead a b * u.snd ^ 2).degree = ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero hH_ne (pow_ne_zero 2 hg)),
          natDegree_mul hH_ne (pow_ne_zero 2 hg), hH_deg, natDegree_pow]; congr 1; omega
      rcases lt_or_gt_of_ne (by omega : 2 * u.fst.natDegree ≠ 2 * u.snd.natDegree + 3) with hlt | hgt
      · have hlt_d : (u.fst ^ 2).degree < (-(H c_lead a b * u.snd ^ 2)).degree := by
          rw [degree_neg, hd1, hd2]; exact WithBot.coe_lt_coe.mpr hlt
        rw [sub_eq_add_neg, degree_add_eq_right_of_degree_lt hlt_d, degree_neg, hd2]
        exact (max_eq_right (WithBot.coe_le_coe.mpr hlt.le)).symm
      · have hlt_d : (-(H c_lead a b * u.snd ^ 2)).degree < (u.fst ^ 2).degree := by
          rw [degree_neg, hd1, hd2]; exact WithBot.coe_lt_coe.mpr hgt
        rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt hlt_d, hd1]
        exact (max_eq_left (WithBot.coe_le_coe.mpr hgt.le)).symm

lemma normPoly_eq_zero_iff (hc : c_lead ≠ 0) (u : EllipticCoordRing F c_lead a b) :
    normPoly u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    have hd := normPoly_degree_eq_max hc u
    rw [h0, degree_zero] at hd
    have h1 : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) = ⊥ :=
      le_antisymm ((le_max_left _ _).trans hd.symm.le) bot_le
    have h2 : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) = ⊥ :=
      le_antisymm ((le_max_right _ _).trans hd.symm.le) bot_le
    have hf : u.fst = 0 := by
      by_contra hne; rw [ite_eq_right (fun h => absurd h hne)] at h1; exact WithBot.coe_ne_bot h1
    have hg : u.snd = 0 := by
      by_contra hne; rw [ite_eq_right (fun h => absurd h hne)] at h2; exact WithBot.coe_ne_bot h2
    exact EllipticCoordRing.ext hf hg
  · rintro rfl; exact normPoly_zero

lemma isDomain_of_ne_zero (hc : c_lead ≠ 0) : IsDomain (EllipticCoordRing F c_lead a b) := by
  have : Nontrivial (EllipticCoordRing F c_lead a b) :=
    ⟨⟨1, 0, fun h => one_ne_zero (congrArg EllipticCoordRing.fst h)⟩⟩
  have : NoZeroDivisors (EllipticCoordRing F c_lead a b) := ⟨fun {u v} huv => by
    have hN : normPoly u * normPoly v = 0 := by rw [← normPoly_mul, huv, normPoly_zero]
    rcases mul_eq_zero.mp hN with hu | hv
    · exact Or.inl ((normPoly_eq_zero_iff hc u).mp hu)
    · exact Or.inr ((normPoly_eq_zero_iff hc v).mp hv)⟩
  exact NoZeroDivisors.to_isDomain _

noncomputable def toBombieriCurveRing (hc : c_lead ≠ 0) :
    letI : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
    BombieriCurveRing F (EllipticCoordRing F c_lead a b) := by
  letI : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
  refine
    { degInf := fun u => (normPoly u).degree
      degInf_zero := by rw [normPoly_zero, degree_zero]
      degInf_eq_bot_iff := fun u => by rw [degree_eq_bot, normPoly_eq_zero_iff hc]
      degInf_add_le := ?_
      degInf_mul := fun u v => by rw [normPoly_mul, degree_mul]
      degInf_algebraMap := fun r hr => by rw [normPoly_algebraMap, degree_C (pow_ne_zero 2 hr)]
      degInf_cancel := ?_ }
  · intro u v
    rw [normPoly_degree_eq_max hc (u + v), normPoly_degree_eq_max hc u, normPoly_degree_eq_max hc v]
    have hfst : (if (u + v).fst = 0 then ⊥ else ((2 * (u + v).fst.natDegree : ℕ) : WithBot ℕ)) ≤
        max (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
            (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ)) := by
      change (if u.fst + v.fst = 0 then ⊥ else ((2 * (u.fst + v.fst).natDegree : ℕ) : WithBot ℕ)) ≤ _
      by_cases huv : u.fst + v.fst = 0
      · rw [ite_eq_left huv]; exact bot_le
      · rw [ite_eq_right (fun h => absurd h huv)]
        by_cases hu : u.fst = 0
        · have hv : v.fst ≠ 0 := fun h => huv (by rw [hu, h, add_zero])
          rw [ite_eq_left hu, ite_eq_right (fun h => absurd h hv), max_eq_right bot_le, hu, zero_add]
        · by_cases hv : v.fst = 0
          · rw [ite_eq_right (fun h => absurd h hu), ite_eq_left hv, max_eq_left bot_le, hv, add_zero]
          · rw [ite_eq_right (fun h => absurd h hu), ite_eq_right (fun h => absurd h hv)]
            rcases le_max_iff.mp (natDegree_add_le u.fst v.fst) with h1 | h2
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.fst + v.fst).natDegree ≤ 2 * u.fst.natDegree)) (le_max_left _ _)
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.fst + v.fst).natDegree ≤ 2 * v.fst.natDegree)) (le_max_right _ _)
    have hsnd : (if (u + v).snd = 0 then ⊥ else ((2 * (u + v).snd.natDegree + 3 : ℕ) : WithBot ℕ)) ≤
        max (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) := by
      change (if u.snd + v.snd = 0 then ⊥ else ((2 * (u.snd + v.snd).natDegree + 3 : ℕ) : WithBot ℕ)) ≤ _
      by_cases huv : u.snd + v.snd = 0
      · rw [ite_eq_left huv]; exact bot_le
      · rw [ite_eq_right (fun h => absurd h huv)]
        by_cases hu : u.snd = 0
        · have hv : v.snd ≠ 0 := fun h => huv (by rw [hu, h, add_zero])
          rw [ite_eq_left hu, ite_eq_right (fun h => absurd h hv), max_eq_right bot_le, hu, zero_add]
        · by_cases hv : v.snd = 0
          · rw [ite_eq_right (fun h => absurd h hu), ite_eq_left hv, max_eq_left bot_le, hv, add_zero]
          · rw [ite_eq_right (fun h => absurd h hu), ite_eq_right (fun h => absurd h hv)]
            rcases le_max_iff.mp (natDegree_add_le u.snd v.snd) with h1 | h2
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.snd + v.snd).natDegree + 3 ≤ 2 * u.snd.natDegree + 3)) (le_max_left _ _)
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.snd + v.snd).natDegree + 3 ≤ 2 * v.snd.natDegree + 3)) (le_max_right _ _)
    exact max_le
      (hfst.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))))
      (hsnd.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))))
  · intro u v n hu hv
    rw [normPoly_degree_eq_max hc u] at hu
    rw [normPoly_degree_eq_max hc v] at hv
    by_cases hev : n % 2 = 0
    · have hu_snd_lt : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hg : u.snd = 0
        · rw [ite_eq_left hg]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hg)]
          have hle : ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_right (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
              (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hu, ite_eq_right (fun h' => absurd h' hg)] at h1; exact h1
          have hnat : 2 * u.snd.natDegree + 3 ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * u.snd.natDegree + 3 < n)
      have hv_snd_lt : (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hg : v.snd = 0
        · rw [ite_eq_left hg]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hg)]
          have hle : ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_right (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
              (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hv, ite_eq_right (fun h' => absurd h' hg)] at h1; exact h1
          have hnat : 2 * v.snd.natDegree + 3 ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * v.snd.natDegree + 3 < n)
      have hu_fst : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) = (n : ℕ) := by
        rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
            (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
        · rwa [h1] at hu
        · exfalso; rw [h2] at hu; exact (ne_of_lt hu_snd_lt) hu
      have hv_fst : (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ)) = (n : ℕ) := by
        rcases max_choice (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
            (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
        · rwa [h1] at hv
        · exfalso; rw [h2] at hv; exact (ne_of_lt hv_snd_lt) hv
      have huf_ne : u.fst ≠ 0 := fun h => by rw [ite_eq_left h] at hu_fst; exact WithBot.bot_ne_coe hu_fst
      have hvf_ne : v.fst ≠ 0 := fun h => by rw [ite_eq_left h] at hv_fst; exact WithBot.bot_ne_coe hv_fst
      rw [ite_eq_right (fun h => absurd h huf_ne)] at hu_fst
      rw [ite_eq_right (fun h => absurd h hvf_ne)] at hv_fst
      have hdu : 2 * u.fst.natDegree = n := by exact_mod_cast hu_fst
      have hdv : 2 * v.fst.natDegree = n := by exact_mod_cast hv_fst
      have hdeq : u.fst.natDegree = v.fst.natDegree := by omega
      let c : F := u.fst.leadingCoeff / v.fst.leadingCoeff
      refine ⟨c, ?_⟩
      rw [normPoly_degree_eq_max hc (u - c • v)]
      refine max_lt ?_ ?_
      · change (if u.fst - C c * v.fst = 0 then ⊥ else ((2 * (u.fst - C c * v.fst).natDegree : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.fst - C c * v.fst = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          have hlt_deg : (u.fst - C c * v.fst).natDegree < u.fst.natDegree := by
            have hle_deg : (u.fst - C c * v.fst).natDegree ≤ u.fst.natDegree :=
              (natDegree_sub_le u.fst (C c * v.fst)).trans
                (max_le le_rfl ((natDegree_C_mul_le c v.fst).trans hdeq.symm.le))
            refine lt_of_le_of_ne hle_deg fun heq => ?_
            have hcoeff : (u.fst - C c * v.fst).coeff u.fst.natDegree = 0 := by
              rw [coeff_sub, coeff_C_mul, hdeq]
              have hvl : v.fst.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hvf_ne
              have : u.fst.coeff v.fst.natDegree = u.fst.leadingCoeff := by rw [← hdeq]; rfl
              rw [this]; change u.fst.leadingCoeff - c * v.fst.leadingCoeff = 0
              dsimp only [c]; rw [div_mul_cancel₀ _ hvl, sub_self]
            have hlc_ne : (u.fst - C c * v.fst).coeff (u.fst - C c * v.fst).natDegree ≠ 0 :=
              leadingCoeff_ne_zero.mpr h0
            rw [heq] at hlc_ne; exact hlc_ne hcoeff
          exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
      · change (if u.snd - C c * v.snd = 0 then ⊥ else ((2 * (u.snd - C c * v.snd).natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.snd - C c * v.snd = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          rcases le_max_iff.mp (natDegree_sub_le u.snd (C c * v.snd)) with h1 | h2
          · by_cases hus : u.snd = 0
            · have hvs : v.snd ≠ 0 := fun hv0 => h0 (by rw [hus, hv0, mul_zero, sub_zero])
              rw [ite_eq_right (fun h => absurd h hvs)] at hv_snd_lt
              have hv_nat : 2 * v.snd.natDegree + 3 < n := by exact_mod_cast hv_snd_lt
              have hcv : (u.snd - C c * v.snd).natDegree ≤ v.snd.natDegree := by
                rw [hus, zero_sub, natDegree_neg]; exact natDegree_C_mul_le c v.snd
              exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)
            · rw [ite_eq_right (fun h => absurd h hus)] at hu_snd_lt
              have hu_nat : 2 * u.snd.natDegree + 3 < n := by exact_mod_cast hu_snd_lt
              exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)
          · by_cases hvs' : v.snd = 0
            · have hus : u.snd ≠ 0 := fun hu0 => h0 (by rw [hu0, hvs', mul_zero, sub_zero])
              rw [ite_eq_right (fun h => absurd h hus)] at hu_snd_lt
              have hu_nat : 2 * u.snd.natDegree + 3 < n := by exact_mod_cast hu_snd_lt
              rw [hvs', mul_zero, sub_zero]; exact_mod_cast hu_nat
            · rw [ite_eq_right (fun h => absurd h hvs')] at hv_snd_lt
              have hv_nat : 2 * v.snd.natDegree + 3 < n := by exact_mod_cast hv_snd_lt
              have hle' := h2.trans (natDegree_C_mul_le c v.snd)
              exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)
    · have hu_fst_lt : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hf : u.fst = 0
        · rw [ite_eq_left hf]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hf)]
          have hle : ((2 * u.fst.natDegree : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_left (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
              (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hu, ite_eq_right (fun h' => absurd h' hf)] at h1; exact h1
          have hnat : 2 * u.fst.natDegree ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * u.fst.natDegree < n)
      have hv_fst_lt : (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hf : v.fst = 0
        · rw [ite_eq_left hf]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hf)]
          have hle : ((2 * v.fst.natDegree : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_left (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
              (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hv, ite_eq_right (fun h' => absurd h' hf)] at h1; exact h1
          have hnat : 2 * v.fst.natDegree ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * v.fst.natDegree < n)
      have hu_snd : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) = (n : ℕ) := by
        rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
            (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
        · exfalso; rw [h1] at hu; exact (ne_of_lt hu_fst_lt) hu
        · rwa [h2] at hu
      have hv_snd : (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) = (n : ℕ) := by
        rcases max_choice (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
            (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
        · exfalso; rw [h1] at hv; exact (ne_of_lt hv_fst_lt) hv
        · rwa [h2] at hv
      have hus_ne : u.snd ≠ 0 := fun h => by rw [ite_eq_left h] at hu_snd; exact WithBot.bot_ne_coe hu_snd
      have hvs_ne : v.snd ≠ 0 := fun h => by rw [ite_eq_left h] at hv_snd; exact WithBot.bot_ne_coe hv_snd
      rw [ite_eq_right (fun h => absurd h hus_ne)] at hu_snd
      rw [ite_eq_right (fun h => absurd h hvs_ne)] at hv_snd
      have hdu : 2 * u.snd.natDegree + 3 = n := by exact_mod_cast hu_snd
      have hdv : 2 * v.snd.natDegree + 3 = n := by exact_mod_cast hv_snd
      have hdeq : u.snd.natDegree = v.snd.natDegree := by omega
      let c : F := u.snd.leadingCoeff / v.snd.leadingCoeff
      refine ⟨c, ?_⟩
      rw [normPoly_degree_eq_max hc (u - c • v)]
      refine max_lt ?_ ?_
      · change (if u.fst - C c * v.fst = 0 then ⊥ else ((2 * (u.fst - C c * v.fst).natDegree : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.fst - C c * v.fst = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          rcases le_max_iff.mp (natDegree_sub_le u.fst (C c * v.fst)) with h1 | h2
          · by_cases huf : u.fst = 0
            · have hvf : v.fst ≠ 0 := fun hv0 => h0 (by rw [huf, hv0, mul_zero, sub_zero])
              rw [ite_eq_right (fun h => absurd h hvf)] at hv_fst_lt
              have hv_nat : 2 * v.fst.natDegree < n := by exact_mod_cast hv_fst_lt
              have hcv : (u.fst - C c * v.fst).natDegree ≤ v.fst.natDegree := by
                rw [huf, zero_sub, natDegree_neg]; exact natDegree_C_mul_le c v.fst
              exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
            · rw [ite_eq_right (fun h => absurd h huf)] at hu_fst_lt
              have hu_nat : 2 * u.fst.natDegree < n := by exact_mod_cast hu_fst_lt
              exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
          · by_cases hvf : v.fst = 0
            · have huf : u.fst ≠ 0 := fun hu0 => h0 (by rw [hu0, hvf, mul_zero, sub_zero])
              rw [ite_eq_right (fun h => absurd h huf)] at hu_fst_lt
              have hu_nat : 2 * u.fst.natDegree < n := by exact_mod_cast hu_fst_lt
              rw [hvf, mul_zero, sub_zero]; exact_mod_cast hu_nat
            · rw [ite_eq_right (fun h => absurd h hvf)] at hv_fst_lt
              have hv_nat : 2 * v.fst.natDegree < n := by exact_mod_cast hv_fst_lt
              have hle' := h2.trans (natDegree_C_mul_le c v.fst)
              exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
      · change (if u.snd - C c * v.snd = 0 then ⊥ else ((2 * (u.snd - C c * v.snd).natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.snd - C c * v.snd = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          have hlt_deg : (u.snd - C c * v.snd).natDegree < u.snd.natDegree := by
            have hle_deg : (u.snd - C c * v.snd).natDegree ≤ u.snd.natDegree :=
              (natDegree_sub_le u.snd (C c * v.snd)).trans
                (max_le le_rfl ((natDegree_C_mul_le c v.snd).trans hdeq.symm.le))
            refine lt_of_le_of_ne hle_deg fun heq => ?_
            have hcoeff : (u.snd - C c * v.snd).coeff u.snd.natDegree = 0 := by
              rw [coeff_sub, coeff_C_mul, hdeq]
              have hvl : v.snd.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hvs_ne
              have : u.snd.coeff v.snd.natDegree = u.snd.leadingCoeff := by rw [← hdeq]; rfl
              rw [this]; change u.snd.leadingCoeff - c * v.snd.leadingCoeff = 0
              dsimp only [c]; rw [div_mul_cancel₀ _ hvl, sub_self]
            have hlc_ne : (u.snd - C c * v.snd).coeff (u.snd - C c * v.snd).natDegree ≠ 0 :=
              leadingCoeff_ne_zero.mpr h0
            rw [heq] at hlc_ne; exact hlc_ne hcoeff
          exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)

lemma exists_degInf_eq (hc : c_lead ≠ 0) {d : ℕ} (hd : d ≠ 1) :
    ∃ u : EllipticCoordRing F c_lead a b, (normPoly u).degree = (d : ℕ) := by
  by_cases hev : d % 2 = 0
  · refine ⟨⟨X ^ (d / 2), 0⟩, ?_⟩
    rw [normPoly_degree_eq_max hc]
    have hne : (X ^ (d / 2) : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    simp only [hne, ↓reduceIte, natDegree_X_pow, bot_le, max_eq_left]
    exact_mod_cast (by omega : 2 * (d / 2) = d)
  · have hd3 : 3 ≤ d := by omega
    refine ⟨⟨0, X ^ ((d - 3) / 2)⟩, ?_⟩
    rw [normPoly_degree_eq_max hc]
    have hne : (X ^ ((d - 3) / 2) : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    simp only [hne, ↓reduceIte, natDegree_X_pow, bot_le, max_eq_right]
    exact_mod_cast (by omega : 2 * ((d - 3) / 2) + 3 = d)

lemma degInf_ne_one (hc : c_lead ≠ 0) (u : EllipticCoordRing F c_lead a b) :
    (normPoly u).degree ≠ (1 : ℕ) := by
  intro hu
  rw [normPoly_degree_eq_max hc u] at hu
  rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
      (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
  · rw [h1] at hu
    by_cases hf : u.fst = 0
    · rw [ite_eq_left hf] at hu; exact WithBot.bot_ne_coe hu
    · rw [ite_eq_right (fun h => absurd h hf)] at hu
      have : 2 * u.fst.natDegree = 1 := by exact_mod_cast hu
      omega
  · rw [h2] at hu
    by_cases hg : u.snd = 0
    · rw [ite_eq_left hg] at hu; exact WithBot.bot_ne_coe hu
    · rw [ite_eq_right (fun h => absurd h hg)] at hu
      have : 2 * u.snd.natDegree + 3 = 1 := by exact_mod_cast hu
      omega

theorem ellBombieri_finrank_eq (hc : c_lead ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    let _ : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
    Module.finrank F ((toBombieriCurveRing (F := F) (a := a) (b := b) hc).space m) = m := by
  let _ : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
  let B := toBombieriCurveRing (F := F) (a := a) (b := b) hc
  have hBdeg : ∀ u : EllipticCoordRing F c_lead a b, B.degInf u = (normPoly u).degree := fun _ => rfl
  rw [(B.space_finite_and_finrank m).2.1]
  have hng : B.nonGaps m = (Finset.range (m + 1)).erase 1 := by
    ext d
    simp only [BombieriCurveRing.nonGaps, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hBdeg]
    constructor
    · rintro ⟨hlt, ⟨u, hu⟩⟩
      exact ⟨fun hd1 => degInf_ne_one hc u (hd1 ▸ hu), hlt⟩
    · rintro ⟨hd1, hlt⟩
      exact ⟨hlt, exists_degInf_eq hc hd1⟩
  rw [hng, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

noncomputable def evalAlgHom {x y : F} (hxy : y ^ 2 = c_lead * (x ^ 3 + a * x + b)) :
    EllipticCoordRing F c_lead a b →ₐ[F] F where
  toFun u := u.fst.eval x + y * u.snd.eval x
  map_one' := by change (1 : F[X]).eval x + y * (0 : F[X]).eval x = 1; simp
  map_mul' u v := by
    change (u.fst * v.fst + H c_lead a b * u.snd * v.snd).eval x +
        y * (u.fst * v.snd + u.snd * v.fst).eval x =
      (u.fst.eval x + y * u.snd.eval x) * (v.fst.eval x + y * v.snd.eval x)
    have hH : (H c_lead a b).eval x = y ^ 2 := by unfold H; simp [hxy]
    simp only [eval_add, eval_mul, hH]; ring
  map_zero' := by change (0 : F[X]).eval x + y * (0 : F[X]).eval x = 0; simp
  map_add' u v := by
    change (u.fst + v.fst).eval x + y * (u.snd + v.snd).eval x =
      (u.fst.eval x + y * u.snd.eval x) + (v.fst.eval x + y * v.snd.eval x)
    simp only [eval_add]; ring
  commutes' r := by change (C r : F[X]).eval x + y * (0 : F[X]).eval x = r; simp

lemma evalAlgHom_injective {x₁ y₁ x₂ y₂ : F}
    (h₁ : y₁ ^ 2 = c_lead * (x₁ ^ 3 + a * x₁ + b))
    (h₂ : y₂ ^ 2 = c_lead * (x₂ ^ 3 + a * x₂ + b))
    (heq : evalAlgHom h₁ = evalAlgHom h₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx := congrArg (fun φ : EllipticCoordRing F c_lead a b →ₐ[F] F => φ ⟨X, 0⟩) heq
  have hy := congrArg (fun φ : EllipticCoordRing F c_lead a b →ₐ[F] F => φ ⟨0, 1⟩) heq
  change X.eval x₁ + y₁ * (0 : F[X]).eval x₁ = X.eval x₂ + y₂ * (0 : F[X]).eval x₂ at hx
  change (0 : F[X]).eval x₁ + y₁ * (1 : F[X]).eval x₁ = (0 : F[X]).eval x₂ + y₂ * (1 : F[X]).eval x₂ at hy
  simp at hx hy; exact ⟨hx, hy⟩

theorem bombieri_twisted_elliptic_affine_le
    {p k : ℕ} [hp : Fact p.Prime] [Fintype F] [DecidableEq F] [CharP F p]
    (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hcard : Fintype.card F = (p ^ k) ^ 2)
    (hQ6 : 6 ≤ p ^ k) (hc : c_lead ≠ 0) :
    (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = c_lead * (xy.1 ^ 3 + a * xy.1 + b)).card ≤
      (p ^ k) ^ 2 + 3 * (p ^ k) - 1 := by
  classical
  have h2_ne : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  let _ : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
  let B := toBombieriCurveRing (F := F) (a := a) (b := b) hc
  let Pts : Finset (F × F) :=
    Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = c_lead * (xy.1 ^ 3 + a * xy.1 + b)
  let S : Finset (EllipticCoordRing F c_lead a b →ₐ[F] F) :=
    Pts.attach.image fun q => evalAlgHom (x := q.1.1) (y := q.1.2)
      (by have h := q.2; simp only [Pts, Finset.mem_filter] at h; exact h.2)
  have hS_card : S.card = Pts.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro p₁ p₂ h
    have hxy := evalAlgHom_injective
      (by have h := p₁.2; simp only [Pts, Finset.mem_filter] at h; exact h.2)
      (by have h := p₂.2; simp only [Pts, Finset.mem_filter] at h; exact h.2) h
    exact Subtype.ext (Prod.ext hxy.1 hxy.2)
  have hbezout : ∀ W : EllipticCoordRing F c_lead a b, W ≠ 0 → ∀ d : ℕ, B.degInf W ≤ (d : ℕ) →
      (S.filter fun P => P W = 0).card ≤ d := by
    intro W hW0 d hWd
    have hN_ne0 : normPoly W ≠ 0 := mt (normPoly_eq_zero_iff hc W).mp hW0
    have hN_deg : (normPoly W).natDegree ≤ d := by
      have h1 : (normPoly W).degree ≤ (d : ℕ) := hWd
      rw [degree_eq_natDegree hN_ne0] at h1; exact WithBot.coe_le_coe.mp h1
    let Z : Finset (F × F) := Pts.filter fun xy => W.fst.eval xy.1 + xy.2 * W.snd.eval xy.1 = 0
    have hcard_Z : (S.filter fun P => P W = 0).card ≤ Z.card := by
      have hsub : S.filter (fun P => P W = 0) ⊆
          Z.attach.image (fun q => evalAlgHom (x := q.1.1) (y := q.1.2)
            (by have h := q.2; simp only [Z, Pts, Finset.mem_filter] at h; exact h.1.2)) := by
        intro P hP
        rcases Finset.mem_filter.mp hP with ⟨hPS, hPW⟩
        rcases Finset.mem_image.mp hPS with ⟨q, _, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨q.1, Finset.mem_filter.mpr ⟨q.2, hPW⟩⟩, Finset.mem_attach _ _, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
    have hZ_root : ∀ xy ∈ Z, xy.1 ∈ (normPoly W).roots.toFinset := fun xy hxy => by
      rcases Finset.mem_filter.mp hxy with ⟨hPt, hWxy⟩
      have heq : xy.2 ^ 2 = (H c_lead a b).eval xy.1 := by
        unfold H; simp [(Finset.mem_filter.mp hPt).2]
      rw [Multiset.mem_toFinset, mem_roots hN_ne0, IsRoot]
      unfold normPoly; simp only [eval_sub, eval_pow, eval_mul, ← heq]
      linear_combination (W.fst.eval xy.1 - xy.2 * W.snd.eval xy.1) * hWxy
    have hfiber_le : ∀ x : F, (Z.filter fun xy => xy.1 = x).card ≤ (normPoly W).roots.count x := by
      intro x
      set F_x := Z.filter fun xy => xy.1 = x
      by_cases h0 : F_x.card = 0
      · omega
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h0) with ⟨⟨x₀, y₀⟩, hmem₀⟩
        have hx₀ : x₀ = x := (Finset.mem_filter.mp hmem₀).2; subst x₀
        have hmemZ₀ : (x, y₀) ∈ Z := (Finset.mem_filter.mp hmem₀).1
        have hPt₀ : (x, y₀) ∈ Pts := (Finset.mem_filter.mp hmemZ₀).1
        have hW₀ : W.fst.eval x + y₀ * W.snd.eval x = 0 := (Finset.mem_filter.mp hmemZ₀).2
        have hsub2 : F_x ⊆ {(x, y₀), (x, -y₀)} := by
          intro ⟨x', y'⟩ hmem
          have hx' : x' = x := (Finset.mem_filter.mp hmem).2; subst x'
          have hPt' : (x, y') ∈ Pts := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
          have hy2 : y' ^ 2 = y₀ ^ 2 := (Finset.mem_filter.mp hPt').2.trans (Finset.mem_filter.mp hPt₀).2.symm
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl <;> simp
        have hcard_le2 : F_x.card ≤ 2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
        by_cases h1 : F_x.card = 1
        · rw [h1]; exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hZ_root (x, y₀) hmemZ₀))
        · have hcard2 : F_x.card = 2 := by omega
          have hne_neg : y₀ ≠ -y₀ := fun heq => by
            have hsub1 : F_x ⊆ {(x, y₀)} := hsub2.trans (by rw [← heq]; simp)
            have hle1 : F_x.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
            omega
          have hneg_mem : (x, -y₀) ∈ F_x := by
            by_contra hnot
            have hsub1 : F_x ⊆ {(x, y₀)} := fun p hp => by
              rcases Finset.mem_insert.mp (hsub2 hp) with rfl | h2
              · simp
              · exact absurd ((Finset.mem_singleton.mp h2) ▸ hp) hnot
            have hle1 : F_x.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
            omega
          have hW_neg : W.fst.eval x + (-y₀) * W.snd.eval x = 0 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hneg_mem).1).2
          have hf0 : W.fst.eval x = 0 :=
            (mul_eq_zero.mp (by linear_combination hW₀ + hW_neg : (2 : F) * W.fst.eval x = 0)).resolve_left h2_ne
          have hy0_ne : y₀ ≠ 0 := fun h => hne_neg (by rw [h, neg_zero])
          have hg0 : W.snd.eval x = 0 :=
            (mul_eq_zero.mp (by linear_combination hW₀ - hf0 : y₀ * W.snd.eval x = 0)).resolve_left hy0_ne
          have hdvd_N : (X - C x) ^ 2 ∣ normPoly W :=
            dvd_sub (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hf0) 2)
              (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hg0) 2) _)
          rw [hcard2, count_roots, le_rootMultiplicity_iff hN_ne0]; exact hdvd_N
    have hZ_card_le : Z.card ≤ (normPoly W).natDegree := by
      calc Z.card = ∑ x ∈ (normPoly W).roots.toFinset, (Z.filter fun xy => xy.1 = x).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext xy; simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun h => ⟨xy.1, hZ_root xy h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
            · intro x₁ _ x₂ _ hne
              exact Finset.disjoint_left.mpr fun xy h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ x ∈ (normPoly W).roots.toFinset, (normPoly W).roots.count x :=
            Finset.sum_le_sum fun x _ => hfiber_le x
        _ = (normPoly W).roots.card := Multiset.toFinset_sum_count_eq _
        _ ≤ (normPoly W).natDegree := card_roots' _
    exact hcard_Z.trans (hZ_card_le.trans hN_deg)
  have hRR1 : p ^ k - 1 ≤ Module.finrank F (B.space (p ^ k - 1)) := by
    rw [ellBombieri_finrank_eq hc (by omega)]
  have hRR2 : p ^ k + 1 + 1 ≤ Module.finrank F (B.space (p ^ k + 2 * 1)) := by
    rw [ellBombieri_finrank_eq hc (by omega)]
  have hB := B.bombieri_stepanov_point_bound_any_genus (g := 1) hk hcard (by omega) hRR1 hRR2 S
    (fun W hW0 d hWd => by convert hbezout W hW0 d hWd)
  rw [← hS_card]; simpa using hB.2

theorem bombieri_elliptic_affine_lower
    {p k : ℕ} [hp : Fact p.Prime] [Fintype F] [DecidableEq F] [CharP F p]
    (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hcard : Fintype.card F = (p ^ k) ^ 2)
    (hQ6 : 6 ≤ p ^ k) (a b : F) :
    (((p ^ k) ^ 2 : ℕ) : ℝ) - 3 * ((p ^ k : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card : ℝ) := by
  classical
  have h2_ne : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hrc : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  obtain ⟨d, hd_ns⟩ := FiniteField.exists_nonsquare (F := F) hrc
  have hd_ne : d ≠ 0 := fun h0 => hd_ns (h0 ▸ ⟨0, by simp⟩)
  have hup_tw := bombieri_twisted_elliptic_affine_le (F := F) (c_lead := d) (a := a) (b := b)
    hp5 hk hcard hQ6 hd_ne
  have hchi_d : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hd_ns
  have hsum_aff :
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = 1 * (xy.1 ^ 3 + a * xy.1 + b)).card : ℤ) +
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = d * (xy.1 ^ 3 + a * xy.1 + b)).card : ℤ) =
      2 * (Fintype.card F : ℤ) := by
    have hgroup : ∀ c : F,
        (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = c * (xy.1 ^ 3 + a * xy.1 + b)).card =
        ∑ x : F, (Finset.univ.filter fun y : F => y ^ 2 = c * (x ^ 3 + a * x + b)).card := fun c => by
      have hfilt : (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = c * (xy.1 ^ 3 + a * xy.1 + b)) =
          (Finset.univ.sigma (fun x : F => Finset.univ.filter fun y : F =>
            y ^ 2 = c * (x ^ 3 + a * x + b))).map
            ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; cases h; rfl⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
        exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨x', y'⟩, h, heq⟩ => by
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
      rw [hfilt, Finset.card_map, Finset.card_sigma]
    rw [hgroup 1, hgroup d]; push_cast; rw [← Finset.sum_add_distrib]
    calc ∑ x : F, (((Finset.univ.filter fun y : F => y ^ 2 = 1 * (x ^ 3 + a * x + b)).card : ℤ) +
            ((Finset.univ.filter fun y : F => y ^ 2 = d * (x ^ 3 + a * x + b)).card : ℤ))
        = ∑ x : F, ((1 + (quadraticChar F (1 * (x ^ 3 + a * x + b)) : ℤ)) +
            (1 + (quadraticChar F (d * (x ^ 3 + a * x + b)) : ℤ))) :=
          Finset.sum_congr rfl fun x _ => by
            rw [card_sq_eq_one_add_quadraticChar h2_ne, card_sq_eq_one_add_quadraticChar h2_ne]
      _ = ∑ _x : F, (2 : ℤ) :=
          Finset.sum_congr rfl fun x _ => by rw [one_mul, map_mul (quadraticChar F), hchi_d]; ring
      _ = 2 * (Fintype.card F : ℤ) := by simp [mul_comm]
  have h1 : 1 ≤ (p ^ k) ^ 2 + 3 * p ^ k := by nlinarith
  have htw_z : ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = d * (xy.1 ^ 3 + a * xy.1 + b)).card : ℤ) ≤
      ((p ^ k) ^ 2 : ℕ) + 3 * (p ^ k : ℤ) - 1 := by zify [h1] at hup_tw; exact hup_tw
  rw [hcard] at hsum_aff
  have heq1 : (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = 1 * (xy.1 ^ 3 + a * xy.1 + b)) =
      (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b) := by
    ext xy; simp
  rw [heq1] at hsum_aff
  have hlo_z : (((p ^ k) ^ 2 : ℕ) : ℤ) - 3 * (p ^ k : ℤ) + 1 ≤
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card : ℤ) := by linarith
  have hlo_r : (((p ^ k) ^ 2 : ℕ) : ℝ) - 3 * ((p ^ k : ℕ) : ℝ) + 1 ≤
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card : ℝ) := by
    exact_mod_cast hlo_z
  linarith

end EllipticCoordRing

/-! ### 1C. Galois-Twist Cancellation & Step 3 Power-Sum Root Descent -/

theorem galois_twist_upper_to_charSum_and_lower
    {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℝ) (M : ℝ) (hM : ∀ g, N g ≤ M) :
    (∀ χ : ι → ℂ, (∀ g, ‖χ g‖ = 1) → (∑ g : ι, χ g) = 0 →
      ‖∑ g : ι, (N g : ℂ) * χ g‖ ≤ (Fintype.card ι : ℝ) * M - ∑ g : ι, N g) ∧
    (∀ g₀ : ι, (∑ g : ι, N g) - ((Fintype.card ι - 1 : ℕ) : ℝ) * M ≤ N g₀) := by
  refine ⟨fun χ hχ1 hχ0 => ?_, fun g₀ => ?_⟩
  · have hrew : (∑ g : ι, (N g : ℂ) * χ g) = -(∑ g : ι, ((M - N g : ℝ) : ℂ) * χ g) := by
      have hM0 : (∑ g : ι, (M : ℂ) * χ g) = 0 := by rw [← Finset.mul_sum, hχ0, mul_zero]
      rw [← sub_zero (∑ g : ι, (N g : ℂ) * χ g), ← hM0, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g _ => by push_cast; ring
    rw [hrew, norm_neg]
    calc ‖∑ g : ι, ((M - N g : ℝ) : ℂ) * χ g‖
        ≤ ∑ g : ι, ‖((M - N g : ℝ) : ℂ) * χ g‖ := norm_sum_le _ _
      _ = ∑ g : ι, (M - N g) := Finset.sum_congr rfl fun g _ => by
          rw [norm_mul, hχ1 g, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hM g))]
      _ = (Fintype.card ι : ℝ) * M - ∑ g : ι, N g := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have hsplit : ∑ g : ι, N g = N g₀ + ∑ g ∈ Finset.univ.erase g₀, N g :=
      (Finset.add_sum_erase Finset.univ N (Finset.mem_univ g₀)).symm
    have hrest : ∑ g ∈ Finset.univ.erase g₀, N g ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * M := by
      calc ∑ g ∈ Finset.univ.erase g₀, N g
          ≤ ∑ _g ∈ Finset.univ.erase g₀, M := Finset.sum_le_sum fun g _ => hM g
        _ = ((Finset.univ.erase g₀).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * M := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ]
    linarith

theorem norm_le_sqrt_of_power_sum_arithProg_bound
    (R : Multiset ℂ) {p d₀ : ℕ} (hp_pos : 0 < p) (hd₀ : 1 ≤ d₀) (A : ℝ) (k₀ : ℕ)
    (hbound : ∀ k ≥ k₀,
      ‖(R.map fun ω => ω ^ (d₀ * k)).sum‖ ≤ A * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) :
    (∀ ω ∈ R, ‖ω‖ ≤ Real.sqrt (p : ℝ)) ∧
    ‖(R.map fun ω => ω).sum‖ ≤ (R.card : ℝ) * Real.sqrt (p : ℝ) := by
  have hroots : ∀ ω ∈ R, ‖ω‖ ≤ Real.sqrt (p : ℝ) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨ω_bad, hω_bad, hgt_sqrt⟩ := hnot
    have hR_ne : R.toFinset.Nonempty := ⟨ω_bad, Multiset.mem_toFinset.mpr hω_bad⟩
    obtain ⟨ω₀, hω₀_fs, hω₀_max⟩ := Finset.exists_max_image R.toFinset (fun ω => ‖ω‖) hR_ne
    have hω₀_mem : ω₀ ∈ R := Multiset.mem_toFinset.mp hω₀_fs
    set M : ℝ := ‖ω₀‖
    have hM_gt : Real.sqrt (p : ℝ) < M :=
      hgt_sqrt.trans_le (hω₀_max ω_bad (Multiset.mem_toFinset.mpr hω_bad))
    have hM_pos : 0 < M := lt_of_le_of_lt (Real.sqrt_nonneg _) hM_gt
    have hd₀_ne : d₀ ≠ 0 := by omega
    have hsqrt_pow_lt : (Real.sqrt (p : ℝ)) ^ d₀ < M ^ d₀ :=
      pow_lt_pow_left₀ hM_gt (Real.sqrt_nonneg _) hd₀_ne
    set r : ℝ := (Real.sqrt (p : ℝ)) ^ d₀ / M ^ d₀
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt_one : r < 1 := (div_lt_one (by positivity)).mpr hsqrt_pow_lt
    have hA_nn : 0 ≤ A := by
      have h0 := hbound k₀ le_rfl
      have hnn : 0 ≤ ‖(R.map fun ω => ω ^ (d₀ * k₀)).sum‖ := norm_nonneg _
      have hp_pos' : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_pos)
      have hpow_pos : 0 < (Real.sqrt (p : ℝ)) ^ (d₀ * k₀) := pow_pos hp_pos' _
      nlinarith
    set θ : ℂ := ω₀ ^ d₀
    have hθ_norm : ‖θ‖ = M ^ d₀ := by dsimp only [θ]; rw [norm_pow]
    have hθ_ne : θ ≠ 0 := by
      intro h0; have := congrArg norm h0; rw [hθ_norm, norm_zero] at this
      exact (ne_of_gt (pow_pos hM_pos d₀)) this
    let z : ℂ → ℂ := fun ω => ω ^ d₀ / θ
    have hz_norm : ∀ ω ∈ R, ‖z ω‖ ≤ 1 := fun ω hω => by
      dsimp only [z]; rw [norm_div, norm_pow, hθ_norm]
      exact (div_le_one (by positivity)).mpr
        (pow_le_pow_left₀ (norm_nonneg _) (hω₀_max ω (Multiset.mem_toFinset.mpr hω)) d₀)
    have hz_ω₀ : z ω₀ = 1 := div_self hθ_ne
    set R₁ := R.filter (fun ω => z ω = 1)
    set R₂ := R.filter (fun ω => z ω ≠ 1)
    have hR_split : R = R₁ + R₂ := (Multiset.filter_add_not (fun ω => z ω = 1) R).symm
    have hR₁_pos : 1 ≤ R₁.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨ω₀, Multiset.mem_filter.mpr ⟨hω₀_mem, hz_ω₀⟩⟩
    set B : ℝ := (R₂.map fun ω => 2 / ‖z ω - 1‖).sum
    have hN_bound : ∀ N : ℕ, (R₁.card : ℝ) * (N : ℝ) ≤ B + A * r ^ k₀ / (1 - r) := by
      intro N
      have hupper : ‖∑ j ∈ Finset.range N, (R.map fun ω => (z ω) ^ (k₀ + j)).sum‖ ≤
          A * r ^ k₀ / (1 - r) := by
        have hterm : ∀ j ∈ Finset.range N,
            ‖(R.map fun ω => (z ω) ^ (k₀ + j)).sum‖ ≤ A * r ^ (k₀ + j) := fun j _ => by
          have hrew : (R.map fun ω => (z ω) ^ (k₀ + j)).sum =
              (R.map fun ω => ω ^ (d₀ * (k₀ + j))).sum / θ ^ (k₀ + j) := by
            have h1 : ∀ S : Multiset ℂ, (S.map fun ω => (z ω) ^ (k₀ + j)).sum =
                (S.map fun ω => ω ^ (d₀ * (k₀ + j))).sum / θ ^ (k₀ + j) := fun S => by
              induction S using Multiset.induction with
              | empty => simp
              | cons a s ih =>
                simp only [Multiset.map_cons, Multiset.sum_cons, ih, add_div]
                congr 1; dsimp only [z]; rw [div_pow, ← pow_mul]
            exact h1 R
          rw [hrew, norm_div, norm_pow, hθ_norm]
          have hbk := hbound (k₀ + j) (Nat.le_add_right k₀ j)
          calc ‖(R.map fun ω => ω ^ (d₀ * (k₀ + j))).sum‖ / (M ^ d₀) ^ (k₀ + j)
              ≤ (A * (Real.sqrt (p : ℝ)) ^ (d₀ * (k₀ + j))) / (M ^ d₀) ^ (k₀ + j) :=
                div_le_div_of_nonneg_right hbk (by positivity)
            _ = A * ((Real.sqrt (p : ℝ)) ^ d₀ / M ^ d₀) ^ (k₀ + j) := by
                rw [pow_mul, div_pow, mul_div_assoc]
        calc ‖∑ j ∈ Finset.range N, (R.map fun ω => (z ω) ^ (k₀ + j)).sum‖
            ≤ ∑ j ∈ Finset.range N, ‖(R.map fun ω => (z ω) ^ (k₀ + j)).sum‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range N, A * r ^ (k₀ + j) := Finset.sum_le_sum hterm
          _ = A * r ^ k₀ * ∑ j ∈ Finset.range N, r ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
          _ = A * r ^ k₀ * ((r ^ N - 1) / (r - 1)) := by rw [geom_sum_eq hr_lt_one.ne]
          _ ≤ A * r ^ k₀ * (1 / (1 - r)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
                field_simp [sub_ne_zero.mpr hr_lt_one.ne, sub_ne_zero.mpr hr_lt_one.ne']; ring]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn N]) (by linarith)
          _ = A * r ^ k₀ / (1 - r) := by ring
      have hswap : ∀ S : Multiset ℂ,
          ∑ j ∈ Finset.range N, (S.map fun ω => (z ω) ^ (k₀ + j)).sum =
          (S.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum := fun S => by
        induction S using Multiset.induction with
        | empty => simp
        | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
      have hsplit_eq : ∑ j ∈ Finset.range N, (R.map fun ω => (z ω) ^ (k₀ + j)).sum =
          (R₁.card : ℂ) * (N : ℂ) + (R₂.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum := by
        rw [hswap, hR_split, Multiset.map_add, Multiset.sum_add]
        congr 1
        have h1 : R₁.map (fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)) =
            Multiset.replicate R₁.card (N : ℂ) := by
          refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy => ?_⟩
          obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hy
          rw [(Multiset.mem_filter.mp hω).2]; simp
        rw [h1, Multiset.sum_replicate, nsmul_eq_mul]
      have hR₂_bound : ‖(R₂.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum‖ ≤ B := by
        have hms : ∀ S : Multiset ℂ, (∀ ω ∈ S, ‖z ω‖ ≤ 1 ∧ z ω ≠ 1) →
            ‖(S.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum‖ ≤
              (S.map fun ω => 2 / ‖z ω - 1‖).sum := fun S hS => by
          induction S using Multiset.induction with
          | empty => simp
          | cons ω s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            obtain ⟨hω_le, hω_ne⟩ := hS ω (Multiset.mem_cons_self _ _)
            have hs_le := ih fun u hu => hS u (Multiset.mem_cons_of_mem hu)
            have hterm_le : ‖∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)‖ ≤ 2 / ‖z ω - 1‖ := by
              have hfac : ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j) =
                  (z ω) ^ k₀ * (((z ω) ^ N - 1) / (z ω - 1)) := by
                rw [← geom_sum_eq hω_ne, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
              rw [hfac, norm_mul, norm_div, norm_pow]
              have h1 : ‖z ω‖ ^ k₀ ≤ 1 := pow_le_one₀ (norm_nonneg _) hω_le
              have h2 : ‖(z ω) ^ N - 1‖ ≤ 2 := by
                calc ‖(z ω) ^ N - 1‖ ≤ ‖(z ω) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = ‖z ω‖ ^ N + 1 := by rw [norm_pow, norm_one]
                  _ ≤ 1 + 1 := add_le_add (pow_le_one₀ (norm_nonneg _) hω_le) le_rfl
                  _ = 2 := by norm_num
              have hden_pos : 0 < ‖z ω - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω_ne)
              calc ‖z ω‖ ^ k₀ * (‖(z ω) ^ N - 1‖ / ‖z ω - 1‖)
                  ≤ 1 * (2 / ‖z ω - 1‖) :=
                    mul_le_mul h1 (div_le_div_of_nonneg_right h2 hden_pos.le) (by positivity) zero_le_one
                _ = 2 / ‖z ω - 1‖ := one_mul _
            exact (norm_add_le _ _).trans (add_le_add hterm_le hs_le)
        exact hms R₂ fun ω hω => ⟨hz_norm ω (Multiset.mem_filter.mp hω).1, (Multiset.mem_filter.mp hω).2⟩
      have htri : (R₁.card : ℝ) * (N : ℝ) - B ≤
          ‖∑ j ∈ Finset.range N, (R.map fun ω => (z ω) ^ (k₀ + j)).sum‖ := by
        rw [hsplit_eq]
        have h1 : ‖((R₁.card : ℂ) * (N : ℂ))‖ = (R₁.card : ℝ) * (N : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have h2 := norm_sub_norm_le ((R₁.card : ℂ) * (N : ℂ))
          (-(R₂.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum)
        rw [sub_neg_eq_add, norm_neg, h1] at h2; linarith
      linarith
    set N₀ : ℕ := Nat.ceil (B + A * r ^ k₀ / (1 - r)) + 1
    have hcontra := hN_bound N₀
    have hR1_ge : (1 : ℝ) ≤ (R₁.card : ℝ) := Nat.one_le_cast.mpr hR₁_pos
    have hN0_gt : B + A * r ^ k₀ / (1 - r) < (N₀ : ℝ) := by
      have hceil := Nat.le_ceil (B + A * r ^ k₀ / (1 - r)); dsimp only [N₀]; push_cast; linarith
    have hmul_ge : (N₀ : ℝ) ≤ (R₁.card : ℝ) * (N₀ : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
    linarith
  refine ⟨hroots, ?_⟩
  have hms_norm : ∀ S : Multiset ℂ, (∀ ω ∈ S, ‖ω‖ ≤ Real.sqrt (p : ℝ)) →
      ‖(S.map fun ω => ω).sum‖ ≤ (S.card : ℝ) * Real.sqrt (p : ℝ) := by
    intro S hS
    induction S using Multiset.induction with
    | empty => simp
    | cons ω s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      calc ‖ω + (s.map fun ω => ω).sum‖ ≤ ‖ω‖ + ‖(s.map fun ω => ω).sum‖ := norm_add_le _ _
        _ ≤ Real.sqrt (p : ℝ) + (s.card : ℝ) * Real.sqrt (p : ℝ) :=
            add_le_add (hS ω (Multiset.mem_cons_self _ _)) (ih fun u hu => hS u (Multiset.mem_cons_of_mem hu))
        _ = ((s.card : ℝ) + 1) * Real.sqrt (p : ℝ) := by ring
  exact hms_norm R hroots

theorem bombieri_stepanov_langSheaf_master_assembly
    {p D d₀ k₀ : ℕ} (hp_pos : 0 < p) (hd₀ : 1 ≤ d₀) (S : ℕ → ℂ)
    (R : Multiset ℂ) (hR_card : R.card ≤ D)
    (hL_trace : ∀ m ≥ 1, S m = -(R.map fun ω => ω ^ m).sum)
    (C C₀ : ℝ)
    (htwists : ∀ k ≥ k₀,
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
        (N : ι → ℝ) (χ : ι → ℂ),
        (∀ g, N g ≤ (Real.sqrt (p : ℝ)) ^ (2 * (d₀ * k)) + C * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) ∧
        (Fintype.card ι : ℝ) * ((Real.sqrt (p : ℝ)) ^ (2 * (d₀ * k)) -
            C₀ * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) ≤ ∑ g : ι, N g ∧
        (∀ g, ‖χ g‖ = 1) ∧
        (∑ g : ι, χ g) = 0 ∧
        S (d₀ * k) = ((Fintype.card ι : ℝ) : ℂ)⁻¹ * ∑ g : ι, (N g : ℂ) * χ g) :
    ‖S 1‖ ≤ (D : ℝ) * Real.sqrt (p : ℝ) := by
  have hbound : ∀ k ≥ max 1 k₀,
      ‖(R.map fun ω => ω ^ (d₀ * k)).sum‖ ≤ (C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans (le_max_left 1 k₀) hk
    have hkk0 : k₀ ≤ k := le_trans (le_max_right 1 k₀) hk
    have hdm1 : 1 ≤ d₀ * k := Nat.mul_pos (by omega) (by omega)
    obtain ⟨ι, hfin, hdec, hne, N, χ, hN_up, hN_sum, hχ1, hχ0, hS_eq⟩ := htwists k hkk0
    let _ : Fintype ι := hfin
    let _ : DecidableEq ι := hdec
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcancel := (galois_twist_upper_to_charSum_and_lower N
      ((Real.sqrt (p : ℝ)) ^ (2 * (d₀ * k)) + C * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) hN_up).1
      χ hχ1 hχ0
    have hS_norm : ‖S (d₀ * k)‖ ≤ (C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k) := by
      rw [hS_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcard_pos]
      have hdiff : (Fintype.card ι : ℝ) *
            ((Real.sqrt (p : ℝ)) ^ (2 * (d₀ * k)) + C * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) -
            ∑ g : ι, N g ≤
          (Fintype.card ι : ℝ) * ((C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) := by linarith
      calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ g : ι, (N g : ℂ) * χ g‖
          ≤ (Fintype.card ι : ℝ)⁻¹ *
              ((Fintype.card ι : ℝ) * ((C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k))) :=
            mul_le_mul_of_nonneg_left (hcancel.trans hdiff) (by positivity)
        _ = (C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k) := inv_mul_cancel_left₀ hcard_pos.ne' _
    rw [hL_trace (d₀ * k) hdm1, norm_neg] at hS_norm; exact hS_norm
  have hdesc := (norm_le_sqrt_of_power_sum_arithProg_bound R hp_pos hd₀ (C + C₀) (max 1 k₀) hbound).2
  have hS1 := hL_trace 1 le_rfl
  rw [hS1, norm_neg]
  have hpow1 : (R.map fun ω => ω ^ 1) = R.map (fun ω => ω) := by congr 1; ext ω; exact pow_one ω
  rw [hpow1]
  exact hdesc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR_card) (Real.sqrt_nonneg _))

end Section1BombieriCore

/-! ## Section 2 (Front 1A): Concrete `ArtinSchreierEllipticRing` (`y² = x³ + a x + b`,
    `t^p - t = ξ x + η y + c`) & Exact Genus `g = 2p - 1` `BombieriCurveRing` Instance -/

section Section2ArtinSchreierEllipticRing

open scoped Classical

/-- The Artin–Schreier right-hand-side element `γ = ξ x + η y + c` inside `EllipticCoordRing F 1 a b`. -/
noncomputable def asGamma {F : Type*} [Field F] (a b ξ η c : F) : EllipticCoordRing F 1 a b :=
  ⟨C ξ * X + C c, C η⟩

lemma asGamma_degInf {F : Type*} [Field F] (a b ξ η c : F) (hη : η ≠ 0) :
    (EllipticCoordRing.normPoly (asGamma a b ξ η c)).degree = (3 : ℕ) := by
  rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero (asGamma a b ξ η c)]
  have hCη : (C η : F[X]) ≠ 0 := C_ne_zero.mpr hη
  have hfst_le : (if (C ξ * X + C c : F[X]) = 0 then ⊥
      else ((2 * (C ξ * X + C c : F[X]).natDegree : ℕ) : WithBot ℕ)) ≤ (2 : ℕ) := by
    by_cases h0 : (C ξ * X + C c : F[X]) = 0
    · rw [ite_eq_left h0]; exact bot_le
    · rw [ite_eq_right (fun h => absurd h h0)]
      have hdeg1 : (C ξ * X + C c : F[X]).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (natDegree_C_mul_le ξ X).trans (by simp)
      exact_mod_cast (by omega : 2 * (C ξ * X + C c : F[X]).natDegree ≤ 2)
  change max (if (C ξ * X + C c : F[X]) = 0 then ⊥
      else ((2 * (C ξ * X + C c : F[X]).natDegree : ℕ) : WithBot ℕ))
    (if (C η : F[X]) = 0 then ⊥ else ((2 * (C η : F[X]).natDegree + 3 : ℕ) : WithBot ℕ)) = (3 : ℕ)
  rw [ite_eq_right (fun h => absurd h hCη), natDegree_C, mul_zero, zero_add]
  exact max_eq_right (hfst_le.trans (WithBot.coe_le_coe.mpr (by decide)))

lemma asGamma_ne_zero {F : Type*} [Field F] (a b ξ η c : F) (hη : η ≠ 0) :
    asGamma a b ξ η c ≠ 0 := by
  intro h0
  have hd := asGamma_degInf a b ξ η c hη
  rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hd
  exact WithBot.bot_ne_coe hd

/-- The monic degree-`p` Artin–Schreier polynomial `T^p - T - γ ∈ E₀[T]`. -/
noncomputable def asPoly (p : ℕ) {F : Type*} [Field F] (a b ξ η c : F) :
    (EllipticCoordRing F 1 a b)[X] :=
  X ^ p - X - C (asGamma a b ξ η c)

lemma asPoly_monic {p : ℕ} (hp : 2 ≤ p) {F : Type*} [Field F] (a b ξ η c : F) :
    (asPoly p a b ξ η c).Monic := by
  let _ : IsDomain (EllipticCoordRing F 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  unfold asPoly
  rw [sub_sub]
  refine (monic_X_pow p).sub_of_left ?_
  rw [degree_X_pow]
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [degree_X]; exact WithBot.coe_lt_coe.mpr (by omega : 1 < p)
  · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0 < p))

lemma asPoly_natDegree {p : ℕ} (hp : 2 ≤ p) {F : Type*} [Field F] (a b ξ η c : F) :
    (asPoly p a b ξ η c).natDegree = p := by
  let _ : IsDomain (EllipticCoordRing F 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  unfold asPoly
  rw [sub_sub]
  have hlt : (X + C (asGamma a b ξ η c) : (EllipticCoordRing F 1 a b)[X]).degree <
      (X ^ p : (EllipticCoordRing F 1 a b)[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_X]; exact WithBot.coe_lt_coe.mpr (by omega : 1 < p)
    · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0 < p))
  exact natDegree_eq_of_degree_eq_some
    (by rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt (by rwa [degree_neg]), degree_X_pow])

lemma asPoly_degree {p : ℕ} (hp : 2 ≤ p) {F : Type*} [Field F] (a b ξ η c : F) :
    (asPoly p a b ξ η c).degree = (p : ℕ) := by
  let _ : IsDomain (EllipticCoordRing F 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  rw [degree_eq_natDegree (asPoly_monic hp a b ξ η c).ne_zero, asPoly_natDegree hp]

/-- Concrete affine coordinate ring of the Artin–Schreier elliptic cover
`C_c : y² = x³ + a x + b, t^p - t = ξ x + η y + c`, realized as `AdjoinRoot (asPoly p a b ξ η c)`. -/
abbrev ArtinSchreierEllipticRing (p : ℕ) (F : Type*) [Field F] (a b ξ η c : F) : Type _ :=
  AdjoinRoot (asPoly p a b ξ η c)

namespace ArtinSchreierEllipticRing

variable {p : ℕ} {F : Type*} [Field F] {a b ξ η c : F}

/-- Canonical embedding `E₀ →+* R_c`. -/
noncomputable def embed (p : ℕ) (a b ξ η c : F) :
    EllipticCoordRing F 1 a b →+* ArtinSchreierEllipticRing p F a b ξ η c :=
  AdjoinRoot.of (asPoly p a b ξ η c)

/-- The Artin–Schreier generator `τ = t ∈ R_c` satisfying `τ^p - τ = embed γ`. -/
noncomputable def tau (p : ℕ) (a b ξ η c : F) : ArtinSchreierEllipticRing p F a b ξ η c :=
  AdjoinRoot.root (asPoly p a b ξ η c)

lemma tau_pow_p_sub_tau :
    (tau p a b ξ η c) ^ p - tau p a b ξ η c = embed p a b ξ η c (asGamma a b ξ η c) := by
  have h0 := AdjoinRoot.eval₂_root (asPoly p a b ξ η c)
  unfold asPoly at h0
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h0
  exact sub_eq_zero.mp h0

lemma tau_pow_p :
    (tau p a b ξ η c) ^ p = tau p a b ξ η c + embed p a b ξ η c (asGamma a b ξ η c) := by
  linear_combination tau_pow_p_sub_tau (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c)

/-- Unique reduced polynomial representative `rep u ∈ E₀[T]` of degree `< p` via `modByMonicHom`. -/
noncomputable def rep (hp : 2 ≤ p) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    (EllipticCoordRing F 1 a b)[X] :=
  AdjoinRoot.modByMonicHom (asPoly_monic hp a b ξ η c) u

/-- `r`-th `E₀`-coefficient of `u` in the basis `1, τ, ..., τ^{p-1}`. -/
noncomputable def coeffE (hp : 2 ≤ p) (r : ℕ) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    EllipticCoordRing F 1 a b :=
  (rep hp u).coeff r

lemma rep_mk (hp : 2 ≤ p) (q : (EllipticCoordRing F 1 a b)[X]) :
    rep hp (AdjoinRoot.mk (asPoly p a b ξ η c) q) = q %ₘ (asPoly p a b ξ η c) :=
  AdjoinRoot.modByMonicHom_mk (asPoly_monic hp a b ξ η c) q

lemma mk_rep (hp : 2 ≤ p) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    AdjoinRoot.mk (asPoly p a b ξ η c) (rep hp u) = u := by
  induction u using AdjoinRoot.induction_on with
  | ih q =>
    rw [rep_mk]
    have hdiv := Polynomial.modByMonic_add_div q (asPoly p a b ξ η c)
    have hmk := congrArg (AdjoinRoot.mk (asPoly p a b ξ η c)) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
    exact hmk

lemma degree_rep_lt (hp : 2 ≤ p) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    (rep hp u).degree < (p : ℕ) := by
  let _ : IsDomain (EllipticCoordRing F 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  induction u using AdjoinRoot.induction_on with
  | ih q =>
    rw [rep_mk, ← asPoly_degree hp a b ξ η c]
    exact Polynomial.degree_modByMonic_lt q (asPoly_monic hp a b ξ η c)

lemma coeffE_eq_zero_of_ge (hp : 2 ≤ p) {r : ℕ} (hr : p ≤ r)
    (u : ArtinSchreierEllipticRing p F a b ξ η c) : coeffE hp r u = 0 := by
  unfold coeffE
  exact Polynomial.coeff_eq_zero_of_degree_lt ((degree_rep_lt hp u).trans_le (WithBot.coe_le_coe.mpr hr))

lemma rep_eq_sum (hp : 2 ≤ p) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    rep hp u = ∑ r ∈ Finset.range p, C (coeffE hp r u) * X ^ r := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  change (rep hp u).coeff k = (∑ r ∈ Finset.range p, C (coeffE hp r u) * X ^ r).coeff k
  have hsum_coeff : (∑ r ∈ Finset.range p, C (coeffE hp r u) * X ^ r).coeff k =
      ∑ r ∈ Finset.range p, (C (coeffE hp r u) * X ^ r).coeff k := by
    change (Polynomial.lcoeff (EllipticCoordRing F 1 a b) k) (∑ r ∈ Finset.range p, _) = _
    rw [map_sum]; rfl
  rw [hsum_coeff]
  by_cases hk : k < p
  · rw [Finset.sum_eq_single k]
    · simp [coeffE]
    · intro r _ hrk; simp [hrk.symm]
    · intro hk_not; exact absurd (Finset.mem_range.mpr hk) hk_not
  · rw [Finset.sum_eq_zero]
    · exact coeffE_eq_zero_of_ge hp (by omega) u
    · intro r hr
      have hrp : r < p := Finset.mem_range.mp hr
      simp [show k ≠ r by omega]

lemma eq_sum_coeffE (hp : 2 ≤ p) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    u = ∑ r ∈ Finset.range p, embed p a b ξ η c (coeffE hp r u) * (tau p a b ξ η c) ^ r := by
  have h := congrArg (AdjoinRoot.mk (asPoly p a b ξ η c)) (rep_eq_sum hp u)
  rw [mk_rep, map_sum] at h
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl

lemma coeffE_add (hp : 2 ≤ p) (r : ℕ) (u v : ArtinSchreierEllipticRing p F a b ξ η c) :
    coeffE hp r (u + v) = coeffE hp r u + coeffE hp r v := by
  unfold coeffE rep; rw [map_add, coeff_add]

lemma coeffE_sub (hp : 2 ≤ p) (r : ℕ) (u v : ArtinSchreierEllipticRing p F a b ξ η c) :
    coeffE hp r (u - v) = coeffE hp r u - coeffE hp r v := by
  unfold coeffE rep; rw [map_sub, coeff_sub]

lemma coeffE_neg (hp : 2 ≤ p) (r : ℕ) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    coeffE hp r (-u) = -coeffE hp r u := by
  unfold coeffE rep; rw [map_neg, coeff_neg]

lemma coeffE_smul_F (hp : 2 ≤ p) (r : ℕ) (s : F) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    coeffE hp r (s • u) = s • coeffE hp r u := by
  have hsmul : s • u = (algebraMap F (EllipticCoordRing F 1 a b) s) • u := by
    rw [algebraMap_smul]
  unfold coeffE rep
  rw [hsmul, map_smul]
  change ((algebraMap F (EllipticCoordRing F 1 a b) s) •
    (AdjoinRoot.modByMonicHom (asPoly_monic hp a b ξ η c) u)).coeff r = _
  rw [AddMonoidAlgebra.coeff_smul_apply, algebraMap_smul]

lemma coeffE_zero (hp : 2 ≤ p) (r : ℕ) :
    coeffE hp r (0 : ArtinSchreierEllipticRing p F a b ξ η c) = 0 := by
  unfold coeffE rep; rw [map_zero, coeff_zero]

lemma eq_zero_iff_coeffE (hp : 2 ≤ p) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    u = 0 ↔ ∀ r < p, coeffE hp r u = 0 := by
  constructor
  · rintro rfl r _; exact coeffE_zero hp r
  · intro h
    rw [eq_sum_coeffE hp u]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [h r (Finset.mem_range.mp hr), map_zero, zero_mul]

lemma rep_embed_mul_tau_pow (hp : 2 ≤ p) (w : EllipticCoordRing F 1 a b) {k : ℕ} (hk : k < p) :
    rep hp (embed p a b ξ η c w * (tau p a b ξ η c) ^ k) = C w * X ^ k := by
  let _ : IsDomain (EllipticCoordRing F 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  have hmk : AdjoinRoot.mk (asPoly p a b ξ η c) (C w * X ^ k) =
      embed p a b ξ η c w * (tau p a b ξ η c) ^ k := by
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl
  rw [← hmk, rep_mk, Polynomial.modByMonic_eq_self_iff (asPoly_monic hp a b ξ η c), asPoly_degree hp]
  exact (degree_C_mul_X_pow_le k w).trans_lt (WithBot.coe_lt_coe.mpr hk)

lemma coeffE_embed_mul_tau_pow (hp : 2 ≤ p) (w : EllipticCoordRing F 1 a b) {k : ℕ} (hk : k < p)
    (r : ℕ) :
    coeffE hp r (embed p a b ξ η c w * (tau p a b ξ η c) ^ k) = if r = k then w else 0 := by
  unfold coeffE
  rw [rep_embed_mul_tau_pow hp w hk, coeff_C_mul_X_pow]

lemma coeffE_embed (hp : 2 ≤ p) (w : EllipticCoordRing F 1 a b) (r : ℕ) :
    coeffE hp r (embed p a b ξ η c w) = if r = 0 then w else 0 := by
  have h := coeffE_embed_mul_tau_pow (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c) hp w
    (by omega : 0 < p) r
  simpa using h

lemma embed_injective (hp : 2 ≤ p) :
    Function.Injective (embed p a b ξ η c : EllipticCoordRing F 1 a b → _) := by
  intro w₁ w₂ h
  have h0 := congrArg (coeffE hp 0) h
  simpa [coeffE_embed] using h0

/-- Degree of a single monomial term `embed(w) * τ^r` in `R_c`: `p * deg_{E₀}(w) + 3 * r`. -/
noncomputable def termDeg (p : ℕ) (w : EllipticCoordRing F 1 a b) (r : ℕ) : WithBot ℕ :=
  if w = 0 then ⊥ else ((p * (EllipticCoordRing.normPoly w).natDegree + 3 * r : ℕ) : WithBot ℕ)

/-- Exact pole-order degree at infinity on `ArtinSchreierEllipticRing`:
`degInf u = max_{r < p} (p * deg_{E₀}(u_r) + 3 * r)`. -/
noncomputable def degInf (hp : 2 ≤ p) (u : ArtinSchreierEllipticRing p F a b ξ η c) : WithBot ℕ :=
  (Finset.range p).sup fun r => termDeg p (coeffE hp r u) r

lemma termDeg_zero (p r : ℕ) :
    termDeg p (0 : EllipticCoordRing F 1 a b) r = ⊥ := by
  unfold termDeg; simp

lemma termDeg_of_ne_zero {w : EllipticCoordRing F 1 a b} (hw : w ≠ 0) (r : ℕ) :
    termDeg p w r = ((p * (EllipticCoordRing.normPoly w).natDegree + 3 * r : ℕ) : WithBot ℕ) := by
  unfold termDeg; exact ite_eq_right (fun h => absurd h hw)

lemma termDeg_add_le (p r : ℕ) (w₁ w₂ : EllipticCoordRing F 1 a b) :
    termDeg p (w₁ + w₂) r ≤ max (termDeg p w₁ r) (termDeg p w₂ r) := by
  let _ : IsDomain (EllipticCoordRing F 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  let BE := EllipticCoordRing.toBombieriCurveRing (F := F) (c_lead := 1) (a := a) (b := b) one_ne_zero
  by_cases h12 : w₁ + w₂ = 0
  · rw [h12, termDeg_zero]; exact bot_le
  · have hle := BE.degInf_add_le w₁ w₂
    change (EllipticCoordRing.normPoly (w₁ + w₂)).degree ≤
      max (EllipticCoordRing.normPoly w₁).degree (EllipticCoordRing.normPoly w₂).degree at hle
    have hN12 : EllipticCoordRing.normPoly (w₁ + w₂) ≠ 0 :=
      mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp h12
    rw [degree_eq_natDegree hN12] at hle
    rw [termDeg_of_ne_zero h12]
    rcases le_max_iff.mp hle with h1 | h2
    · have hw1 : w₁ ≠ 0 := fun hw => by
        rw [hw, EllipticCoordRing.normPoly_zero, degree_zero] at h1; exact not_le_of_gt (WithBot.bot_lt_coe _) h1
      have hN1 : EllipticCoordRing.normPoly w₁ ≠ 0 := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hw1
      rw [degree_eq_natDegree hN1] at h1
      have hnat : (EllipticCoordRing.normPoly (w₁ + w₂)).natDegree ≤ (EllipticCoordRing.normPoly w₁).natDegree :=
        WithBot.coe_le_coe.mp h1
      rw [termDeg_of_ne_zero hw1]
      exact le_trans (WithBot.coe_le_coe.mpr (by nlinarith)) (le_max_left _ _)
    · have hw2 : w₂ ≠ 0 := fun hw => by
        rw [hw, EllipticCoordRing.normPoly_zero, degree_zero] at h2; exact not_le_of_gt (WithBot.bot_lt_coe _) h2
      have hN2 : EllipticCoordRing.normPoly w₂ ≠ 0 := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hw2
      rw [degree_eq_natDegree hN2] at h2
      have hnat : (EllipticCoordRing.normPoly (w₁ + w₂)).natDegree ≤ (EllipticCoordRing.normPoly w₂).natDegree :=
        WithBot.coe_le_coe.mp h2
      rw [termDeg_of_ne_zero hw2]
      exact le_trans (WithBot.coe_le_coe.mpr (by nlinarith)) (le_max_right _ _)

lemma termDeg_smul_F_le (p r : ℕ) (s : F) (w : EllipticCoordRing F 1 a b) :
    termDeg p (s • w) r ≤ termDeg p w r := by
  let _ : IsDomain (EllipticCoordRing F 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  let BE := EllipticCoordRing.toBombieriCurveRing (F := F) (c_lead := 1) (a := a) (b := b) one_ne_zero
  by_cases hs : s = 0
  · subst hs; rw [zero_smul, termDeg_zero]; exact bot_le
  · by_cases hw : w = 0
    · subst hw; rw [smul_zero]
    · have hsw : s • w ≠ 0 := by
        intro h0
        have hd := BE.degInf_smul hs w
        rw [h0, BE.degInf_zero] at hd
        exact hw ((BE.degInf_eq_bot_iff w).mp hd.symm)
      have hdeg := BE.degInf_smul hs w
      change (EllipticCoordRing.normPoly (s • w)).degree = (EllipticCoordRing.normPoly w).degree at hdeg
      rw [degree_eq_natDegree (mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hsw),
        degree_eq_natDegree (mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hw)] at hdeg
      have hnat : (EllipticCoordRing.normPoly (s • w)).natDegree = (EllipticCoordRing.normPoly w).natDegree :=
        WithBot.coe_injective hdeg
      rw [termDeg_of_ne_zero hsw, termDeg_of_ne_zero hw, hnat]

lemma degInf_zero (hp : 2 ≤ p) :
    degInf hp (0 : ArtinSchreierEllipticRing p F a b ξ η c) = ⊥ := by
  unfold degInf
  exact le_antisymm (Finset.sup_le fun r _ => by rw [coeffE_zero, termDeg_zero]) bot_le

lemma degInf_eq_bot_iff (hp : 2 ≤ p) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    degInf hp u = ⊥ ↔ u = 0 := by
  rw [eq_zero_iff_coeffE hp]
  unfold degInf
  constructor
  · intro h r hr
    have hbot : termDeg p (coeffE hp r u) r ≤ ⊥ :=
      (Finset.le_sup (f := fun r => termDeg p (coeffE hp r u) r) (Finset.mem_range.mpr hr)).trans h.le
    by_contra hne
    rw [termDeg_of_ne_zero hne] at hbot
    exact not_le_of_gt (WithBot.bot_lt_coe _) hbot
  · intro h
    exact le_antisymm (Finset.sup_le fun r hr => by rw [h r (Finset.mem_range.mp hr), termDeg_zero]) bot_le

lemma degInf_add_le (hp : 2 ≤ p) (u v : ArtinSchreierEllipticRing p F a b ξ η c) :
    degInf hp (u + v) ≤ max (degInf hp u) (degInf hp v) := by
  unfold degInf
  refine Finset.sup_le fun r hr => ?_
  rw [coeffE_add]
  exact (termDeg_add_le p r _ _).trans (max_le
    ((Finset.le_sup (f := fun r => termDeg p (coeffE hp r u) r) hr).trans (le_max_left _ _))
    ((Finset.le_sup (f := fun r => termDeg p (coeffE hp r v) r) hr).trans (le_max_right _ _)))

lemma degInf_neg (hp : 2 ≤ p) (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    degInf hp (-u) = degInf hp u := by
  have h : -u = (-1 : F) • u := by simp
  apply le_antisymm
  · unfold degInf
    refine Finset.sup_le fun r hr => ?_
    rw [h, coeffE_smul_F]
    exact (termDeg_smul_F_le p r (-1) _).trans
      (Finset.le_sup (f := fun r => termDeg p (coeffE hp r u) r) hr)
  · have h2 : u = -(-u) := by simp
    conv_lhs => rw [h2]
    unfold degInf
    refine Finset.sup_le fun r hr => ?_
    have h3 : -(-u) = (-1 : F) • (-u) := by simp
    rw [h3, coeffE_smul_F]
    exact (termDeg_smul_F_le p r (-1) _).trans
      (Finset.le_sup (f := fun r => termDeg p (coeffE hp r (-u)) r) hr)

lemma degInf_sub_le (hp : 2 ≤ p) (u v : ArtinSchreierEllipticRing p F a b ξ η c) :
    degInf hp (u - v) ≤ max (degInf hp u) (degInf hp v) := by
  rw [sub_eq_add_neg]; exact (degInf_add_le hp u (-v)).trans (by rw [degInf_neg])

lemma degInf_add_eq_left_of_lt (hp : 2 ≤ p) {u v : ArtinSchreierEllipticRing p F a b ξ η c}
    (h : degInf hp v < degInf hp u) : degInf hp (u + v) = degInf hp u := by
  apply le_antisymm
  · exact (degInf_add_le hp u v).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have hle := degInf_sub_le hp (u + v) v
    rw [add_sub_cancel_right] at hle
    exact (lt_of_le_of_lt hle (max_lt hlt h)).false

lemma degInf_sum_le {ι : Type*} (hp : 2 ≤ p) (s : Finset ι)
    (f : ι → ArtinSchreierEllipticRing p F a b ξ η c) (M : WithBot ℕ)
    (h : ∀ i ∈ s, degInf hp (f i) ≤ M) : degInf hp (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => simp [degInf_zero]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact (degInf_add_le hp _ _).trans
      (max_le (h x (Finset.mem_insert_self x t))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma degInf_embed_mul_tau_pow (hp : 2 ≤ p) (w : EllipticCoordRing F 1 a b) {k : ℕ} (hk : k < p) :
    degInf hp (embed p a b ξ η c w * (tau p a b ξ η c) ^ k) = termDeg p w k := by
  unfold degInf
  apply le_antisymm
  · refine Finset.sup_le fun r _ => ?_
    rw [coeffE_embed_mul_tau_pow hp w hk r]
    split_ifs with hrk
    · subst hrk; exact le_rfl
    · rw [termDeg_zero]; exact bot_le
  · have hmem : k ∈ Finset.range p := Finset.mem_range.mpr hk
    calc termDeg p w k = termDeg p (coeffE hp k (embed p a b ξ η c w * (tau p a b ξ η c) ^ k)) k := by
          rw [coeffE_embed_mul_tau_pow hp w hk k, ite_eq_left rfl]
      _ ≤ (Finset.range p).sup fun r => termDeg p (coeffE hp r _) r :=
          Finset.le_sup (f := fun r => termDeg p (coeffE hp r _) r) hmem

lemma degInf_embed (hp : 2 ≤ p) (w : EllipticCoordRing F 1 a b) :
    degInf hp (embed p a b ξ η c w) = termDeg p w 0 := by
  have h := degInf_embed_mul_tau_pow (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c) hp w
    (by omega : 0 < p)
  simpa using h

lemma degInf_algebraMap (hp : 2 ≤ p) {s : F} (hs : s ≠ 0) :
    degInf hp (algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c) s) = 0 := by
  have heq : algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c) s =
      embed p a b ξ η c (algebraMap F (EllipticCoordRing F 1 a b) s) := rfl
  rw [heq, degInf_embed]
  have hw0 : algebraMap F (EllipticCoordRing F 1 a b) s ≠ 0 := by
    intro h0
    have h1 := congrArg EllipticCoordRing.fst h0
    change (C s : F[X]) = 0 at h1
    exact hs (C_eq_zero.mp h1)
  rw [termDeg_of_ne_zero hw0, EllipticCoordRing.normPoly_algebraMap, natDegree_C]
  simp

/-- Residue separation mod `p` for `p ≥ 5` prime (`gcd(3, p) = 1`):
`p * d₁ + 3 * r₁ = p * d₂ + 3 * r₂` with `r₁, r₂ < p` forces `r₁ = r₂ ∧ d₁ = d₂`! -/
lemma residue_sep_mod_p [hp : Fact p.Prime] (hp5 : 5 ≤ p) {d₁ d₂ r₁ r₂ : ℕ}
    (hr₁ : r₁ < p) (hr₂ : r₂ < p) (heq : p * d₁ + 3 * r₁ = p * d₂ + 3 * r₂) :
    r₁ = r₂ ∧ d₁ = d₂ := by
  have hmod : (3 : ZMod p) * (r₁ : ZMod p) = (3 : ZMod p) * (r₂ : ZMod p) := by
    have h1 : ((p * d₁ + 3 * r₁ : ℕ) : ZMod p) = ((p * d₂ + 3 * r₂ : ℕ) : ZMod p) :=
      congrArg (Nat.cast : ℕ → ZMod p) heq
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at h1
    exact h1
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hr_zmod : (r₁ : ZMod p) = (r₂ : ZMod p) := mul_left_cancel₀ h3_ne hmod
  have hr_eq : r₁ = r₂ := by
    have h1 := congrArg ZMod.val hr_zmod
    rw [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] at h1
    exact h1
  subst hr_eq
  have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by omega)
  exact ⟨rfl, hd_eq⟩

/-- Every nonzero `u ∈ R_c` achieves `degInf u` at a **UNIQUE** index `r₀ < p`! -/
lemma exists_unique_max_coord [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {u : ArtinSchreierEllipticRing p F a b ξ η c} (hu : u ≠ 0) :
    ∃ r₀ < p, coeffE (by omega : 2 ≤ p) r₀ u ≠ 0 ∧
      degInf (by omega : 2 ≤ p) u = termDeg p (coeffE (by omega : 2 ≤ p) r₀ u) r₀ ∧
      ∀ r < p, r ≠ r₀ → termDeg p (coeffE (by omega : 2 ≤ p) r u) r <
        termDeg p (coeffE (by omega : 2 ≤ p) r₀ u) r₀ := by
  have hp2 : 2 ≤ p := by omega
  have hne_bot : degInf hp2 u ≠ ⊥ := mt (degInf_eq_bot_iff hp2 u).mp hu
  have hex : ∃ r₀ ∈ Finset.range p, termDeg p (coeffE hp2 r₀ u) r₀ = degInf hp2 u := by
    obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_max_image (Finset.range p)
      (fun r => termDeg p (coeffE hp2 r u) r) (Finset.nonempty_range_iff.mpr (by omega))
    refine ⟨r₀, hr₀, le_antisymm
      (Finset.le_sup (f := fun r => termDeg p (coeffE hp2 r u) r) hr₀)
      (Finset.sup_le fun r hr => hmax r hr)⟩
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := hex
  have hr₀_lt : r₀ < p := Finset.mem_range.mp hr₀_mem
  have hc₀_ne : coeffE hp2 r₀ u ≠ 0 := by
    intro h0; rw [h0, termDeg_zero] at hr₀_eq; exact hne_bot hr₀_eq.symm
  refine ⟨r₀, hr₀_lt, hc₀_ne, hr₀_eq.symm, fun r hr hne => ?_⟩
  have hle : termDeg p (coeffE hp2 r u) r ≤ termDeg p (coeffE hp2 r₀ u) r₀ := by
    rw [hr₀_eq]
    exact Finset.le_sup (f := fun r => termDeg p (coeffE hp2 r u) r) (Finset.mem_range.mpr hr)
  refine lt_of_le_of_ne hle fun heq => ?_
  by_cases hcr : coeffE hp2 r u = 0
  · rw [hcr, termDeg_zero, termDeg_of_ne_zero hc₀_ne] at heq; exact WithBot.bot_ne_coe heq
  · rw [termDeg_of_ne_zero hcr, termDeg_of_ne_zero hc₀_ne] at heq
    exact hne (residue_sep_mod_p hp5 hr hr₀_lt (WithBot.coe_injective heq)).1

/-- Exact multiplication degree of a single monomial product `(w₁ τ^r) * (w₂ τ^s)` when `r, s < p`! -/
lemma degInf_monomial_mul (hp5 : 5 ≤ p) (hη : η ≠ 0)
    (w₁ w₂ : EllipticCoordRing F 1 a b) {r s : ℕ} (hr : r < p) (hs : s < p) :
    degInf (by omega : 2 ≤ p)
      ((embed p a b ξ η c w₁ * (tau p a b ξ η c) ^ r) *
       (embed p a b ξ η c w₂ * (tau p a b ξ η c) ^ s)) =
      termDeg p w₁ r + termDeg p w₂ s := by
  have hp2 : 2 ≤ p := by omega
  let _ : IsDomain (EllipticCoordRing F 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  let BE := EllipticCoordRing.toBombieriCurveRing (F := F) (c_lead := 1) (a := a) (b := b) one_ne_zero
  by_cases hw₁ : w₁ = 0
  · subst hw₁; simp [degInf_zero, termDeg_zero]
  · by_cases hw₂ : w₂ = 0
    · subst hw₂; simp [degInf_zero, termDeg_zero]
    · have hw12 : w₁ * w₂ ≠ 0 := mul_ne_zero hw₁ hw₂
      have hN1 : EllipticCoordRing.normPoly w₁ ≠ 0 := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hw₁
      have hN2 : EllipticCoordRing.normPoly w₂ ≠ 0 := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hw₂
      have hN12 : (EllipticCoordRing.normPoly (w₁ * w₂)).natDegree =
          (EllipticCoordRing.normPoly w₁).natDegree + (EllipticCoordRing.normPoly w₂).natDegree := by
        rw [EllipticCoordRing.normPoly_mul, natDegree_mul hN1 hN2]
      have hrew : (embed p a b ξ η c w₁ * (tau p a b ξ η c) ^ r) *
          (embed p a b ξ η c w₂ * (tau p a b ξ η c) ^ s) =
          embed p a b ξ η c (w₁ * w₂) * (tau p a b ξ η c) ^ (r + s) := by
        rw [map_mul, pow_add]; ring
      rw [hrew, termDeg_of_ne_zero hw₁, termDeg_of_ne_zero hw₂]
      by_cases hrs : r + s < p
      · rw [degInf_embed_mul_tau_pow hp2 (w₁ * w₂) hrs, termDeg_of_ne_zero hw12, hN12]
        norm_cast; ring
      · -- `p ≤ r + s ≤ 2p - 2`: write `r + s = p + k` (`k < p - 1`), so `τ^{p+k} = γ τ^k + τ^{k+1}`!
        set k := r + s - p
        have hk_eq : r + s = p + k := by omega
        have hk_lt : k < p := by omega
        have hk1_lt : k + 1 < p := by omega
        have hsplit : embed p a b ξ η c (w₁ * w₂) * (tau p a b ξ η c) ^ (r + s) =
            embed p a b ξ η c (w₁ * w₂ * asGamma a b ξ η c) * (tau p a b ξ η c) ^ k +
            embed p a b ξ η c (w₁ * w₂) * (tau p a b ξ η c) ^ (k + 1) := by
          rw [hk_eq, pow_add, tau_pow_p]
          simp only [map_mul, pow_succ]
          ring
        rw [hsplit]
        have hγ_ne : asGamma a b ξ η c ≠ 0 := asGamma_ne_zero a b ξ η c hη
        have hNγ_ne : EllipticCoordRing.normPoly (asGamma a b ξ η c) ≠ 0 :=
          mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hγ_ne
        have hNγ_deg : (EllipticCoordRing.normPoly (asGamma a b ξ η c)).natDegree = 3 := by
          have hd := asGamma_degInf a b ξ η c hη
          rw [degree_eq_natDegree hNγ_ne] at hd
          exact WithBot.coe_injective hd
        have hprod_ne : w₁ * w₂ * asGamma a b ξ η c ≠ 0 := mul_ne_zero hw12 hγ_ne
        have hdeg_lead : degInf hp2 (embed p a b ξ η c (w₁ * w₂ * asGamma a b ξ η c) * (tau p a b ξ η c) ^ k) =
            ((p * ((EllipticCoordRing.normPoly w₁).natDegree + (EllipticCoordRing.normPoly w₂).natDegree) +
              3 * (r + s) : ℕ) : WithBot ℕ) := by
          rw [degInf_embed_mul_tau_pow hp2 _ hk_lt, termDeg_of_ne_zero hprod_ne,
            EllipticCoordRing.normPoly_mul,
            natDegree_mul (mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hw12) hNγ_ne,
            hN12, hNγ_deg]
          congr 1; nlinarith
        have hdeg_tail : degInf hp2 (embed p a b ξ η c (w₁ * w₂) * (tau p a b ξ η c) ^ (k + 1)) <
            degInf hp2 (embed p a b ξ η c (w₁ * w₂ * asGamma a b ξ η c) * (tau p a b ξ η c) ^ k) := by
          rw [hdeg_lead, degInf_embed_mul_tau_pow hp2 _ hk1_lt, termDeg_of_ne_zero hw12, hN12]
          exact WithBot.coe_lt_coe.mpr (by nlinarith)
        rw [degInf_add_eq_left_of_lt hp2 hdeg_tail, hdeg_lead]
        norm_cast; ring

/-- `[ADVANCE]` **Exact Multiplicativity of `degInf` & Geometric Irreducibility (`IsDomain`) of
`ArtinSchreierEllipticRing` Over ANY Field `F` of Characteristic `p ≥ 5` (Zero Kummer Theory!):** -/
theorem degInf_mul [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hη : η ≠ 0)
    (u v : ArtinSchreierEllipticRing p F a b ξ η c) :
    degInf (by omega : 2 ≤ p) (u * v) =
      degInf (by omega : 2 ≤ p) u + degInf (by omega : 2 ≤ p) v := by
  have hp2 : 2 ≤ p := by omega
  by_cases hu : u = 0
  · subst hu; simp [degInf_zero]
  · by_cases hv : v = 0
    · subst hv; simp [degInf_zero]
    · obtain ⟨r₀, hr₀, hc_r₀, hdu, hmax_u⟩ := exists_unique_max_coord hp5 hu
      obtain ⟨s₀, hs₀, hc_s₀, hdv, hmax_v⟩ := exists_unique_max_coord hp5 hv
      -- Expand `u * v` as a double sum over `(r, s) ∈ range p ×ˢ range p`:
      let term : ℕ × ℕ → ArtinSchreierEllipticRing p F a b ξ η c := fun rs =>
        (embed p a b ξ η c (coeffE hp2 rs.1 u) * (tau p a b ξ η c) ^ rs.1) *
        (embed p a b ξ η c (coeffE hp2 rs.2 v) * (tau p a b ξ η c) ^ rs.2)
      have hprod_eq : u * v = ∑ rs ∈ Finset.range p ×ˢ Finset.range p, term rs := by
        conv_lhs => rw [eq_sum_coeffE hp2 u, eq_sum_coeffE hp2 v]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
      have hmem₀ : (r₀, s₀) ∈ Finset.range p ×ˢ Finset.range p :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr₀, Finset.mem_range.mpr hs₀⟩
      have hdeg₀ : degInf hp2 (term (r₀, s₀)) = degInf hp2 u + degInf hp2 v := by
        rw [degInf_monomial_mul hp5 hη _ _ hr₀ hs₀, ← hdu, ← hdv]
      have hdeg₀_ne_bot : degInf hp2 (term (r₀, s₀)) ≠ ⊥ := by
        rw [hdeg₀, hdu, hdv, termDeg_of_ne_zero hc_r₀, termDeg_of_ne_zero hc_s₀]
        exact WithBot.coe_ne_bot
      have hrest_lt : ∀ rs ∈ (Finset.range p ×ˢ Finset.range p).erase (r₀, s₀),
          degInf hp2 (term rs) < degInf hp2 (term (r₀, s₀)) := by
        intro ⟨r, s⟩ hrs
        have hne : (r, s) ≠ (r₀, s₀) := Finset.ne_of_mem_erase hrs
        have hmem := Finset.mem_product.mp (Finset.mem_of_mem_erase hrs)
        have hr : r < p := Finset.mem_range.mp hmem.1
        have hs : s < p := Finset.mem_range.mp hmem.2
        rw [degInf_monomial_mul hp5 hη _ _ hr hs, hdeg₀, hdu, hdv]
        have hle_u : termDeg p (coeffE hp2 r u) r ≤ termDeg p (coeffE hp2 r₀ u) r₀ := by
          by_cases hrr : r = r₀
          · subst hrr; exact le_rfl
          · exact (hmax_u r hr hrr).le
        have hle_v : termDeg p (coeffE hp2 s v) s ≤ termDeg p (coeffE hp2 s₀ v) s₀ := by
          by_cases hss : s = s₀
          · subst hss; exact le_rfl
          · exact (hmax_v s hs hss).le
        by_cases hcu : coeffE hp2 r u = 0
        · rw [hcu, termDeg_zero, WithBot.bot_add, termDeg_of_ne_zero hc_r₀, termDeg_of_ne_zero hc_s₀]
          exact WithBot.bot_lt_coe _
        · by_cases hcv : coeffE hp2 s v = 0
          · rw [hcv, termDeg_zero, WithBot.add_bot, termDeg_of_ne_zero hc_r₀, termDeg_of_ne_zero hc_s₀]
            exact WithBot.bot_lt_coe _
          · rw [termDeg_of_ne_zero hcu, termDeg_of_ne_zero hcv,
              termDeg_of_ne_zero hc_r₀, termDeg_of_ne_zero hc_s₀]
            have hle_u' : p * (EllipticCoordRing.normPoly (coeffE hp2 r u)).natDegree + 3 * r ≤
                p * (EllipticCoordRing.normPoly (coeffE hp2 r₀ u)).natDegree + 3 * r₀ := by
              rw [termDeg_of_ne_zero hcu, termDeg_of_ne_zero hc_r₀] at hle_u; exact_mod_cast hle_u
            have hle_v' : p * (EllipticCoordRing.normPoly (coeffE hp2 s v)).natDegree + 3 * s ≤
                p * (EllipticCoordRing.normPoly (coeffE hp2 s₀ v)).natDegree + 3 * s₀ := by
              rw [termDeg_of_ne_zero hcv, termDeg_of_ne_zero hc_s₀] at hle_v; exact_mod_cast hle_v
            by_cases hrr : r = r₀
            · have hss : s ≠ s₀ := fun e => hne (Prod.ext hrr e)
              have hlt_v := hmax_v s hs hss
              rw [termDeg_of_ne_zero hcv, termDeg_of_ne_zero hc_s₀] at hlt_v
              have hlt_v' : p * (EllipticCoordRing.normPoly (coeffE hp2 s v)).natDegree + 3 * s <
                  p * (EllipticCoordRing.normPoly (coeffE hp2 s₀ v)).natDegree + 3 * s₀ := by
                exact_mod_cast hlt_v
              exact_mod_cast (by omega :
                (p * (EllipticCoordRing.normPoly (coeffE hp2 r u)).natDegree + 3 * r) +
                (p * (EllipticCoordRing.normPoly (coeffE hp2 s v)).natDegree + 3 * s) <
                (p * (EllipticCoordRing.normPoly (coeffE hp2 r₀ u)).natDegree + 3 * r₀) +
                (p * (EllipticCoordRing.normPoly (coeffE hp2 s₀ v)).natDegree + 3 * s₀))
            · have hlt_u := hmax_u r hr hrr
              rw [termDeg_of_ne_zero hcu, termDeg_of_ne_zero hc_r₀] at hlt_u
              have hlt_u' : p * (EllipticCoordRing.normPoly (coeffE hp2 r u)).natDegree + 3 * r <
                  p * (EllipticCoordRing.normPoly (coeffE hp2 r₀ u)).natDegree + 3 * r₀ := by
                exact_mod_cast hlt_u
              exact_mod_cast (by omega :
                (p * (EllipticCoordRing.normPoly (coeffE hp2 r u)).natDegree + 3 * r) +
                (p * (EllipticCoordRing.normPoly (coeffE hp2 s v)).natDegree + 3 * s) <
                (p * (EllipticCoordRing.normPoly (coeffE hp2 r₀ u)).natDegree + 3 * r₀) +
                (p * (EllipticCoordRing.normPoly (coeffE hp2 s₀ v)).natDegree + 3 * s₀))
      have hsum_rest_lt :
          degInf hp2 (∑ rs ∈ (Finset.range p ×ˢ Finset.range p).erase (r₀, s₀), term rs) <
            degInf hp2 (term (r₀, s₀)) := by
        have hsub : ∀ T : Finset (ℕ × ℕ),
            (∀ rs ∈ T, degInf hp2 (term rs) < degInf hp2 (term (r₀, s₀))) →
            degInf hp2 (∑ rs ∈ T, term rs) < degInf hp2 (term (r₀, s₀)) := by
          intro T hT
          induction T using Finset.induction with
          | empty =>
            rw [Finset.sum_empty, degInf_zero]
            cases hd : degInf hp2 (term (r₀, s₀)) with
            | bot => exact absurd hd hdeg₀_ne_bot
            | coe n => exact WithBot.bot_lt_coe n
          | insert x t hx ih =>
            rw [Finset.sum_insert hx]
            exact (degInf_add_le hp2 _ _).trans_lt
              (max_lt (hT x (Finset.mem_insert_self x t))
                (ih fun y hy => hT y (Finset.mem_insert_of_mem hy)))
        exact hsub _ hrest_lt
      rw [hprod_eq, ← Finset.add_sum_erase _ term hmem₀, degInf_add_eq_left_of_lt hp2 hsum_rest_lt, hdeg₀]

theorem isDomain_of_ne_zero [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hη : η ≠ 0) :
    IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := by
  have hp2 : 2 ≤ p := by omega
  have h10 : (1 : ArtinSchreierEllipticRing p F a b ξ η c) ≠ 0 := by
    intro h
    have h0 := congrArg (coeffE hp2 0) h
    have h1 : (1 : ArtinSchreierEllipticRing p F a b ξ η c) = embed p a b ξ η c 1 := (map_one _).symm
    rw [h1, coeffE_embed, ite_eq_left rfl, coeffE_zero] at h0
    exact one_ne_zero (congrArg EllipticCoordRing.fst h0)
  have : Nontrivial (ArtinSchreierEllipticRing p F a b ξ η c) := ⟨⟨1, 0, h10⟩⟩
  have : NoZeroDivisors (ArtinSchreierEllipticRing p F a b ξ η c) := ⟨fun {u v} huv => by
    by_contra hnot
    push Not at hnot
    have hdm := degInf_mul (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c) hp5 hη u v
    rw [huv, degInf_zero] at hdm
    have hu_ne : degInf hp2 u ≠ ⊥ := mt (degInf_eq_bot_iff hp2 u).mp hnot.1
    have hv_ne : degInf hp2 v ≠ ⊥ := mt (degInf_eq_bot_iff hp2 v).mp hnot.2
    cases h1 : degInf hp2 u with
    | bot => exact hu_ne h1
    | coe n₁ =>
      cases h2 : degInf hp2 v with
      | bot => exact hv_ne h2
      | coe n₂ => rw [h1, h2] at hdm; exact WithBot.bot_ne_coe hdm⟩
  exact NoZeroDivisors.to_isDomain _

/-- `[ADVANCE]` **Concrete `BombieriCurveRing` Instance on `ArtinSchreierEllipticRing` (`y² = x³ + a x + b`,
`t^p - t = ξ x + η y + c`)!** -/
noncomputable def toBombieriCurveRing [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hη : η ≠ 0) :
    letI : IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := isDomain_of_ne_zero hp5 hη
    BombieriCurveRing F (ArtinSchreierEllipticRing p F a b ξ η c) := by
  have hp2 : 2 ≤ p := by omega
  letI : IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := isDomain_of_ne_zero hp5 hη
  refine
    { degInf := degInf hp2
      degInf_zero := degInf_zero hp2
      degInf_eq_bot_iff := degInf_eq_bot_iff hp2
      degInf_add_le := degInf_add_le hp2
      degInf_mul := degInf_mul hp5 hη
      degInf_algebraMap := fun s hs => degInf_algebraMap hp2 hs
      degInf_cancel := ?_ }
  intro u v n hu hv
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, degInf_zero] at hu; exact WithBot.bot_ne_coe hu
  have hv_ne : v ≠ 0 := fun h0 => by rw [h0, degInf_zero] at hv; exact WithBot.bot_ne_coe hv
  obtain ⟨r₁, hr₁, hcu, hdu, hmax_u⟩ := exists_unique_max_coord hp5 hu_ne
  obtain ⟨r₂, hr₂, hcv, hdv, hmax_v⟩ := exists_unique_max_coord hp5 hv_ne
  rw [hu, termDeg_of_ne_zero hcu] at hdu
  rw [hv, termDeg_of_ne_zero hcv] at hdv
  have hsep := residue_sep_mod_p hp5 hr₁ hr₂ ((WithBot.coe_injective hdu).symm.trans (WithBot.coe_injective hdv))
  rcases hsep with ⟨rfl, hd_eq⟩
  set d := (EllipticCoordRing.normPoly (coeffE hp2 r₁ u)).natDegree
  let _ : IsDomain (EllipticCoordRing F 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  let BE := EllipticCoordRing.toBombieriCurveRing (F := F) (c_lead := 1) (a := a) (b := b) one_ne_zero
  have hNu : BE.degInf (coeffE hp2 r₁ u) = (d : ℕ) :=
    degree_eq_natDegree (mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hcu)
  have hNv : BE.degInf (coeffE hp2 r₁ v) = (d : ℕ) := by
    rw [hd_eq]
    exact degree_eq_natDegree (mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hcv)
  obtain ⟨s, hs_lt⟩ := BE.degInf_cancel (coeffE hp2 r₁ u) (coeffE hp2 r₁ v) d hNu hNv
  refine ⟨s, ?_⟩
  unfold degInf
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun r hr => ?_
  have hr_lt : r < p := Finset.mem_range.mp hr
  rw [coeffE_sub, coeffE_smul_F]
  by_cases hrr : r = r₁
  · subst hrr
    by_cases h0 : coeffE hp2 r u - s • coeffE hp2 r v = 0
    · rw [h0, termDeg_zero]; exact WithBot.bot_lt_coe n
    · rw [termDeg_of_ne_zero h0]
      have hNsub : EllipticCoordRing.normPoly (coeffE hp2 r u - s • coeffE hp2 r v) ≠ 0 :=
        mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp h0
      have hlt_nat : (EllipticCoordRing.normPoly (coeffE hp2 r u - s • coeffE hp2 r v)).natDegree < d := by
        change (EllipticCoordRing.normPoly _).degree < (d : ℕ) at hs_lt
        rw [degree_eq_natDegree hNsub] at hs_lt
        exact WithBot.coe_lt_coe.mp hs_lt
      have hn_eq : n = p * d + 3 * r := WithBot.coe_injective hdu
      exact WithBot.coe_lt_coe.mpr (by nlinarith)
  · have hlt_u : termDeg p (coeffE hp2 r u) r < (n : ℕ) := by
      have h := hmax_u r hr_lt hrr
      rwa [termDeg_of_ne_zero hcu, ← hdu] at h
    have hlt_v : termDeg p (coeffE hp2 r v) r < (n : ℕ) := by
      have h := hmax_v r hr_lt hrr
      rwa [termDeg_of_ne_zero hcv, ← hdv] at h
    rw [sub_eq_add_neg]
    have hneg : -(s • coeffE hp2 r v) = (-s) • coeffE hp2 r v := by simp
    rw [hneg]
    exact (termDeg_add_le p r _ _).trans_lt
      (max_lt hlt_u ((termDeg_smul_F_le p r (-s) _).trans_lt hlt_v))

/-- Explicit gap set of the Artin–Schreier elliptic semigroup `{p d + 3 r : d ≠ 1, 0 ≤ r < p}`:
`{p + 3 r : r < p} ∪ {3 r - p : r < p, p ≤ 3 r} ∪ {3 r - 2 p : r < p, 2 p ≤ 3 r}`. -/
def asEllGaps (p : ℕ) : Finset ℕ :=
  (Finset.range p).image (fun r => p + 3 * r) ∪
  (((Finset.range p).filter (fun r => p ≤ 3 * r)).image (fun r => 3 * r - p) ∪
   ((Finset.range p).filter (fun r => 2 * p ≤ 3 * r)).image (fun r => 3 * r - 2 * p))

/-- Exact genus `g = 2 p - 1`: `(asEllGaps p).card ≤ 2 * p - 1` (in fact EQUAL!). -/
theorem asEllGaps_card_eq [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (asEllGaps p).card = 2 * p - 1 := by
  let A0 := (Finset.range p).image (fun r => p + 3 * r)
  let A1 := ((Finset.range p).filter (fun r => p ≤ 3 * r)).image (fun r => 3 * r - p)
  let A2 := ((Finset.range p).filter (fun r => 2 * p ≤ 3 * r)).image (fun r => 3 * r - 2 * p)
  have hA0_card : A0.card = p := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by omega), Finset.card_range]
  have hA1_card : A1.card = ((Finset.range p).filter (fun r => p ≤ 3 * r)).card := by
    refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ h => ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂; omega
  have hA2_card : A2.card = ((Finset.range p).filter (fun r => 2 * p ≤ 3 * r)).card := by
    refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ h => ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂; omega
  -- Pair `{r ∈ 1..p-1 : 3r < p}` bijectively with `{r < p : 2p ≤ 3r}` via `r ↦ p - r`!
  have h3_ndvd : ∀ r, 1 ≤ r → r < p → 3 * r ≠ p ∧ 3 * r ≠ 2 * p := fun r hr1 hrp => by
    have h3p : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
    constructor
    · intro h
      have hd : p ∣ 3 * r := ⟨1, by omega⟩
      rcases hp.out.dvd_mul.mp hd with h3 | hr
      · exact h3p h3
      · have := Nat.le_of_dvd (by omega) hr; omega
    · intro h
      have hd : p ∣ 3 * r := ⟨2, by omega⟩
      rcases hp.out.dvd_mul.mp hd with h3 | hr
      · exact h3p h3
      · have := Nat.le_of_dvd (by omega) hr; omega
  have hA2_eq_small : ((Finset.range p).filter (fun r => 2 * p ≤ 3 * r)).card =
      ((Finset.range p).filter (fun r => 1 ≤ r ∧ 3 * r < p)).card := by
    refine Finset.card_bij (fun r _ => p - r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      have hr1 : 1 ≤ r := by omega
      have hne := (h3_ndvd r hr1 hr.1).2
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨p - r, ?_, by omega⟩
      have hne := (h3_ndvd r hr.2.1 hr.1).1
      omega
  have hsum12 : A1.card + A2.card = p - 1 := by
    rw [hA1_card, hA2_card, hA2_eq_small]
    have hunion : ((Finset.range p).filter (fun r => p ≤ 3 * r)) ∪
        ((Finset.range p).filter (fun r => 1 ≤ r ∧ 3 * r < p)) =
        (Finset.range p).erase 0 := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      omega
    have hdisj : Disjoint ((Finset.range p).filter (fun r => p ≤ 3 * r))
        ((Finset.range p).filter (fun r => 1 ≤ r ∧ 3 * r < p)) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  -- Pairwise disjointness of `A0`, `A1`, `A2` via mod-`p` residue separation!
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨r₂, hr₂, heq⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have heq' : p * 0 + 3 * r₂ = p * 1 + 3 * r₁ := by omega
    have hsep := residue_sep_mod_p hp5 hr₂.1 hr₁.1 heq'
    omega
  have hdisj0_12 : Disjoint A0 (A1 ∪ A2) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx12
    rcases Finset.mem_image.mp hx0 with ⟨r₀, hr₀, rfl⟩
    have hr₀' : r₀ < p := Finset.mem_range.mp hr₀
    rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨r₁, hr₁, heq⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hr₁
      have heq' : p * 2 + 3 * r₀ = p * 0 + 3 * r₁ := by omega
      have hsep := residue_sep_mod_p hp5 hr₀' hr₁.1 heq'
      omega
    · rcases Finset.mem_image.mp hx2 with ⟨r₂, hr₂, heq⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hr₂
      have heq' : p * 3 + 3 * r₀ = p * 0 + 3 * r₂ := by omega
      have hsep := residue_sep_mod_p hp5 hr₀' hr₂.1 heq'
      omega
  change (A0 ∪ (A1 ∪ A2)).card = 2 * p - 1
  rw [Finset.card_union_of_disjoint hdisj0_12, Finset.card_union_of_disjoint hdisj12, hA0_card, hsum12]
  omega

/-- Every `n ∈ ℕ` NOT in `asEllGaps p` is attained as `degInf u = n` in `ArtinSchreierEllipticRing`! -/
theorem exists_degInf_eq_of_not_mem_asEllGaps [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {n : ℕ} (hn : n ∉ asEllGaps p) :
    ∃ u : ArtinSchreierEllipticRing p F a b ξ η c, degInf (by omega : 2 ≤ p) u = (n : ℕ) := by
  have hp2 : 2 ≤ p := by omega
  -- Find unique `r < p` with `3 * r ≡ n (mod p)`:
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd; omega
  let rZ : ZMod p := (3 : ZMod p)⁻¹ * (n : ZMod p)
  set r : ℕ := rZ.val
  have hr_lt : r < p := ZMod.val_lt rZ
  have h3r_mod : (3 : ZMod p) * (r : ZMod p) = (n : ZMod p) := by
    dsimp only [r, rZ]; rw [ZMod.natCast_zmod_val, mul_inv_cancel_left₀ h3_ne]
  have hdvd_diff : (p : ℤ) ∣ ((n : ℤ) - (3 * r : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [h3r_mod, sub_self]
  rcases hdvd_diff with ⟨k, hk⟩
  have hk_ge_m2 : -2 ≤ k := by nlinarith
  have hk_ne_m2 : k ≠ -2 := by
    intro h; subst h
    have h2p : 2 * p ≤ 3 * r := by omega
    have hn_eq : n = 3 * r - 2 * p := by omega
    apply hn; unfold asEllGaps
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, h2p⟩, hn_eq.symm⟩
  have hk_ne_m1 : k ≠ -1 := by
    intro h; subst h
    have h1p : p ≤ 3 * r := by omega
    have hn_eq : n = 3 * r - p := by omega
    apply hn; unfold asEllGaps
    refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, h1p⟩, hn_eq.symm⟩
  have hk_ne_1 : k ≠ 1 := by
    intro h; subst h
    have hn_eq : n = p + 3 * r := by omega
    apply hn; unfold asEllGaps
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
    exact ⟨r, Finset.mem_range.mpr hr_lt, hn_eq.symm⟩
  have hk_nn : 0 ≤ k := by omega
  set d : ℕ := k.toNat
  have hd_eq : n = p * d + 3 * r := by
    have hk_cast : (d : ℤ) = k := Int.toNat_of_nonneg hk_nn
    zify; nlinarith
  have hd_ne1 : d ≠ 1 := by omega
  obtain ⟨w, hw_deg⟩ := EllipticCoordRing.exists_degInf_eq (F := F) (c_lead := 1) (a := a) (b := b)
    one_ne_zero hd_ne1
  have hw_ne0 : w ≠ 0 := fun h0 => by
    rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hw_deg; exact WithBot.bot_ne_coe hw_deg
  have hw_nat : (EllipticCoordRing.normPoly w).natDegree = d := by
    rw [degree_eq_natDegree (mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hw_ne0)] at hw_deg
    exact WithBot.coe_injective hw_deg
  refine ⟨embed p a b ξ η c w * (tau p a b ξ η c) ^ r, ?_⟩
  rw [degInf_embed_mul_tau_pow hp2 w hr_lt, termDeg_of_ne_zero hw_ne0, hw_nat, ← hd_eq]

/-- `[ADVANCE]` **Exact Genus `g = 2p - 1` Riemann–Roch Lower Bound on `ArtinSchreierEllipticRing`:**
For EVERY prime `p ≥ 5`, `η ≠ 0`, and EVERY `m : ℕ`:
`m + 1 - (2 * p - 1) ≤ Module.finrank F ((toBombieriCurveRing hp5 hη).space m)`! -/
theorem asEll_finrank_ge [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hη : η ≠ 0) (m : ℕ) :
    let _ : IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := isDomain_of_ne_zero hp5 hη
    m + 1 - (2 * p - 1) ≤ Module.finrank F ((toBombieriCurveRing (p := p) (F := F) (a := a) (b := b)
      (ξ := ξ) (η := η) (c := c) hp5 hη).space m) := by
  let _ : IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := isDomain_of_ne_zero hp5 hη
  let B := toBombieriCurveRing (p := p) (F := F) (a := a) (b := b) (ξ := ξ) (η := η) (c := c) hp5 hη
  rw [(B.space_finite_and_finrank m).2.1]
  have hsub : Finset.range (m + 1) \ asEllGaps p ⊆ B.nonGaps m := by
    intro n hn
    rcases Finset.mem_sdiff.mp hn with ⟨hn_r, hn_not⟩
    exact Finset.mem_filter.mpr ⟨hn_r, exists_degInf_eq_of_not_mem_asEllGaps hp5 hn_not⟩
  have hle : (Finset.range (m + 1) \ asEllGaps p).card ≤ (B.nonGaps m).card :=
    Finset.card_le_card hsub
  have hsdiff : (Finset.range (m + 1)).card - (asEllGaps p).card ≤ (Finset.range (m + 1) \ asEllGaps p).card :=
    Finset.le_card_sdiff _ _
  rw [Finset.card_range, asEllGaps_card_eq hp5] at hsdiff
  exact hsdiff.trans hle

/-- Reverse inclusion: NO element of `asEllGaps p` is attained as `degInf u` in
`ArtinSchreierEllipticRing`! -/
theorem degInf_not_mem_asEllGaps [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (u : ArtinSchreierEllipticRing p F a b ξ η c) {n : ℕ}
    (hu : degInf (by omega : 2 ≤ p) u = (n : ℕ)) :
    n ∉ asEllGaps p := by
  have hp2 : 2 ≤ p := by omega
  have hu0 : u ≠ 0 := fun h0 => by
    rw [h0, degInf_zero hp2] at hu; exact WithBot.bot_ne_coe hu
  obtain ⟨r, hr_lt, hcr_ne, hr_eq, _⟩ := exists_unique_max_coord hp5 hu0
  set d : ℕ := (EllipticCoordRing.normPoly (coeffE hp2 r u)).natDegree
  have hn_eq : n = p * d + 3 * r := by
    have h1 : ((n : ℕ) : WithBot ℕ) = ((p * d + 3 * r : ℕ) : WithBot ℕ) := by
      rw [← hu, hr_eq, termDeg_of_ne_zero hcr_ne]
    exact WithBot.coe_injective h1
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    apply EllipticCoordRing.degInf_ne_one one_ne_zero (coeffE hp2 r u)
    rw [Polynomial.degree_eq_natDegree (mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hcr_ne)]
    exact congrArg (Nat.cast : ℕ → WithBot ℕ) hd1
  intro hmem
  unfold asEllGaps at hmem
  rcases Finset.mem_union.mp hmem with h0 | h12
  · rcases Finset.mem_image.mp h0 with ⟨r₀, hr₀, hEq⟩
    have hr₀_lt : r₀ < p := Finset.mem_range.mp hr₀
    have hsep := residue_sep_mod_p hp5 hr_lt hr₀_lt (by omega : p * d + 3 * r = p * 1 + 3 * r₀)
    exact hd_ne1 hsep.2
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, hEq⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hr₁
      have hsep := residue_sep_mod_p hp5 hr_lt hr₁.1
        (by rw [mul_add, mul_one]; omega : p * (d + 1) + 3 * r = p * 0 + 3 * r₁)
      omega
    · rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, hEq⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hr₂
      have hsep := residue_sep_mod_p hp5 hr_lt hr₂.1
        (by rw [mul_add, mul_comm p 2]; omega : p * (d + 2) + 3 * r = p * 0 + 3 * r₂)
      omega

/-- Exact largest Weierstrass gap `4 p - 3 = 2 g - 1` of `ArtinSchreierEllipticRing`. -/
theorem asEllGaps_max_eq (hp5 : 5 ≤ p) :
    4 * p - 3 ∈ asEllGaps p ∧ ∀ n ∈ asEllGaps p, n ≤ 4 * p - 3 := by
  constructor
  · unfold asEllGaps
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
    exact ⟨p - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro n hn
    unfold asEllGaps at hn
    rcases Finset.mem_union.mp hn with h0 | h12
    · rcases Finset.mem_image.mp h0 with ⟨r, hr, rfl⟩
      have := Finset.mem_range.mp hr; omega
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨r, hr, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hr; omega
      · rcases Finset.mem_image.mp h2 with ⟨r, hr, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hr; omega

/-- Exact non-gap set of `ArtinSchreierEllipticRing`: `nonGaps m = range (m + 1) \ asEllGaps p`. -/
theorem asEll_nonGaps_eq_sdiff [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hη : η ≠ 0) (m : ℕ) :
    let _ : IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := isDomain_of_ne_zero hp5 hη
    (toBombieriCurveRing (p := p) (F := F) (a := a) (b := b)
      (ξ := ξ) (η := η) (c := c) hp5 hη).nonGaps m =
      Finset.range (m + 1) \ asEllGaps p := by
  let _ : IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := isDomain_of_ne_zero hp5 hη
  ext n
  simp only [BombieriCurveRing.nonGaps, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hn_r, u, hu⟩
    exact ⟨hn_r, degInf_not_mem_asEllGaps hp5 u hu⟩
  · rintro ⟨hn_r, hn_not⟩
    exact ⟨hn_r, exists_degInf_eq_of_not_mem_asEllGaps hp5 hn_not⟩

/-- `[ADVANCE]` **Exact Eventual Riemann–Roch Equality (`g = 2 p - 1`, `m ≥ 4 p - 3`):**
For EVERY prime `p ≥ 5`, `η ≠ 0`, and EVERY `m ≥ 4 * p - 3`:
`Module.finrank F ((toBombieriCurveRing hp5 hη).space m) = m + 1 - (2 * p - 1)`! -/
theorem asEll_finrank_eq_of_ge [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hη : η ≠ 0)
    {m : ℕ} (hm : 4 * p - 3 ≤ m) :
    let _ : IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := isDomain_of_ne_zero hp5 hη
    Module.finrank F ((toBombieriCurveRing (p := p) (F := F) (a := a) (b := b)
      (ξ := ξ) (η := η) (c := c) hp5 hη).space m) = m + 1 - (2 * p - 1) := by
  let _ : IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := isDomain_of_ne_zero hp5 hη
  let B := toBombieriCurveRing (p := p) (F := F) (a := a) (b := b) (ξ := ξ) (η := η) (c := c) hp5 hη
  rw [(B.space_finite_and_finrank m).2.1, asEll_nonGaps_eq_sdiff hp5 hη m]
  have hsub : asEllGaps p ⊆ Finset.range (m + 1) := fun n hn =>
    Finset.mem_range.mpr (by have := (asEllGaps_max_eq hp5).2 n hn; omega)
  have hcard_union := Finset.card_union_of_disjoint
    (s := Finset.range (m + 1) \ asEllGaps p) (t := asEllGaps p) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hsub, Finset.card_range, asEllGaps_card_eq hp5] at hcard_union
  omega

/-- Point evaluation `ev_{(x, y, t)} : ArtinSchreierEllipticRing →ₐ[F] F` for any affine point
`(x, y, t)` on `y² = x³ + a x + b, t^p - t = ξ x + η y + c`. -/
noncomputable def evalAlgHom {x y t : F}
    (hxy : y ^ 2 = x ^ 3 + a * x + b)
    (ht : t ^ p - t = ξ * x + η * y + c) :
    ArtinSchreierEllipticRing p F a b ξ η c →ₐ[F] F :=
  AdjoinRoot.liftAlgHom (asPoly p a b ξ η c)
    (EllipticCoordRing.evalAlgHom (F := F) (c_lead := 1) (a := a) (b := b) (x := x) (y := y)
      (by simpa using hxy))
    t (by
      unfold asPoly asGamma
      simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      change t ^ p - t - ((C ξ * X + C c).eval x + y * (C η).eval x) = 0
      simp only [eval_add, eval_mul, eval_C, eval_X]
      linear_combination ht)

lemma evalAlgHom_embed {x y t : F}
    (hxy : y ^ 2 = x ^ 3 + a * x + b) (ht : t ^ p - t = ξ * x + η * y + c)
    (w : EllipticCoordRing F 1 a b) :
    evalAlgHom (p := p) hxy ht (embed p a b ξ η c w) = w.fst.eval x + y * w.snd.eval x := by
  unfold evalAlgHom embed
  exact AdjoinRoot.liftAlgHom_of (asPoly p a b ξ η c)
    (EllipticCoordRing.evalAlgHom (F := F) (c_lead := 1) (a := a) (b := b) (x := x) (y := y)
      (by simpa using hxy)) t _ w

lemma evalAlgHom_tau {x y t : F}
    (hxy : y ^ 2 = x ^ 3 + a * x + b) (ht : t ^ p - t = ξ * x + η * y + c) :
    evalAlgHom (p := p) hxy ht (tau p a b ξ η c) = t := by
  unfold evalAlgHom tau
  exact AdjoinRoot.liftAlgHom_root (asPoly p a b ξ η c)
    (EllipticCoordRing.evalAlgHom (F := F) (c_lead := 1) (a := a) (b := b) (x := x) (y := y)
      (by simpa using hxy)) t _

lemma evalAlgHom_injective {x₁ y₁ t₁ x₂ y₂ t₂ : F}
    (hxy₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b) (ht₁ : t₁ ^ p - t₁ = ξ * x₁ + η * y₁ + c)
    (hxy₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b) (ht₂ : t₂ ^ p - t₂ = ξ * x₂ + η * y₂ + c)
    (heq : evalAlgHom (p := p) hxy₁ ht₁ = evalAlgHom (p := p) hxy₂ ht₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ t₁ = t₂ := by
  have hx := congrArg (fun φ : ArtinSchreierEllipticRing p F a b ξ η c →ₐ[F] F =>
    φ (embed p a b ξ η c ⟨X, 0⟩)) heq
  have hy := congrArg (fun φ : ArtinSchreierEllipticRing p F a b ξ η c →ₐ[F] F =>
    φ (embed p a b ξ η c ⟨0, 1⟩)) heq
  have ht := congrArg (fun φ : ArtinSchreierEllipticRing p F a b ξ η c →ₐ[F] F =>
    φ (tau p a b ξ η c)) heq
  simp only [evalAlgHom_embed, evalAlgHom_tau, eval_X, eval_zero, eval_one, mul_zero, mul_one,
    add_zero, zero_add] at hx hy ht
  exact ⟨hx, hy, ht⟩

end ArtinSchreierEllipticRing

end Section2ArtinSchreierEllipticRing

/-! ## Section 3 (Front 1B): Artin–Schreier Galois Norm, Formal `PowerSeries F` Bézout
    Zero-Counting, & Unconditional Bombieri Upper Bound `|C_c(𝔽_{p^{2k}})| ≤ p^{2k} + (4p - 1) p^k - 1` -/

section Section3GaloisNormAndBezout

open scoped Classical

namespace ArtinSchreierEllipticRing

variable {p : ℕ} {F : Type*} [Field F] {a b ξ η c : F}

/-- The Artin–Schreier Galois automorphism `σ_j : R_c →ₐ[E₀] R_c` sending `τ ↦ τ + j`
for every `j : ZMod p` (in characteristic `p`). -/
noncomputable def galoisAut [hp : Fact p.Prime] [CharP F p] (j : ZMod p) :
    ArtinSchreierEllipticRing p F a b ξ η c →ₐ[EllipticCoordRing F 1 a b]
      ArtinSchreierEllipticRing p F a b ξ η c :=
  AdjoinRoot.liftAlgHom (asPoly p a b ξ η c)
    (Algebra.ofId (EllipticCoordRing F 1 a b) (ArtinSchreierEllipticRing p F a b ξ η c))
    (tau p a b ξ η c + algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c) (j.val : F))
    (by
      have hcharR : CharP (ArtinSchreierEllipticRing p F a b ξ η c) p := by
        have hinj : Function.Injective (algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c)) := by
          intro r s hrs
          have h1 : embed p a b ξ η c (algebraMap F (EllipticCoordRing F 1 a b) r) =
              embed p a b ξ η c (algebraMap F (EllipticCoordRing F 1 a b) s) := hrs
          have h2 := embed_injective (by have := hp.out.two_le; omega) h1
          have h3 := congrArg EllipticCoordRing.fst h2
          change (C r : F[X]) = C s at h3
          exact C_injective h3
        exact charP_of_injective_algebraMap hinj p
      have hj_pow : (algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c) (j.val : F)) ^ p =
          algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c) (j.val : F) := by
        rw [← map_pow]
        congr 1
        have hnat : ((j.val : F) ^ p) = (((j.val ^ p : ℕ) : F)) := by push_cast; rfl
        have hfermat : (j.val : ZMod p) ^ p = (j.val : ZMod p) := ZMod.pow_card _
        have hdvd : (p : ℕ) ∣ (j.val ^ p - j.val) := by
          have hle : j.val ≤ j.val ^ p := Nat.le_self_pow hp.out.ne_zero j.val
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, hfermat, sub_self]
        have hle : j.val ≤ j.val ^ p := Nat.le_self_pow hp.out.ne_zero j.val
        have hzero : ((j.val ^ p - j.val : ℕ) : F) = 0 :=
          (CharP.cast_eq_zero_iff F p _).mpr hdvd
        rw [Nat.cast_sub hle, Nat.cast_pow] at hzero
        exact sub_eq_zero.mp hzero
      have hev : eval₂ (Algebra.ofId (EllipticCoordRing F 1 a b) (ArtinSchreierEllipticRing p F a b ξ η c)).toRingHom
          (tau p a b ξ η c + algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c) (j.val : F))
          (X ^ p - X - C (asGamma a b ξ η c)) = 0 := by
        simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
        rw [add_pow_char, hj_pow]
        change (tau p a b ξ η c) ^ p + _ - (tau p a b ξ η c + _) -
          embed p a b ξ η c (asGamma a b ξ η c) = 0
        linear_combination tau_pow_p_sub_tau (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c)
      exact hev)

lemma galoisAut_embed [Fact p.Prime] [CharP F p] (j : ZMod p) (w : EllipticCoordRing F 1 a b) :
    galoisAut (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c) j (embed p a b ξ η c w) =
      embed p a b ξ η c w :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ w

lemma galoisAut_tau [Fact p.Prime] [CharP F p] (j : ZMod p) :
    galoisAut (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c) j (tau p a b ξ η c) =
      tau p a b ξ η c + algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c) (j.val : F) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma galoisAut_algebraMap [Fact p.Prime] [CharP F p] (j : ZMod p) (s : F) :
    galoisAut (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c) j
      (algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c) s) =
      algebraMap F (ArtinSchreierEllipticRing p F a b ξ η c) s :=
  galoisAut_embed j (algebraMap F (EllipticCoordRing F 1 a b) s)

lemma galoisAut_comp [hp : Fact p.Prime] [CharP F p] (j₁ j₂ : ZMod p)
    (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    galoisAut j₁ (galoisAut j₂ u) = galoisAut (j₁ + j₂) u := by
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [eq_sum_coeffE hp2 u]
  simp only [map_sum, map_mul, map_pow, map_add, galoisAut_embed, galoisAut_tau, galoisAut_algebraMap]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 2
  rw [add_assoc, ← map_add]
  congr 2
  have hmod : (j₁ + j₂).val = (j₁.val + j₂.val) % p := ZMod.val_add j₁ j₂
  have hcast : (((j₁ + j₂).val : ℕ) : F) = (j₁.val : F) + (j₂.val : F) := by
    rw [hmod]
    have hdiv := Nat.div_add_mod (j₁.val + j₂.val) p
    have h0 : ((p * ((j₁.val + j₂.val) / p) : ℕ) : F) = 0 := by
      rw [Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
    have hsum : ((p * ((j₁.val + j₂.val) / p) + (j₁.val + j₂.val) % p : ℕ) : F) =
        ((j₁.val + j₂.val : ℕ) : F) := congrArg Nat.cast hdiv
    rw [Nat.cast_add, h0, zero_add, Nat.cast_add] at hsum
    exact hsum
  rw [hcast]

/-- Every Galois automorphism `σ_j` preserves `degInf` identically! -/
lemma degInf_galoisAut [hp : Fact p.Prime] (hp5 : 5 ≤ p) [CharP F p] (j : ZMod p)
    (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    degInf (by omega : 2 ≤ p) (galoisAut j u) = degInf (by omega : 2 ≤ p) u := by
  have hp2 : 2 ≤ p := by omega
  -- First show `degInf (σ_j u - u) < degInf u` for `u ≠ 0` (so `degInf (σ_j u) = degInf u`)!
  by_cases hu : u = 0
  · subst hu; rw [map_zero]
  · have hlt : degInf hp2 (galoisAut j u - u) < degInf hp2 u := by
      -- Expand `σ_j u - u = ∑_{r < p} embed(u_r) * ((τ + j)^r - τ^r)`:
      have hexp : galoisAut j u - u =
          ∑ r ∈ Finset.range p, embed p a b ξ η c (coeffE hp2 r u) *
            ((tau p a b ξ η c + algebraMap F _ (j.val : F)) ^ r - (tau p a b ξ η c) ^ r) := by
        conv_lhs => rw [eq_sum_coeffE hp2 u]
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, map_pow, galoisAut_embed, galoisAut_tau, mul_sub]
      rw [hexp]
      have hterm_lt : ∀ r ∈ Finset.range p,
          degInf hp2 (embed p a b ξ η c (coeffE hp2 r u) *
            ((tau p a b ξ η c + algebraMap F _ (j.val : F)) ^ r - (tau p a b ξ η c) ^ r)) <
          degInf hp2 u := by
        intro r hr
        have hrp : r < p := Finset.mem_range.mp hr
        by_cases hcr : coeffE hp2 r u = 0
        · rw [hcr, map_zero, zero_mul, degInf_zero]
          have hne : degInf hp2 u ≠ ⊥ := mt (degInf_eq_bot_iff hp2 u).mp hu
          cases hd : degInf hp2 u with
          | bot => exact absurd hd hne
          | coe n => exact WithBot.bot_lt_coe n
        · -- Expand `(τ + j)^r - τ^r = ∑_{k ∈ range r} C(r, k) j^{r-k} τ^k`:
          have hbin : (tau p a b ξ η c + algebraMap F _ (j.val : F)) ^ r - (tau p a b ξ η c) ^ r =
              ∑ k ∈ Finset.range r,
                algebraMap F _ ((j.val : F) ^ (r - k) * (Nat.choose r k : F)) *
                  (tau p a b ξ η c) ^ k := by
            rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
              Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, map_pow, map_natCast, map_natCast]; ring
          rw [hbin, Finset.mul_sum]
          have hbound_r : termDeg p (coeffE hp2 r u) r ≤ degInf hp2 u :=
            Finset.le_sup (f := fun r => termDeg p (coeffE hp2 r u) r) hr
          have hsub_lt : ∀ T : Finset ℕ, (∀ k ∈ T, k < r) →
              degInf hp2 (∑ k ∈ T, embed p a b ξ η c (coeffE hp2 r u) *
                (algebraMap F _ ((j.val : F) ^ (r - k) * (Nat.choose r k : F)) *
                  (tau p a b ξ η c) ^ k)) < termDeg p (coeffE hp2 r u) r := by
            intro T hT
            induction T using Finset.induction with
            | empty =>
              rw [Finset.sum_empty, degInf_zero, termDeg_of_ne_zero hcr]
              exact WithBot.bot_lt_coe _
            | insert k t hkt ih =>
              rw [Finset.sum_insert hkt]
              refine (degInf_add_le hp2 _ _).trans_lt (max_lt ?_ (ih fun x hx => hT x (Finset.mem_insert_of_mem hx)))
              have hkr : k < r := hT k (Finset.mem_insert_self k t)
              have hkp : k < p := by omega
              set s : F := (j.val : F) ^ (r - k) * (Nat.choose r k : F)
              have hrew : embed p a b ξ η c (coeffE hp2 r u) *
                  (algebraMap F _ s * (tau p a b ξ η c) ^ k) =
                  embed p a b ξ η c (s • coeffE hp2 r u) * (tau p a b ξ η c) ^ k := by
                have h1 : embed p a b ξ η c (s • coeffE hp2 r u) =
                    algebraMap F _ s * embed p a b ξ η c (coeffE hp2 r u) := by
                  rw [Algebra.smul_def, map_mul]; rfl
                rw [h1]; ring
              rw [hrew, degInf_embed_mul_tau_pow hp2 _ hkp]
              have hle_s := termDeg_smul_F_le (a := a) (b := b) p k s (coeffE hp2 r u)
              refine hle_s.trans_lt ?_
              rw [termDeg_of_ne_zero hcr, termDeg_of_ne_zero hcr]
              exact WithBot.coe_lt_coe.mpr (by nlinarith)
          exact (hsub_lt (Finset.range r) fun k hk => Finset.mem_range.mp hk).trans_le hbound_r
      have hsum_lt : ∀ T : Finset ℕ,
          (∀ r ∈ T, degInf hp2 (embed p a b ξ η c (coeffE hp2 r u) *
            ((tau p a b ξ η c + algebraMap F _ (j.val : F)) ^ r - (tau p a b ξ η c) ^ r)) < degInf hp2 u) →
          degInf hp2 (∑ r ∈ T, embed p a b ξ η c (coeffE hp2 r u) *
            ((tau p a b ξ η c + algebraMap F _ (j.val : F)) ^ r - (tau p a b ξ η c) ^ r)) < degInf hp2 u := by
        intro T hT
        induction T using Finset.induction with
        | empty =>
          rw [Finset.sum_empty, degInf_zero]
          have hne : degInf hp2 u ≠ ⊥ := mt (degInf_eq_bot_iff hp2 u).mp hu
          cases hd : degInf hp2 u with
          | bot => exact absurd hd hne
          | coe n => exact WithBot.bot_lt_coe n
        | insert r t hrt ih =>
          rw [Finset.sum_insert hrt]
          exact (degInf_add_le hp2 _ _).trans_lt
            (max_lt (hT r (Finset.mem_insert_self r t)) (ih fun x hx => hT x (Finset.mem_insert_of_mem hx)))
      exact hsum_lt _ hterm_lt
    have heq : galoisAut j u = u + (galoisAut j u - u) := by ring
    rw [heq, degInf_add_eq_left_of_lt hp2 hlt]

/-- Fixed-ring theorem: `σ_1(u) = u` iff `u ∈ range(embed)` (10-line leading `τ`-coefficient proof!). -/
lemma fix_galoisAut_one_iff [hp : Fact p.Prime] (hp5 : 5 ≤ p) [CharP F p]
    (u : ArtinSchreierEllipticRing p F a b ξ η c) :
    galoisAut (1 : ZMod p) u = u ↔ ∃ w : EllipticCoordRing F 1 a b, embed p a b ξ η c w = u := by
  have hp2 : 2 ≤ p := by omega
  constructor
  · intro hfix
    suffices hall : ∀ r, 1 ≤ r → r < p → coeffE hp2 r u = 0 by
      refine ⟨coeffE hp2 0 u, ?_⟩
      conv_rhs => rw [eq_sum_coeffE hp2 u]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r hr hr0; rw [hall r (by omega) (Finset.mem_range.mp hr), map_zero, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega : 0 < p)) h0
    -- Suppose not; take the largest `k ∈ {1, ..., p - 1}` with `coeffE k u ≠ 0`!
    by_contra hnot
    push Not at hnot
    obtain ⟨r_nz, hr_ge1, hr_ltp, hcr_nz⟩ := hnot
    let S : Finset ℕ := (Finset.range p).filter fun r => 1 ≤ r ∧ coeffE hp2 r u ≠ 0
    have hS_ne : S.Nonempty := ⟨r_nz, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_ltp, hr_ge1, hcr_nz⟩⟩
    obtain ⟨k, hk_S, hk_max⟩ := Finset.exists_max_image S id hS_ne
    have hk_mem := Finset.mem_filter.mp hk_S
    have hk_ltp : k < p := Finset.mem_range.mp hk_mem.1
    have hk_ge1 : 1 ≤ k := hk_mem.2.1
    have hck_ne : coeffE hp2 k u ≠ 0 := hk_mem.2.2
    -- Look at `coeffE (k - 1) (σ_1 u - u) = 0`:
    have h1_val : ((1 : ZMod p).val : F) = 1 := by
      have : (1 : ZMod p).val = 1 := ZMod.val_one p
      rw [this, Nat.cast_one]
    have hdiff0 : galoisAut (1 : ZMod p) u - u = 0 := sub_eq_zero.mpr hfix
    have hexp : galoisAut (1 : ZMod p) u - u =
        ∑ r ∈ Finset.range (k + 1), embed p a b ξ η c (coeffE hp2 r u) *
          ((tau p a b ξ η c + 1) ^ r - (tau p a b ξ η c) ^ r) := by
      conv_lhs => rw [eq_sum_coeffE hp2 u]
      rw [map_sum, ← Finset.sum_sub_distrib]
      have hsub_rng : Finset.range (k + 1) ⊆ Finset.range p := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub_rng]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, map_pow, galoisAut_embed, galoisAut_tau, h1_val, map_one, mul_sub]
      · intro r hr hr_not
        have hr_lt : r < p := Finset.mem_range.mp hr
        have hr_gt : k < r := by simp only [Finset.mem_range] at hr_not; omega
        have hcr0 : coeffE hp2 r u = 0 := by
          by_contra hne
          have hmemS : r ∈ S := Finset.mem_filter.mpr ⟨hr, by omega, hne⟩
          have hle := hk_max r hmemS
          dsimp only [id] at hle; omega
        rw [hcr0, map_zero, zero_mul, map_zero, sub_self]
    -- Compute `coeffE (k - 1)` of the RHS: every term `r < k` has degree `< k - 1` in `τ`,
    -- while term `r = k` has `coeffE (k - 1)` equal to `(k : F) • coeffE k u`!
    have hcoeff_sum : ∀ (T : Finset ℕ) (f : ℕ → ArtinSchreierEllipticRing p F a b ξ η c),
        coeffE hp2 (k - 1) (∑ r ∈ T, f r) = ∑ r ∈ T, coeffE hp2 (k - 1) (f r) := fun T f => by
      induction T using Finset.induction with
      | empty => simp [coeffE_zero]
      | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coeffE_add, ih]
    have h0 : ∑ r ∈ Finset.range (k + 1),
        coeffE hp2 (k - 1) (embed p a b ξ η c (coeffE hp2 r u) *
          ((tau p a b ξ η c + 1) ^ r - (tau p a b ξ η c) ^ r)) = 0 := by
      rw [← hcoeff_sum, ← hexp, hdiff0, coeffE_zero]
    have hterm_val : ∀ r ∈ Finset.range (k + 1),
        coeffE hp2 (k - 1) (embed p a b ξ η c (coeffE hp2 r u) *
          ((tau p a b ξ η c + 1) ^ r - (tau p a b ξ η c) ^ r)) =
        if r = k then (k : F) • coeffE hp2 k u else 0 := by
      intro r hr
      have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hbin : (tau p a b ξ η c + 1) ^ r - (tau p a b ξ η c) ^ r =
          ∑ j ∈ Finset.range r, (Nat.choose r j : F) • (tau p a b ξ η c) ^ j := by
        rw [add_pow, Finset.sum_range_succ, Nat.choose_self, one_pow, mul_one, Nat.cast_one,
          mul_one, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one, Algebra.smul_def, map_natCast]; ring
      rw [hbin, Finset.mul_sum, hcoeff_sum]
      have hterm_j : ∀ j ∈ Finset.range r,
          coeffE hp2 (k - 1) (embed p a b ξ η c (coeffE hp2 r u) *
            ((Nat.choose r j : F) • (tau p a b ξ η c) ^ j)) =
          if k - 1 = j then (Nat.choose r j : F) • coeffE hp2 r u else 0 := fun j hj => by
        have hjp : j < p := by have := Finset.mem_range.mp hj; omega
        have hrew : embed p a b ξ η c (coeffE hp2 r u) * ((Nat.choose r j : F) • (tau p a b ξ η c) ^ j) =
            embed p a b ξ η c ((Nat.choose r j : F) • coeffE hp2 r u) * (tau p a b ξ η c) ^ j := by
          rw [mul_smul_comm, Algebra.smul_def, Algebra.smul_def, map_mul, ← mul_assoc]; rfl
        rw [hrew, coeffE_embed_mul_tau_pow hp2 _ hjp]
      rw [Finset.sum_congr rfl hterm_j]
      by_cases hrk : r = k
      · subst hrk
        rw [ite_eq_left rfl, Finset.sum_eq_single (r - 1)]
        · rw [ite_eq_left rfl, ← Nat.choose_symm (by omega : r - 1 ≤ r),
            show r - (r - 1) = 1 by omega, Nat.choose_one_right]
        · intro j _ hjk; exact ite_eq_right (fun h => absurd h.symm hjk)
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega : r - 1 < r)) hnot
      · rw [ite_eq_right hrk]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        exact ite_eq_right (by omega)
    rw [Finset.sum_congr rfl hterm_val, Finset.sum_ite_eq' _ k,
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self k))] at h0
    have hk_ne_F : (k : F) ≠ 0 := by
      intro hk0
      have hdvd : p ∣ k := (CharP.cast_eq_zero_iff F p k).mp hk0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hck0 : coeffE hp2 k u = 0 := by
      have h1 := congrArg ((k : F)⁻¹ • ·) h0
      rw [smul_smul, inv_mul_cancel₀ hk_ne_F, one_smul, smul_zero] at h1
      exact h1
    exact hck_ne hck0
  · rintro ⟨w, rfl⟩; exact galoisAut_embed 1 w

/-- Galois norm product `∏_{j : ZMod p} σ_j(W) ∈ R_c` lies in `range(embed)`. -/
lemma exists_normToEll [hp : Fact p.Prime] (hp5 : 5 ≤ p) [CharP F p]
    (W : ArtinSchreierEllipticRing p F a b ξ η c) :
    ∃ w : EllipticCoordRing F 1 a b,
      embed p a b ξ η c w = ∏ j : ZMod p, galoisAut j W := by
  refine (fix_galoisAut_one_iff hp5 _).mp ?_
  rw [map_prod]
  simp_rw [galoisAut_comp]
  exact Fintype.prod_equiv (Equiv.addLeft (1 : ZMod p)) _ _ (fun _ => rfl)

/-- Exact Artin–Schreier Galois norm `N_{R_c / E₀}(W) ∈ E₀` (`embed (normToEll W) = ∏ j, σ_j W`). -/
noncomputable def normToEll [hp : Fact p.Prime] (hp5 : 5 ≤ p) [CharP F p]
    (W : ArtinSchreierEllipticRing p F a b ξ η c) : EllipticCoordRing F 1 a b :=
  Classical.choose (exists_normToEll hp5 W)

lemma embed_normToEll [hp : Fact p.Prime] (hp5 : 5 ≤ p) [CharP F p]
    (W : ArtinSchreierEllipticRing p F a b ξ η c) :
    embed p a b ξ η c (normToEll hp5 W) = ∏ j : ZMod p, galoisAut j W :=
  Classical.choose_spec (exists_normToEll hp5 W)

/-- Exact total norm `N_{R_c / F[X]}(W) = normPoly (normToEll W) ∈ F[X]`. -/
noncomputable def normToX [hp : Fact p.Prime] (hp5 : 5 ≤ p) [CharP F p]
    (W : ArtinSchreierEllipticRing p F a b ξ η c) : F[X] :=
  EllipticCoordRing.normPoly (normToEll hp5 W)

/-- Exact degree preservation: `(normToX W).degree = degInf W`! -/
theorem normToX_degree_eq [hp : Fact p.Prime] (hp5 : 5 ≤ p) [CharP F p] (hη : η ≠ 0)
    (W : ArtinSchreierEllipticRing p F a b ξ η c) :
    (normToX hp5 W).degree = degInf (by omega : 2 ≤ p) W := by
  have hp2 : 2 ≤ p := by omega
  -- Take `degInf` of `embed (normToEll W) = ∏_{j : ZMod p} σ_j W`:
  have hprod_deg : ∀ s : Finset (ZMod p),
      degInf hp2 (∏ j ∈ s, galoisAut j W) =
        if W = 0 then (if s = ∅ then 0 else ⊥)
        else ((s.card * (degInf hp2 W).unbotD 0 : ℕ) : WithBot ℕ) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, Nat.cast_zero]
      have h1 : (1 : ArtinSchreierEllipticRing p F a b ξ η c) = algebraMap F _ 1 := (map_one _).symm
      rw [h1, degInf_algebraMap hp2 one_ne_zero]
      split_ifs <;> rfl
    | insert j t hjt ih =>
      rw [Finset.prod_insert hjt, degInf_mul hp5 hη, degInf_galoisAut hp5 j W, ih]
      by_cases hW : W = 0
      · subst hW; simp [degInf_zero]
      · rw [ite_eq_right hW, ite_eq_right hW, Finset.card_insert_of_notMem hjt]
        have hne : degInf hp2 W ≠ ⊥ := mt (degInf_eq_bot_iff hp2 W).mp hW
        cases hd : degInf hp2 W with
        | bot => exact absurd hd hne
        | coe n =>
          simp only [WithBot.unbotD_coe]
          change ((n + t.card * n : ℕ) : WithBot ℕ) = _
          congr 1; ring
  have hdeg_emb := congrArg (degInf hp2) (embed_normToEll hp5 W)
  rw [hprod_deg Finset.univ, Finset.card_univ, ZMod.card, degInf_embed] at hdeg_emb
  by_cases hW : W = 0
  · subst hW
    have huniv : (Finset.univ : Finset (ZMod p)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    rw [ite_eq_left rfl, ite_eq_right huniv] at hdeg_emb
    have hnorm0 : normToEll hp5 (0 : ArtinSchreierEllipticRing p F a b ξ η c) = 0 := by
      by_contra hne
      rw [termDeg_of_ne_zero hne] at hdeg_emb
      exact WithBot.coe_ne_bot hdeg_emb
    unfold normToX; rw [hnorm0, EllipticCoordRing.normPoly_zero, degree_zero, degInf_zero]
  · rw [ite_eq_right hW] at hdeg_emb
    have hne_bot : degInf hp2 W ≠ ⊥ := mt (degInf_eq_bot_iff hp2 W).mp hW
    have hnorm_ne : normToEll hp5 W ≠ 0 := by
      intro h0; rw [h0, termDeg_zero] at hdeg_emb; exact WithBot.bot_ne_coe hdeg_emb
    rw [termDeg_of_ne_zero hnorm_ne, mul_zero, add_zero] at hdeg_emb
    have hnat_eq : (normToX hp5 W).natDegree = (degInf hp2 W).unbotD 0 :=
      Nat.eq_of_mul_eq_mul_left hp.out.pos (WithBot.coe_injective hdeg_emb)
    have hNX_ne : normToX hp5 W ≠ 0 := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hnorm_ne
    rw [degree_eq_natDegree hNX_ne, hnat_eq]
    cases hd : degInf hp2 W with
    | bot => exact absurd hd hne_bot
    | coe n => rfl

lemma normToX_ne_zero [hp : Fact p.Prime] (hp5 : 5 ≤ p) [CharP F p] (hη : η ≠ 0)
    {W : ArtinSchreierEllipticRing p F a b ξ η c} (hW : W ≠ 0) :
    normToX hp5 W ≠ 0 := by
  intro h0
  have hd := normToX_degree_eq hp5 hη W
  rw [h0, degree_zero] at hd
  exact hW ((degInf_eq_bot_iff (by omega) W).mp hd.symm)

/-! ### 3B. Formal `PowerSeries F` Local Embeddings & Exact Bézout Zero-Counting -/

/-- Characteristic-`p` power series Frobenius identity:
`coeff n (f ^ p) = if p ∣ n then (coeff (n / p) f) ^ p else 0`! -/
lemma powerSeries_coeff_pow_char [hp : Fact p.Prime] [CharP F p] (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff n (f ^ p) = if p ∣ n then (PowerSeries.coeff (n / p) f) ^ p else 0 := by
  have hcharPS : CharP (PowerSeries F) p :=
    charP_of_injective_algebraMap (PowerSeries.C : F →+* PowerSeries F).injective p
  let q : PowerSeries F :=
    ∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k
  have hq_coeff : ∀ m < n + 1, PowerSeries.coeff m q = PowerSeries.coeff m f := fun m hm => by
    dsimp only [q]
    rw [map_sum]
    rw [Finset.sum_eq_single m]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro k _ hkm
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hkm), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  have hdvd : PowerSeries.X ^ (n + 1) ∣ f - q := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm; rw [map_sub, hq_coeff m hm, sub_self]
  rcases hdvd with ⟨h, hh⟩
  have hf_eq : f = q + PowerSeries.X ^ (n + 1) * h := by linear_combination hh
  have hfp : f ^ p = q ^ p + PowerSeries.X ^ ((n + 1) * p) * h ^ p := by
    rw [hf_eq, add_pow_char, mul_pow, ← pow_mul]
  have htail0 : PowerSeries.coeff n (PowerSeries.X ^ ((n + 1) * p) * h ^ p) = 0 := by
    have hd : PowerSeries.X ^ ((n + 1) * p) ∣ PowerSeries.X ^ ((n + 1) * p) * h ^ p := dvd_mul_right _ _
    exact (PowerSeries.X_pow_dvd_iff.mp hd) n (by nlinarith [hp.out.pos])
  rw [hfp, map_add, htail0, add_zero]
  have hsum_pow : ∀ (s : Finset ℕ) (g : ℕ → PowerSeries F),
      (∑ k ∈ s, g k) ^ p = ∑ k ∈ s, (g k) ^ p := fun s g => by
    induction s using Finset.induction with
    | empty => simp [zero_pow hp.out.ne_zero]
    | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_pow_char, ih]
  have hqp : q ^ p = ∑ k ∈ Finset.range (n + 1),
      PowerSeries.C ((PowerSeries.coeff k f) ^ p) * PowerSeries.X ^ (k * p) := by
    dsimp only [q]
    rw [hsum_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [hqp, map_sum]
  by_cases hdiv : p ∣ n
  · rw [ite_eq_left hdiv]
    have hlt : n / p < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self n p)
    have hmul : (n / p) * p = n := Nat.div_mul_cancel hdiv
    rw [Finset.sum_eq_single (n / p)]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hmul, ite_eq_left rfl, mul_one]
    · intro k _ hkne
      have hne : n ≠ k * p := fun e => hkne (by rw [← hmul] at e; exact Nat.eq_of_mul_eq_mul_right hp.out.pos e.symm)
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · rw [ite_eq_right hdiv]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : n ≠ k * p := fun e => hdiv ⟨k, by linarith⟩
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]

/-- Universal 1-line Artin–Schreier power-series lift `t(u) ∈ F[[u]]` solving `t^p - t = Γ`
with `t(0) = t₀` whenever `t₀^p - t₀ = Γ(0)`! -/
private noncomputable def psASCoeff (p : ℕ) (hp : 2 ≤ p) (Γ : PowerSeries F) (t₀ : F) : ℕ → F
  | 0 => t₀
  | n + 1 =>
    (if p ∣ n + 1 then (psASCoeff p hp Γ t₀ ((n + 1) / p)) ^ p else 0) - PowerSeries.coeff (n + 1) Γ
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

lemma exists_powerSeries_artinSchreier_root [hp : Fact p.Prime] [CharP F p]
    (Γ : PowerSeries F) (t₀ : F) (ht₀ : t₀ ^ p - t₀ = PowerSeries.constantCoeff Γ) :
    ∃ T : PowerSeries F, PowerSeries.constantCoeff T = t₀ ∧ T ^ p - T = Γ := by
  have hp2 : 2 ≤ p := hp.out.two_le
  let T : PowerSeries F := PowerSeries.mk (psASCoeff p hp2 Γ t₀)
  refine ⟨T, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, psASCoeff]
  · apply PowerSeries.ext
    intro n
    rw [map_sub, powerSeries_coeff_pow_char]
    cases n with
    | zero =>
      have h0 : p ∣ 0 := dvd_zero p
      rw [ite_eq_left h0, Nat.zero_div, PowerSeries.coeff_mk, psASCoeff,
        PowerSeries.coeff_zero_eq_constantCoeff, ht₀]
    | succ m =>
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, psASCoeff]
      split_ifs <;> ring

/-- Helper: if `f - g` is divisible by `X ^ n` and `X ∣ f` and `X ∣ g`, then
`coeff n (f^2) = coeff n (g^2)` and `coeff n (f^3) = coeff n (g^3)`. -/
private lemma ps_coeff_pow2_eq_of_trunc {f g : PowerSeries F} {n : ℕ}
    (hdiff : PowerSeries.X ^ n ∣ f - g) (hf0 : PowerSeries.constantCoeff f = 0)
    (hg0 : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff n (f ^ 2) = PowerSeries.coeff n (g ^ 2) ∧
    PowerSeries.coeff n (f ^ 3) = PowerSeries.coeff n (g ^ 3) := by
  have hX_fg : PowerSeries.X ∣ f + g := by
    rw [← pow_one PowerSeries.X, PowerSeries.X_pow_dvd_iff]
    intro m hm; have : m = 0 := by omega
    subst this; rw [PowerSeries.coeff_zero_eq_constantCoeff, map_add, hf0, hg0, add_zero]
  have h2 : PowerSeries.X ^ (n + 1) ∣ f ^ 2 - g ^ 2 := by
    rw [show f ^ 2 - g ^ 2 = (f - g) * (f + g) by ring, pow_succ]
    exact mul_dvd_mul hdiff hX_fg
  have hX_sq : PowerSeries.X ∣ f ^ 2 + f * g + g ^ 2 := by
    rw [← pow_one PowerSeries.X, PowerSeries.X_pow_dvd_iff]
    intro m hm; have : m = 0 := by omega
    subst this; rw [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_add, map_pow, map_mul,
      map_pow, hf0, hg0]; ring
  have h3 : PowerSeries.X ^ (n + 1) ∣ f ^ 3 - g ^ 3 := by
    rw [show f ^ 3 - g ^ 3 = (f - g) * (f ^ 2 + f * g + g ^ 2) by ring, pow_succ]
    exact mul_dvd_mul hdiff hX_sq
  exact ⟨sub_eq_zero.mp (by rw [← map_sub]; exact (PowerSeries.X_pow_dvd_iff.mp h2) n (Nat.lt_succ_self n)),
         sub_eq_zero.mp (by rw [← map_sub]; exact (PowerSeries.X_pow_dvd_iff.mp h3) n (Nat.lt_succ_self n))⟩

/-- Recursive square-root power series `y(u) = y₀ + δ(u) ∈ F[[u]]` solving `y(u)² = A(u)`
whenever `A(0) = y₀²`, `y₀ ≠ 0`, `2 ≠ 0`! -/
private noncomputable def psSqrtDeltaCoeff (A : PowerSeries F) (y₀ : F) : ℕ → F
  | 0 => 0
  | n + 1 =>
    (2 * y₀)⁻¹ * (PowerSeries.coeff (n + 1) A -
      PowerSeries.coeff (n + 1)
        ((∑ k ∈ (Finset.range (n + 1)).attach,
          PowerSeries.C (psSqrtDeltaCoeff A y₀ k.1) * PowerSeries.X ^ k.1) ^ 2))
termination_by n => n
decreasing_by have := Finset.mem_range.mp k.2; omega

lemma exists_powerSeries_sqrt (h2 : (2 : F) ≠ 0) (A : PowerSeries F) (y₀ : F) (hy₀ : y₀ ≠ 0)
    (hA0 : PowerSeries.constantCoeff A = y₀ ^ 2) :
    ∃ Y : PowerSeries F, PowerSeries.constantCoeff Y = y₀ ∧ Y ^ 2 = A := by
  let δ : PowerSeries F := PowerSeries.mk (psSqrtDeltaCoeff A y₀)
  let Y : PowerSeries F := PowerSeries.C y₀ + δ
  have hδ0 : PowerSeries.constantCoeff δ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, psSqrtDeltaCoeff]
  refine ⟨Y, ?_, ?_⟩
  · dsimp only [Y]; rw [map_add, PowerSeries.constantCoeff_C, hδ0, add_zero]
  · apply PowerSeries.ext
    intro n
    dsimp only [Y]
    rw [show (PowerSeries.C y₀ + δ) ^ 2 = PowerSeries.C (y₀ ^ 2) + PowerSeries.C (2 * y₀) * δ + δ ^ 2 by
      rw [map_pow, map_mul, map_ofNat]; ring]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff,
        map_add, map_add, PowerSeries.constantCoeff_C, map_mul, hδ0, mul_zero, add_zero,
        map_pow, hδ0, zero_pow two_ne_zero, add_zero, hA0]
    | succ m =>
      rw [map_add, map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m), zero_add,
        PowerSeries.coeff_C_mul]
      let g : PowerSeries F := ∑ k ∈ (Finset.range (m + 1)).attach,
        PowerSeries.C (psSqrtDeltaCoeff A y₀ k.1) * PowerSeries.X ^ k.1
      have hg_coeff : ∀ j < m + 1, PowerSeries.coeff j g = PowerSeries.coeff j δ := fun j hj => by
        dsimp only [g]; rw [map_sum]
        rw [Finset.sum_eq_single ⟨j, Finset.mem_range.mpr hj⟩]
        · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one, PowerSeries.coeff_mk]
        · intro k _ hkj
          have hne : j ≠ k.1 := fun e => hkj (Subtype.ext e.symm)
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      have hg0 : PowerSeries.constantCoeff g = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hg_coeff 0 (Nat.succ_pos m),
          PowerSeries.coeff_zero_eq_constantCoeff, hδ0]
      have hdiff : PowerSeries.X ^ (m + 1) ∣ δ - g := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro j hj; rw [map_sub, hg_coeff j hj, sub_self]
      have hsq_eq := (ps_coeff_pow2_eq_of_trunc hdiff hδ0 hg0).1
      rw [hsq_eq, PowerSeries.coeff_mk, psSqrtDeltaCoeff]
      have h2y_ne : 2 * y₀ ≠ 0 := mul_ne_zero h2 hy₀
      field_simp [h2y_ne]; ring

/-- Recursive ramified `x(u) = x₀ + δ(u) ∈ F[[u]]` at a 2-torsion point `(x₀, 0)` (`H(x₀) = 0`,
`H'(x₀) = 3 x₀² + a ≠ 0`), solving `H(x₀ + δ) = u²` with `δ = H'(x₀)⁻¹ u² + O(u³)`! -/
private noncomputable def psRamifiedDeltaCoeff (a x₀ : F) : ℕ → F
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    (3 * x₀ ^ 2 + a)⁻¹ *
      ((if n = 0 then 1 else 0) -
        PowerSeries.coeff (n + 2)
          (PowerSeries.C (3 * x₀) *
            (∑ k ∈ (Finset.range (n + 2)).attach,
              PowerSeries.C (psRamifiedDeltaCoeff a x₀ k.1) * PowerSeries.X ^ k.1) ^ 2 +
            (∑ k ∈ (Finset.range (n + 2)).attach,
              PowerSeries.C (psRamifiedDeltaCoeff a x₀ k.1) * PowerSeries.X ^ k.1) ^ 3))
termination_by n => n
decreasing_by all_goals (have := Finset.mem_range.mp k.2; omega)

lemma exists_powerSeries_ramified_x {a b x₀ : F} (hx₀ : x₀ ^ 3 + a * x₀ + b = 0)
    (hderiv : 3 * x₀ ^ 2 + a ≠ 0) :
    ∃ r : PowerSeries F,
      PowerSeries.constantCoeff r = (3 * x₀ ^ 2 + a)⁻¹ ∧
      let xu := PowerSeries.C x₀ + PowerSeries.X ^ 2 * r
      xu ^ 3 + PowerSeries.C a * xu + PowerSeries.C b = PowerSeries.X ^ 2 := by
  let δ : PowerSeries F := PowerSeries.mk (psRamifiedDeltaCoeff a x₀)
  have hδ0 : PowerSeries.coeff 0 δ = 0 := by rw [PowerSeries.coeff_mk, psRamifiedDeltaCoeff]
  have hδ1 : PowerSeries.coeff 1 δ = 0 := by rw [PowerSeries.coeff_mk, psRamifiedDeltaCoeff]
  have hδ0_cc : PowerSeries.constantCoeff δ = 0 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hδ0]
  have hδ_dvd : PowerSeries.X ^ 2 ∣ δ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact hδ0
    · exact hδ1
  rcases hδ_dvd with ⟨r, hr⟩
  have hr0 : PowerSeries.constantCoeff r = (3 * x₀ ^ 2 + a)⁻¹ := by
    have h2 : PowerSeries.coeff 2 δ = PowerSeries.constantCoeff r := by
      rw [hr, PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (2, 0)]
      · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul, PowerSeries.coeff_zero_eq_constantCoeff]
      · intro ij hij hne
        have hsum : ij.1 + ij.2 = 2 := by simpa using hij
        have hij1 : ij.1 ≠ 2 := fun e => hne (Prod.ext e (by omega))
        rw [PowerSeries.coeff_X_pow, ite_eq_right hij1, zero_mul]
      · intro hnot; exact absurd (by simp : (2, 0) ∈ Finset.HasAntidiagonal.antidiagonal 2) hnot
    rw [← h2, PowerSeries.coeff_mk, psRamifiedDeltaCoeff, ite_eq_left rfl]
    have hg0 : (∑ k ∈ (Finset.range 2).attach,
        PowerSeries.C (psRamifiedDeltaCoeff a x₀ k.1) * PowerSeries.X ^ k.1) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : k.1 < 2 := Finset.mem_range.mp k.2
      rcases (by omega : k.1 = 0 ∨ k.1 = 1) with h0 | h1
      · rw [h0, psRamifiedDeltaCoeff, map_zero, zero_mul]
      · rw [h1, psRamifiedDeltaCoeff, map_zero, zero_mul]
    rw [hg0, zero_pow two_ne_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, map_zero,
      sub_zero, mul_one]
  refine ⟨r, hr0, ?_⟩
  dsimp only
  rw [← hr]
  have hexp : (PowerSeries.C x₀ + δ) ^ 3 + PowerSeries.C a * (PowerSeries.C x₀ + δ) + PowerSeries.C b =
      PowerSeries.C (3 * x₀ ^ 2 + a) * δ + PowerSeries.C (3 * x₀) * δ ^ 2 + δ ^ 3 := by
    have h0 : PowerSeries.C (x₀ ^ 3 + a * x₀ + b) = (0 : PowerSeries F) := by rw [hx₀, map_zero]
    simp only [map_add, map_mul, map_pow, map_ofNat] at h0 ⊢
    linear_combination h0
  rw [hexp]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by decide : (0 : ℕ) ≠ 2)]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_add, map_mul, map_mul, map_pow,
      map_pow, hδ0_cc]; ring
  | succ m =>
    cases m with
    | zero =>
      rw [PowerSeries.coeff_X_pow, ite_eq_right (by decide : (1 : ℕ) ≠ 2)]
      rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hδ1, mul_zero, zero_add]
      have h20 : PowerSeries.coeff 1 (δ ^ 2) = 0 := by
        have hd : PowerSeries.X ^ 4 ∣ δ ^ 2 := by
          rw [hr, mul_pow, ← pow_mul]; exact dvd_mul_right _ _
        exact (PowerSeries.X_pow_dvd_iff.mp hd) 1 (by decide)
      have h30 : PowerSeries.coeff 1 (δ ^ 3) = 0 := by
        have hd : PowerSeries.X ^ 6 ∣ δ ^ 3 := by
          rw [hr, mul_pow, ← pow_mul]; exact dvd_mul_right _ _
        exact (PowerSeries.X_pow_dvd_iff.mp hd) 1 (by decide)
      rw [h20, h30]; ring
    | succ k =>
      let g : PowerSeries F := ∑ j ∈ (Finset.range (k + 2)).attach,
        PowerSeries.C (psRamifiedDeltaCoeff a x₀ j.1) * PowerSeries.X ^ j.1
      have hg_coeff : ∀ j < k + 2, PowerSeries.coeff j g = PowerSeries.coeff j δ := fun j hj => by
        dsimp only [g]; rw [map_sum]
        rw [Finset.sum_eq_single ⟨j, Finset.mem_range.mpr hj⟩]
        · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one, PowerSeries.coeff_mk]
        · intro i _ hij
          have hne : j ≠ i.1 := fun e => hij (Subtype.ext e.symm)
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      have hg0 : PowerSeries.constantCoeff g = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hg_coeff 0 (by omega), hδ0]
      have hdiff : PowerSeries.X ^ (k + 2) ∣ δ - g := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro j hj; rw [map_sub, hg_coeff j hj, sub_self]
      have h23 := ps_coeff_pow2_eq_of_trunc hdiff hδ0_cc hg0
      rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        h23.1, h23.2, PowerSeries.coeff_mk, psRamifiedDeltaCoeff, PowerSeries.coeff_X_pow]
      have heq_if : (if k + 2 = 2 then (1 : F) else 0) = if k = 0 then 1 else 0 := by
        by_cases hk : k = 0 <;> simp [hk]
      rw [heq_if, map_add, PowerSeries.coeff_C_mul]
      field_simp [hderiv]; ring

/-- Helper: `constantCoeff (aeval g q) = q.eval (constantCoeff g)` for any `q : F[X]`, `g : PowerSeries F`. -/
lemma constantCoeff_aeval_poly (g : PowerSeries F) (q : F[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval g q) = q.eval (PowerSeries.constantCoeff g) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial n r =>
    simp only [aeval_monomial, eval_monomial, map_mul, map_pow]
    change PowerSeries.constantCoeff (PowerSeries.C r) * _ = _
    rw [PowerSeries.constantCoeff_C]

/-- Helper: local embedding `E₀ →ₐ[F] PowerSeries F` given `(xu, yu)` with `yu^2 = xu^3 + a xu + b`. -/
noncomputable def ellPowerSeriesHom {xu yu : PowerSeries F}
    (hxy : yu ^ 2 = xu ^ 3 + PowerSeries.C a * xu + PowerSeries.C b) :
    EllipticCoordRing F 1 a b →ₐ[F] PowerSeries F where
  toFun u := Polynomial.aeval xu u.fst + yu * Polynomial.aeval xu u.snd
  map_one' := by change Polynomial.aeval xu (1 : F[X]) + yu * Polynomial.aeval xu (0 : F[X]) = 1; simp
  map_mul' u v := by
    change Polynomial.aeval xu (u.fst * v.fst + EllipticCoordRing.H 1 a b * u.snd * v.snd) +
        yu * Polynomial.aeval xu (u.fst * v.snd + u.snd * v.fst) =
      (Polynomial.aeval xu u.fst + yu * Polynomial.aeval xu u.snd) *
      (Polynomial.aeval xu v.fst + yu * Polynomial.aeval xu v.snd)
    have hH : Polynomial.aeval xu (EllipticCoordRing.H 1 a b) = yu ^ 2 := by
      unfold EllipticCoordRing.H
      simp only [map_mul, map_add, map_pow, aeval_C, aeval_X, map_one, one_mul]
      change xu ^ 3 + PowerSeries.C a * xu + PowerSeries.C b = yu ^ 2
      exact hxy.symm
    simp only [map_add, map_mul, hH]; ring
  map_zero' := by change Polynomial.aeval xu (0 : F[X]) + yu * Polynomial.aeval xu (0 : F[X]) = 0; simp
  map_add' u v := by
    change Polynomial.aeval xu (u.fst + v.fst) + yu * Polynomial.aeval xu (u.snd + v.snd) = _
    simp only [map_add]; ring
  commutes' r := by
    change Polynomial.aeval xu (C r) + yu * Polynomial.aeval xu (0 : F[X]) = PowerSeries.C r
    simp

/-- Helper: `Φ_+(w) * Φ_-(w) = aeval xu (normPoly w)`! -/
lemma ellPowerSeriesHom_mul_conj {xu yu : PowerSeries F}
    (hxy : yu ^ 2 = xu ^ 3 + PowerSeries.C a * xu + PowerSeries.C b)
    (w : EllipticCoordRing F 1 a b) :
    ellPowerSeriesHom (a := a) (b := b) hxy w *
      ellPowerSeriesHom (a := a) (b := b) (xu := xu) (yu := -yu)
        (by simpa [neg_sq] using hxy) w =
    Polynomial.aeval xu (EllipticCoordRing.normPoly w) := by
  change (Polynomial.aeval xu w.fst + yu * Polynomial.aeval xu w.snd) *
      (Polynomial.aeval xu w.fst + (-yu) * Polynomial.aeval xu w.snd) =
    Polynomial.aeval xu (w.fst ^ 2 - EllipticCoordRing.H 1 a b * w.snd ^ 2)
  have hH : Polynomial.aeval xu (EllipticCoordRing.H 1 a b) = yu ^ 2 := by
    unfold EllipticCoordRing.H
    simp only [map_mul, map_add, map_pow, aeval_C, aeval_X, map_one, one_mul]
    change xu ^ 3 + PowerSeries.C a * xu + PowerSeries.C b = yu ^ 2
    exact hxy.symm
  simp only [map_sub, map_pow, map_mul, hH]; ring

/-- Key local multiplicity lemma: given `xu, yu : PowerSeries F` centered at `(x₀, y₀)` with
`yu^2 = H(xu)`, if `m` distinct values `t ∈ F` satisfy `t^p - t = ξ x₀ + η y₀ + c` AND
`evalAlgHom (x₀, y₀, t) W = 0`, then `PowerSeries.X ^ m ∣ ellPowerSeriesHom (normToEll W)`! -/
lemma X_pow_dvd_ellPowerSeriesHom_normToEll [hp : Fact p.Prime] (hp5 : 5 ≤ p) [CharP F p]
    {x₀ y₀ : F} (hxy₀ : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b)
    {xu yu : PowerSeries F}
    (hxu₀ : PowerSeries.constantCoeff xu = x₀) (hyu₀ : PowerSeries.constantCoeff yu = y₀)
    (hxyu : yu ^ 2 = xu ^ 3 + PowerSeries.C a * xu + PowerSeries.C b)
    (W : ArtinSchreierEllipticRing p F a b ξ η c)
    (T : Finset F)
    (hT : ∀ t ∈ T, ∃ ht : t ^ p - t = ξ * x₀ + η * y₀ + c,
      evalAlgHom (p := p) hxy₀ ht W = 0) :
    PowerSeries.X ^ T.card ∣ ellPowerSeriesHom (a := a) (b := b) hxyu (normToEll hp5 W) := by
  by_cases hT0 : T = ∅
  · subst hT0; simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hT0 with ⟨t₀, ht₀_mem⟩
    obtain ⟨ht₀, _⟩ := hT t₀ ht₀_mem
    let Φ := ellPowerSeriesHom (a := a) (b := b) hxyu
    let Γ : PowerSeries F := Φ (asGamma a b ξ η c)
    have hΓ0 : PowerSeries.constantCoeff Γ = ξ * x₀ + η * y₀ + c := by
      dsimp only [Γ, Φ, ellPowerSeriesHom, asGamma]
      change PowerSeries.constantCoeff (Polynomial.aeval xu (C ξ * X + C c) +
        yu * Polynomial.aeval xu (C η)) = _
      rw [map_add, map_mul, constantCoeff_aeval_poly, constantCoeff_aeval_poly, hxu₀, hyu₀]
      simp; ring
    obtain ⟨tu, htu₀, htu_eq⟩ := exists_powerSeries_artinSchreier_root Γ t₀ (by rw [hΓ0, ht₀])
    -- Lift `Φ` to `Φ_as : R_c →ₐ[F] PowerSeries F` sending `τ ↦ tu`:
    let Φ_as : ArtinSchreierEllipticRing p F a b ξ η c →ₐ[F] PowerSeries F :=
      AdjoinRoot.liftAlgHom (asPoly p a b ξ η c) Φ tu (by
        have hev : eval₂ Φ.toRingHom tu (X ^ p - X - C (asGamma a b ξ η c)) = 0 := by
          simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
          change tu ^ p - tu - Γ = 0
          exact sub_eq_zero.mpr htu_eq
        exact hev)
    have hΦ_embed : ∀ w : EllipticCoordRing F 1 a b, Φ_as (embed p a b ξ η c w) = Φ w := fun w =>
      AdjoinRoot.liftAlgHom_of _ _ _ _ w
    have hΦ_tau : Φ_as (tau p a b ξ η c) = tu := AdjoinRoot.liftAlgHom_root _ _ _ _
    -- Constant coefficient of `Φ_as (σ_j W)` equals `evalAlgHom (x₀, y₀, t₀ + j) W`!
    have hcc_eq : ∀ (j : ZMod p) (htj : (t₀ + (j.val : F)) ^ p - (t₀ + (j.val : F)) = ξ * x₀ + η * y₀ + c),
        PowerSeries.constantCoeff (Φ_as (galoisAut j W)) = evalAlgHom (p := p) hxy₀ htj W := by
      intro j htj
      have hp2 : 2 ≤ p := by omega
      rw [eq_sum_coeffE hp2 W]
      simp only [map_sum, map_mul, map_pow, galoisAut_embed, galoisAut_tau, hΦ_embed,
        evalAlgHom_embed, evalAlgHom_tau]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      · dsimp only [Φ, ellPowerSeriesHom]
        change PowerSeries.constantCoeff (Polynomial.aeval xu (coeffE hp2 r W).fst +
          yu * Polynomial.aeval xu (coeffE hp2 r W).snd) = _
        rw [map_add, map_mul, constantCoeff_aeval_poly, constantCoeff_aeval_poly, hxu₀, hyu₀]
      · congr 1
        rw [map_add, map_add, hΦ_tau, htu₀]
        congr 1
        have h1 : Φ_as (algebraMap F _ (j.val : F)) = algebraMap F (PowerSeries F) (j.val : F) :=
          Φ_as.commutes (j.val : F)
        rw [h1]
        exact PowerSeries.constantCoeff_C (j.val : F)
    -- Every `t ∈ T` satisfies `(t - t₀)^p = t - t₀`, hence `t = t₀ + (j.val : F)` for a UNIQUE `j : ZMod p`!
    have hex_j : ∀ t ∈ T, ∃ j : ZMod p, t = t₀ + (j.val : F) := fun t ht_mem => by
      obtain ⟨ht, _⟩ := hT t ht_mem
      have hfix : (t - t₀) ^ p = t - t₀ := by
        rw [sub_pow_char]; linear_combination ht - ht₀
      -- Every root of `X^p - X` in `F` lies in `{0, 1, ..., p - 1}` (by `X^p - X` degree `p`!)
      let P : F[X] := X ^ p - X
      have hP_deg : P.natDegree = p := by
        have hlt : (X : F[X]).degree < (X ^ p : F[X]).degree := by
          rw [degree_X, degree_X_pow]; exact WithBot.coe_lt_coe.mpr hp.out.one_lt
        exact natDegree_eq_of_degree_eq_some
          (by dsimp only [P]; rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt (by rwa [degree_neg]),
            degree_X_pow])
      have hP_ne : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; have := hp.out.pos; omega
      let img : Finset F := Finset.univ.image fun j : ZMod p => (j.val : F)
      have hinj_j : Function.Injective (fun j : ZMod p => (j.val : F)) := fun j₁ j₂ h => by
        dsimp only at h
        by_contra hne
        have hlt1 : j₁.val < p := ZMod.val_lt j₁
        have hlt2 : j₂.val < p := ZMod.val_lt j₂
        have hval_ne : j₁.val ≠ j₂.val := fun e => hne (ZMod.val_injective p e)
        rcases lt_or_gt_of_ne hval_ne with h12 | h21
        · have hsub0 : ((j₂.val - j₁.val : ℕ) : F) = 0 := by rw [Nat.cast_sub h12.le, h, sub_self]
          have hdvd := (CharP.cast_eq_zero_iff F p _).mp hsub0
          have := Nat.le_of_dvd (by omega) hdvd; omega
        · have hsub0 : ((j₁.val - j₂.val : ℕ) : F) = 0 := by rw [Nat.cast_sub h21.le, h, sub_self]
          have hdvd := (CharP.cast_eq_zero_iff F p _).mp hsub0
          have := Nat.le_of_dvd (by omega) hdvd; omega
      have himg_card : img.card = p := by
        rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, ZMod.card]
      have himg_sub : img ⊆ P.roots.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
        dsimp only [P]; rw [eval_sub, eval_pow, eval_X]
        have hle : j.val ≤ j.val ^ p := Nat.le_self_pow hp.out.ne_zero j.val
        have hdvd : p ∣ (j.val ^ p - j.val) := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
        have h0 := (CharP.cast_eq_zero_iff F p _).mpr hdvd
        rw [Nat.cast_sub hle, Nat.cast_pow] at h0; exact h0
      have hrt_le : P.roots.toFinset.card ≤ p :=
        (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP_deg.le)
      have heq_sets : img = P.roots.toFinset := Finset.eq_of_subset_of_card_le himg_sub (by omega)
      have hmem : t - t₀ ∈ P.roots.toFinset := by
        rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
        dsimp only [P]; rw [eval_sub, eval_pow, eval_X, hfix, sub_self]
      rw [← heq_sets] at hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, by linear_combination -hj⟩
    -- Build the set `J ⊆ Finset.univ : Finset (ZMod p)` of size `T.card` with `X ∣ Φ̃ (σ_j W)` for all `j ∈ J`!
    let J : Finset (ZMod p) := Finset.univ.filter fun j => t₀ + (j.val : F) ∈ T
    have hJ_card : J.card = T.card := by
      refine Finset.card_bij (fun j _ => t₀ + (j.val : F)) ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ heq
        have hj_eq : (j₁.val : F) = (j₂.val : F) := add_left_cancel heq
        by_contra hne
        have hlt1 := ZMod.val_lt j₁; have hlt2 := ZMod.val_lt j₂
        have hval_ne : j₁.val ≠ j₂.val := fun e => hne (ZMod.val_injective p e)
        rcases lt_or_gt_of_ne hval_ne with h12 | h21
        · have hdvd := (CharP.cast_eq_zero_iff F p _).mp (by rw [Nat.cast_sub h12.le, hj_eq, sub_self])
          have := Nat.le_of_dvd (by omega) hdvd; omega
        · have hdvd := (CharP.cast_eq_zero_iff F p _).mp (by rw [Nat.cast_sub h21.le, hj_eq, sub_self])
          have := Nat.le_of_dvd (by omega) hdvd; omega
      · intro t ht
        obtain ⟨j, rfl⟩ := hex_j t ht
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩, rfl⟩
    have hdvd_j : ∀ j ∈ J, PowerSeries.X ∣ Φ_as (galoisAut j W) := fun j hj => by
      have ht_mem : t₀ + (j.val : F) ∈ T := (Finset.mem_filter.mp hj).2
      obtain ⟨htj, hW0⟩ := hT (t₀ + (j.val : F)) ht_mem
      rw [← pow_one PowerSeries.X, PowerSeries.X_pow_dvd_iff]
      intro m hm; have : m = 0 := by omega
      subst this; rw [PowerSeries.coeff_zero_eq_constantCoeff, hcc_eq j htj, hW0]
    have hprod_dvd : PowerSeries.X ^ J.card ∣ ∏ j ∈ J, Φ_as (galoisAut j W) := by
      have hsub : ∀ s : Finset (ZMod p), (∀ j ∈ s, PowerSeries.X ∣ Φ_as (galoisAut j W)) →
          PowerSeries.X ^ s.card ∣ ∏ j ∈ s, Φ_as (galoisAut j W) := fun s hs => by
        induction s using Finset.induction with
        | empty => simp
        | insert j t hjt ih =>
          rw [Finset.card_insert_of_notMem hjt, Finset.prod_insert hjt, pow_succ']
          exact mul_dvd_mul (hs j (Finset.mem_insert_self j t))
            (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
      exact hsub J hdvd_j
    have hsplit : (∏ j : ZMod p, Φ_as (galoisAut j W)) =
        (∏ j ∈ J, Φ_as (galoisAut j W)) * (∏ j ∈ Finset.univ \ J, Φ_as (galoisAut j W)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ J)]
    have hΦ_eq : Φ (normToEll hp5 W) = ∏ j : ZMod p, Φ_as (galoisAut j W) := by
      rw [← hΦ_embed, embed_normToEll hp5 W, map_prod]
    rw [← hJ_card, hΦ_eq, hsplit]
    exact dvd_mul_of_dvd_left hprod_dvd _

/-- `[ADVANCE]` **Exact Bézout Zero-Counting on `ArtinSchreierEllipticRing` (Power-Series Local
Multiplicity Proof, Both Unramified `y₀ ≠ 0` & 2-Torsion `y₀ = 0`!):**
For EVERY prime `p ≥ 5`, smooth `(a, b)`, `η ≠ 0`, ANY `c ∈ F`, and ANY nonzero `W ∈ R_c` with
`degInf W ≤ d`, the number of affine points `(x, y, t) ∈ C_c(F)` with `W(x, y, t) = 0` is `≤ d`! -/
theorem artinSchreier_bezout_zero_count [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    [Fintype F] [DecidableEq F] [CharP F p]
    (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hη : η ≠ 0)
    (W : ArtinSchreierEllipticRing p F a b ξ η c) (hW0 : W ≠ 0)
    (d : ℕ) (hWd : degInf (by omega : 2 ≤ p) W ≤ (d : ℕ)) :
    (Finset.univ.filter fun xyt : F × F × F =>
      xyt.2.1 ^ 2 = xyt.1 ^ 3 + a * xyt.1 + b ∧
      xyt.2.2 ^ p - xyt.2.2 = ξ * xyt.1 + η * xyt.2.1 + c ∧
      ∃ h : xyt.2.1 ^ 2 = xyt.1 ^ 3 + a * xyt.1 + b ∧
            xyt.2.2 ^ p - xyt.2.2 = ξ * xyt.1 + η * xyt.2.1 + c,
        evalAlgHom (p := p) h.1 h.2 W = 0).card ≤ d := by
  have h2_ne : (2 : F) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)); omega
  let N : F[X] := normToX hp5 W
  have hN_ne : N ≠ 0 := normToX_ne_zero hp5 hη hW0
  have hN_deg : N.natDegree ≤ d := by
    have h1 : N.degree ≤ (d : ℕ) := by dsimp only [N]; rw [normToX_degree_eq hp5 hη W]; exact hWd
    rw [degree_eq_natDegree hN_ne] at h1; exact WithBot.coe_le_coe.mp h1
  let Z : Finset (F × F × F) := Finset.univ.filter fun xyt : F × F × F =>
    xyt.2.1 ^ 2 = xyt.1 ^ 3 + a * xyt.1 + b ∧
    xyt.2.2 ^ p - xyt.2.2 = ξ * xyt.1 + η * xyt.2.1 + c ∧
    ∃ h : xyt.2.1 ^ 2 = xyt.1 ^ 3 + a * xyt.1 + b ∧
          xyt.2.2 ^ p - xyt.2.2 = ξ * xyt.1 + η * xyt.2.1 + c,
      evalAlgHom (p := p) h.1 h.2 W = 0
  -- Key fiber inequality for EVERY `x₀ ∈ F`: `(Z.filter (·.1 = x₀)).card ≤ N.rootMultiplicity x₀`!
  have hfiber_le : ∀ x₀ : F, (Z.filter fun p => p.1 = x₀).card ≤ N.rootMultiplicity x₀ := by
    intro x₀
    set F_x := Z.filter fun q => q.1 = x₀
    by_cases hFx0 : F_x.card = 0
    · omega
    · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hFx0) with ⟨⟨x', y₀, t'⟩, hmem₀⟩
      have hx' : x' = x₀ := (Finset.mem_filter.mp hmem₀).2; subst x'
      have hxy₀ : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem₀).1).2.1
      -- Factor `N = (X - C x₀)^k * q` with `q.eval x₀ ≠ 0` where `k = N.rootMultiplicity x₀`:
      set k := N.rootMultiplicity x₀
      obtain ⟨q, hNq, hqx₀⟩ : ∃ q : F[X], N = (X - C x₀) ^ k * q ∧ q.eval x₀ ≠ 0 := by
        obtain ⟨q, hNq⟩ := pow_rootMultiplicity_dvd N x₀
        refine ⟨q, hNq, fun hq0 => ?_⟩
        have hdvd_q : X - C x₀ ∣ q := dvd_iff_isRoot.mpr hq0
        have hdvd_k1 : (X - C x₀) ^ (k + 1) ∣ N := by
          rw [hNq, pow_succ]; exact mul_dvd_mul_left _ hdvd_q
        have hle := (le_rootMultiplicity_iff hN_ne).mpr hdvd_k1
        omega
      by_cases hy₀ : y₀ = 0
      · -- Case 2: 2-torsion `(x₀, 0)`, `H(x₀) = 0`, smooth `3 x₀² + a ≠ 0`!
        subst hy₀
        have hH0 : x₀ ^ 3 + a * x₀ + b = 0 := by linear_combination -hxy₀
        have hderiv : 3 * x₀ ^ 2 + a ≠ 0 := smooth_cubic_deriv_ne_zero hΔ hH0
        obtain ⟨r, hr₀, hxu_eq⟩ := exists_powerSeries_ramified_x hH0 hderiv
        let xu : PowerSeries F := PowerSeries.C x₀ + PowerSeries.X ^ 2 * r
        have hxu₀ : PowerSeries.constantCoeff xu = x₀ := by
          dsimp only [xu]; rw [map_add, PowerSeries.constantCoeff_C, map_mul, map_pow,
            PowerSeries.constantCoeff_X, zero_pow two_ne_zero, zero_mul, add_zero]
        let T₀ : Finset F := F_x.image fun q => q.2.2
        have hT₀_card : T₀.card = F_x.card := by
          refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
          have h1 := Finset.mem_filter.mp hq₁
          have h2 := Finset.mem_filter.mp hq₂
          have hy1 : q₁.2.1 = 0 := by
            have hy12 : q₁.2.1 ^ 2 = 0 := (Finset.mem_filter.mp h1.1).2.1.trans (by rw [h1.2]; exact hH0)
            exact eq_zero_of_pow_eq_zero hy12
          have hy2 : q₂.2.1 = 0 := by
            have hy22 : q₂.2.1 ^ 2 = 0 := (Finset.mem_filter.mp h2.1).2.1.trans (by rw [h2.2]; exact hH0)
            exact eq_zero_of_pow_eq_zero hy22
          exact Prod.ext (h1.2.trans h2.2.symm) (Prod.ext (hy1.trans hy2.symm) heq)
        have hT₀_spec : ∀ t ∈ T₀, ∃ ht : t ^ p - t = ξ * x₀ + η * 0 + c,
            evalAlgHom (p := p) hxy₀ ht W = 0 := fun t ht => by
          rcases Finset.mem_image.mp ht with ⟨⟨x₁, y₁, t₁⟩, hq, rfl⟩
          have h1 := Finset.mem_filter.mp hq
          have hx1 : x₁ = x₀ := h1.2; subst x₁
          have hz1 := (Finset.mem_filter.mp h1.1).2
          have hy1 : y₁ = 0 := eq_zero_of_pow_eq_zero (hz1.1.trans hH0); subst y₁
          rcases hz1.2.2 with ⟨⟨_, ht1⟩, hW1⟩
          exact ⟨ht1, hW1⟩
        have hdvd_p : PowerSeries.X ^ T₀.card ∣
            ellPowerSeriesHom (a := a) (b := b) hxu_eq.symm (normToEll hp5 W) :=
          X_pow_dvd_ellPowerSeriesHom_normToEll hp5 hxy₀ hxu₀ PowerSeries.constantCoeff_X
            hxu_eq.symm W T₀ hT₀_spec
        have hxu_neg : (-PowerSeries.X) ^ 2 = xu ^ 3 + PowerSeries.C a * xu + PowerSeries.C b := by
          simpa [neg_sq] using hxu_eq.symm
        have hdvd_m : PowerSeries.X ^ T₀.card ∣
            ellPowerSeriesHom (a := a) (b := b) hxu_neg (normToEll hp5 W) :=
          X_pow_dvd_ellPowerSeriesHom_normToEll hp5 hxy₀ hxu₀
            (by rw [map_neg, PowerSeries.constantCoeff_X, neg_zero]) hxu_neg W T₀ hT₀_spec
        have hdvd_2m : PowerSeries.X ^ (2 * T₀.card) ∣ Polynomial.aeval xu N := by
          rw [two_mul, pow_add]
          have hmul := mul_dvd_mul hdvd_p hdvd_m
          rwa [ellPowerSeriesHom_mul_conj hxu_eq.symm (normToEll hp5 W)] at hmul
        -- Evaluate `aeval xu N = X ^ (2 * k) * (r ^ k * aeval xu q)`:
        have hN_eval : Polynomial.aeval xu N = PowerSeries.X ^ (2 * k) * (r ^ k * Polynomial.aeval xu q) := by
          rw [hNq, map_mul, map_pow, map_sub, aeval_X, aeval_C]
          have hsub : xu - algebraMap F (PowerSeries F) x₀ = PowerSeries.X ^ 2 * r := by
            dsimp only [xu]; change PowerSeries.C x₀ + PowerSeries.X ^ 2 * r - PowerSeries.C x₀ = _; ring
          rw [hsub, mul_pow, ← pow_mul]; ring
        -- Its `2 * k`-th coefficient is `(3 x₀² + a)⁻¹ ^ k * q(x₀) ≠ 0`!
        have hcoeff_2k : PowerSeries.coeff (2 * k) (Polynomial.aeval xu N) ≠ 0 := by
          rw [hN_eval, PowerSeries.coeff_mul]
          rw [Finset.sum_eq_single (2 * k, 0)]
          · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul,
              PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, hr₀,
              constantCoeff_aeval_poly, hxu₀]
            exact mul_ne_zero (pow_ne_zero k (inv_ne_zero hderiv)) hqx₀
          · intro ij hij hne
            have hsum : ij.1 + ij.2 = 2 * k := by simpa using hij
            have hij1 : ij.1 ≠ 2 * k := fun e => hne (Prod.ext e (by omega))
            rw [PowerSeries.coeff_X_pow, ite_eq_right hij1, zero_mul]
          · intro hnot; exact absurd (by simp : (2 * k, 0) ∈ Finset.HasAntidiagonal.antidiagonal (2 * k)) hnot
        have h2m_le : 2 * T₀.card ≤ 2 * k := by
          by_contra hgt
          push Not at hgt
          exact hcoeff_2k ((PowerSeries.X_pow_dvd_iff.mp hdvd_2m) (2 * k) hgt)
        omega
      · -- Case 1: unramified `y₀ ≠ 0`, split fiber into `y = y₀` (`T_+`) and `y = -y₀` (`T_-`)!
        let xu : PowerSeries F := PowerSeries.C x₀ + PowerSeries.X
        have hxu₀ : PowerSeries.constantCoeff xu = x₀ := by
          dsimp only [xu]; rw [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        let A : PowerSeries F := xu ^ 3 + PowerSeries.C a * xu + PowerSeries.C b
        have hA₀ : PowerSeries.constantCoeff A = y₀ ^ 2 := by
          dsimp only [A]; rw [map_add, map_add, map_pow, map_mul, PowerSeries.constantCoeff_C,
            PowerSeries.constantCoeff_C, hxu₀, hxy₀]
        obtain ⟨yu, hyu₀, hyu_eq⟩ := exists_powerSeries_sqrt h2_ne A y₀ hy₀ hA₀
        let T_p : Finset F := (F_x.filter fun q => q.2.1 = y₀).image fun q => q.2.2
        let T_m : Finset F := (F_x.filter fun q => q.2.1 = -y₀).image fun q => q.2.2
        have hne_neg : y₀ ≠ -y₀ := fun h => by
          have : (2 : F) * y₀ = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).elim h2_ne hy₀
        have hTp_card : T_p.card = (F_x.filter fun q => q.2.1 = y₀).card := by
          refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
          have h1 := Finset.mem_filter.mp hq₁; have h2 := Finset.mem_filter.mp hq₂
          exact Prod.ext ((Finset.mem_filter.mp h1.1).2.trans (Finset.mem_filter.mp h2.1).2.symm)
            (Prod.ext (h1.2.trans h2.2.symm) heq)
        have hTm_card : T_m.card = (F_x.filter fun q => q.2.1 = -y₀).card := by
          refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
          have h1 := Finset.mem_filter.mp hq₁; have h2 := Finset.mem_filter.mp hq₂
          exact Prod.ext ((Finset.mem_filter.mp h1.1).2.trans (Finset.mem_filter.mp h2.1).2.symm)
            (Prod.ext (h1.2.trans h2.2.symm) heq)
        have hFx_split : F_x.card = T_p.card + T_m.card := by
          rw [hTp_card, hTm_card, ← Finset.card_union_of_disjoint]
          · congr 1; ext ⟨x₁, y₁, t₁⟩
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hmem
              have hx1 : x₁ = x₀ := (Finset.mem_filter.mp hmem).2
              have hy12 : y₁ ^ 2 = y₀ ^ 2 := by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.1
                rw [hx1] at h1; exact h1.trans hxy₀.symm
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy12 with rfl | rfl
              · exact Or.inl ⟨hmem, rfl⟩
              · exact Or.inr ⟨hmem, rfl⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · rw [Finset.disjoint_left]
            intro q h1 h2
            exact hne_neg ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hTp_spec : ∀ t ∈ T_p, ∃ ht : t ^ p - t = ξ * x₀ + η * y₀ + c,
            evalAlgHom (p := p) hxy₀ ht W = 0 := fun t ht => by
          rcases Finset.mem_image.mp ht with ⟨⟨x₁, y₁, t₁⟩, hq, rfl⟩
          have h1 := Finset.mem_filter.mp hq
          have hx1 : x₁ = x₀ := (Finset.mem_filter.mp h1.1).2; subst x₁
          have hy1 : y₁ = y₀ := h1.2; subst y₁
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.2.2 with ⟨⟨_, ht1⟩, hW1⟩
          exact ⟨ht1, hW1⟩
        have hxy₀_neg : (-y₀) ^ 2 = x₀ ^ 3 + a * x₀ + b := by simpa [neg_sq] using hxy₀
        have hTm_spec : ∀ t ∈ T_m, ∃ ht : t ^ p - t = ξ * x₀ + η * (-y₀) + c,
            evalAlgHom (p := p) hxy₀_neg ht W = 0 := fun t ht => by
          rcases Finset.mem_image.mp ht with ⟨⟨x₁, y₁, t₁⟩, hq, rfl⟩
          have h1 := Finset.mem_filter.mp hq
          have hx1 : x₁ = x₀ := (Finset.mem_filter.mp h1.1).2; subst x₁
          have hy1 : y₁ = -y₀ := h1.2; subst y₁
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.2.2 with ⟨⟨_, ht1⟩, hW1⟩
          exact ⟨ht1, hW1⟩
        have hdvd_p : PowerSeries.X ^ T_p.card ∣
            ellPowerSeriesHom (a := a) (b := b) hyu_eq (normToEll hp5 W) :=
          X_pow_dvd_ellPowerSeriesHom_normToEll hp5 hxy₀ hxu₀ hyu₀ hyu_eq W T_p hTp_spec
        have hyu_neg : (-yu) ^ 2 = xu ^ 3 + PowerSeries.C a * xu + PowerSeries.C b := by
          simpa [neg_sq] using hyu_eq
        have hdvd_m : PowerSeries.X ^ T_m.card ∣
            ellPowerSeriesHom (a := a) (b := b) hyu_neg (normToEll hp5 W) :=
          X_pow_dvd_ellPowerSeriesHom_normToEll hp5 hxy₀_neg hxu₀
            (by rw [map_neg, hyu₀]) hyu_neg W T_m hTm_spec
        have hdvd_sum : PowerSeries.X ^ (T_p.card + T_m.card) ∣ Polynomial.aeval xu N := by
          rw [pow_add]
          have hmul := mul_dvd_mul hdvd_p hdvd_m
          rwa [ellPowerSeriesHom_mul_conj hyu_eq (normToEll hp5 W)] at hmul
        have hN_eval : Polynomial.aeval xu N = PowerSeries.X ^ k * Polynomial.aeval xu q := by
          rw [hNq, map_mul, map_pow, map_sub, aeval_X, aeval_C]
          have hsub : xu - algebraMap F (PowerSeries F) x₀ = PowerSeries.X := by
            dsimp only [xu]; change PowerSeries.C x₀ + PowerSeries.X - PowerSeries.C x₀ = _; ring
          rw [hsub]
        have hcoeff_k : PowerSeries.coeff k (Polynomial.aeval xu N) ≠ 0 := by
          rw [hN_eval, PowerSeries.coeff_mul]
          rw [Finset.sum_eq_single (k, 0)]
          · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul,
              PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_aeval_poly, hxu₀]
            exact hqx₀
          · intro ij hij hne
            have hsum : ij.1 + ij.2 = k := by simpa using hij
            have hij1 : ij.1 ≠ k := fun e => hne (Prod.ext e (by omega))
            rw [PowerSeries.coeff_X_pow, ite_eq_right hij1, zero_mul]
          · intro hnot; exact absurd (by simp : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k) hnot
        have hle : T_p.card + T_m.card ≤ k := by
          by_contra hgt
          push Not at hgt
          exact hcoeff_k ((PowerSeries.X_pow_dvd_iff.mp hdvd_sum) k hgt)
        omega
  -- Sum over all `x₀ ∈ N.roots.toFinset`!
  have hZ_root : ∀ q ∈ Z, q.1 ∈ N.roots.toFinset := fun q hq => by
    have hpos : 0 < (Z.filter fun p => p.1 = q.1).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
    have hmult : 0 < N.rootMultiplicity q.1 := lt_of_lt_of_le hpos (hfiber_le q.1)
    rw [Multiset.mem_toFinset, mem_roots hN_ne, IsRoot]
    exact (rootMultiplicity_pos hN_ne).mp hmult
  have hZ_card : Z.card ≤ N.natDegree := by
    calc Z.card = ∑ x₀ ∈ N.roots.toFinset, (Z.filter fun q => q.1 = x₀).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun h => ⟨q.1, hZ_root q h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
          · intro x₁ _ x₂ _ hne
            exact Finset.disjoint_left.mpr fun q h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ ∑ x₀ ∈ N.roots.toFinset, N.roots.count x₀ := by
          refine Finset.sum_le_sum fun x₀ _ => ?_
          rw [count_roots]; exact hfiber_le x₀
      _ = N.roots.card := Multiset.toFinset_sum_count_eq _
      _ ≤ N.natDegree := card_roots' _
  exact hZ_card.trans hN_deg

/-- `[ADVANCE]` **Unconditional Bombieri (1973) Upper Bound on EVERY Artin–Schreier Elliptic Cover
`C_c : y² = x³ + a x + b, t^p - t = ξ x + η y + c` (`g = 2p - 1`) Over `𝔽_{p^{2k}}` (`p^k ≥ 4p² + 2p`):**
Proves `|C_c(F)| ≤ (p^k)² + (4p - 1) p^k - 1` directly via `BombieriCurveRing.bombieri_stepanov_point_bound_any_genus`
— ZERO étale cohomology, ZERO `L`-series! -/
theorem artinSchreier_elliptic_affine_le
    {k : ℕ} [hp : Fact p.Prime] [Fintype F] [DecidableEq F] [CharP F p]
    (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hcard : Fintype.card F = (p ^ k) ^ 2)
    (hQ_big : 4 * p ^ 2 + 2 * p ≤ p ^ k)
    (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hη : η ≠ 0) :
    (Finset.univ.filter fun xyt : F × F × F =>
      xyt.2.1 ^ 2 = xyt.1 ^ 3 + a * xyt.1 + b ∧
      xyt.2.2 ^ p - xyt.2.2 = ξ * xyt.1 + η * xyt.2.1 + c).card ≤
    (p ^ k) ^ 2 + (4 * p - 1) * (p ^ k) - 1 := by
  let _ : IsDomain (ArtinSchreierEllipticRing p F a b ξ η c) := isDomain_of_ne_zero hp5 hη
  let B := toBombieriCurveRing (p := p) (F := F) (a := a) (b := b) (ξ := ξ) (η := η) (c := c) hp5 hη
  let Pts : Finset (F × F × F) := Finset.univ.filter fun xyt : F × F × F =>
    xyt.2.1 ^ 2 = xyt.1 ^ 3 + a * xyt.1 + b ∧
    xyt.2.2 ^ p - xyt.2.2 = ξ * xyt.1 + η * xyt.2.1 + c
  let S : Finset (ArtinSchreierEllipticRing p F a b ξ η c →ₐ[F] F) :=
    Pts.attach.image fun q =>
      evalAlgHom (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c)
        (Finset.mem_filter.mp q.2).2.1 (Finset.mem_filter.mp q.2).2.2
  have hS_card : S.card = Pts.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro p₁ p₂ h
    have heq := evalAlgHom_injective
      (Finset.mem_filter.mp p₁.2).2.1 (Finset.mem_filter.mp p₁.2).2.2
      (Finset.mem_filter.mp p₂.2).2.1 (Finset.mem_filter.mp p₂.2).2.2 h
    exact Subtype.ext (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2))
  have hbezout : ∀ W : ArtinSchreierEllipticRing p F a b ξ η c, W ≠ 0 → ∀ d : ℕ,
      B.degInf W ≤ (d : ℕ) → (S.filter fun P => P W = 0).card ≤ d := by
    intro W hW0 d hWd
    let Z : Finset (F × F × F) := Finset.univ.filter fun xyt : F × F × F =>
      xyt.2.1 ^ 2 = xyt.1 ^ 3 + a * xyt.1 + b ∧
      xyt.2.2 ^ p - xyt.2.2 = ξ * xyt.1 + η * xyt.2.1 + c ∧
      ∃ h : xyt.2.1 ^ 2 = xyt.1 ^ 3 + a * xyt.1 + b ∧
            xyt.2.2 ^ p - xyt.2.2 = ξ * xyt.1 + η * xyt.2.1 + c,
        evalAlgHom (p := p) h.1 h.2 W = 0
    have hsub : S.filter (fun P => P W = 0) ⊆
        Z.attach.image (fun q =>
          evalAlgHom (p := p) (a := a) (b := b) (ξ := ξ) (η := η) (c := c)
            (Finset.mem_filter.mp q.2).2.1 (Finset.mem_filter.mp q.2).2.2.1) := by
      intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hPS, hPW⟩
      rcases Finset.mem_image.mp hPS with ⟨q, _, rfl⟩
      have hq := (Finset.mem_filter.mp q.2).2
      refine Finset.mem_image.mpr ⟨⟨q.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hq.1, hq.2, ⟨hq.1, hq.2⟩, hPW⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hle_Z : (S.filter fun P => P W = 0).card ≤ Z.card :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
    exact hle_Z.trans (artinSchreier_bezout_zero_count hp5 hΔ hη W hW0 d hWd)
  set g : ℕ := 2 * p - 1
  have hQ_gt : g ^ 2 + 3 * g + 1 < p ^ k := by
    dsimp only [g]
    have hg1 : 2 * p - 1 + 1 = 2 * p := by omega
    zify [show 1 ≤ 2 * p by omega] at hQ_big ⊢
    nlinarith
  have hRR1 : p ^ k - g ≤ Module.finrank F (B.space (p ^ k - 1)) := by
    have h := asEll_finrank_ge (p := p) (F := F) (a := a) (b := b) (ξ := ξ) (η := η) (c := c)
      hp5 hη (p ^ k - 1)
    have hQ1 : p ^ k - 1 + 1 = p ^ k := by omega
    rw [hQ1] at h; exact h
  have hRR2 : p ^ k + g + 1 ≤ Module.finrank F (B.space (p ^ k + 2 * g)) := by
    have h := asEll_finrank_ge (p := p) (F := F) (a := a) (b := b) (ξ := ξ) (η := η) (c := c)
      hp5 hη (p ^ k + 2 * g)
    have heq : p ^ k + 2 * g + 1 - (2 * p - 1) = p ^ k + g + 1 := by dsimp only [g]; omega
    rw [heq] at h; exact h
  have hB := B.bombieri_stepanov_point_bound_any_genus (g := g) hk hcard hQ_gt hRR1 hRR2 S
    (fun W hW0 d hWd => by convert hbezout W hW0 d hWd)
  rw [← hS_card]
  have h2g1 : 2 * g + 1 = 4 * p - 1 := by dsimp only [g]; omega
  rw [← h2g1]; exact hB.2

end ArtinSchreierEllipticRing

end Section3GaloisNormAndBezout

/-! ## Section 4 (Front 1C): All-`m` Additive Hilbert 90 (Including `p ∣ m`!), Unconditional
    Bombieri–Stepanov Twisted Elliptic Character Sum Bound (`‖S_{2k}(ξ, η)‖ ≤ (4p + 2) p^k`),
    Sharp `m = 1` Reduction Solely to Fence 1, & Concrete `secp256k1` Wiring -/

section Section4TwistedEllipticCharSum

open scoped Classical

/-- Frobenius fixed-field characterization over any `ZMod p`-algebra field `K`:
`x ^ p = x ↔ ∃ c : ZMod p, algebraMap (ZMod p) K c = x`. -/
theorem frob_fix_iff_mem_zmod {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (x : K) :
    x ^ p = x ↔ ∃ c : ZMod p, algebraMap (ZMod p) K c = x := by
  constructor
  · intro hxp
    let P : K[X] := X ^ p - X
    have hP_deg : P.natDegree = p := by
      have hlt : (X : K[X]).degree < (X ^ p : K[X]).degree := by
        rw [degree_X, degree_X_pow]; exact WithBot.coe_lt_coe.mpr hp.out.one_lt
      exact natDegree_eq_of_degree_eq_some
        (by dsimp only [P]; rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt (by rwa [degree_neg]),
          degree_X_pow])
    have hP_ne0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; have := hp.out.pos; omega
    let img : Finset K := Finset.univ.image (algebraMap (ZMod p) K)
    have himg_card : img.card = p := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective,
        Finset.card_univ, ZMod.card]
    have himg_sub : img ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot]
      dsimp only [P]; rw [eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
    have hrt_le : P.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP_deg.le)
    have heq_sets : img = P.roots.toFinset := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hx_rt : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot]
      dsimp only [P]; rw [eval_sub, eval_pow, eval_X, hxp, sub_self]
    rw [← heq_sets] at hx_rt
    rcases Finset.mem_image.mp hx_rt with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩; rw [← map_pow, ZMod.pow_card]

/-- Frobenius trace `Tr_{K / 𝔽_p} : K → ZMod p` for any finite extension `K / ZMod p` of cardinality `p^m`. -/
noncomputable def fieldFrobTrace {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (m : ℕ) (x : K) : ZMod p :=
  if h : ∃ c : ZMod p, algebraMap (ZMod p) K c = ∑ i ∈ Finset.range m, x ^ (p ^ i)
  then Classical.choose h else 0

lemma algebraMap_fieldFrobTrace {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (x : K) :
    algebraMap (ZMod p) K (fieldFrobTrace m x) = ∑ i ∈ Finset.range m, x ^ (p ^ i) := by
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hex : ∃ c : ZMod p, algebraMap (ZMod p) K c = ∑ i ∈ Finset.range m, x ^ (p ^ i) := by
    rw [← frob_fix_iff_mem_zmod]
    have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → K), (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := fun s f => by
      induction s using Finset.induction with
      | empty => simp [zero_pow hp.out.ne_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
    rw [hsum_pow]
    have hshift : ∑ i ∈ Finset.range m, (x ^ (p ^ i)) ^ p = ∑ i ∈ Finset.range m, x ^ (p ^ (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ]
    rw [hshift]
    have hm1 : m = (m - 1) + 1 := by omega
    have hcard_pow : x ^ (p ^ m) = x := by rw [← hcard, FiniteField.pow_card]
    conv_rhs => rw [hm1, Finset.sum_range_succ']
    conv_lhs => rw [hm1, Finset.sum_range_succ]
    rw [← hm1, hcard_pow, pow_zero, pow_one, add_comm]
  unfold fieldFrobTrace
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

lemma fieldFrobTrace_add {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (x y : K) :
    fieldFrobTrace (p := p) m (x + y) = fieldFrobTrace (p := p) m x + fieldFrobTrace (p := p) m y := by
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  apply (algebraMap (ZMod p) K).injective
  rw [map_add, algebraMap_fieldFrobTrace hm hcard, algebraMap_fieldFrobTrace hm hcard,
    algebraMap_fieldFrobTrace hm hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => add_pow_char_pow x y p i

lemma fieldFrobTrace_sub {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (x y : K) :
    fieldFrobTrace (p := p) m (x - y) = fieldFrobTrace (p := p) m x - fieldFrobTrace (p := p) m y := by
  have h := fieldFrobTrace_add hm hcard (x - y) y
  rw [sub_add_cancel] at h; linear_combination -h

lemma fieldFrobTrace_zmod_mul {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (c : ZMod p) (x : K) :
    fieldFrobTrace (p := p) m (algebraMap (ZMod p) K c * x) = c * fieldFrobTrace (p := p) m x := by
  have hcp : ∀ i : ℕ, c ^ (p ^ i) = c := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  apply (algebraMap (ZMod p) K).injective
  rw [map_mul, algebraMap_fieldFrobTrace hm hcard, algebraMap_fieldFrobTrace hm hcard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, ← map_pow, hcp i]

lemma fieldFrobTrace_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    fieldFrobTrace (p := p) (K := ZMod p) 1 x = x := by
  have h := algebraMap_fieldFrobTrace (p := p) (m := 1) (K := ZMod p) le_rfl
    (by rw [ZMod.card, pow_one]) x
  simpa using h

private lemma addMonoidHom_natCard_range_mul_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : Nat.card f.range * Nat.card f.ker = Nat.card A := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h2 : Nat.card (A ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [← h2, ← h1]

/-- `[ADVANCE]` **All-`m` Additive Hilbert 90 (Including `p ∣ m`!):**
For EVERY prime `p`, EVERY `m ≥ 1` (**no `p ∤ m` hypothesis!**), and EVERY finite extension
`K / ZMod p` of cardinality `p ^ m`:
1. `fieldFrobTrace m : K → ZMod p` is **SURJECTIVE** (in particular `∃ θ : K, fieldFrobTrace m θ = 1`),
2. `∀ z : K, (∃ t : K, t ^ p - t = z) ↔ fieldFrobTrace m z = 0`, AND
3. **Exact Fiber Count:** `#{t : K | t ^ p - t = z} = if fieldFrobTrace m z = 0 then p else 0`! -/
theorem additive_hilbert90_all_m {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) :
    (∃ θ : K, fieldFrobTrace (p := p) m θ = 1) ∧
    (∀ z : K, (Finset.univ.filter fun t : K => t ^ p - t = z).card =
      if fieldFrobTrace (p := p) m z = 0 then p else 0) := by
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let TrPoly : K[X] := ∑ i ∈ Finset.range m, X ^ (p ^ i)
  have hTrPoly_deg : TrPoly.degree = ((p ^ (m - 1) : ℕ) : WithBot ℕ) := by
    have hm1 : m = (m - 1) + 1 := by omega
    dsimp only [TrPoly]
    rw [hm1, Finset.sum_range_succ, ← hm1]
    have hlt : (∑ i ∈ Finset.range (m - 1), (X ^ (p ^ i) : K[X])).degree <
        (X ^ (p ^ (m - 1)) : K[X]).degree := by
      rw [degree_X_pow]
      have hsub : ∀ s : Finset ℕ, (∀ i ∈ s, i < m - 1) →
          (∑ i ∈ s, (X ^ (p ^ i) : K[X])).degree < ((p ^ (m - 1) : ℕ) : WithBot ℕ) := fun s hs => by
        induction s using Finset.induction with
        | empty => rw [Finset.sum_empty, degree_zero]; exact WithBot.bot_lt_coe _
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          refine (degree_add_le _ _).trans_lt (max_lt ?_ (ih fun x hx => hs x (Finset.mem_insert_of_mem hx)))
          rw [degree_X_pow]
          exact WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right hp.out.one_lt (hs a (Finset.mem_insert_self a t)))
      exact hsub _ fun i hi => Finset.mem_range.mp hi
    rw [degree_add_eq_right_of_degree_lt hlt, degree_X_pow]
  have hTrPoly_ne0 : TrPoly ≠ 0 := fun h0 => by
    rw [h0, degree_zero] at hTrPoly_deg; exact WithBot.bot_ne_coe hTrPoly_deg
  have hex_nz : ∃ x₀ : K, fieldFrobTrace (p := p) m x₀ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hall_rt : ∀ x : K, x ∈ TrPoly.roots.toFinset := fun x => by
      rw [Multiset.mem_toFinset, mem_roots hTrPoly_ne0, IsRoot]
      dsimp only [TrPoly]
      have hsum_ev : (∑ i ∈ Finset.range m, (X ^ (p ^ i) : K[X])).eval x =
          ∑ i ∈ Finset.range m, (X ^ (p ^ i) : K[X]).eval x := by
        change Polynomial.evalRingHom x (∑ i ∈ Finset.range m, _) = _
        rw [map_sum]; rfl
      rw [hsum_ev]
      have hev : ∑ i ∈ Finset.range m, (X ^ (p ^ i) : K[X]).eval x =
          algebraMap (ZMod p) K (fieldFrobTrace (p := p) m x) := by
        rw [algebraMap_fieldFrobTrace hm hcard x]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hev, hnot x, map_zero]
    have hcard_le : Fintype.card K ≤ TrPoly.natDegree := by
      have hsub : (Finset.univ : Finset K) ⊆ TrPoly.roots.toFinset := fun x _ => hall_rt x
      exact (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (card_roots' TrPoly))
    have hnat : TrPoly.natDegree = p ^ (m - 1) := by
      rw [degree_eq_natDegree hTrPoly_ne0] at hTrPoly_deg; exact WithBot.coe_injective hTrPoly_deg
    rw [hcard, hnat] at hcard_le
    have hlt : p ^ (m - 1) < p ^ m := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    omega
  obtain ⟨x₀, hx₀⟩ := hex_nz
  let θ : K := algebraMap (ZMod p) K (fieldFrobTrace (p := p) m x₀)⁻¹ * x₀
  have hθ : fieldFrobTrace (p := p) m θ = 1 := by
    dsimp only [θ]
    rw [fieldFrobTrace_zmod_mul hm hcard, inv_mul_cancel₀ hx₀]
  let wp : K →+ K :=
    { toFun := fun t => t ^ p - t
      map_zero' := by simp [zero_pow hp.out.ne_zero]
      map_add' := fun x y => by rw [add_pow_char]; ring }
  let Tr : K →+ ZMod p :=
    { toFun := fieldFrobTrace (p := p) m
      map_zero' := by
        apply (algebraMap (ZMod p) K).injective
        rw [map_zero, algebraMap_fieldFrobTrace hm hcard]
        refine Finset.sum_eq_zero fun i _ => zero_pow (pow_ne_zero i hp.out.ne_zero)
      map_add' := fieldFrobTrace_add hm hcard }
  have hker_wp : Nat.card wp.ker = p := by
    have hker_eq : (wp.ker : Set K) = Set.range (algebraMap (ZMod p) K) := by
      ext t; simp only [SetLike.mem_coe, Set.mem_range]
      change t ^ p - t = 0 ↔ _
      rw [sub_eq_zero, frob_fix_iff_mem_zmod]
    have hbij : Function.Bijective (fun c : ZMod p => (⟨algebraMap (ZMod p) K c, by
        rw [AddMonoidHom.mem_ker]; change (algebraMap (ZMod p) K c) ^ p - algebraMap (ZMod p) K c = 0
        rw [← map_pow, ZMod.pow_card, sub_self]⟩ : wp.ker)) := by
      refine ⟨fun c₁ c₂ h => (algebraMap (ZMod p) K).injective (congrArg Subtype.val h), fun ⟨t, ht⟩ => ?_⟩
      have ht' : t ∈ Set.range (algebraMap (ZMod p) K) := by rw [← hker_eq]; exact ht
      rcases ht' with ⟨c, rfl⟩; exact ⟨c, rfl⟩
    rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij, ZMod.card]
  have hTr_surj : Tr.range = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact ⟨algebraMap (ZMod p) K c * θ, by
      change fieldFrobTrace (p := p) m (algebraMap (ZMod p) K c * θ) = c
      rw [fieldFrobTrace_zmod_mul hm hcard, hθ, mul_one]⟩
  have hTr_range_card : Nat.card Tr.range = p := by
    rw [hTr_surj, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hwp_le_ker : wp.range ≤ Tr.ker := by
    rintro _ ⟨t, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply (algebraMap (ZMod p) K).injective
    rw [map_zero]
    change algebraMap (ZMod p) K (fieldFrobTrace (p := p) m (t ^ p - t)) = 0
    rw [algebraMap_fieldFrobTrace hm hcard]
    have htele : ∀ r : ℕ, ∑ i ∈ Finset.range r, (t ^ p - t) ^ (p ^ i) = t ^ (p ^ r) - t := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, sub_pow_char_pow, ← pow_mul, ← pow_succ']
        ring
    rw [htele m, ← hcard, FiniteField.pow_card, sub_self]
  have hwp_range_eq : wp.range = Tr.ker := by
    have h1 := addMonoidHom_natCard_range_mul_ker wp
    have h2 := addMonoidHom_natCard_range_mul_ker Tr
    have hmul : p * Nat.card wp.range = p * Nat.card Tr.ker := by
      calc p * Nat.card wp.range = Nat.card wp.range * Nat.card wp.ker := by rw [hker_wp, mul_comm]
        _ = Nat.card Tr.range * Nat.card Tr.ker := h1.trans h2.symm
        _ = p * Nat.card Tr.ker := by rw [hTr_range_card]
    have hcard_eq := Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
    exact AddSubgroup.eq_of_le_of_card_ge hwp_le_ker hcard_eq.ge
  refine ⟨⟨θ, hθ⟩, fun z => ?_⟩
  by_cases hz : fieldFrobTrace (p := p) m z = 0
  · rw [ite_eq_left hz]
    have hmem : z ∈ wp.range := by rw [hwp_range_eq]; exact hz
    rcases hmem with ⟨t₀, ht₀⟩
    have hfib : (Finset.univ.filter fun t : K => t ^ p - t = z) =
        Finset.univ.image (fun k : wp.ker => t₀ + (k : K)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ht
        have hdiff : t - t₀ ∈ wp.ker := by
          rw [AddMonoidHom.mem_ker]; change wp (t - t₀) = 0
          rw [map_sub]; exact sub_eq_zero.mpr (ht.trans ht₀.symm)
        exact ⟨⟨t - t₀, hdiff⟩, add_sub_cancel t₀ t⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        change wp (t₀ + k) = z
        rw [map_add, ht₀, AddMonoidHom.mem_ker.mp hk, add_zero]
    rw [hfib, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (add_left_cancel h)),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hker_wp]
  · rw [ite_eq_right hz]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    have hmem : z ∈ wp.range := ⟨t, ht⟩
    rw [hwp_range_eq] at hmem
    exact hz hmem

/-- The twisted elliptic Artin–Schreier character sum over ANY finite extension `K / ZMod p`
of cardinality `p^m`:
`S_m(ξ, η) = ∑_{(x, y) ∈ E_aff(K)} ψ_p(Tr_{K/𝔽_p}(ξ x + η y))`. -/
noncomputable def twistedEllipticCharSum {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (m : ℕ) (a b ξ η : ZMod p) : ℂ :=
  let aK := algebraMap (ZMod p) K a
  let bK := algebraMap (ZMod p) K b
  let xiK := algebraMap (ZMod p) K ξ
  let etaK := algebraMap (ZMod p) K η
  ∑ xy ∈ Finset.univ.filter (fun xy : K × K => xy.2 ^ 2 = xy.1 ^ 3 + aK * xy.1 + bK),
    (ZMod.stdAddChar (fieldFrobTrace (p := p) m (xiK * xy.1 + etaK * xy.2)) : ℂ)

lemma twistedEllipticCharSum_one {p : ℕ} [Fact p.Prime] (a b ξ η : ZMod p) :
    twistedEllipticCharSum (ZMod p) 1 a b ξ η =
      ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1 + η * xy.2) : ℂ) := by
  unfold twistedEllipticCharSum
  simp only [Algebra.algebraMap_self, RingHom.id_apply, fieldFrobTrace_one]

/-- Exact Artin–Schreier twist decomposition of `twistedEllipticCharSum` over ANY `K / ZMod p`
of cardinality `p ^ m` (**INCLUDING `p ∣ m`!**) using `θ ∈ K` with `Tr_m(θ) = 1`:
1. `∑ j : ZMod p, N_m(j) = p * |E_aff(K)|`,
2. `S_m(ξ, η) = p⁻¹ * ∑ j : ZMod p, N_m(j) * ψ_p(j)`! -/
theorem twistedEllipticCharSum_eq_twist_fourier {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (a b ξ η : ZMod p) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let xiK := algebraMap (ZMod p) K ξ
    let etaK := algebraMap (ZMod p) K η
    ∃ θ : K,
      let N : ZMod p → ℕ := fun j =>
        (Finset.univ.filter fun xyt : K × K × K =>
          xyt.2.1 ^ 2 = xyt.1 ^ 3 + aK * xyt.1 + bK ∧
          xyt.2.2 ^ p - xyt.2.2 = xiK * xyt.1 + etaK * xyt.2.1 + (-(algebraMap (ZMod p) K j * θ))).card
      (∑ j : ZMod p, N j) =
        p * (Finset.univ.filter fun xy : K × K => xy.2 ^ 2 = xy.1 ^ 3 + aK * xy.1 + bK).card ∧
      twistedEllipticCharSum K m a b ξ η =
        ((p : ℝ) : ℂ)⁻¹ * ∑ j : ZMod p, (N j : ℂ) * (ZMod.stdAddChar j : ℂ) := by
  intro aK bK xiK etaK
  obtain ⟨⟨θ, hθ⟩, hfib⟩ := additive_hilbert90_all_m hm hcard
  refine ⟨θ, ?_, ?_⟩
  · -- 1. `∑ j, N j = p * |E_aff(K)|`:
    dsimp only
    let E_aff : Finset (K × K) :=
      Finset.univ.filter fun xy : K × K => xy.2 ^ 2 = xy.1 ^ 3 + aK * xy.1 + bK
    have hNj_eq : ∀ j : ZMod p,
        (Finset.univ.filter fun xyt : K × K × K =>
          xyt.2.1 ^ 2 = xyt.1 ^ 3 + aK * xyt.1 + bK ∧
          xyt.2.2 ^ p - xyt.2.2 = xiK * xyt.1 + etaK * xyt.2.1 + (-(algebraMap (ZMod p) K j * θ))).card =
        ∑ xy ∈ E_aff, if fieldFrobTrace m (xiK * xy.1 + etaK * xy.2) = j then p else 0 := fun j => by
      have hgroup : (Finset.univ.filter fun xyt : K × K × K =>
            xyt.2.1 ^ 2 = xyt.1 ^ 3 + aK * xyt.1 + bK ∧
            xyt.2.2 ^ p - xyt.2.2 = xiK * xyt.1 + etaK * xyt.2.1 + (-(algebraMap (ZMod p) K j * θ))) =
          (E_aff.sigma (fun xy => Finset.univ.filter fun t : K =>
            t ^ p - t = xiK * xy.1 + etaK * xy.2 + (-(algebraMap (ZMod p) K j * θ)))).map
            ⟨fun q => (q.1.1, q.1.2, q.2), fun q₁ q₂ h => by
              cases q₁; cases q₂; rcases Prod.mk.inj h with ⟨h1, h2⟩
              rcases Prod.mk.inj h2 with ⟨h3, h4⟩; congr; exact Prod.ext h1 h3⟩ := by
        ext ⟨x, y, t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
          E_aff]
        constructor
        · intro h; exact ⟨⟨(x, y), t⟩, ⟨h.1, h.2⟩, rfl⟩
        · rintro ⟨⟨⟨x', y'⟩, t'⟩, ⟨h1, h2⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          exact ⟨h1, h2⟩
      rw [hgroup, Finset.card_map, Finset.card_sigma]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [hfib]
      have htr : fieldFrobTrace m (xiK * xy.1 + etaK * xy.2 + (-(algebraMap (ZMod p) K j * θ))) =
          fieldFrobTrace m (xiK * xy.1 + etaK * xy.2) - j := by
        rw [← sub_eq_add_neg, fieldFrobTrace_sub hm hcard, fieldFrobTrace_zmod_mul hm hcard, hθ, mul_one]
      simp only [htr, sub_eq_zero]
    simp_rw [hNj_eq]
    rw [Finset.sum_comm]
    calc ∑ xy ∈ E_aff, ∑ j : ZMod p, (if fieldFrobTrace m (xiK * xy.1 + etaK * xy.2) = j then p else 0)
        = ∑ _xy ∈ E_aff, p := Finset.sum_congr rfl fun xy _ => by simp
      _ = p * E_aff.card := by simp [mul_comm]
  · -- 2. `S_m(ξ, η) = p⁻¹ * ∑ j, N j * ψ_p(j)`:
    dsimp only
    let E_aff : Finset (K × K) :=
      Finset.univ.filter fun xy : K × K => xy.2 ^ 2 = xy.1 ^ 3 + aK * xy.1 + bK
    have hNj_eq : ∀ j : ZMod p,
        ((Finset.univ.filter fun xyt : K × K × K =>
          xyt.2.1 ^ 2 = xyt.1 ^ 3 + aK * xyt.1 + bK ∧
          xyt.2.2 ^ p - xyt.2.2 = xiK * xyt.1 + etaK * xyt.2.1 + (-(algebraMap (ZMod p) K j * θ))).card : ℂ) =
        ∑ xy ∈ E_aff, if fieldFrobTrace m (xiK * xy.1 + etaK * xy.2) = j then (p : ℂ) else 0 := fun j => by
      have hnat : (Finset.univ.filter fun xyt : K × K × K =>
            xyt.2.1 ^ 2 = xyt.1 ^ 3 + aK * xyt.1 + bK ∧
            xyt.2.2 ^ p - xyt.2.2 = xiK * xyt.1 + etaK * xyt.2.1 + (-(algebraMap (ZMod p) K j * θ))).card =
          ∑ xy ∈ E_aff, if fieldFrobTrace m (xiK * xy.1 + etaK * xy.2) = j then p else 0 := by
        have hgroup : (Finset.univ.filter fun xyt : K × K × K =>
              xyt.2.1 ^ 2 = xyt.1 ^ 3 + aK * xyt.1 + bK ∧
              xyt.2.2 ^ p - xyt.2.2 = xiK * xyt.1 + etaK * xyt.2.1 + (-(algebraMap (ZMod p) K j * θ))) =
            (E_aff.sigma (fun xy => Finset.univ.filter fun t : K =>
              t ^ p - t = xiK * xy.1 + etaK * xy.2 + (-(algebraMap (ZMod p) K j * θ)))).map
              ⟨fun q => (q.1.1, q.1.2, q.2), fun q₁ q₂ h => by
                cases q₁; cases q₂; rcases Prod.mk.inj h with ⟨h1, h2⟩
                rcases Prod.mk.inj h2 with ⟨h3, h4⟩; congr; exact Prod.ext h1 h3⟩ := by
          ext ⟨x, y, t⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma, E_aff]
          constructor
          · intro h; exact ⟨⟨(x, y), t⟩, ⟨h.1, h.2⟩, rfl⟩
          · rintro ⟨⟨⟨x', y'⟩, t'⟩, ⟨h1, h2⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
            exact ⟨h1, h2⟩
        rw [hgroup, Finset.card_map, Finset.card_sigma]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [hfib]
        have htr : fieldFrobTrace m (xiK * xy.1 + etaK * xy.2 + (-(algebraMap (ZMod p) K j * θ))) =
            fieldFrobTrace m (xiK * xy.1 + etaK * xy.2) - j := by
          rw [← sub_eq_add_neg, fieldFrobTrace_sub hm hcard, fieldFrobTrace_zmod_mul hm hcard, hθ, mul_one]
        simp only [htr, sub_eq_zero]
      rw [hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> simp
    simp_rw [hNj_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∑ xy ∈ E_aff, ∑ j : ZMod p,
        (if fieldFrobTrace (p := p) m (xiK * xy.1 + etaK * xy.2) = j then (p : ℂ) else 0) * (ZMod.stdAddChar j : ℂ) =
        (p : ℂ) * ∑ xy ∈ E_aff, (ZMod.stdAddChar (fieldFrobTrace (p := p) m (xiK * xy.1 + etaK * xy.2)) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [Finset.sum_eq_single (fieldFrobTrace (p := p) m (xiK * xy.1 + etaK * xy.2))]
      · rw [ite_eq_left rfl]
      · intro j _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hinner]
    have hp_ne : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hp_cast : ((p : ℝ) : ℂ) = (p : ℂ) := by norm_cast
    rw [← hp_cast, inv_mul_cancel_left₀ hp_ne]
    rfl

/-- `[ADVANCE]` **UNCONDITIONAL TWISTED ELLIPTIC BOMBIERI–STEPANOV CHARACTER-SUM BOUND
(ZERO ÉTALE COHOMOLOGY, ZERO `L`-SERIES, ALL `k ≥ 3` INCLUDING `p ∣ 2k`!):**
For EVERY prime `p ≥ 5`, EVERY smooth short Weierstrass elliptic curve `y² = x³ + a x + b`
over `ZMod p`, EVERY `ξ, η : ZMod p` with `η ≠ 0`, and EVERY finite extension `K / ZMod p`
of cardinality `|K| = (p ^ k) ^ 2` with `k ≥ 3` (or any `k ≥ 1` with `p ^ k ≥ 4 p² + 2 p`):
1. `‖twistedEllipticCharSum K (2 * k) a b ξ η‖ ≤ (4 * p + 2) * (p ^ k)`, AND
2. ALL FIVE obligations of Track 11 Fence 2 hold simultaneously with `d₀ = 2, C = 4 p - 1, C₀ = 3`! -/
theorem twistedEllipticCharSum_bombieri_even_bound
    {p k : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hk : 1 ≤ k)
    (hQ_big : 4 * p ^ 2 + 2 * p ≤ p ^ k)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hη : η ≠ 0)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = (p ^ k) ^ 2) :
    ‖twistedEllipticCharSum K (2 * k) a b ξ η‖ ≤
      ((4 * p + 2 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) := by
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hcard2k : Fintype.card K = p ^ (2 * k) := by rw [hcard, ← pow_mul, mul_comm]
  let aK := algebraMap (ZMod p) K a
  let bK := algebraMap (ZMod p) K b
  let xiK := algebraMap (ZMod p) K ξ
  let etaK := algebraMap (ZMod p) K η
  have hΔK : (shortWeierstrass aK bK).Δ ≠ 0 := by
    have hmap : (shortWeierstrass aK bK).Δ = algebraMap (ZMod p) K (shortWeierstrass a b).Δ := by
      rw [shortWeierstrass_Δ, shortWeierstrass_Δ]
      simp only [aK, bK, map_neg, map_mul, map_add, map_pow, map_ofNat]
    rw [hmap]; exact (map_ne_zero (algebraMap (ZMod p) K)).mpr hΔ
  have hηK : etaK ≠ 0 := (map_ne_zero (algebraMap (ZMod p) K)).mpr hη
  obtain ⟨θ, hsum_N, hS_eq⟩ := twistedEllipticCharSum_eq_twist_fourier (by omega : 1 ≤ 2 * k) K
    hcard2k a b ξ η
  let Nnat : ZMod p → ℕ := fun j =>
    (Finset.univ.filter fun xyt : K × K × K =>
      xyt.2.1 ^ 2 = xyt.1 ^ 3 + aK * xyt.1 + bK ∧
      xyt.2.2 ^ p - xyt.2.2 = xiK * xyt.1 + etaK * xyt.2.1 + (-(algebraMap (ZMod p) K j * θ))).card
  let N : ZMod p → ℝ := fun j => (Nnat j : ℝ)
  set M : ℝ := (((p ^ k) ^ 2 : ℕ) : ℝ) + ((4 * p - 1 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ)
  have hM : ∀ j : ZMod p, N j ≤ M := fun j => by
    have hup := ArtinSchreierEllipticRing.artinSchreier_elliptic_affine_le
      (p := p) (F := K) (a := aK) (b := bK) (ξ := xiK) (η := etaK)
      (c := -(algebraMap (ZMod p) K j * θ)) hp5 hk hcard hQ_big hΔK hηK
    have hle_nat : Nnat j ≤ (p ^ k) ^ 2 + (4 * p - 1) * (p ^ k) :=
      hup.trans (Nat.sub_le _ 1)
    have hle_r : (Nnat j : ℝ) ≤ (((p ^ k) ^ 2 + (4 * p - 1) * (p ^ k) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle_nat
    dsimp only [N, M]
    push_cast at hle_r ⊢; exact hle_r
  have hQ6 : 6 ≤ p ^ k := by nlinarith
  have hE_lo := EllipticCoordRing.bombieri_elliptic_affine_lower (F := K) hp5 hk hcard hQ6 aK bK
  have hsum_lo : (p : ℝ) * ((((p ^ k) ^ 2 : ℕ) : ℝ) - 3 * ((p ^ k : ℕ) : ℝ)) ≤ ∑ j : ZMod p, N j := by
    have hcast : (∑ j : ZMod p, N j) =
        (p : ℝ) * ((Finset.univ.filter fun xy : K × K => xy.2 ^ 2 = xy.1 ^ 3 + aK * xy.1 + bK).card : ℝ) := by
      dsimp only [N]
      rw [← Nat.cast_sum, hsum_N, Nat.cast_mul]
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hE_lo (Nat.cast_nonneg p)
  have hχ1 : ∀ j : ZMod p, ‖(ZMod.stdAddChar j : ℂ)‖ = 1 := fun j => Circle.norm_coe _
  have hχ0 : ∑ j : ZMod p, (ZMod.stdAddChar j : ℂ) = 0 := by
    have h := sum_stdAddChar_mul (N := p) 1
    simpa [hp.out.ne_one] using h
  have hcancel := (galois_twist_upper_to_charSum_and_lower N M hM).1
    (fun j => (ZMod.stdAddChar j : ℂ)) hχ1 hχ0
  rw [ZMod.card] at hcancel
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  rw [hS_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
  have h4p1 : ((4 * p - 1 : ℕ) : ℝ) + 3 = ((4 * p + 2 : ℕ) : ℝ) := by
    have h1 : 1 ≤ 4 * p := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  have hdiff : (p : ℝ) * M - ∑ j : ZMod p, N j ≤
      (p : ℝ) * (((4 * p + 2 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ)) := by
    dsimp only [M]; rw [← h4p1]; nlinarith
  have hnorm_sum : ‖∑ j : ZMod p, (Nnat j : ℂ) * (ZMod.stdAddChar j : ℂ)‖ =
      ‖∑ j : ZMod p, (N j : ℂ) * (ZMod.stdAddChar j : ℂ)‖ := rfl
  rw [hnorm_sum]
  calc (p : ℝ)⁻¹ * ‖∑ j : ZMod p, (N j : ℂ) * (ZMod.stdAddChar j : ℂ)‖
      ≤ (p : ℝ)⁻¹ * ((p : ℝ) * (((4 * p + 2 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hcancel.trans hdiff) (by positivity)
    _ = ((4 * p + 2 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) := inv_mul_cancel_left₀ hp_pos.ne' _

/-- Canonical extension-degree character sum `S_m(ξ, η)` over `GaloisField p m` (using `ZMod p` at `m = 1`). -/
noncomputable def twistedEllipticSumSeq {p : ℕ} [Fact p.Prime] (a b ξ η : ZMod p) (m : ℕ) : ℂ :=
  if m = 1 then
    twistedEllipticCharSum (ZMod p) 1 a b ξ η
  else if 1 ≤ m then
    let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    twistedEllipticCharSum (GaloisField p m) m a b ξ η
  else 0

/-- `[ADVANCE]` **Complete Discharge of Fence 2 for Twisted Elliptic Artin–Schreier Sums `S_m(ξ, η)`
(`η ≠ 0`) & Sharp `m = 1` Weil Bound `≤ 4 √p` Modulo ONLY Fence 1 (`L`-Polynomiality `D ≤ 4`):**
Feeds `twistedEllipticCharSum_bombieri_even_bound` directly into `bombieri_stepanov_langSheaf_master_assembly`
with `d₀ = 2, k₀ = 3` (since `p ≥ 5 ⇒ p³ ≥ 5 p² > 4 p² + 2 p`, ALL `k ≥ 3` work with ZERO
divisibility exceptions, including `p ∣ 2k`!). -/
theorem twistedEllipticCharSum_sharp_m1_of_Lpoly
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hη : η ≠ 0)
    -- ONLY REMAINING HYPOTHESIS = FENCE 1 (`L`-polynomiality of degree `≤ 4`):
    (R : Multiset ℂ) (hR_card : R.card ≤ 4)
    (hL_trace : ∀ m ≥ 1, twistedEllipticSumSeq a b ξ η m = -(R.map fun ω => ω ^ m).sum) :
    ‖∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1 + η * xy.2) : ℂ)‖ ≤
      4 * Real.sqrt (p : ℝ) := by
  -- Discharge ALL 5 obligations of Fence 2 via `twistedEllipticCharSum_eq_twist_fourier` +
  -- `artinSchreier_elliptic_affine_le` + `bombieri_elliptic_affine_lower` for ALL `k ≥ 3`!
  have htwists : ∀ k ≥ 3,
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
        (N : ι → ℝ) (χ : ι → ℂ),
        (∀ g, N g ≤ (Real.sqrt (p : ℝ)) ^ (2 * (2 * k)) +
          ((4 * p - 1 : ℕ) : ℝ) * (Real.sqrt (p : ℝ)) ^ (2 * k)) ∧
        (Fintype.card ι : ℝ) * ((Real.sqrt (p : ℝ)) ^ (2 * (2 * k)) -
          (3 : ℝ) * (Real.sqrt (p : ℝ)) ^ (2 * k)) ≤ ∑ g : ι, N g ∧
        (∀ g, ‖χ g‖ = 1) ∧
        (∑ g : ι, χ g) = 0 ∧
        twistedEllipticSumSeq a b ξ η (2 * k) =
          ((Fintype.card ι : ℝ) : ℂ)⁻¹ * ∑ g : ι, (N g : ℂ) * χ g := by
    intro k hk3
    let K := GaloisField p (2 * k)
    let _ : Fintype K := Fintype.ofFinite K
    have hcard2k : Fintype.card K = p ^ (2 * k) := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (2 * k) (by omega)
    have hcard_sq : Fintype.card K = (p ^ k) ^ 2 := by rw [hcard2k, ← pow_mul, mul_comm]
    have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    have hQ_big : 4 * p ^ 2 + 2 * p ≤ p ^ k := by
      have hp3 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk3
      have h5 : 4 * p ^ 2 + 2 * p ≤ p ^ 3 := by nlinarith
      exact h5.trans hp3
    have hQ6 : 6 ≤ p ^ k := by nlinarith
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let xiK := algebraMap (ZMod p) K ξ
    let etaK := algebraMap (ZMod p) K η
    have hΔK : (shortWeierstrass aK bK).Δ ≠ 0 := by
      have hmap : (shortWeierstrass aK bK).Δ = algebraMap (ZMod p) K (shortWeierstrass a b).Δ := by
        rw [shortWeierstrass_Δ, shortWeierstrass_Δ]
        simp only [aK, bK, map_neg, map_mul, map_add, map_pow, map_ofNat]
      rw [hmap]; exact (map_ne_zero (algebraMap (ZMod p) K)).mpr hΔ
    have hηK : etaK ≠ 0 := (map_ne_zero (algebraMap (ZMod p) K)).mpr hη
    obtain ⟨θ, hsum_N, hS_eq⟩ := twistedEllipticCharSum_eq_twist_fourier (by omega : 1 ≤ 2 * k) K
      hcard2k a b ξ η
    let Nnat : ZMod p → ℕ := fun j =>
      (Finset.univ.filter fun xyt : K × K × K =>
        xyt.2.1 ^ 2 = xyt.1 ^ 3 + aK * xyt.1 + bK ∧
        xyt.2.2 ^ p - xyt.2.2 = xiK * xyt.1 + etaK * xyt.2.1 + (-(algebraMap (ZMod p) K j * θ))).card
    have hsqrt2k : (Real.sqrt (p : ℝ)) ^ (2 * k) = ((p ^ k : ℕ) : ℝ) := by
      rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg p), Nat.cast_pow]
    have hsqrt4k : (Real.sqrt (p : ℝ)) ^ (2 * (2 * k)) = (((p ^ k) ^ 2 : ℕ) : ℝ) := by
      rw [show 2 * (2 * k) = (2 * k) * 2 by ring, pow_mul, hsqrt2k]; push_cast; rfl
    have hS_seq : twistedEllipticSumSeq a b ξ η (2 * k) = twistedEllipticCharSum K (2 * k) a b ξ η := by
      unfold twistedEllipticSumSeq
      rw [ite_eq_right (by omega : 2 * k ≠ 1), ite_eq_left (by omega : 1 ≤ 2 * k)]
    refine ⟨ZMod p, inferInstance, inferInstance, ⟨0⟩, fun j => (Nnat j : ℝ),
      fun j => (ZMod.stdAddChar j : ℂ), ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [hsqrt4k, hsqrt2k]
      have hup := ArtinSchreierEllipticRing.artinSchreier_elliptic_affine_le
        (p := p) (F := K) (a := aK) (b := bK) (ξ := xiK) (η := etaK)
        (c := -(algebraMap (ZMod p) K j * θ)) hp5 (by omega) hcard_sq hQ_big hΔK hηK
      have hle_r : (Nnat j : ℝ) ≤ (((p ^ k) ^ 2 + (4 * p - 1) * (p ^ k) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hup.trans (Nat.sub_le _ 1))
      dsimp only
      push_cast at hle_r ⊢; exact hle_r
    · rw [ZMod.card, hsqrt4k, hsqrt2k]
      have hE_lo := EllipticCoordRing.bombieri_elliptic_affine_lower (F := K) hp5 (by omega)
        hcard_sq hQ6 aK bK
      have hcast : (∑ j : ZMod p, (Nnat j : ℝ)) =
          (p : ℝ) * ((Finset.univ.filter fun xy : K × K => xy.2 ^ 2 = xy.1 ^ 3 + aK * xy.1 + bK).card : ℝ) := by
        rw [← Nat.cast_sum, hsum_N, Nat.cast_mul]
      rw [hcast]
      exact mul_le_mul_of_nonneg_left hE_lo (Nat.cast_nonneg p)
    · intro j; exact Circle.norm_coe _
    · have h := sum_stdAddChar_mul (N := p) 1; simpa [hp.out.ne_one] using h
    · rw [ZMod.card, hS_seq, hS_eq]
      congr 1
  have hmaster := bombieri_stepanov_langSheaf_master_assembly (p := p) (D := 4) (d₀ := 2) (k₀ := 3)
    hp.out.pos (by decide) (twistedEllipticSumSeq a b ξ η) R hR_card hL_trace
    ((4 * p - 1 : ℕ) : ℝ) 3 htwists
  have h1 : twistedEllipticSumSeq a b ξ η 1 =
      ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1 + η * xy.2) : ℂ) := by
    unfold twistedEllipticSumSeq; rw [ite_eq_left rfl, twistedEllipticCharSum_one]
  rw [h1] at hmaster
  simpa using hmaster

/-! ### 4B. Concrete Bitcoin `secp256k1` Direct Wiring (Cofactor-1 `k • Secp256k1.G` Bridge) -/

/-- Short Weierstrass curve of Bitcoin `secp256k1` (`a = 0, b = 7`) matches `Secp256k1.affCurve`. -/
lemma secp256k1_Δ_ne_zero :
    (shortWeierstrass (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p)).Δ ≠ 0 := by
  rw [shortWeierstrass_Δ]
  intro h0
  have h1 : (21168 : ZMod Secp256k1.p) = 0 := by linear_combination -h0
  have hdvd : Secp256k1.p ∣ 21168 := (ZMod.natCast_eq_zero_iff 21168 Secp256k1.p).mp h1
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hgt : 21168 < Secp256k1.p := by norm_num [Secp256k1.p]
  omega

/-- `[ADVANCE]` **Concrete Bitcoin `secp256k1` Unconditional Bombieri–Stepanov Twisted Character Sum Bound:**
For EVERY `ξ, η : ZMod Secp256k1.p` with `η ≠ 0`, EVERY `k ≥ 3`, and EVERY extension `K / 𝔽_p`
of cardinality `(Secp256k1.p ^ k) ^ 2` (including `p ∣ 2k`!), unconditionally (zero étale cohomology!):
`‖twistedEllipticCharSum K (2 * k) 0 7 ξ η‖ ≤ (4 * Secp256k1.p + 2) * Secp256k1.p ^ k`! -/
theorem secp256k1_twistedEllipticCharSum_bombieri_even_bound
    {k : ℕ} (hk3 : 3 ≤ k) {ξ η : ZMod Secp256k1.p} (hη : η ≠ 0)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod Secp256k1.p) K]
    (hcard : Fintype.card K = (Secp256k1.p ^ k) ^ 2) :
    ‖twistedEllipticCharSum K (2 * k) 0 7 ξ η‖ ≤
      ((4 * Secp256k1.p + 2 : ℕ) : ℝ) * ((Secp256k1.p ^ k : ℕ) : ℝ) := by
  have hp5 : 5 ≤ Secp256k1.p := by norm_num [Secp256k1.p]
  have hQ_big : 4 * Secp256k1.p ^ 2 + 2 * Secp256k1.p ≤ Secp256k1.p ^ k := by
    have hp3 : Secp256k1.p ^ 3 ≤ Secp256k1.p ^ k :=
      Nat.pow_le_pow_right (Fact.out : Nat.Prime Secp256k1.p).pos hk3
    have h5 : 4 * Secp256k1.p ^ 2 + 2 * Secp256k1.p ≤ Secp256k1.p ^ 3 := by nlinarith
    exact h5.trans hp3
  exact twistedEllipticCharSum_bombieri_even_bound hp5 (by omega) hQ_big secp256k1_Δ_ne_zero hη K hcard

/-- General cofactor-1 sum bijection: for ANY smooth short Weierstrass curve over `ZMod p`
(`p ≥ 5` prime) and generator `G` of prime order `n` with `p + 1 + 2 √p < 2 n`,
`Fintype.card W.Point = n` and summing over `k ∈ Icc 1 (n - 1)` of `k • G` equals summing over
all affine points `(x, y)` of `y² = x³ + a x + b`! -/
lemma shortWeierstrass_cofactor_one_card_and_sum
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    Fintype.card (shortWeierstrass a b).toAffine.Point = n ∧
    ∀ f : ZMod p → ZMod p → ℂ,
      ∑ k ∈ Finset.Icc 1 (n - 1), f (affPointX (k • G)) (affPointY (k • G)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p =>
            xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b), f xy.1 xy.2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  let W := (shortWeierstrass a b).toAffine
  have hcard_z : (Fintype.card W.Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) := by
    have hcard_opt : Fintype.card W.Point = 1 + Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } := by
      rw [Fintype.card_congr (affPointEquivOption W), Fintype.card_option, add_comm]
    have hns_iff : ∀ x y : ZMod p, W.Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := fun x y => by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, shortWeierstrass_equation_iff]
    have hsub_card : Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } =
        ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun xy : ZMod p × ZMod p => W.Nonsingular xy.1 xy.2) =
          (Finset.univ.sigma (fun x : ZMod p => Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).map
            ⟨fun q => (q.1, q.2), fun q₁ q₂ h => by cases q₁; cases q₂; cases h; rfl⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma, hns_iff]
        exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨x', y'⟩, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
      rw [hfilt, Finset.card_map, Finset.card_sigma]
    rw [hcard_opt, hsub_card]; push_cast
    have hsum : ∑ x : ZMod p, ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card : ℤ) =
        (p : ℤ) + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) := by
      calc _ = ∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ)) :=
            Finset.sum_congr rfl fun x _ => card_sq_eq_one_add_quadraticChar h2 _
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]; simp
    linarith
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := cubic_monic_deg3_not_isSquare a b
  have hweil := norm_sum_quadraticChar_eval_le (p := p) (by omega : 3 ≤ p) hf_mon hf_nsq
  rw [hf_deg] at hweil
  have heval : ∀ x : ZMod p, (X ^ 3 + C a * X + C b).eval x = x ^ 3 + a * x + b := fun x => by simp
  simp_rw [heval] at hweil
  have hhasse : (Fintype.card W.Point : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by
    have hnorm : |∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)| ≤
        2 * Real.sqrt (p : ℝ) := by
      have h1 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)‖ =
          |∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)| := by
        rw [show (∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) =
            ((∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) : ℝ) : ℂ) by
              push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      rw [← h1]; simpa using hweil
    have hcast : ((Fintype.card W.Point : ℤ) : ℝ) =
        (((p : ℤ) + 1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) : ℤ) : ℝ) :=
      congrArg Int.cast hcard_z
    push_cast at hcast; linarith [(abs_le.mp hnorm).2]
  have hord : addOrderOf G = n := by
    have hdvd : addOrderOf G ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hnG
    rcases hn.out.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · exfalso
      have : 1 • G = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero (x := G)
      exact hG_ne (by simpa using this)
    · exact hself
  have hdvd_card : n ∣ Fintype.card W.Point := by rw [← hord]; exact addOrderOf_dvd_card (x := G)
  rcases hdvd_card with ⟨h, hcard_nh⟩
  have hlt2n : Fintype.card W.Point < 2 * n := by
    have h2sqrt_lt : 2 * Real.sqrt (p : ℝ) < 2 * (n : ℝ) - ((p : ℝ) + 1) := by
      have hdiff_nn : 0 ≤ 2 * (n : ℝ) - ((p : ℝ) + 1) := by
        have : ((p + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_le.mpr hle
        push_cast at this; linarith
      have hsq_r : (2 * Real.sqrt (p : ℝ)) ^ 2 < (2 * (n : ℝ) - ((p : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hcast : ((4 * p : ℕ) : ℝ) < (((2 * n - (p + 1)) ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hsq
        rw [Nat.cast_pow, Nat.cast_sub hle] at hcast; push_cast at hcast ⊢; linarith
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    exact Nat.cast_lt.mp (by push_cast; linarith : (Fintype.card W.Point : ℝ) < ((2 * n : ℕ) : ℝ))
  have hh1 : h = 1 := by
    have hpos : 0 < Fintype.card W.Point := Fintype.card_pos_iff.mpr ⟨0⟩
    have hh_pos : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with rfl | hp'
      · rw [mul_zero] at hcard_nh; omega
      · exact hp'
    by_contra hne
    have hh2 : 2 ≤ h := by omega
    have hge : 2 * n ≤ n * h := by nlinarith
    omega
  have hcard_n : Fintype.card W.Point = n := by rw [hcard_nh, hh1, mul_one]
  refine ⟨hcard_n, fun f => ?_⟩
  let E_aff : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b
  have hE_aff_card : E_aff.card = n - 1 := by
    have hopt : Fintype.card W.Point = 1 + Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } := by
      rw [Fintype.card_congr (affPointEquivOption W), Fintype.card_option, add_comm]
    have hsub : E_aff.card = Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } := by
      rw [Fintype.card_subtype]; congr 1; ext ⟨x, y⟩
      simp only [E_aff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          ((shortWeierstrass_equation_iff a b x y).mpr h),
        fun h => (shortWeierstrass_equation_iff a b x y).mp h.1⟩
    omega
  have hIcc_card : (Finset.Icc 1 (n - 1)).card = E_aff.card := by
    rw [Nat.card_Icc, hE_aff_card]; have := hn.out.two_le; omega
  have hkG_ne0 : ∀ k ∈ Finset.Icc 1 (n - 1), k • G ≠ 0 := fun k hk h0 => by
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0; rw [hord] at hd
    have hle' := Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hk).1; omega) hd
    have := (Finset.mem_Icc.mp hk).2; omega
  have hmem_E : ∀ k ∈ Finset.Icc 1 (n - 1), (affPointX (k • G), affPointY (k • G)) ∈ E_aff := fun k hk => by
    cases hP : (k • G : W.Point) with
    | zero => exact absurd hP (hkG_ne0 k hk)
    | some x y hns =>
      simp only [E_aff, Finset.mem_filter, Finset.mem_univ, true_and, affPointX, affPointY]
      exact (shortWeierstrass_equation_iff a b x y).mp hns.1
  have hinj : Set.InjOn (fun k => (affPointX (k • G), affPointY (k • G)))
      (Finset.Icc 1 (n - 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hpt_eq : (k₁ • G : W.Point) = k₂ • G := by
      cases h1 : (k₁ • G : W.Point) with
      | zero => exact absurd h1 (hkG_ne0 k₁ hk₁)
      | some x₁ y₁ hns₁ =>
        cases h2 : (k₂ • G : W.Point) with
        | zero => exact absurd h2 (hkG_ne0 k₂ hk₂)
        | some x₂ y₂ hns₂ =>
          rw [h1, h2] at heq
          rcases Prod.mk.inj heq with ⟨hx, hy⟩
          change x₁ = x₂ at hx; change y₁ = y₂ at hy
          subst hx; subst hy; rfl
    have h12 := Finset.mem_Icc.mp hk₁; have h22 := Finset.mem_Icc.mp hk₂
    have hn_pos : 1 ≤ n := hn.out.pos
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hsub : (k₂ - k₁) • G = 0 := by
        have h : (k₂ - k₁) • G + k₁ • G = k₁ • G := by
          rw [← add_nsmul, Nat.sub_add_cancel hlt.le, hpt_eq]
        exact add_right_cancel (h.trans (zero_add _).symm)
      have hd := addOrderOf_dvd_of_nsmul_eq_zero hsub; rw [hord] at hd
      have := Nat.le_of_dvd (by omega) hd; omega
    · rfl
    · have hsub : (k₁ - k₂) • G = 0 := by
        have h : (k₁ - k₂) • G + k₂ • G = k₂ • G := by
          rw [← add_nsmul, Nat.sub_add_cancel hgt.le, ← hpt_eq]
        exact add_right_cancel (h.trans (zero_add _).symm)
      have hd := addOrderOf_dvd_of_nsmul_eq_zero hsub; rw [hord] at hd
      have := Nat.le_of_dvd (by omega) hd; omega
  have himg_eq : (Finset.Icc 1 (n - 1)).image (fun k => (affPointX (k • G), affPointY (k • G))) = E_aff :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmem_E)
      (by rw [Finset.card_image_of_injOn hinj, hIcc_card])
  change _ = ∑ xy ∈ E_aff, f xy.1 xy.2
  rw [← himg_eq, Finset.sum_image hinj]

/-- Concrete cofactor-1 `Fintype.card` & sum identity on Bitcoin `secp256k1` (`Secp256k1.G`). -/
lemma secp256k1_card_eq_n_and_sum :
    Fintype.card (shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.Point = Secp256k1.n ∧
    ∀ f : ZMod Secp256k1.p → ZMod Secp256k1.p → ℂ,
      ∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
          f (affPointX (k • Secp256k1.G)) (affPointY (k • Secp256k1.G)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod Secp256k1.p × ZMod Secp256k1.p =>
            xy.2 ^ 2 = xy.1 ^ 3 + 0 * xy.1 + 7), f xy.1 xy.2 :=
  shortWeierstrass_cofactor_one_card_and_sum
    (by norm_num [Secp256k1.p]) (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero
    Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n])
    (by norm_num [Secp256k1.p, Secp256k1.n])

/-- `[ADVANCE]` **Concrete Bitcoin `secp256k1` `α = 0, η ≠ 0` Slice of `HasLangSheafEllipticBound`
(`≤ 4 √p`) Reduced SOLELY to Fence 1 (`L`-Polynomiality of Degree `≤ 4`):**
ALL five obligations of Track 11 Fence 2 are completely discharged unconditionally by Track 16's
`ArtinSchreierEllipticRing` + Bombieri–Stepanov engine! -/
theorem secp256k1_E1_alpha0_eta_ne_zero_of_Lpoly
    {ξ η : ZMod Secp256k1.p} (hη : η ≠ 0)
    (R : Multiset ℂ) (hR_card : R.card ≤ 4)
    (hL_trace : ∀ m ≥ 1, twistedEllipticSumSeq (0 : ZMod Secp256k1.p) 7 ξ η m = -(R.map fun ω => ω ^ m).sum) :
    ‖∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        (ZMod.stdAddChar (ξ * affPointX (k • Secp256k1.G) + η * affPointY (k • Secp256k1.G)) : ℂ)‖ ≤
      4 * Real.sqrt (Secp256k1.p : ℝ) := by
  have hp5 : 5 ≤ Secp256k1.p := by norm_num [Secp256k1.p]
  rw [secp256k1_card_eq_n_and_sum.2 (fun x y => (ZMod.stdAddChar (ξ * x + η * y) : ℂ))]
  exact twistedEllipticCharSum_sharp_m1_of_Lpoly hp5 secp256k1_Δ_ne_zero hη R hR_card hL_trace

end Section4TwistedEllipticCharSum

/-! ## Section 5 (Front 2): Complete Resolution of Track 11's `n ∣ m` Lang-Cocycle Gap
    for EVERY `m ≥ 1` via Elementary `2q < 2q + 1` Surjectivity over `AlgebraicClosure K`! -/

section Section5AllMLangExactSequence

open scoped Classical

/-- Frobenius `ZMod p`-algebra endomorphism `x ↦ x ^ p` on any field `K` over `ZMod p`. -/
def frobAlgHom (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K] :
    K →ₐ[ZMod p] K :=
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  { toFun := fun x => x ^ p
    map_one' := one_pow p
    map_mul' := fun x y => mul_pow x y p
    map_zero' := zero_pow hp.out.ne_zero
    map_add' := fun x y => add_pow_char x y p
    commutes' := fun c => by rw [← map_pow, ZMod.pow_card] }

lemma frobAlgHom_apply {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] (x : K) :
    frobAlgHom p K x = x ^ p := rfl

lemma frobAlgHom_iter_eq_pow {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    (x : K) : ∀ i : ℕ, ((frobAlgHom p K)^[i]) x = x ^ (p ^ i)
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply', frobAlgHom_iter_eq_pow x i, frobAlgHom_apply, ← pow_mul,
      ← pow_succ]

/-- Frobenius fixed-field characterization for a finite subfield `K` (`|K| = q`) inside any
extension `L / K` (`x ^ q = x ↔ x ∈ range(algebraMap K L)`). -/
theorem frob_q_fix_iff_mem_field {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    (x : L) :
    x ^ (Fintype.card K) = x ↔ ∃ c : K, algebraMap K L c = x := by
  set q := Fintype.card K
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  constructor
  · intro hxq
    let P : L[X] := X ^ q - X
    have hP_deg : P.natDegree = q := by
      have hlt : (X : L[X]).degree < (X ^ q : L[X]).degree := by
        rw [degree_X, degree_X_pow]; exact WithBot.coe_lt_coe.mpr hq_gt1
      exact natDegree_eq_of_degree_eq_some
        (by dsimp only [P]; rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt (by rwa [degree_neg]),
          degree_X_pow])
    have hP_ne0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; omega
    let img : Finset L := Finset.univ.image (algebraMap K L)
    have himg_card : img.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
    have himg_sub : img ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot]
      dsimp only [P]; rw [eval_sub, eval_pow, eval_X, ← map_pow, FiniteField.pow_card, sub_self]
    have hrt_le : P.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP_deg.le)
    have heq_sets : img = P.roots.toFinset := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hx_rt : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot]
      dsimp only [P]; rw [eval_sub, eval_pow, eval_X, hxq, sub_self]
    rw [← heq_sets] at hx_rt
    rcases Finset.mem_image.mp hx_rt with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩; rw [← map_pow, FiniteField.pow_card]

/-- Frobenius additive group endomorphism on `(W.baseChange K).Point` (`(x, y) ↦ (x^p, y^p)`). -/
noncomputable def frobPt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    ((shortWeierstrass a b).toAffine.baseChange K).Point →+
      ((shortWeierstrass a b).toAffine.baseChange K).Point :=
  WeierstrassCurve.Affine.Point.map (frobAlgHom p K)

/-- Base-change additive group embedding from `W(𝔽_p)` into `W(K)`. -/
noncomputable def baseChangePt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point →+
      ((shortWeierstrass a b).toAffine.baseChange K).Point :=
  WeierstrassCurve.Affine.Point.map (Algebra.ofId (ZMod p) K)

/-- Base-change additive group embedding from `W(K)` into `W(L)` for any `ZMod p`-algebra map `K →ₐ[ZMod p] L`. -/
noncomputable def extPt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K L : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    [Field L] [DecidableEq L] [Algebra (ZMod p) L] [Algebra K L] [IsScalarTower (ZMod p) K L] :
    ((shortWeierstrass a b).toAffine.baseChange K).Point →+
      ((shortWeierstrass a b).toAffine.baseChange L).Point :=
  WeierstrassCurve.Affine.Point.map (IsScalarTower.toAlgHom (ZMod p) K L)

/-- The Lang isogeny `L(Q) = Frob_p(Q) - Q` as an additive group endomorphism of `W(K)`. -/
noncomputable def langPt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    ((shortWeierstrass a b).toAffine.baseChange K).Point →+
      ((shortWeierstrass a b).toAffine.baseChange K).Point :=
  frobPt (a := a) (b := b) K - AddMonoidHom.id _

private lemma addMonoidHom_iterate_add {A : Type*} [AddCommMonoid A] (f : A →+ A) (i : ℕ)
    (x y : A) : (f^[i]) (x + y) = (f^[i]) x + (f^[i]) y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Elliptic-curve Frobenius trace `Tr_m(P) = ∑_{i=0}^{m-1} Frob_p^i(P)` as an `AddMonoidHom`. -/
noncomputable def tracePt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] (m : ℕ) :
    ((shortWeierstrass a b).toAffine.baseChange K).Point →+
      ((shortWeierstrass a b).toAffine.baseChange K).Point where
  toFun P := ∑ i ∈ Finset.range m, ((frobPt (a := a) (b := b) K)^[i]) P
  map_zero' := by simp
  map_add' P Q := by simp only [addMonoidHom_iterate_add, Finset.sum_add_distrib]

lemma baseChangePt_injective {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    Function.Injective (baseChangePt (a := a) (b := b) K) := by
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hns =>
      change baseChangePt K 0 = baseChangePt K (WeierstrassCurve.Affine.Point.some x y hns) at hPQ
      rw [map_zero] at hPQ
      dsimp only [baseChangePt] at hPQ
      rw [WeierstrassCurve.Affine.Point.map_some] at hPQ
      exact absurd hPQ.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
  | some x₁ y₁ hns₁ =>
    cases Q with
    | zero =>
      change baseChangePt K (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁) = baseChangePt K 0 at hPQ
      rw [map_zero] at hPQ
      dsimp only [baseChangePt] at hPQ
      rw [WeierstrassCurve.Affine.Point.map_some] at hPQ
      exact absurd hPQ (WeierstrassCurve.Affine.Point.some_ne_zero _)
    | some x₂ y₂ hns₂ =>
      dsimp only [baseChangePt] at hPQ
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some] at hPQ
      have hx : algebraMap (ZMod p) K x₁ = algebraMap (ZMod p) K x₂ := congrArg affPointX hPQ
      have hy : algebraMap (ZMod p) K y₁ = algebraMap (ZMod p) K y₂ := congrArg affPointY hPQ
      have hx' := (algebraMap (ZMod p) K).injective hx
      have hy' := (algebraMap (ZMod p) K).injective hy
      subst hx'; subst hy'; rfl

lemma extPt_injective {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K L : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    [Field L] [DecidableEq L] [Algebra (ZMod p) L] [Algebra K L] [IsScalarTower (ZMod p) K L] :
    Function.Injective (extPt (a := a) (b := b) K L) := by
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hns =>
      change extPt K L 0 = extPt K L (WeierstrassCurve.Affine.Point.some x y hns) at hPQ
      rw [map_zero] at hPQ; dsimp only [extPt] at hPQ
      rw [WeierstrassCurve.Affine.Point.map_some] at hPQ
      exact absurd hPQ.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
  | some x₁ y₁ hns₁ =>
    cases Q with
    | zero =>
      change extPt K L (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁) = extPt K L 0 at hPQ
      rw [map_zero] at hPQ; dsimp only [extPt] at hPQ
      rw [WeierstrassCurve.Affine.Point.map_some] at hPQ
      exact absurd hPQ (WeierstrassCurve.Affine.Point.some_ne_zero _)
    | some x₂ y₂ hns₂ =>
      dsimp only [extPt] at hPQ
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some] at hPQ
      have hx : algebraMap K L x₁ = algebraMap K L x₂ := congrArg affPointX hPQ
      have hy : algebraMap K L y₁ = algebraMap K L y₂ := congrArg affPointY hPQ
      have hx' := (algebraMap K L).injective hx
      have hy' := (algebraMap K L).injective hy
      subst hx'; subst hy'; rfl

lemma frobPt_iter_some {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    {x y : K} (hns : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular x y) :
    ∀ i : ℕ, ∃ hns',
      ((frobPt (a := a) (b := b) K)^[i]) (WeierstrassCurve.Affine.Point.some x y hns) =
        WeierstrassCurve.Affine.Point.some (x ^ (p ^ i)) (y ^ (p ^ i)) hns'
  | 0 => ⟨by simpa using hns, by simp⟩
  | i + 1 => by
    obtain ⟨hns_i, hi⟩ := frobPt_iter_some K hns i
    rw [Function.iterate_succ_apply', hi]
    dsimp only [frobPt]
    rw [WeierstrassCurve.Affine.Point.map_some]
    generalize_proofs hns_next
    have hx : frobAlgHom p K (x ^ (p ^ i)) = x ^ (p ^ (i + 1)) := by
      rw [frobAlgHom_apply, ← pow_mul, ← pow_succ]
    have hy : frobAlgHom p K (y ^ (p ^ i)) = y ^ (p ^ (i + 1)) := by
      rw [frobAlgHom_apply, ← pow_mul, ← pow_succ]
    have hns' : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular (x ^ (p ^ (i + 1))) (y ^ (p ^ (i + 1))) := by
      rwa [hx, hy] at hns_next
    exact ⟨hns', by simp only [hx, hy]⟩

lemma frobPt_iter_card {p m : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    (P : ((shortWeierstrass a b).toAffine.baseChange K).Point) :
    ((frobPt (a := a) (b := b) K)^[m]) P = P := by
  cases P with
  | zero =>
    have hz : ∀ i : ℕ, ((frobPt (a := a) (b := b) K)^[i]) 0 = 0 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
    exact hz m
  | some x y hns =>
    obtain ⟨hns', hm⟩ := frobPt_iter_some K hns m
    rw [hm]
    have hx : x ^ (p ^ m) = x := by rw [← hcard, FiniteField.pow_card]
    have hy : y ^ (p ^ m) = y := by rw [← hcard, FiniteField.pow_card]
    simp only [hx, hy]

lemma ker_langPt_eq_range_baseChange {p : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    (langPt (a := a) (b := b) K).ker = (baseChangePt (a := a) (b := b) K).range := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  change frobPt K P - P = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro hfix
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hns =>
      dsimp only [frobPt] at hfix
      rw [WeierstrassCurve.Affine.Point.map_some] at hfix
      have hx : x ^ p = x := congrArg affPointX hfix
      have hy : y ^ p = y := congrArg affPointY hfix
      obtain ⟨x₀, hx₀⟩ := (frob_fix_iff_mem_zmod x).mp hx
      obtain ⟨y₀, hy₀⟩ := (frob_fix_iff_mem_zmod y).mp hy
      have heqK := hns.1
      rw [WeierstrassCurve.Affine.equation_iff] at heqK
      have heq0 : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by
        apply (algebraMap (ZMod p) K).injective
        simp only [map_add, map_mul, map_pow, hx₀, hy₀]
        change y ^ 2 = x ^ 3 + algebraMap (ZMod p) K a * x + algebraMap (ZMod p) K b
        have hK : y ^ 2 + 0 * x * y + 0 * y =
            x ^ 3 + 0 * x ^ 2 + algebraMap (ZMod p) K a * x + algebraMap (ZMod p) K b := by
          simpa [shortWeierstrass] using heqK
        linear_combination hK
      have hW0 : (shortWeierstrass a b).toAffine.baseChange (ZMod p) = (shortWeierstrass a b).toAffine := by
        have h1 : (shortWeierstrass a b).baseChange (ZMod p) = shortWeierstrass a b := by
          unfold shortWeierstrass WeierstrassCurve.baseChange WeierstrassCurve.map; simp
        exact congrArg WeierstrassCurve.toAffine h1
      have hΔ0 : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Δ ≠ 0 := by
        rw [hW0]; exact hΔ
      have hns0 : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Nonsingular x₀ y₀ := by
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ0,
          WeierstrassCurve.Affine.equation_iff]
        change y₀ ^ 2 + 0 * x₀ * y₀ + 0 * y₀ = x₀ ^ 3 + 0 * x₀ ^ 2 + a * x₀ + b
        linear_combination heq0
      refine ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns0, ?_⟩
      dsimp only [baseChangePt]
      rw [WeierstrassCurve.Affine.Point.map_some]
      change WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) K x₀) (algebraMap (ZMod p) K y₀) _ =
        WeierstrassCurve.Affine.Point.some x y hns
      subst hx₀; subst hy₀; rfl
  · rintro ⟨P₀, rfl⟩
    cases P₀ with
    | zero => change frobPt K (baseChangePt K 0) = baseChangePt K 0; rw [map_zero, map_zero]
    | some x₀ y₀ hns₀ =>
      dsimp only [baseChangePt, frobPt]
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
      have hx : frobAlgHom p K (Algebra.ofId (ZMod p) K x₀) = Algebra.ofId (ZMod p) K x₀ :=
        (frobAlgHom p K).commutes x₀
      have hy : frobAlgHom p K (Algebra.ofId (ZMod p) K y₀) = Algebra.ofId (ZMod p) K y₀ :=
        (frobAlgHom p K).commutes y₀
      simp only [hx, hy]

lemma frob_iter_fix_iff_mem_extPt {p m : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (K L : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    [Field L] [DecidableEq L] [Algebra (ZMod p) L] [Algebra K L] [IsScalarTower (ZMod p) K L]
    (P : ((shortWeierstrass a b).toAffine.baseChange L).Point) :
    ((frobPt (a := a) (b := b) L)^[m]) P = P ↔ P ∈ (extPt (a := a) (b := b) K L).range := by
  rw [AddMonoidHom.mem_range]
  constructor
  · intro hfix
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hns =>
      obtain ⟨hns', hiter⟩ := frobPt_iter_some L hns m
      rw [hiter] at hfix
      have hx : x ^ (Fintype.card K) = x := by rw [hcard]; exact congrArg affPointX hfix
      have hy : y ^ (Fintype.card K) = y := by rw [hcard]; exact congrArg affPointY hfix
      obtain ⟨x₀, hx₀⟩ := (frob_q_fix_iff_mem_field (K := K) (L := L) x).mp hx
      obtain ⟨y₀, hy₀⟩ := (frob_q_fix_iff_mem_field (K := K) (L := L) y).mp hy
      have heqL := hns.1
      rw [WeierstrassCurve.Affine.equation_iff] at heqL
      have heq0 : y₀ ^ 2 = x₀ ^ 3 + algebraMap (ZMod p) K a * x₀ + algebraMap (ZMod p) K b := by
        apply (algebraMap K L).injective
        simp only [map_add, map_mul, map_pow, hx₀, hy₀, ← IsScalarTower.algebraMap_apply]
        have hL : y ^ 2 + 0 * x * y + 0 * y =
            x ^ 3 + 0 * x ^ 2 + algebraMap (ZMod p) L a * x + algebraMap (ZMod p) L b := by
          simpa [shortWeierstrass] using heqL
        linear_combination hL
      have hWK : (shortWeierstrass a b).toAffine.baseChange K =
          (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine := by
        have h1 : (shortWeierstrass a b).baseChange K =
            shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) := by
          unfold shortWeierstrass WeierstrassCurve.baseChange WeierstrassCurve.map; simp
        exact congrArg WeierstrassCurve.toAffine h1
      have hΔK : ((shortWeierstrass a b).toAffine.baseChange K).Δ ≠ 0 := by
        rw [hWK]
        change (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).Δ ≠ 0
        have hmap : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).Δ =
            algebraMap (ZMod p) K (shortWeierstrass a b).Δ := by
          rw [shortWeierstrass_Δ, shortWeierstrass_Δ]
          simp only [map_neg, map_mul, map_add, map_pow, map_ofNat]
        rw [hmap]; exact (map_ne_zero (algebraMap (ZMod p) K)).mpr hΔ
      have hns0 : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular x₀ y₀ := by
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔK, hWK,
          shortWeierstrass_equation_iff]
        exact heq0
      refine ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns0, ?_⟩
      dsimp only [extPt]
      rw [WeierstrassCurve.Affine.Point.map_some]
      change WeierstrassCurve.Affine.Point.some (algebraMap K L x₀) (algebraMap K L y₀) _ =
        WeierstrassCurve.Affine.Point.some x y hns
      subst hx₀; subst hy₀; rfl
  · rintro ⟨P₀, rfl⟩
    have hcomm : ∀ i : ℕ, ((frobPt (a := a) (b := b) L)^[i]) (extPt K L P₀) =
        extPt K L (((frobPt (a := a) (b := b) K)^[i]) P₀) := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        cases (((frobPt (a := a) (b := b) K)^[i]) P₀) with
        | zero =>
          change frobPt L (extPt K L 0) = extPt K L (frobPt K 0)
          simp only [map_zero]
        | some x y hns =>
          dsimp only [extPt, frobPt]
          rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some,
            WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
          have hx : frobAlgHom p L (IsScalarTower.toAlgHom (ZMod p) K L x) =
              IsScalarTower.toAlgHom (ZMod p) K L (frobAlgHom p K x) := by
            change (algebraMap K L x) ^ p = algebraMap K L (x ^ p); rw [map_pow]
          have hy : frobAlgHom p L (IsScalarTower.toAlgHom (ZMod p) K L y) =
              IsScalarTower.toAlgHom (ZMod p) K L (frobAlgHom p K y) := by
            change (algebraMap K L y) ^ p = algebraMap K L (y ^ p); rw [map_pow]
          simp only [hx, hy]
    rw [hcomm m, frobPt_iter_card K hcard P₀]

lemma tracePt_langPt_eq_zero {p m : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    (Q : ((shortWeierstrass a b).toAffine.baseChange K).Point) :
    tracePt (a := a) (b := b) K m (langPt (a := a) (b := b) K Q) = 0 := by
  change ∑ i ∈ Finset.range m, ((frobPt (a := a) (b := b) K)^[i]) (frobPt K Q - Q) = 0
  have hiter_sub : ∀ i : ℕ, ((frobPt (a := a) (b := b) K)^[i]) (frobPt K Q - Q) =
      ((frobPt (a := a) (b := b) K)^[i]) (frobPt K Q) - ((frobPt (a := a) (b := b) K)^[i]) Q := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  simp_rw [hiter_sub]
  have htele : ∀ r : ℕ,
      (∑ i ∈ Finset.range r,
          (((frobPt (a := a) (b := b) K)^[i]) (frobPt (a := a) (b := b) K Q) -
            ((frobPt (a := a) (b := b) K)^[i]) Q)) =
        ((frobPt (a := a) (b := b) K)^[r]) Q - Q := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, ← Function.iterate_succ_apply (frobPt (a := a) (b := b) K) r Q]
      abel
  rw [htele m, frobPt_iter_card K hcard Q, sub_self]

lemma frobPt_tracePt {p m : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    (P : ((shortWeierstrass a b).toAffine.baseChange K).Point) :
    frobPt (a := a) (b := b) K (tracePt (a := a) (b := b) K m P) =
      tracePt (a := a) (b := b) K m P := by
  have h0 := tracePt_langPt_eq_zero (a := a) (b := b) K hcard P
  have hcomm : tracePt (a := a) (b := b) K m (langPt (a := a) (b := b) K P) =
      frobPt (a := a) (b := b) K (tracePt (a := a) (b := b) K m P) -
        tracePt (a := a) (b := b) K m P := by
    change ∑ i ∈ Finset.range m, ((frobPt (a := a) (b := b) K)^[i]) (frobPt K P - P) =
      frobPt K (∑ i ∈ Finset.range m, ((frobPt K)^[i]) P) -
        ∑ i ∈ Finset.range m, ((frobPt K)^[i]) P
    have hiter_sub : ∀ i : ℕ, ((frobPt (a := a) (b := b) K)^[i]) (frobPt K P - P) =
        ((frobPt (a := a) (b := b) K)^[i]) (frobPt K P) - ((frobPt (a := a) (b := b) K)^[i]) P := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
    simp_rw [hiter_sub]
    rw [Finset.sum_sub_distrib, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [hcomm, sub_eq_zero] at h0; exact h0

/-! ### 5B. The `q`-Lang Polynomial `U_{z, q}(Y)` & Elementary `2q < 2q + 1` Proof of
    `Frob_q - id` Surjectivity Over `AlgebraicClosure K` -/

/-- Short Weierstrass cubic `H(X) = X³ + a X + b` over `K`. -/
noncomputable def weierstrassH {K : Type*} [CommRing K] (a b : K) : K[X] :=
  X ^ 3 + C a * X + C b

/-- The `q`-Lang polynomial `U_{z, q}(Y) = H(Y) (H(Y)^{(q-1)/2} + 1)² - (z + Y^q + Y) (Y^q - Y)² ∈ K[Y]`. -/
noncomputable def langPolyUq {K : Type*} [CommRing K] (q : ℕ) (a b z : K) : K[X] :=
  weierstrassH a b * (weierstrassH a b ^ ((q - 1) / 2) + 1) ^ 2 -
    (C z + X ^ q + X) * (X ^ q - X) ^ 2

/-- `[ADVANCE]` **Exact Degree & Monicity of `U_{z, q}(Y)`:**
Over ANY finite field `K` of odd prime-power cardinality `q = p ^ m ≥ 5` (`p ≥ 5` prime),
for ALL `a, b, z ∈ K`, `langPolyUq q a b z` is **MONIC OF EXACT DEGREE `2 * q + 1`**! -/
theorem langPolyUq_monic_natDegree {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (a b z : K) :
    let q := p ^ m
    (langPolyUq q a b z).Monic ∧ (langPolyUq q a b z).natDegree = 2 * q + 1 := by
  intro q
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hq5 : 5 ≤ q := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hq_odd : q % 2 = 1 := by
    have hp_odd : p % 2 = 1 := by rcases hp.out.eq_two_or_odd with rfl | h <;> omega
    dsimp only [q]; rw [Nat.pow_mod, hp_odd, one_pow]; decide
  have h2half : 2 * ((q - 1) / 2) + 1 = q := by omega
  have ha_q : a ^ q = a := by dsimp only [q]; rw [← hcard, FiniteField.pow_card]
  have hb_q : b ^ q = b := by dsimp only [q]; rw [← hcard, FiniteField.pow_card]
  have hH_pow_q : (weierstrassH a b) ^ q = X ^ (3 * q) + C a * X ^ q + C b := by
    unfold weierstrassH
    have hcharP : CharP K[X] p := charP_of_injective_algebraMap (C : K →+* K[X]).injective p
    dsimp only [q]
    rw [add_pow_char_pow, add_pow_char_pow, mul_pow, ← C_pow, ← C_pow, ← pow_mul, mul_comm 3]
    change X ^ (q * 3) + C (a ^ q) * X ^ q + C (b ^ q) = _
    rw [ha_q, hb_q, mul_comm q 3]
  have hterm1 : weierstrassH a b * (weierstrassH a b ^ ((q - 1) / 2) + 1) ^ 2 =
      X ^ (3 * q) + C a * X ^ q + C b + 2 * (weierstrassH a b) ^ ((q - 1) / 2 + 1) + weierstrassH a b := by
    have h1 : weierstrassH a b * (weierstrassH a b ^ ((q - 1) / 2)) ^ 2 = (weierstrassH a b) ^ q := by
      rw [← pow_mul, mul_comm ((q - 1) / 2) 2, ← pow_succ', h2half]
    have h2 : weierstrassH a b * weierstrassH a b ^ ((q - 1) / 2) =
        (weierstrassH a b) ^ ((q - 1) / 2 + 1) := by rw [pow_succ']
    calc weierstrassH a b * (weierstrassH a b ^ ((q - 1) / 2) + 1) ^ 2
        = weierstrassH a b * (weierstrassH a b ^ ((q - 1) / 2)) ^ 2 +
            2 * (weierstrassH a b * weierstrassH a b ^ ((q - 1) / 2)) + weierstrassH a b := by ring
      _ = (weierstrassH a b) ^ q + 2 * (weierstrassH a b) ^ ((q - 1) / 2 + 1) + weierstrassH a b := by
            rw [h1, h2]
      _ = _ := by rw [hH_pow_q]
  have hterm2 : (C z + X ^ q + X) * (X ^ q - X) ^ 2 =
      X ^ (3 * q) - X ^ (2 * q + 1) + C z * X ^ (2 * q) - X ^ (q + 2) -
        C (2 * z) * X ^ (q + 1) + X ^ 3 + C z * X ^ 2 := by
    have h3q : (X : K[X]) ^ (3 * q) = (X ^ q) ^ 3 := by rw [← pow_mul, mul_comm]
    have h2q1 : (X : K[X]) ^ (2 * q + 1) = (X ^ q) ^ 2 * X := by
      rw [pow_add, pow_one, ← pow_mul, mul_comm q 2]
    have h2q : (X : K[X]) ^ (2 * q) = (X ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
    have hq2 : (X : K[X]) ^ (q + 2) = X ^ q * X ^ 2 := by rw [pow_add]
    have hq1 : (X : K[X]) ^ (q + 1) = X ^ q * X := by rw [pow_add, pow_one]
    rw [h3q, h2q1, h2q, hq2, hq1, map_mul, map_ofNat]
    ring
  let R : K[X] :=
    (-C z * X ^ (2 * q)) + 2 * (weierstrassH a b) ^ ((q - 1) / 2 + 1) + X ^ (q + 2) +
    C (2 * z) * X ^ (q + 1) + C a * X ^ q + C b + weierstrassH a b - X ^ 3 - C z * X ^ 2
  have hU_eq : langPolyUq q a b z = X ^ (2 * q + 1) + R := by
    unfold langPolyUq; rw [hterm1, hterm2]; dsimp only [R]; ring
  have hH_deg : (weierstrassH a b).degree = (3 : ℕ) := by
    obtain ⟨hmon, hdeg, _⟩ := cubic_monic_deg3_not_isSquare a b
    unfold weierstrassH; rw [degree_eq_natDegree hmon.ne_zero, hdeg]
  have hR_deg : R.degree < (X ^ (2 * q + 1) : K[X]).degree := by
    rw [degree_X_pow]
    have hdeg_lt : ∀ P : K[X], P.degree < ((2 * q + 1 : ℕ) : WithBot ℕ) →
        ∀ Q : K[X], Q.degree < ((2 * q + 1 : ℕ) : WithBot ℕ) →
        (P + Q).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) ∧ (P - Q).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) :=
      fun P hP Q hQ => ⟨(degree_add_le P Q).trans_lt (max_lt hP hQ),
        (degree_sub_le P Q).trans_lt (max_lt hP hQ)⟩
    have h1 : (-C z * X ^ (2 * q) : K[X]).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) := by
      rw [neg_mul, degree_neg]
      exact (degree_C_mul_X_pow_le (2 * q) z).trans_lt (WithBot.coe_lt_coe.mpr (by omega : 2 * q < 2 * q + 1))
    have h2 : (2 * (weierstrassH a b) ^ ((q - 1) / 2 + 1) : K[X]).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) := by
      calc (2 * (weierstrassH a b) ^ ((q - 1) / 2 + 1) : K[X]).degree
          ≤ (2 : K[X]).degree + ((weierstrassH a b) ^ ((q - 1) / 2 + 1)).degree := degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + ((weierstrassH a b) ^ ((q - 1) / 2 + 1)).degree :=
            add_le_add (by rw [show (2 : K[X]) = C 2 from (map_ofNat C 2).symm]; exact degree_C_le) le_rfl
        _ = ((weierstrassH a b) ^ ((q - 1) / 2 + 1)).degree := zero_add _
        _ ≤ (((q - 1) / 2 + 1) • (weierstrassH a b).degree) := degree_pow_le _ _
        _ = ((3 * ((q - 1) / 2 + 1) : ℕ) : WithBot ℕ) := by
            rw [hH_deg, nsmul_eq_mul]; norm_cast; ring
        _ < ((2 * q + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (by omega : 3 * ((q - 1) / 2 + 1) < 2 * q + 1)
    have h3 : (X ^ (q + 2) : K[X]).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega : q + 2 < 2 * q + 1)
    have h4 : (C (2 * z) * X ^ (q + 1) : K[X]).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) :=
      (degree_C_mul_X_pow_le (q + 1) (2 * z)).trans_lt (WithBot.coe_lt_coe.mpr (by omega : q + 1 < 2 * q + 1))
    have h5 : (C a * X ^ q : K[X]).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) :=
      (degree_C_mul_X_pow_le q a).trans_lt (WithBot.coe_lt_coe.mpr (by omega : q < 2 * q + 1))
    have h6 : (C b : K[X]).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) :=
      degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0 < 2 * q + 1))
    have h7 : (weierstrassH a b).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) := by
      rw [hH_deg]; exact WithBot.coe_lt_coe.mpr (by omega : 3 < 2 * q + 1)
    have h8 : (X ^ 3 : K[X]).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega : 3 < 2 * q + 1)
    have h9 : (C z * X ^ 2 : K[X]).degree < ((2 * q + 1 : ℕ) : WithBot ℕ) :=
      (degree_C_mul_X_pow_le 2 z).trans_lt (WithBot.coe_lt_coe.mpr (by omega : 2 < 2 * q + 1))
    dsimp only [R]
    exact (hdeg_lt _ (hdeg_lt _ (hdeg_lt _ (hdeg_lt _ (hdeg_lt _ (hdeg_lt _ (hdeg_lt _
      (hdeg_lt _ h1 _ h2).1 _ h3).1 _ h4).1 _ h5).1 _ h6).1 _ h7).1 _ h8).2 _ h9).2
  rw [hU_eq]
  refine ⟨(monic_X_pow (2 * q + 1)).add_of_left hR_deg, ?_⟩
  exact natDegree_eq_of_degree_eq_some
    (by rw [degree_add_eq_left_of_degree_lt hR_deg, degree_X_pow])

/-- Elementary polynomial power coefficients at degrees `0` and `1`:
`(P ^ e).coeff 0 = (P.coeff 0) ^ e` and `(P ^ e).coeff 1 = e * (P.coeff 0) ^ (e - 1) * P.coeff 1`. -/
private lemma poly_pow_coeff_zero_one {K : Type*} [CommRing K] (P : K[X]) :
    ∀ e : ℕ,
      (P ^ e).coeff 0 = (P.coeff 0) ^ e ∧
      (1 ≤ e → (P ^ e).coeff 1 = (e : K) * (P.coeff 0) ^ (e - 1) * P.coeff 1)
  | 0 => ⟨by simp, fun h => by omega⟩
  | 1 => ⟨by simp, fun _ => by simp⟩
  | e + 2 => by
    obtain ⟨h0, h1⟩ := poly_pow_coeff_zero_one P (e + 1)
    have hc0 : (P ^ (e + 2)).coeff 0 = (P.coeff 0) ^ (e + 2) := by
      rw [pow_succ, Polynomial.mul_coeff_zero, h0, pow_succ]; ring
    refine ⟨hc0, fun _ => ?_⟩
    rw [pow_succ, coeff_mul]
    have hanti : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hanti, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), h0, h1 (by omega)]
    have hsub : e + 1 - 1 = e := by omega
    have hsub2 : e + 2 - 1 = e + 1 := by omega
    rw [hsub, hsub2, Nat.cast_add, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- `[ADVANCE]` **Root Multiplicity `≤ 2` or Exact Doubling Solution for `U_{z, q}(Y)` at EVERY `x ∈ K`:**
If `x ∈ K` has root multiplicity `≥ 3` in `(langPolyUq q a b z).map ι`, then `H(x)` is a non-square in `K`
(`H(x) ≠ 0`, `H(x)^((q-1)/2) = -1`) AND `(3 x² + a)² - 4 H(x) (z + 2 x) = 0`! -/
theorem langPolyUq_rootMult_le_two_or_doubling
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    [Field L] [Algebra K L]
    (hcard : Fintype.card K = p ^ m)
    {a b : K} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (z x : K) :
    let q := p ^ m
    ((langPolyUq q a b z).map (algebraMap K L)).rootMultiplicity (algebraMap K L x) ≤ 2 ∨
    (let Hx := x ^ 3 + a * x + b
     Hx ≠ 0 ∧ Hx ^ ((q - 1) / 2) = -1 ∧ (3 * x ^ 2 + a) ^ 2 - 4 * Hx * (z + 2 * x) = 0) := by
  intro q
  by_cases hle2 : ((langPolyUq q a b z).map (algebraMap K L)).rootMultiplicity (algebraMap K L x) ≤ 2
  · exact Or.inl hle2
  · right
    have hge3 : 3 ≤ ((langPolyUq q a b z).map (algebraMap K L)).rootMultiplicity (algebraMap K L x) := by omega
    have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    have h2 : (2 : K) ≠ 0 := by
      intro h0; have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)); omega
    have hq5 : 5 ≤ q := le_trans hp5 (Nat.le_self_pow (by omega) p)
    have hq_odd : q % 2 = 1 := by
      have hp_odd : p % 2 = 1 := by rcases hp.out.eq_two_or_odd with rfl | h <;> omega
      dsimp only [q]; rw [Nat.pow_mod, hp_odd, one_pow]; decide
    have h2half : 2 * ((q - 1) / 2) + 1 = q := by omega
    obtain ⟨hmon, _⟩ := langPolyUq_monic_natDegree hp5 hm hcard a b z
    have hU_map_ne : (langPolyUq q a b z).map (algebraMap K L) ≠ 0 :=
      (hmon.map (algebraMap K L)).ne_zero
    have hdvd3 : (X - C (algebraMap K L x)) ^ 3 ∣ (langPolyUq q a b z).map (algebraMap K L) :=
      (le_rootMultiplicity_iff hU_map_ne).mp hge3
    -- Compose with `X + C (algebraMap K L x)` to get `X^3 ∣ ((U.comp (X + C x)).map ι)`, hence
    -- `coeff 0 = coeff 1 = coeff 2 = 0` in `U.comp (X + C x) : K[X]`!
    set Ux : K[X] := (langPolyUq q a b z).comp (X + C x)
    have hUx_map : ((langPolyUq q a b z).map (algebraMap K L)).comp (X + C (algebraMap K L x)) =
        Ux.map (algebraMap K L) := by
      dsimp only [Ux]
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    have hX3_dvd_map : X ^ 3 ∣ Ux.map (algebraMap K L) := by
      rcases hdvd3 with ⟨Q, hQ⟩
      refine ⟨Q.comp (X + C (algebraMap K L x)), ?_⟩
      have hc := congrArg (fun P : L[X] => P.comp (X + C (algebraMap K L x))) hQ
      rw [hUx_map, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right] at hc
      exact hc
    have hUx_coeff : ∀ j < 3, Ux.coeff j = 0 := fun j hj => by
      apply (algebraMap K L).injective
      rw [map_zero, ← coeff_map]
      rcases hX3_dvd_map with ⟨Q, hQ⟩
      rw [hQ, coeff_X_pow_mul']
      exact ite_eq_right (by omega)
    have hc0 : Ux.coeff 0 = 0 := hUx_coeff 0 (by decide)
    have hc1 : Ux.coeff 1 = 0 := hUx_coeff 1 (by decide)
    have hc2 : Ux.coeff 2 = 0 := hUx_coeff 2 (by decide)
    -- Expand `Ux = Hx_poly * A^2 - B * D^2`:
    have hx_q : x ^ q = x := by dsimp only [q]; rw [← hcard, FiniteField.pow_card]
    have hX_add_q : (X + C x : K[X]) ^ q = X ^ q + C x := by
      have hcharP : CharP K[X] p := charP_of_injective_algebraMap (C : K →+* K[X]).injective p
      dsimp only [q]; rw [add_pow_char_pow, ← C_pow]; change X ^ q + C (x ^ q) = _; rw [hx_q]
    set Hx_poly : K[X] := (weierstrassH a b).comp (X + C x)
    set Hx : K := x ^ 3 + a * x + b
    set Hpx : K := 3 * x ^ 2 + a
    have hHx_eq : Hx_poly = C Hx + C Hpx * X + C (3 * x) * X ^ 2 + X ^ 3 := by
      dsimp only [Hx_poly, weierstrassH, Hx, Hpx]
      simp only [add_comp, pow_comp, mul_comp, C_comp, X_comp, map_add, map_mul, map_pow, map_ofNat]
      ring
    have hHx_c0 : Hx_poly.coeff 0 = Hx := by
      rw [hHx_eq]
      simp only [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, coeff_X_pow, mul_zero, add_zero,
        ite_eq_right (by decide : (0 : ℕ) ≠ 2), ite_eq_right (by decide : (0 : ℕ) ≠ 3)]
    have hHx_c1 : Hx_poly.coeff 1 = Hpx := by
      rw [hHx_eq]
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_one, coeff_X_pow, mul_one, mul_zero,
        zero_add, add_zero, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
        ite_eq_right (by decide : (1 : ℕ) ≠ 2), ite_eq_right (by decide : (1 : ℕ) ≠ 3)]
    set A : K[X] := Hx_poly ^ ((q - 1) / 2) + 1
    set B : K[X] := C (z + 2 * x) + X ^ q + X
    set D : K[X] := X ^ q - X
    have hUx_form : Ux = Hx_poly * A ^ 2 - B * D ^ 2 := by
      dsimp only [Ux, langPolyUq, A, B, D, Hx_poly]
      simp only [sub_comp, mul_comp, add_comp, pow_comp, C_comp, X_comp, one_comp, hX_add_q]
      congr 1
      have hB : C z + (X ^ q + C x) + (X + C x) = C (z + 2 * x) + X ^ q + X := by
        simp only [map_add, map_mul, map_ofNat]; ring
      have hD : X ^ q + C x - (X + C x) = X ^ q - X := by ring
      rw [hB, hD]
    have hD_c0 : D.coeff 0 = 0 := by
      dsimp only [D]; rw [coeff_sub, coeff_X_pow, coeff_X_zero, ite_eq_right (by omega : (0 : ℕ) ≠ q), sub_zero]
    have hD_c1 : D.coeff 1 = -1 := by
      dsimp only [D]; rw [coeff_sub, coeff_X_pow, coeff_X_one, ite_eq_right (by omega : (1 : ℕ) ≠ q), zero_sub]
    have hD_c2 : D.coeff 2 = 0 := by
      dsimp only [D]; rw [coeff_sub, coeff_X_pow, coeff_X, ite_eq_right (by omega : (2 : ℕ) ≠ q),
        ite_eq_right (by decide : (1 : ℕ) ≠ 2), sub_self]
    have hD2_c0 : (D ^ 2).coeff 0 = 0 := by rw [sq, Polynomial.mul_coeff_zero, hD_c0, mul_zero]
    have hD2_c1 : (D ^ 2).coeff 1 = 0 := by
      rw [sq, coeff_mul, show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide), hD_c0, zero_mul, mul_zero, add_zero]
    have hD2_c2 : (D ^ 2).coeff 2 = 1 := by
      rw [sq, coeff_mul, show Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
      simp [hD_c0, hD_c1]
    have hB_c0 : B.coeff 0 = z + 2 * x := by
      dsimp only [B]; rw [coeff_add, coeff_add, coeff_C_zero, coeff_X_pow, coeff_X_zero,
        ite_eq_right (by omega : (0 : ℕ) ≠ q), add_zero, add_zero]
    have hBD2_c0 : (B * D ^ 2).coeff 0 = 0 := by rw [Polynomial.mul_coeff_zero, hD2_c0, mul_zero]
    have hBD2_c1 : (B * D ^ 2).coeff 1 = 0 := by
      rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide), hD2_c0, hD2_c1, mul_zero, mul_zero, add_zero]
    have hBD2_c2 : (B * D ^ 2).coeff 2 = z + 2 * x := by
      rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
      simp [hD2_c0, hD2_c1, hD2_c2, hB_c0]
    have hA_c0 : A.coeff 0 = Hx ^ ((q - 1) / 2) + 1 := by
      dsimp only [A]
      rw [coeff_add, coeff_one, ite_eq_left rfl, (poly_pow_coeff_zero_one Hx_poly _).1, hHx_c0]
    -- Rule out `Hx = 0`:
    have hHx_ne0 : Hx ≠ 0 := by
      intro h0
      have hA0_1 : A.coeff 0 = 1 := by rw [hA_c0, h0, zero_pow (by omega), zero_add]
      have hHA2_c1 : (Hx_poly * A ^ 2).coeff 1 = Hpx := by
        rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
          Finset.sum_pair (by decide), hHx_c0, h0, zero_mul, zero_add, hHx_c1,
          (poly_pow_coeff_zero_one A 2).1, hA0_1, one_pow, mul_one]
      rw [hUx_form, coeff_sub, hHA2_c1, hBD2_c1, sub_zero] at hc1
      exact smooth_cubic_deriv_ne_zero hΔ h0 hc1
    -- By Euler dichotomy `Hx ^ ((q - 1) / 2) = 1 ∨ -1`; rule out `= 1`:
    have hrc : ringChar K ≠ 2 := by rw [ringChar.eq K p]; omega
    have hdiv : q / 2 = (q - 1) / 2 := by omega
    have hdich : Hx ^ ((q - 1) / 2) = 1 ∨ Hx ^ ((q - 1) / 2) = -1 := by
      rw [← hdiv]; dsimp only [q]; rw [← hcard]; exact FiniteField.pow_dichotomy hrc hHx_ne0
    have hHx_m1 : Hx ^ ((q - 1) / 2) = -1 := by
      rcases hdich with h1 | hm1
      · exfalso
        rw [hUx_form, coeff_sub, hBD2_c0, sub_zero, Polynomial.mul_coeff_zero, hHx_c0,
          (poly_pow_coeff_zero_one A 2).1, hA_c0, h1] at hc0
        have h4 : (4 : K) * Hx = 0 := by linear_combination hc0
        have h4_ne : (4 : K) ≠ 0 := by
          rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
        exact (mul_eq_zero.mp h4).elim h4_ne hHx_ne0
      · exact hm1
    -- Now `A.coeff 0 = 0`, compute `A.coeff 1 = Hpx / (2 * Hx)` and `coeff 2 = 0`!
    have hA0 : A.coeff 0 = 0 := by rw [hA_c0, hHx_m1]; ring
    have hA1 : 2 * Hx * A.coeff 1 = Hpx := by
      have h1 : A.coeff 1 = (((q - 1) / 2 : ℕ) : K) * Hx ^ ((q - 1) / 2 - 1) * Hpx := by
        dsimp only [A]
        rw [coeff_add, coeff_one, ite_eq_right (by decide), add_zero,
          (poly_pow_coeff_zero_one Hx_poly _).2 (by omega), hHx_c0, hHx_c1]
      have h2half_K : (2 : K) * (((q - 1) / 2 : ℕ) : K) = -1 := by
        have hq0 : (q : K) = 0 := by
          dsimp only [q]; rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]
        have hc : (2 : K) * (((q - 1) / 2 : ℕ) : K) + 1 = (q : K) := by
          have := congrArg (Nat.cast : ℕ → K) h2half; push_cast at this; exact this
        rw [hq0] at hc; linear_combination hc
      have hHx_pow : Hx * Hx ^ ((q - 1) / 2 - 1) = -1 := by
        rw [← pow_succ', show (q - 1) / 2 - 1 + 1 = (q - 1) / 2 by omega, hHx_m1]
      rw [h1]
      calc 2 * Hx * ((((q - 1) / 2 : ℕ) : K) * Hx ^ ((q - 1) / 2 - 1) * Hpx)
          = (2 * (((q - 1) / 2 : ℕ) : K)) * (Hx * Hx ^ ((q - 1) / 2 - 1)) * Hpx := by ring
        _ = (-1) * (-1) * Hpx := by rw [h2half_K, hHx_pow]
        _ = Hpx := by ring
    have hA2_c0 : (A ^ 2).coeff 0 = 0 := by rw [sq, Polynomial.mul_coeff_zero, hA0, mul_zero]
    have hA2_c1 : (A ^ 2).coeff 1 = 0 := by
      rw [sq, coeff_mul, show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide), hA0, zero_mul, mul_zero, add_zero]
    have hA2_c2 : (A ^ 2).coeff 2 = (A.coeff 1) ^ 2 := by
      rw [sq, coeff_mul, show Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
      simp [hA0, sq]
    have hHA2_c2 : (Hx_poly * A ^ 2).coeff 2 = Hx * (A.coeff 1) ^ 2 := by
      rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
      simp [hA2_c0, hA2_c1, hA2_c2, hHx_c0]
    rw [hUx_form, coeff_sub, hHA2_c2, hBD2_c2] at hc2
    refine ⟨hHx_ne0, hHx_m1, ?_⟩
    have h4Hx : 4 * Hx * (Hx * (A.coeff 1) ^ 2 - (z + 2 * x)) =
        (2 * Hx * A.coeff 1) ^ 2 - 4 * Hx * (z + 2 * x) := by ring
    rw [hA1] at h4Hx
    linear_combination -h4Hx + 4 * Hx * hc2

/-- `[ADVANCE]` **Elementary `2q < 2q + 1` Surjectivity of `Frob_q - id` Over `AlgebraicClosure K`:**
For EVERY prime `p ≥ 5`, EVERY smooth short Weierstrass curve `W` over `ZMod p`, EVERY finite
extension `K / ZMod p` of cardinality `q = p ^ m` (`m ≥ 1`), and EVERY affine point
`P₀ = .some z yz hP₀ ∈ W(K)` with `yz ≠ 0`, there EXISTS `Q ∈ W(AlgebraicClosure K)` such that
`((frobPt (AlgebraicClosure K))^[m]) Q - Q = extPt K (AlgebraicClosure K) P₀`! -/
theorem langPt_q_surjective_over_algClosure
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    {z yz : K} (hP₀ : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular z yz)
    (hyz : yz ≠ 0) :
    let L := AlgebraicClosure K
    ∃ Q : ((shortWeierstrass a b).toAffine.baseChange L).Point,
      ((frobPt (a := a) (b := b) L)^[m]) Q - Q =
        extPt (a := a) (b := b) K L (WeierstrassCurve.Affine.Point.some z yz hP₀) := by
  intro L
  set q := p ^ m
  have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have h2K : (2 : K) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)); omega
  have h2L : (2 : L) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)); omega
  have hq5 : 5 ≤ q := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hq_odd : q % 2 = 1 := by
    have hp_odd : p % 2 = 1 := by rcases hp.out.eq_two_or_odd with rfl | h <;> omega
    dsimp only [q]; rw [Nat.pow_mod, hp_odd, one_pow]; decide
  have h2half : 2 * ((q - 1) / 2) + 1 = q := by omega
  let aK := algebraMap (ZMod p) K a
  let bK := algebraMap (ZMod p) K b
  let aL := algebraMap (ZMod p) L a
  let bL := algebraMap (ZMod p) L b
  have haL_eq : aL = algebraMap K L aK := (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
  have hbL_eq : bL = algebraMap K L bK := (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
  have haL_q : aL ^ q = aL := by rw [haL_eq, ← map_pow, ← hcard, FiniteField.pow_card]
  have hbL_q : bL ^ q = bL := by rw [hbL_eq, ← map_pow, ← hcard, FiniteField.pow_card]
  have hWK : (shortWeierstrass a b).toAffine.baseChange K = (shortWeierstrass aK bK).toAffine := by
    have h1 : (shortWeierstrass a b).baseChange K = shortWeierstrass aK bK := by
      unfold shortWeierstrass WeierstrassCurve.baseChange WeierstrassCurve.map; simp [aK, bK]
    exact congrArg WeierstrassCurve.toAffine h1
  have hWL : (shortWeierstrass a b).toAffine.baseChange L = (shortWeierstrass aL bL).toAffine := by
    have h1 : (shortWeierstrass a b).baseChange L = shortWeierstrass aL bL := by
      unfold shortWeierstrass WeierstrassCurve.baseChange WeierstrassCurve.map; simp [aL, bL]
    exact congrArg WeierstrassCurve.toAffine h1
  have hΔK : (shortWeierstrass aK bK).Δ ≠ 0 := by
    have hmap : (shortWeierstrass aK bK).Δ = algebraMap (ZMod p) K (shortWeierstrass a b).Δ := by
      rw [shortWeierstrass_Δ, shortWeierstrass_Δ]
      simp only [aK, bK, map_neg, map_mul, map_add, map_pow, map_ofNat]
    rw [hmap]; exact (map_ne_zero (algebraMap (ZMod p) K)).mpr hΔ
  have hΔL : ((shortWeierstrass a b).toAffine.baseChange L).Δ ≠ 0 := by
    rw [hWL]
    change (shortWeierstrass aL bL).Δ ≠ 0
    have hmap : (shortWeierstrass aL bL).Δ = algebraMap (ZMod p) L (shortWeierstrass a b).Δ := by
      rw [shortWeierstrass_Δ, shortWeierstrass_Δ]
      simp only [aL, bL, map_neg, map_mul, map_add, map_pow, map_ofNat]
    rw [hmap]; exact (map_ne_zero (algebraMap (ZMod p) L)).mpr hΔ
  have hnegY : ∀ x y : L, ((shortWeierstrass a b).toAffine.baseChange L).negY x y = -y := fun x y => by
    rw [hWL]; exact shortWeierstrass_negY aL bL x y
  have haddX : ∀ x₁ x₂ ℓ : L, ((shortWeierstrass a b).toAffine.baseChange L).addX x₁ x₂ ℓ =
      ℓ ^ 2 - x₁ - x₂ := fun x₁ x₂ ℓ => by rw [hWL]; exact shortWeierstrass_addX aL bL x₁ x₂ ℓ
  have haddY : ∀ x₁ x₂ y₁ ℓ : L, ((shortWeierstrass a b).toAffine.baseChange L).addY x₁ x₂ y₁ ℓ =
      -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := fun x₁ x₂ y₁ ℓ => by
    rw [hWL]; exact shortWeierstrass_addY aL bL x₁ x₂ y₁ ℓ
  have heq_iff : ∀ x y : L,
      ((shortWeierstrass a b).toAffine.baseChange L).Equation x y ↔ y ^ 2 = x ^ 3 + aL * x + bL :=
    fun x y => by rw [hWL]; exact shortWeierstrass_equation_iff aL bL x y
  have hyz_eq : yz ^ 2 = z ^ 3 + aK * z + bK := by
    have h := hP₀.1; rw [hWK, shortWeierstrass_equation_iff] at h; exact h
  have hHz_ne : z ^ 3 + aK * z + bK ≠ 0 := by rw [← hyz_eq]; exact pow_ne_zero 2 hyz
  let zL : L := algebraMap K L z
  let yzL : L := algebraMap K L yz
  have hyzL_eq : yzL ^ 2 = zL ^ 3 + aL * zL + bL := by
    dsimp only [zL, yzL]; rw [haL_eq, hbL_eq]
    have h := congrArg (algebraMap K L) hyz_eq; simpa using h
  have hHzL_ne : zL ^ 3 + aL * zL + bL ≠ 0 := by
    rw [← hyzL_eq]; exact pow_ne_zero 2 ((map_ne_zero (algebraMap K L)).mpr hyz)
  -- Split into Case 1 (exact doubling solution over `K`) vs Case 2 (`rootMult ≤ 2` for all `x ∈ K`, forcing `Y ∈ L \ K`!):
  by_cases hdoub : ∃ x : K,
      let Hx := x ^ 3 + aK * x + bK
      Hx ≠ 0 ∧ Hx ^ ((q - 1) / 2) = -1 ∧ (3 * x ^ 2 + aK) ^ 2 - 4 * Hx * (z + 2 * x) = 0
  · -- Case 1: Doubling solution `Q = (ι x, ±W)` with `W² = ι(H(x))`!
    obtain ⟨x, hHx_ne, hHx_m1, hdoub_eq⟩ := hdoub
    let xL : L := algebraMap K L x
    let HxL : L := xL ^ 3 + aL * xL + bL
    have hHxL_eq : HxL = algebraMap K L (x ^ 3 + aK * x + bK) := by
      dsimp only [HxL, xL]; rw [haL_eq, hbL_eq]; simp
    have hHxL_ne : HxL ≠ 0 := by rw [hHxL_eq]; exact (map_ne_zero (algebraMap K L)).mpr hHx_ne
    -- Extract `W ∈ L` with `W ^ 2 = HxL` via `IsAlgClosed.exists_root` on `X^2 - C HxL`:
    have hexW : ∃ W : L, W ^ 2 = HxL := by
      have hdeg2 : (X ^ 2 - C HxL : L[X]).degree = (2 : ℕ) := by
        have hlt : (C HxL : L[X]).degree < (X ^ 2 : L[X]).degree := by
          rw [degree_X_pow]; exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
        rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt (by rwa [degree_neg]), degree_X_pow]
      obtain ⟨W, hW⟩ := IsAlgClosed.exists_root (X ^ 2 - C HxL : L[X])
        (by rw [hdeg2]; intro h; have := WithBot.coe_injective h; omega)
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hW
      exact ⟨W, hW⟩
    obtain ⟨W, hW2⟩ := hexW
    have hW_ne : W ≠ 0 := fun h0 => hHxL_ne (by rw [← hW2, h0, zero_pow two_ne_zero])
    have hWq : W ^ q = -W := by
      have h1 : W ^ q = W * HxL ^ ((q - 1) / 2) := by
        rw [← hW2, ← pow_mul, ← pow_succ', h2half]
      have h2 : HxL ^ ((q - 1) / 2) = -1 := by
        rw [hHxL_eq, ← map_pow, hHx_m1, map_neg, map_one]
      rw [h1, h2]; ring
    have hxLq : xL ^ q = xL := by dsimp only [xL]; rw [← map_pow, ← hcard, FiniteField.pow_card]
    have hQ_ns : ((shortWeierstrass a b).toAffine.baseChange L).Nonsingular xL W :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔL).mp ((heq_iff xL W).mpr hW2)
    let Q₀ : ((shortWeierstrass a b).toAffine.baseChange L).Point :=
      WeierstrassCurve.Affine.Point.some xL W hQ_ns
    -- Compute `Frob_q Q₀ - Q₀ = (xL, -W) + (xL, -W)` (doubling!):
    have hFrobQ₀ : ((frobPt (a := a) (b := b) L)^[m]) Q₀ - Q₀ =
        WeierstrassCurve.Affine.Point.some xL (-W)
          ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔL).mp
            ((heq_iff xL (-W)).mpr (by simpa [neg_sq] using hW2))) +
        WeierstrassCurve.Affine.Point.some xL (-W)
          ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔL).mp
            ((heq_iff xL (-W)).mpr (by simpa [neg_sq] using hW2))) := by
      rw [sub_eq_add_neg]
      dsimp only [Q₀]
      obtain ⟨hns', hiter⟩ := frobPt_iter_some L hQ_ns m
      rw [hiter, WeierstrassCurve.Affine.Point.neg_some]
      have hxLq' : xL ^ (p ^ m) = xL := hxLq
      have hWq' : W ^ (p ^ m) = -W := hWq
      simp only [hxLq', hWq', hnegY]
    have hne_negW : -W ≠ ((shortWeierstrass a b).toAffine.baseChange L).negY xL (-W) := by
      rw [hnegY, neg_neg]
      intro h; have : (2 : L) * W = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).elim h2L hW_ne
    rw [WeierstrassCurve.Affine.Point.add_some (fun h => hne_negW h.2)] at hFrobQ₀
    have hsl : ((shortWeierstrass a b).toAffine.baseChange L).slope xL xL (-W) (-W) =
        (3 * xL ^ 2 + aL) / (-2 * W) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne_negW, hnegY]
      have h1 : ((shortWeierstrass a b).toAffine.baseChange L).a₁ = 0 := by rw [hWL]; rfl
      have h2 : ((shortWeierstrass a b).toAffine.baseChange L).a₂ = 0 := by rw [hWL]; rfl
      have h4 : ((shortWeierstrass a b).toAffine.baseChange L).a₄ = aL := by rw [hWL]; rfl
      rw [h1, h2, h4]; congr 1 <;> ring
    have hdoubL : (3 * xL ^ 2 + aL) ^ 2 - 4 * HxL * (zL + 2 * xL) = 0 := by
      dsimp only [HxL, xL, zL]; rw [haL_eq, hbL_eq]
      have h := congrArg (algebraMap K L) hdoub_eq
      simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, map_zero] at h
      exact h
    have hx_res : ((shortWeierstrass a b).toAffine.baseChange L).addX xL xL
        (((shortWeierstrass a b).toAffine.baseChange L).slope xL xL (-W) (-W)) = zL := by
      rw [haddX, hsl, div_pow, show (-2 * W) ^ 2 = 4 * HxL by rw [← hW2]; ring]
      have h4H_ne : 4 * HxL ≠ 0 := mul_ne_zero (by rw [show (4 : L) = 2 * 2 by norm_num]; exact mul_ne_zero h2L h2L) hHxL_ne
      have hdiv_eq : (3 * xL ^ 2 + aL) ^ 2 / (4 * HxL) = zL + 2 * xL :=
        (div_eq_iff h4H_ne).mpr (by linear_combination hdoubL)
      linear_combination hdiv_eq
    set y_res := ((shortWeierstrass a b).toAffine.baseChange L).addY xL xL (-W)
      (((shortWeierstrass a b).toAffine.baseChange L).slope xL xL (-W) (-W))
    have hns_res : ((shortWeierstrass a b).toAffine.baseChange L).Nonsingular zL y_res := by
      generalize_proofs hns_add at hFrobQ₀
      rwa [hx_res] at hns_add
    have hFrobQ₀' : ((frobPt (a := a) (b := b) L)^[m]) Q₀ - Q₀ =
        WeierstrassCurve.Affine.Point.some zL y_res hns_res := by
      rw [hFrobQ₀]; simp only [hx_res]; rfl
    have hy_sq : y_res ^ 2 = yzL ^ 2 := ((heq_iff zL y_res).mp hns_res.1).trans hyzL_eq.symm
    have hext_P₀ : extPt (a := a) (b := b) K L (WeierstrassCurve.Affine.Point.some z yz hP₀) =
        WeierstrassCurve.Affine.Point.some zL yzL
          ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔL).mp
            ((heq_iff zL yzL).mpr hyzL_eq)) := by
      dsimp only [extPt]; rw [WeierstrassCurve.Affine.Point.map_some]; rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_pos | hy_neg
    · refine ⟨Q₀, ?_⟩
      rw [hFrobQ₀', hext_P₀]
      simp only [hy_pos]
    · refine ⟨-Q₀, ?_⟩
      have hneg_iter : ∀ i : ℕ, ((frobPt (a := a) (b := b) L)^[i]) (-Q₀) =
          -(((frobPt (a := a) (b := b) L)^[i]) Q₀) := fun i => by
        induction i with
        | zero => rfl
        | succ i ih => rw [Function.iterate_succ_apply', ih, map_neg, Function.iterate_succ_apply']
      rw [hneg_iter m, show -(((frobPt (a := a) (b := b) L)^[m]) Q₀) - -Q₀ =
          -((((frobPt (a := a) (b := b) L)^[m]) Q₀) - Q₀) by abel, hFrobQ₀',
        WeierstrassCurve.Affine.Point.neg_some, hext_P₀]
      have hny : ((shortWeierstrass a b).toAffine.baseChange L).negY zL y_res = yzL := by
        rw [hnegY, hy_neg, neg_neg]
      simp only [hny]
  · -- Case 2: NO doubling solution in `K`, so EVERY `x ∈ K` has `rootMultiplicity ≤ 2`!
    -- By `2 * q < 2 * q + 1`, `(langPolyUq q aK bK z).map ι` MUST have a root `Y ∈ L \ K` (`Y^q ≠ Y`)!
    push Not at hdoub
    set U : K[X] := langPolyUq q aK bK z
    obtain ⟨hU_mon, hU_deg⟩ := langPolyUq_monic_natDegree hp5 hm hcard aK bK z
    let ι : K →+* L := algebraMap K L
    have hUL_deg : (U.map ι).natDegree = 2 * q + 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hU_deg]
    have hUL_roots_card : (U.map ι).roots.card = 2 * q + 1 := by
      rw [← (IsAlgClosed.splits (U.map ι)).natDegree_eq_card_roots, hUL_deg]
    have hmult_le2 : ∀ x : K, (U.map ι).roots.count (ι x) ≤ 2 := fun x => by
      rw [count_roots]
      rcases langPolyUq_rootMult_le_two_or_doubling (L := L) hp5 hm hcard hΔK z x with hle | hbad
      · exact hle
      · exfalso; exact hdoub x hbad
    -- Sum of root multiplicities over `img = Finset.univ.image ι` is `≤ 2 * q < 2 * q + 1`!
    let img : Finset L := Finset.univ.image ι
    have himg_sum_le : ∑ y ∈ img, (U.map ι).roots.count y ≤ 2 * q := by
      calc ∑ y ∈ img, (U.map ι).roots.count y
          = ∑ x : K, (U.map ι).roots.count (ι x) := Finset.sum_image (fun x₁ _ x₂ _ h => ι.injective h)
        _ ≤ ∑ _x : K, 2 := Finset.sum_le_sum fun x _ => hmult_le2 x
        _ = 2 * q := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard, mul_comm]
    -- Hence there exists `Y ∈ (U.map ι).roots` with `Y ∉ img` (i.e., `Y^q ≠ Y`!)
    have hex_Y : ∃ Y : L, Y ∈ (U.map ι).roots ∧ Y ∉ img := by
      by_contra hnot
      push Not at hnot
      have hsub : (U.map ι).roots.toFinset ⊆ img := fun y hy => hnot y (Multiset.mem_toFinset.mp hy)
      have hle : (U.map ι).roots.card ≤ ∑ y ∈ img, (U.map ι).roots.count y := by
        rw [← Multiset.toFinset_sum_count_eq]
        exact Finset.sum_le_sum_of_subset hsub
      omega
    obtain ⟨Y, hY_rt, hY_not_img⟩ := hex_Y
    have hYq_ne : Y ^ q ≠ Y := by
      intro hfix
      have hfix' : Y ^ (Fintype.card K) = Y := by rwa [hcard]
      obtain ⟨x, rfl⟩ := (frob_q_fix_iff_mem_field (K := K) (L := L) Y).mp hfix'
      exact hY_not_img (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    have hUY : (U.map ι).eval Y = 0 := (mem_roots (hU_mon.map ι).ne_zero).mp hY_rt
    -- Evaluate `U.map ι` at `Y` and lift via the exact universal identity `h * R² = H(zL) = yzL² ≠ 0`!
    set h : L := Y ^ 3 + aL * Y + bL
    set s : L := h ^ ((q - 1) / 2)
    set lam0 : L := (s + 1) / (Y ^ q - Y)
    set R : L := lam0 * (Y ^ q - zL) - s
    have hden : Y ^ q - Y ≠ 0 := sub_ne_zero.mpr hYq_ne
    have hden2 : (Y ^ q - Y) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have hUz_eq : h * (s + 1) ^ 2 - (zL + Y ^ q + Y) * (Y ^ q - Y) ^ 2 = 0 := by
      have hev : (U.map ι).eval Y = h * (s + 1) ^ 2 - (zL + Y ^ q + Y) * (Y ^ q - Y) ^ 2 := by
        dsimp only [U, langPolyUq, weierstrassH, h, s, zL]
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
          Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, eval_sub, eval_mul, eval_add,
          eval_pow, eval_one, eval_C, eval_X, haL_eq, hbL_eq, ι]
      rw [← hev]; exact hUY
    have hhs2 : h * s ^ 2 = (Y ^ q) ^ 3 + aL * Y ^ q + bL := by
      have h1 : h * s ^ 2 = h ^ q := by
        dsimp only [s]; rw [← pow_mul, mul_comm ((q - 1) / 2) 2, ← pow_succ', h2half]
      have h2 : h ^ q = (Y ^ q) ^ 3 + aL * Y ^ q + bL := by
        dsimp only [h, q]
        rw [add_pow_char_pow, add_pow_char_pow, mul_pow]
        change (Y ^ 3) ^ q + aL ^ q * Y ^ q + bL ^ q = _
        rw [haL_q, hbL_q, ← pow_mul, mul_comm 3 q, pow_mul]
      exact h1.trans h2
    have hs_def : s + 1 = lam0 * (Y ^ q - Y) := by dsimp only [lam0]; exact (div_mul_cancel₀ _ hden).symm
    have ha_id : h * (s - 1) * lam0 = (Y ^ q) ^ 2 + Y ^ q * Y + Y ^ 2 + aL := by
      have hdiff : h * (s - 1) * (s + 1) = (Y ^ q - Y) * ((Y ^ q) ^ 2 + Y ^ q * Y + Y ^ 2 + aL) := by
        dsimp only [h] at hhs2 ⊢; linear_combination hhs2
      rw [hs_def] at hdiff
      exact mul_left_cancel₀ hden (by linear_combination hdiff)
    have hz_id : zL = h * lam0 ^ 2 - Y ^ q - Y := by
      have h1 : h * (lam0 * (Y ^ q - Y)) ^ 2 = (zL + Y ^ q + Y) * (Y ^ q - Y) ^ 2 := by
        rw [← hs_def]; exact sub_eq_zero.mp hUz_eq
      have h3 : h * lam0 ^ 2 = zL + Y ^ q + Y := mul_left_cancel₀ hden2 (by linear_combination h1)
      linear_combination -h3
    have hid : h * R ^ 2 = zL ^ 3 + aL * zL + bL := by
      have hs_sub : s = lam0 * (Y ^ q - Y) - 1 := by linear_combination hs_def
      have ha_sub : aL = h * (s - 1) * lam0 - (Y ^ q) ^ 2 - Y ^ q * Y - Y ^ 2 := by
        linear_combination -ha_id
      have hb_sub : bL = h - Y ^ 3 - aL * Y := by dsimp only [h]; ring
      dsimp only [R]; rw [hb_sub, hz_id, ha_sub, hs_sub]; ring
    have hR_ne : R ≠ 0 := fun h0 => hHzL_ne (by rw [← hid, h0, zero_pow two_ne_zero, mul_zero])
    let W : L := yzL / R
    have hW2 : W ^ 2 = h := by
      dsimp only [W]
      rw [div_pow, hyzL_eq, ← hid, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR_ne)]
    have hWq : W ^ q = W * s := by
      dsimp only [s]; rw [← hW2, ← pow_mul, ← pow_succ', h2half]
    have hlam : (W ^ q + W) / (Y ^ q - Y) = W * lam0 := by
      dsimp only [lam0]; rw [hWq, ← mul_add_one, mul_div_assoc]
    have hQ_ns : ((shortWeierstrass a b).toAffine.baseChange L).Nonsingular Y W :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔL).mp ((heq_iff Y W).mpr hW2)
    refine ⟨WeierstrassCurve.Affine.Point.some Y W hQ_ns, ?_⟩
    rw [sub_eq_add_neg]
    obtain ⟨hns', hiter⟩ := frobPt_iter_some L hQ_ns m
    rw [hiter, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_some (fun h0 => hYq_ne h0.1)]
    have hsl : ((shortWeierstrass a b).toAffine.baseChange L).slope (Y ^ q) Y (W ^ q)
        (((shortWeierstrass a b).toAffine.baseChange L).negY Y W) = W * lam0 := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hYq_ne, hnegY, sub_neg_eq_add, hlam]
    have hx_eq : ((shortWeierstrass a b).toAffine.baseChange L).addX (Y ^ q) Y (W * lam0) = zL := by
      rw [haddX, mul_pow, hW2, hz_id]
    have hy_eq : ((shortWeierstrass a b).toAffine.baseChange L).addY (Y ^ q) Y (W ^ q) (W * lam0) = yzL := by
      rw [haddY, hWq]
      have h1 : -((W * lam0) * ((W * lam0) ^ 2 - Y ^ q - Y - Y ^ q) + W * s) = W * R := by
        have hsq : (W * lam0) ^ 2 - Y ^ q - Y = zL := by rw [mul_pow, hW2, hz_id]
        rw [hsq]; dsimp only [R]; ring
      rw [h1]; exact div_mul_cancel₀ _ hR_ne
    have hsl' : ((shortWeierstrass a b).toAffine.baseChange L).slope (Y ^ (p ^ m)) Y (W ^ (p ^ m))
        (((shortWeierstrass a b).toAffine.baseChange L).negY Y W) = W * lam0 := hsl
    have hx_eq' : ((shortWeierstrass a b).toAffine.baseChange L).addX (Y ^ (p ^ m)) Y (W * lam0) = zL := hx_eq
    have hy_eq' : ((shortWeierstrass a b).toAffine.baseChange L).addY (Y ^ (p ^ m)) Y (W ^ (p ^ m)) (W * lam0) = yzL := hy_eq
    dsimp only [extPt]
    rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by rw [hsl']; exact hx_eq', by rw [hsl']; exact hy_eq'⟩

/-- `[ADVANCE]` **COMPLETE RESOLUTION OF TRACK 11's `n ∣ m` LANG-COCYCLE GAP — ALL-`m` EXACT
LANG–FROBENIUS–TRACE SEQUENCE (ZERO `n ∤ m` HYPOTHESIS!):**
For EVERY prime `p ≥ 5`, EVERY smooth short Weierstrass curve `W` over `ZMod p` of odd prime
order `n ≥ 3` (e.g. Bitcoin's `secp256k1`!), and **EVERY** finite extension `K / ZMod p` of
cardinality `p ^ m` (`m ≥ 1`, **INCLUDING ALL `n ∣ m` AND `p ∣ m`!**):
1. **`(tracePt K m).range = (baseChangePt K).range`** (`Tr_m : W(K) ↠ W(𝔽_p)` is SURJECTIVE!),
2. **`(langPt K).range = (tracePt K m).ker`** (**EXACT** Lang sequence: `Tr_m(P) = 0 ↔ ∃ Q, Frob_p Q - Q = P`!),
3. **Exact Coset-Twisted Lang Fiber Cardinality for ALL `m ≥ 1`:** there exists a section
   `R : W(𝔽_p) → W(K)` with `tracePt K m (R P₀) = baseChangePt K P₀` such that for EVERY
   `P ∈ W(K)` and EVERY `P₀ ∈ W(𝔽_p)`:
   `#{Q ∈ W(K) | langPt K Q = P - R P₀} = if tracePt K m P = baseChangePt K P₀ then n else 0`!
4. **Exact All-`m` Lang-Character Fourier Identity:** for EVERY function `f : W(K) → ℂ` and
   EVERY `χ : W(𝔽_p) → ℂ`:
   `∑ P : W(K), f P * χ (Tr_base P) = n⁻¹ * ∑ P₀ : W(𝔽_p), χ P₀ * ∑ Q : W(K), f (langPt K Q + R P₀)`! -/
theorem lang_exact_sequence_all_m
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n) (hm : 1 ≤ m)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (hcard_base : Fintype.card ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point = n)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcardK : Fintype.card K = p ^ m) :
    (tracePt (a := a) (b := b) K m).range = (baseChangePt (a := a) (b := b) K).range ∧
    (langPt (a := a) (b := b) K).range = (tracePt (a := a) (b := b) K m).ker ∧
    ∃ R : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point →
        ((shortWeierstrass a b).toAffine.baseChange K).Point,
      (∀ P₀, tracePt (a := a) (b := b) K m (R P₀) = baseChangePt (a := a) (b := b) K P₀) ∧
      (∀ (P : ((shortWeierstrass a b).toAffine.baseChange K).Point)
          (P₀ : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point),
        (Finset.univ.filter fun Q => langPt (a := a) (b := b) K Q = P - R P₀).card =
          if tracePt (a := a) (b := b) K m P = baseChangePt (a := a) (b := b) K P₀ then n else 0) ∧
      (∀ (f : ((shortWeierstrass a b).toAffine.baseChange K).Point → ℂ)
          (χ : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point → ℂ),
        (∑ P : ((shortWeierstrass a b).toAffine.baseChange K).Point,
          ∑ P₀ : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point,
            if tracePt (a := a) (b := b) K m P = baseChangePt (a := a) (b := b) K P₀
            then f P * χ P₀ else 0) =
        ((n : ℝ) : ℂ)⁻¹ *
          ∑ P₀ : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point,
            χ P₀ * ∑ Q : ((shortWeierstrass a b).toAffine.baseChange K).Point,
              f (langPt (a := a) (b := b) K Q + R P₀)) := by
  let L := langPt (a := a) (b := b) K
  let T := tracePt (a := a) (b := b) K m
  let ι := baseChangePt (a := a) (b := b) K
  have hkerL : L.ker = ι.range := ker_langPt_eq_range_baseChange hΔ K
  have hrange_card : Fintype.card ι.range = n := by
    have heq := Fintype.card_of_bijective (f := ι.rangeRestrict)
      ⟨fun x y h => baseChangePt_injective K (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩
    rw [← heq, hcard_base]
  -- 1. `T.range ≤ ι.range`:
  have hTr_le : T.range ≤ ι.range := by
    rintro P ⟨Q, rfl⟩
    rw [← hkerL, AddMonoidHom.mem_ker]
    change frobPt (a := a) (b := b) K (T Q) - T Q = 0
    rw [frobPt_tracePt K hcardK Q, sub_self]
  -- 2. `ι.range ≤ T.range` for EVERY `m ≥ 1` (INCLUDING `n ∣ m`!) via `langPt_q_surjective_over_algClosure`!
  -- Every nonzero `P₀ ∈ W(𝔽_p)` has `yz ≠ 0` (no 2-torsion since `n ≥ 3` is odd prime!)!
  have hTr_ge : ι.range ≤ T.range := by
    rintro _ ⟨P₀, rfl⟩
    cases P₀ with
    | zero => exact ⟨0, by change T 0 = ι 0; rw [map_zero, map_zero]⟩
    | some z₀ y₀ hns₀ =>
      have hy₀_ne : y₀ ≠ 0 := by
        intro h0; subst h0
        let W0 := (shortWeierstrass a b).toAffine.baseChange (ZMod p)
        let P0 : W0.Point := WeierstrassCurve.Affine.Point.some z₀ 0 hns₀
        have hP0_ne : P0 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns₀
        have h2P0 : 2 • P0 = 0 := by
          rw [two_nsmul]
          apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
          have hW0_eq : W0 = (shortWeierstrass a b).toAffine := by
            have h1 : (shortWeierstrass a b).baseChange (ZMod p) = shortWeierstrass a b := by
              unfold shortWeierstrass WeierstrassCurve.baseChange WeierstrassCurve.map; simp
            exact congrArg WeierstrassCurve.toAffine h1
          rw [hW0_eq, shortWeierstrass_negY, neg_zero]
        have hord2 : addOrderOf P0 = 2 := by
          have hd := addOrderOf_dvd_of_nsmul_eq_zero h2P0
          rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h1 | h2
          · exfalso
            have : 1 • P0 = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero (x := P0)
            rw [one_nsmul] at this
            exact hP0_ne this
          · exact h2
        have h2dvd : 2 ∣ n := by rw [← hcard_base, ← hord2]; exact addOrderOf_dvd_card (x := P0)
        have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn.out).mp h2dvd
        omega
      let Kbar := AlgebraicClosure K
      let zK : K := algebraMap (ZMod p) K z₀
      let yK : K := algebraMap (ZMod p) K y₀
      have hyK_ne : yK ≠ 0 := (map_ne_zero (algebraMap (ZMod p) K)).mpr hy₀_ne
      have hWK : (shortWeierstrass a b).toAffine.baseChange K =
          (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine := by
        have h1 : (shortWeierstrass a b).baseChange K =
            shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) := by
          unfold shortWeierstrass WeierstrassCurve.baseChange WeierstrassCurve.map; simp
        exact congrArg WeierstrassCurve.toAffine h1
      have hΔK : ((shortWeierstrass a b).toAffine.baseChange K).Δ ≠ 0 := by
        rw [hWK]
        change (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).Δ ≠ 0
        have hmap : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).Δ =
            algebraMap (ZMod p) K (shortWeierstrass a b).Δ := by
          rw [shortWeierstrass_Δ, shortWeierstrass_Δ]
          simp only [map_neg, map_mul, map_add, map_pow, map_ofNat]
        rw [hmap]; exact (map_ne_zero (algebraMap (ZMod p) K)).mpr hΔ
      have hnsK : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular zK yK := by
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔK, hWK,
          shortWeierstrass_equation_iff]
        have heq0 : y₀ ^ 2 = z₀ ^ 3 + a * z₀ + b := by
          have hW0 : (shortWeierstrass a b).toAffine.baseChange (ZMod p) = (shortWeierstrass a b).toAffine := by
            have h1 : (shortWeierstrass a b).baseChange (ZMod p) = shortWeierstrass a b := by
              unfold shortWeierstrass WeierstrassCurve.baseChange WeierstrassCurve.map; simp
            exact congrArg WeierstrassCurve.toAffine h1
          have h := hns₀.1; rw [hW0, shortWeierstrass_equation_iff] at h; exact h
        dsimp only [zK, yK]
        have hm := congrArg (algebraMap (ZMod p) K) heq0
        simp only [map_pow, map_add, map_mul] at hm; exact hm
      have hι_some : ι (WeierstrassCurve.Affine.Point.some z₀ y₀ hns₀) =
          WeierstrassCurve.Affine.Point.some zK yK hnsK := by
        dsimp only [ι, baseChangePt]; rw [WeierstrassCurve.Affine.Point.map_some]; rfl
      obtain ⟨Q, hQ⟩ := langPt_q_surjective_over_algClosure hp5 hm hΔ K hcardK hnsK hyK_ne
      -- Define `P_bar := Frob_p(Q) - Q ∈ W(Kbar)` and descend to `P ∈ W(K)`!
      let P_bar := langPt (a := a) (b := b) Kbar Q
      have hP0_fix : frobPt (a := a) (b := b) Kbar (extPt (a := a) (b := b) K Kbar
          (WeierstrassCurve.Affine.Point.some zK yK hnsK)) =
          extPt (a := a) (b := b) K Kbar (WeierstrassCurve.Affine.Point.some zK yK hnsK) := by
        dsimp only [extPt, frobPt]
        rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
        have hx : frobAlgHom p Kbar (IsScalarTower.toAlgHom (ZMod p) K Kbar zK) =
            IsScalarTower.toAlgHom (ZMod p) K Kbar zK := by
          dsimp only [zK]
          change (algebraMap K Kbar (algebraMap (ZMod p) K z₀)) ^ p =
            algebraMap K Kbar (algebraMap (ZMod p) K z₀)
          rw [← IsScalarTower.algebraMap_apply, ← map_pow, ZMod.pow_card]
        have hy : frobAlgHom p Kbar (IsScalarTower.toAlgHom (ZMod p) K Kbar yK) =
            IsScalarTower.toAlgHom (ZMod p) K Kbar yK := by
          dsimp only [yK]
          change (algebraMap K Kbar (algebraMap (ZMod p) K y₀)) ^ p =
            algebraMap K Kbar (algebraMap (ZMod p) K y₀)
          rw [← IsScalarTower.algebraMap_apply, ← map_pow, ZMod.pow_card]
        simp only [hx, hy]
      have hiter_sub : ∀ i : ℕ, ((frobPt (a := a) (b := b) Kbar)^[i]) (frobPt Kbar Q - Q) =
          frobPt Kbar (((frobPt (a := a) (b := b) Kbar)^[i]) Q) -
            ((frobPt (a := a) (b := b) Kbar)^[i]) Q := fun i => by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply']
      have hPbar_fix : ((frobPt (a := a) (b := b) Kbar)^[m]) P_bar = P_bar := by
        dsimp only [P_bar, langPt]
        change ((frobPt (a := a) (b := b) Kbar)^[m]) (frobPt Kbar Q - Q) = frobPt Kbar Q - Q
        rw [hiter_sub m]
        have hQ' : ((frobPt (a := a) (b := b) Kbar)^[m]) Q =
            Q + extPt (a := a) (b := b) K Kbar (WeierstrassCurve.Affine.Point.some zK yK hnsK) := by
          rw [add_comm]; exact eq_add_of_sub_eq hQ
        rw [hQ', map_add, hP0_fix]; abel
      obtain ⟨P, hP_ext⟩ := (frob_iter_fix_iff_mem_extPt hΔ K Kbar hcardK P_bar).mp hPbar_fix
      -- Now verify `extPt K Kbar (T P) = extPt K Kbar (some zK yK)`, hence `T P = ι P₀`!
      have hext_comm : ∀ i : ℕ, extPt (a := a) (b := b) K Kbar (((frobPt (a := a) (b := b) K)^[i]) P) =
          ((frobPt (a := a) (b := b) Kbar)^[i]) (extPt K Kbar P) := fun i => by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          cases (((frobPt (a := a) (b := b) K)^[i]) P) with
          | zero =>
            change extPt K Kbar (frobPt K 0) = frobPt Kbar (extPt K Kbar 0)
            rw [map_zero, map_zero, map_zero]
          | some x y hns =>
            dsimp only [extPt, frobPt]
            rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some,
              WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
            have hx : IsScalarTower.toAlgHom (ZMod p) K Kbar (frobAlgHom p K x) =
                frobAlgHom p Kbar (IsScalarTower.toAlgHom (ZMod p) K Kbar x) := by
              change algebraMap K Kbar (x ^ p) = (algebraMap K Kbar x) ^ p; rw [map_pow]
            have hy : IsScalarTower.toAlgHom (ZMod p) K Kbar (frobAlgHom p K y) =
                frobAlgHom p Kbar (IsScalarTower.toAlgHom (ZMod p) K Kbar y) := by
              change algebraMap K Kbar (y ^ p) = (algebraMap K Kbar y) ^ p; rw [map_pow]
            simp only [hx, hy]
      have htele : ∀ r : ℕ,
          (∑ i ∈ Finset.range r, ((frobPt (a := a) (b := b) Kbar)^[i]) (frobPt Kbar Q - Q)) =
          ((frobPt (a := a) (b := b) Kbar)^[r]) Q - Q := fun r => by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih, hiter_sub r, Function.iterate_succ_apply']; abel
      have hTP : T P = ι (WeierstrassCurve.Affine.Point.some z₀ y₀ hns₀) := by
        rw [hι_some]
        apply extPt_injective K Kbar
        change extPt K Kbar (∑ i ∈ Finset.range m, ((frobPt (a := a) (b := b) K)^[i]) P) = _
        rw [map_sum]
        simp_rw [hext_comm, hP_ext]
        exact (htele m).trans hQ
      exact ⟨P, hTP⟩
  have hTr_eq : T.range = ι.range := le_antisymm hTr_le hTr_ge
  -- 3. `L.range = T.ker` by exact cardinality match!
  have hLr_le : L.range ≤ T.ker := fun _ ⟨Q, hQ⟩ => hQ ▸ tracePt_langPt_eq_zero K hcardK Q
  have hkerL_card : Nat.card L.ker = n := by rw [hkerL, Nat.card_eq_fintype_card, hrange_card]
  have hTr_card : Nat.card T.range = n := by rw [hTr_eq, Nat.card_eq_fintype_card, hrange_card]
  have hLr_card_eq : Nat.card L.range = Nat.card T.ker := by
    have h1 := addMonoidHom_natCard_range_mul_ker L
    have h2 := addMonoidHom_natCard_range_mul_ker T
    have hmul : n * Nat.card L.range = n * Nat.card T.ker := by
      calc n * Nat.card L.range = Nat.card L.range * Nat.card L.ker := by rw [hkerL_card, mul_comm]
        _ = Nat.card T.range * Nat.card T.ker := h1.trans h2.symm
        _ = n * Nat.card T.ker := by rw [hTr_card]
    exact Nat.eq_of_mul_eq_mul_left hn.out.pos hmul
  have hLr_eq : L.range = T.ker := AddSubgroup.eq_of_le_of_card_ge hLr_le hLr_card_eq.ge
  -- 4. Choose section `R : W(𝔽_p) → W(K)` with `T (R P₀) = ι P₀`, prove exact fiber count & Fourier identity!
  have hex_R : ∀ P₀ : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point,
      ∃ r : ((shortWeierstrass a b).toAffine.baseChange K).Point, T r = ι P₀ := fun P₀ => by
    have hmem : ι P₀ ∈ T.range := by rw [hTr_eq]; exact ⟨P₀, rfl⟩
    exact hmem
  choose R hR using hex_R
  have hfib : ∀ (P : ((shortWeierstrass a b).toAffine.baseChange K).Point)
      (P₀ : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point),
      (Finset.univ.filter fun Q => L Q = P - R P₀).card =
        if T P = ι P₀ then n else 0 := fun P P₀ => by
    have hT_sub : T (P - R P₀) = T P - ι P₀ := by rw [map_sub, hR P₀]
    by_cases hcond : T P = ι P₀
    · rw [ite_eq_left hcond]
      have hmem_ker : P - R P₀ ∈ T.ker := by rw [AddMonoidHom.mem_ker, hT_sub, hcond, sub_self]
      rw [← hLr_eq] at hmem_ker
      rcases hmem_ker with ⟨Q₀, hQ₀⟩
      have hset : (Finset.univ.filter fun Q => L Q = P - R P₀) =
          Finset.univ.image (fun K0 : L.ker => Q₀ + (K0 : _)) := by
        ext Q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hLQ
          have hdiff : Q - Q₀ ∈ L.ker := by rw [AddMonoidHom.mem_ker, map_sub, hLQ, hQ₀, sub_self]
          exact ⟨⟨Q - Q₀, hdiff⟩, add_sub_cancel Q₀ Q⟩
        · rintro ⟨⟨K0, hK0⟩, rfl⟩
          rw [map_add, hQ₀, AddMonoidHom.mem_ker.mp hK0, add_zero]
      rw [hset, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (add_left_cancel h)),
        Finset.card_univ, ← Nat.card_eq_fintype_card, hkerL_card]
    · rw [ite_eq_right hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro Q _ hLQ
      have hmem : P - R P₀ ∈ L.range := ⟨Q, hLQ⟩
      rw [hLr_eq, AddMonoidHom.mem_ker, hT_sub, sub_eq_zero] at hmem
      exact hcond hmem
  refine ⟨hTr_eq, hLr_eq, R, hR, hfib, fun f χ => ?_⟩
  -- 5. Exact Lang-character Fourier identity over ALL `m ≥ 1`!
  have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.out.ne_zero
  have hinner : ∀ P₀ : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point,
      (∑ Q : ((shortWeierstrass a b).toAffine.baseChange K).Point, f (L Q + R P₀)) =
      ((n : ℝ) : ℂ) * ∑ P : ((shortWeierstrass a b).toAffine.baseChange K).Point,
        if T P = ι P₀ then f P else 0 := fun P₀ => by
    calc ∑ Q, f (L Q + R P₀)
        = ∑ Q, ∑ P, if L Q + R P₀ = P then f P else 0 :=
          Finset.sum_congr rfl fun Q _ => by simp
      _ = ∑ P, ∑ Q, if L Q + R P₀ = P then f P else 0 := Finset.sum_comm
      _ = ∑ P, ((Finset.univ.filter fun Q => L Q = P - R P₀).card : ℂ) * f P :=
          Finset.sum_congr rfl fun P _ => by
            have heq : (∑ Q, if L Q + R P₀ = P then f P else 0) =
                ∑ Q ∈ Finset.univ.filter (fun Q => L Q = P - R P₀), f P := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun Q _ => by
                have hiff : L Q + R P₀ = P ↔ L Q = P - R P₀ := eq_sub_iff_add_eq.symm
                simp only [hiff]
            rw [heq, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ P, ((if T P = ι P₀ then n else 0 : ℕ) : ℂ) * f P :=
          Finset.sum_congr rfl fun P _ => by rw [hfib P P₀]
      _ = ((n : ℝ) : ℂ) * ∑ P, if T P = ι P₀ then f P else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => by split_ifs <;> simp
  change (∑ P, ∑ P₀, if T P = ι P₀ then f P * χ P₀ else 0) =
    ((n : ℝ) : ℂ)⁻¹ * ∑ P₀, χ P₀ * ∑ Q, f (L Q + R P₀)
  simp_rw [hinner]
  rw [show (∑ P₀, χ P₀ * (((n : ℝ) : ℂ) * ∑ P, if T P = ι P₀ then f P else 0)) =
      ((n : ℝ) : ℂ) * ∑ P₀, ∑ P, if T P = ι P₀ then f P * χ P₀ else 0 by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P₀ _ => by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun P _ => by split_ifs <;> ring]
  rw [inv_mul_cancel_left₀ hn_ne, Finset.sum_comm]

/-- `[ADVANCE]` **Concrete Bitcoin `secp256k1` All-`m` Exact Lang–Frobenius–Trace Sequence
(Resolving `Secp256k1.n ∣ m` Completely!):**
For EVERY `m ≥ 1` (including ALL multiples of `Secp256k1.n` and `Secp256k1.p`!) and EVERY finite
extension `K / ZMod Secp256k1.p` of cardinality `Secp256k1.p ^ m`, `tracePt K m` is surjective
onto `secp256k1(𝔽_p)` and `im(langPt K) = ker(tracePt K m)` with a section `R` obtained by choice, exact
`n`-vs-`0` coset fibers, and exact all-`m` Lang-character Fourier identity! -/
theorem secp256k1_lang_exact_sequence_all_m
    {m : ℕ} (hm : 1 ≤ m)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod Secp256k1.p) K]
    (hcardK : Fintype.card K = Secp256k1.p ^ m) :
    (tracePt (a := (0 : ZMod Secp256k1.p)) (b := 7) K m).range =
      (baseChangePt (a := (0 : ZMod Secp256k1.p)) (b := 7) K).range ∧
    (langPt (a := (0 : ZMod Secp256k1.p)) (b := 7) K).range =
      (tracePt (a := (0 : ZMod Secp256k1.p)) (b := 7) K m).ker ∧
    ∃ R : ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange (ZMod Secp256k1.p)).Point →
        ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange K).Point,
      (∀ P₀, tracePt (a := (0 : ZMod Secp256k1.p)) (b := 7) K m (R P₀) =
        baseChangePt (a := (0 : ZMod Secp256k1.p)) (b := 7) K P₀) ∧
      (∀ (P : ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange K).Point)
          (P₀ : ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange (ZMod Secp256k1.p)).Point),
        (Finset.univ.filter fun Q =>
            langPt (a := (0 : ZMod Secp256k1.p)) (b := 7) K Q = P - R P₀).card =
          if tracePt (a := (0 : ZMod Secp256k1.p)) (b := 7) K m P =
            baseChangePt (a := (0 : ZMod Secp256k1.p)) (b := 7) K P₀ then Secp256k1.n else 0) ∧
      (∀ (f : ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange K).Point → ℂ)
          (χ : ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange (ZMod Secp256k1.p)).Point → ℂ),
        (∑ P : ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange K).Point,
          ∑ P₀ : ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange (ZMod Secp256k1.p)).Point,
            if tracePt (a := (0 : ZMod Secp256k1.p)) (b := 7) K m P =
              baseChangePt (a := (0 : ZMod Secp256k1.p)) (b := 7) K P₀
            then f P * χ P₀ else 0) =
        ((Secp256k1.n : ℝ) : ℂ)⁻¹ *
          ∑ P₀ : ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange (ZMod Secp256k1.p)).Point,
            χ P₀ * ∑ Q : ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange K).Point,
              f (langPt (a := (0 : ZMod Secp256k1.p)) (b := 7) K Q + R P₀)) := by
  have hp5 : 5 ≤ Secp256k1.p := by norm_num [Secp256k1.p]
  have hn3 : 3 ≤ Secp256k1.n := by norm_num [Secp256k1.n]
  have hbase_eq : (shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange (ZMod Secp256k1.p) =
      (shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine := by
    have h1 : (shortWeierstrass (0 : ZMod Secp256k1.p) 7).baseChange (ZMod Secp256k1.p) =
        shortWeierstrass (0 : ZMod Secp256k1.p) 7 := by
      unfold shortWeierstrass WeierstrassCurve.baseChange WeierstrassCurve.map; simp
    exact congrArg WeierstrassCurve.toAffine h1
  have hcard_base : Fintype.card
      ((shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.baseChange (ZMod Secp256k1.p)).Point =
      Secp256k1.n := by
    rw [← Nat.card_eq_fintype_card, hbase_eq, Nat.card_eq_fintype_card]
    exact secp256k1_card_eq_n_and_sum.1
  exact lang_exact_sequence_all_m hp5 hn3 hm secp256k1_Δ_ne_zero hcard_base K hcardK

end Section5AllMLangExactSequence

/-! ## Section 6: `#print axioms` Audit -/

section AxiomAudit

#print axioms BombieriCurveRing.bombieri_stepanov_point_bound_any_genus
#print axioms EllipticCoordRing.bombieri_twisted_elliptic_affine_le
#print axioms EllipticCoordRing.bombieri_elliptic_affine_lower
#print axioms ArtinSchreierEllipticRing.degInf_mul
#print axioms ArtinSchreierEllipticRing.isDomain_of_ne_zero
#print axioms ArtinSchreierEllipticRing.toBombieriCurveRing
#print axioms ArtinSchreierEllipticRing.asEllGaps_card_eq
#print axioms ArtinSchreierEllipticRing.degInf_not_mem_asEllGaps
#print axioms ArtinSchreierEllipticRing.asEllGaps_max_eq
#print axioms ArtinSchreierEllipticRing.asEll_nonGaps_eq_sdiff
#print axioms ArtinSchreierEllipticRing.asEll_finrank_ge
#print axioms ArtinSchreierEllipticRing.asEll_finrank_eq_of_ge
#print axioms ArtinSchreierEllipticRing.normToX_degree_eq
#print axioms ArtinSchreierEllipticRing.artinSchreier_bezout_zero_count
#print axioms ArtinSchreierEllipticRing.artinSchreier_elliptic_affine_le
#print axioms additive_hilbert90_all_m
#print axioms twistedEllipticCharSum_eq_twist_fourier
#print axioms twistedEllipticCharSum_bombieri_even_bound
#print axioms twistedEllipticCharSum_sharp_m1_of_Lpoly
#print axioms secp256k1_twistedEllipticCharSum_bombieri_even_bound
#print axioms secp256k1_E1_alpha0_eta_ne_zero_of_Lpoly
#print axioms frob_q_fix_iff_mem_field
#print axioms langPolyUq_monic_natDegree
#print axioms langPolyUq_rootMult_le_two_or_doubling
#print axioms langPt_q_surjective_over_algClosure
#print axioms lang_exact_sequence_all_m
#print axioms secp256k1_lang_exact_sequence_all_m

end AxiomAudit

end RhoFloor.Frontier.Track16

