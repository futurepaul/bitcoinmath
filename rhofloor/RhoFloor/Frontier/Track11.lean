module

public import Mathlib
public import RhoFloor.FixedGenWeilTransferFloor

/-!
# Track 11 Frontier Formalization (`Track 6B`): Concrete `secp256k1` Group Wiring &
Bombieri–Stepanov Steps 2–3 in Lean 4

This module formalizes in Lean 4 (zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 (Front 1A — Unconditional Hasse Bound & General Weierstrass Group-Law Bridge):**
   - `shortWeierstrass_card_eq_sum_quadraticChar`: exact point count
     `#W(𝔽_p) = p + 1 + ∑ x, χ(x³ + a x + b)` on Mathlib's `WeierstrassCurve.Affine.Point`.
   - `shortWeierstrass_hasse_bound`: unconditional Hasse's Theorem
     `|#W(𝔽_p) - (p + 1)| ≤ 2 √p` for every smooth short Weierstrass curve over `𝔽_p` (`p ≥ 5`).
   - `shortWeierstrass_cofactor_one_of_hasse`: exact cofactor-1 (`#W(𝔽_p) = n`), full-group
     generation (`⟨G⟩ = W(𝔽_p)`), and cubic non-vanishing (`∀ x, x³ + a x + b ≠ 0`) from
     `G ≠ 0`, `n • G = 0`, and `p + 1 + 2 √p < 2 n`.
   - `shortWeierstrass_shift_fiber_le_four`: 4-element shift fiber proved directly from Mathlib's
     real Weierstrass chord AND tangent/doubling group law + `weierstrass_shift_q4_universal`.
   - `weierstrassGroupToFixedGen`: genuine `PrimeWeierstrassFixedGen p n` instance whose
     `ptX k, ptY k` are literally the affine coordinates of `k • G : W.toAffine.Point`.

2. **Section 2 (Front 1B — Concrete Bitcoin `secp256k1` Cofactor-1 Certificate & Wiring):**
   - `secp256k1_card_eq_n`: unconditional proof that Bitcoin's `secp256k1` has exact group order
     `Fintype.card Secp256k1.affCurve.Point = Secp256k1.n` (cofactor `h = 1`, zero `native_decide`).
   - `secp256k1_cubic_no_root`: `∀ x : ZMod Secp256k1.p, x ^ 3 + 7 ≠ 0`.
   - `secp256k1FixedGen : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n`: concrete instance
     wired directly to Satoshi's generator `Secp256k1.G` (`a_c = 0`, `b_c = 7`,
     `ptX 1 = Gx`, `ptY 1 = Gy`, `ptX k = x(k • G)`, `ptY k = y(k • G)`).
   - `secp256k1_concrete_G_weil_transfer_floor`: eliminates the abstract `E` record from
     `FixedGenWeilTransferFloor.secp256k1_fixed_G_weil_transfer_floor`!

3. **Section 3 (Front 2A — Unconditional Pure-Abscissa `E1` (`3√p`) & `G4` (`12√p` / `9√p`)):**
   - `smooth_shifted_cubic_prod_not_isSquare`: `H(X) H(X + c)` is monic of degree `6` and
     non-square for EVERY smooth short Weierstrass cubic `H` (`p ≥ 5`, `4a³ + 27b² ≠ 0`) and `c ≠ 0`.
   - Exact unconditional discharge of `HasLangSheafEllipticBound` at `α = 0, η = 0, ξ ≠ 0` (`≤ 3√p`)
     and `HasLangSheafGenus4Bound` at `α = 0, β = 0, η₁ = η₂ = 0, ξ ≠ 0` (`≤ 12√p`, exact match!)
     plus the 2-shift point count `|N_c - p| ≤ 9√p`.

4. **Section 4 (Front 2B — Bombieri 1973 Auxiliary-Function Engine, Concrete Genus-1 Elliptic
   Coordinate Ring, Exact Lang–Frobenius–Trace Sequence Over `𝔽_{p^m}`, & Galois-Twist Cancellation).**

5. **Section 5 (Front 2C — Bombieri–Stepanov Step 3 Power-Sum Root Descent: Two-Sided Cesàro &
   One-Sided Dirichlet Simultaneous Approximation on Arbitrary Arithmetic Progressions `d₀ k`,
   Master Assembly Isolating the Sharpest Remaining Fence, & `#print axioms` Audit).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option linter.concreteInstances false

namespace RhoFloor.Frontier.Track11

open scoped BigOperators Polynomial
open Finset Polynomial
open RhoFloor.WeilCharSumEngine
open RhoFloor.FixedGenWeilTransferFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.AlgebraicBooleanBridgeFloor
open RhoFloor.Secp256k1

/-! ## Section 1: Unconditional Hasse Bound & General Weierstrass Group-Law Bridge -/

section Section1WeierstrassBridge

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

@[simp] lemma affPointX_zero {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} :
    affPointX (0 : W.Point) = 0 := rfl

@[simp] lemma affPointY_zero {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} :
    affPointY (0 : W.Point) = 0 := rfl

@[simp] lemma affPointX_some {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R}
    {x y : R} (h : W.Nonsingular x y) :
    affPointX (WeierstrassCurve.Affine.Point.some x y h) = x := rfl

@[simp] lemma affPointY_some {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R}
    {x y : R} (h : W.Nonsingular x y) :
    affPointY (WeierstrassCurve.Affine.Point.some x y h) = y := rfl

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
    (W : WeierstrassCurve.Affine R) : Fintype W.Point := by
  classical
  exact Fintype.ofEquiv (Option { xy : R × R // W.Nonsingular xy.1 xy.2 })
    (affPointEquivOption W).symm

/-- Short Weierstrass discriminant formula: `Δ = -16 * (4 a³ + 27 b²)`. -/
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
  change -y - 0 * x - 0 = -y
  ring

lemma shortWeierstrass_addX {R : Type*} [CommRing R] (a b x₁ x₂ ℓ : R) :
    (shortWeierstrass a b).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = ℓ ^ 2 - x₁ - x₂
  ring

lemma shortWeierstrass_addY {R : Type*} [CommRing R] (a b x₁ x₂ y₁ ℓ : R) :
    (shortWeierstrass a b).toAffine.addY x₁ x₂ y₁ ℓ =
      -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    shortWeierstrass_negY, shortWeierstrass_addX]

/-- Helper: in any finite field `F` of odd characteristic (`2 ≠ 0`), the number of square roots
of `u : F` equals `1 + quadraticChar F u` (in `ℤ`). -/
lemma card_sq_eq_one_add_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (u : F) :
    ((Finset.univ.filter fun y : F => y ^ 2 = u).card : ℤ) = 1 + (quadraticChar F u : ℤ) := by
  by_cases hu : u = 0
  · subst hu
    have hset : (Finset.univ.filter fun y : F => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hset, Finset.card_singleton, MulChar.map_zero]
    simp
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
      rw [hset, Finset.card_pair hne, (quadraticChar_one_iff_isSquare hu).mpr ⟨r, hr⟩]
      norm_num
    · have hset : (Finset.univ.filter fun y : F => y ^ 2 = u) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hset, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      norm_num

/-- Exact point-counting formula on any smooth short Weierstrass curve over any finite field `F`
with `2 ≠ 0`: `#W(F) = |F| + 1 + ∑ x : F, χ(x³ + a x + b)` (in `ℤ`). -/
theorem shortWeierstrass_card_eq_sum_quadraticChar
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (a b : F) (hΔ : (shortWeierstrass a b).Δ ≠ 0) :
    (Fintype.card (shortWeierstrass a b).toAffine.Point : ℤ) =
      (Fintype.card F : ℤ) + 1 +
        ∑ x : F, (quadraticChar F (x ^ 3 + a * x + b) : ℤ) := by
  classical
  let W := (shortWeierstrass a b).toAffine
  have hcard_opt : Fintype.card W.Point =
      1 + Fintype.card { xy : F × F // W.Nonsingular xy.1 xy.2 } := by
    rw [Fintype.card_congr (affPointEquivOption W), Fintype.card_option, add_comm]
  have hns_iff : ∀ x y : F, W.Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := fun x y => by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
      shortWeierstrass_equation_iff]
  have hsub_card : Fintype.card { xy : F × F // W.Nonsingular xy.1 xy.2 } =
      ∑ x : F, (Finset.univ.filter fun y : F => y ^ 2 = x ^ 3 + a * x + b).card := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun xy : F × F => W.Nonsingular xy.1 xy.2) =
        (Finset.univ.sigma (fun x : F => Finset.univ.filter fun y : F => y ^ 2 = x ^ 3 + a * x + b)).map
          ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; cases h; rfl⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, hns_iff]
      constructor
      · intro h; exact ⟨⟨x, y⟩, h, rfl⟩
      · rintro ⟨⟨x', y'⟩, h, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact h
    rw [hfilt, Finset.card_map, Finset.card_sigma]
  have hsum_z : ((∑ x : F, (Finset.univ.filter fun y : F => y ^ 2 = x ^ 3 + a * x + b).card : ℕ) : ℤ) =
      (Fintype.card F : ℤ) + ∑ x : F, (quadraticChar F (x ^ 3 + a * x + b) : ℤ) := by
    push_cast
    calc ∑ x : F, ((Finset.univ.filter fun y : F => y ^ 2 = x ^ 3 + a * x + b).card : ℤ)
        = ∑ x : F, (1 + (quadraticChar F (x ^ 3 + a * x + b) : ℤ)) :=
          Finset.sum_congr rfl fun x _ => card_sq_eq_one_add_quadraticChar h2 (x ^ 3 + a * x + b)
      _ = (∑ _x : F, (1 : ℤ)) + ∑ x : F, (quadraticChar F (x ^ 3 + a * x + b) : ℤ) :=
          Finset.sum_add_distrib
      _ = (Fintype.card F : ℤ) + ∑ x : F, (quadraticChar F (x ^ 3 + a * x + b) : ℤ) := by
          simp
  change (Fintype.card W.Point : ℤ) = _
  rw [hcard_opt, hsub_card]
  push_cast at hsum_z ⊢
  linarith [hsum_z]

/-- Helper: every monic cubic polynomial `X³ + C a * X + C b` over any field is monic of degree `3`
and NEVER a square. -/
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
    rw [hrew]
    exact (monic_X_pow 3).add_of_left hlow_deg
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

/-- `[ADVANCE]` **Unconditional Hasse's Theorem on Mathlib's `WeierstrassCurve.Affine.Point`:**
For EVERY prime `p ≥ 5` and EVERY smooth short Weierstrass elliptic curve `y² = x³ + a x + b`
over `ZMod p` (`Δ ≠ 0`),
`|(Fintype.card W.toAffine.Point : ℝ) - (p + 1)| ≤ 2 * Real.sqrt p`! -/
theorem shortWeierstrass_hasse_bound {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0) :
    |(Fintype.card (shortWeierstrass a b).toAffine.Point : ℝ) - ((p : ℝ) + 1)| ≤
      2 * Real.sqrt (p : ℝ) := by
  let W := (shortWeierstrass a b).toAffine
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hcard_z := shortWeierstrass_card_eq_sum_quadraticChar h2 a b hΔ
  rw [ZMod.card] at hcard_z
  have hdiff_r : (Fintype.card W.Point : ℝ) - ((p : ℝ) + 1) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) := by
    have hcast : ((Fintype.card W.Point : ℤ) : ℝ) =
        (((p : ℤ) + 1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) hcard_z
    push_cast at hcast
    linarith
  change |(Fintype.card W.Point : ℝ) - ((p : ℝ) + 1)| ≤ _
  rw [hdiff_r]
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := cubic_monic_deg3_not_isSquare a b
  have hweil := norm_sum_quadraticChar_eval_le (p := p) (by omega : 3 ≤ p) hf_mon hf_nsq
  rw [hf_deg] at hweil
  have heval : ∀ x : ZMod p,
      (X ^ 3 + C a * X + C b : (ZMod p)[X]).eval x = x ^ 3 + a * x + b := fun x => by
    simp
  simp_rw [heval] at hweil
  have hnorm_eq : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)‖ =
      |∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)| := by
    rw [show (∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) =
        ((∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) : ℝ) : ℂ) by
          push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_eq]
  simpa using hweil

/-- Helper: cyclic subgroup `zmultiples G` has cardinality `n` whenever `n` is prime, `G ≠ 0`,
and `n • G = 0`. -/
lemma addOrderOf_eq_prime_of_nsmul_eq_zero {A : Type*} [AddGroup A] {n : ℕ} (hn : n.Prime)
    {G : A} (hG_ne : G ≠ 0) (hnG : n • G = 0) : addOrderOf G = n := by
  have hdvd : addOrderOf G ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hnG
  rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | hself
  · exfalso
    have : 1 • G = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero (x := G)
    exact hG_ne (by simpa using this)
  · exact hself

/-- `[ADVANCE]` **Unconditional Cofactor-1, Full-Group Generation, & Cubic Non-Vanishing Certificate:**
For ANY smooth short Weierstrass curve `W : y² = x³ + a x + b` over `ZMod p` (`p ≥ 5` prime) and
ANY point `G : W.toAffine.Point` of odd prime order `n ≥ 3` (`G ≠ 0`, `n • G = 0`):
whenever `p + 1 ≤ 2 * n` and `4 * p < (2 * n - (p + 1)) ^ 2` (i.e. `p + 1 + 2 √p < 2 n`):
1. `Fintype.card W.toAffine.Point = n` (exact cofactor `h = 1`),
2. `AddSubgroup.zmultiples G = ⊤` (every curve point is a scalar multiple of `G`), AND
3. `∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0` (no 2-torsion / cubic never vanishes on `𝔽_p`)! -/
theorem shortWeierstrass_cofactor_one_of_hasse
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    Fintype.card (shortWeierstrass a b).toAffine.Point = n ∧
    AddSubgroup.zmultiples G = ⊤ ∧
    ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0 := by
  classical
  let W := (shortWeierstrass a b).toAffine
  have hord : addOrderOf G = n := addOrderOf_eq_prime_of_nsmul_eq_zero hn.out hG_ne hnG
  have hsub_card : Nat.card (AddSubgroup.zmultiples G) = n := by
    rw [Nat.card_zmultiples, hord]
  have hdvd : n ∣ Fintype.card W.Point := by
    rw [← hord]
    exact addOrderOf_dvd_card (x := G)
  have hpos : 0 < Fintype.card W.Point := Fintype.card_pos_iff.mpr ⟨0⟩
  rcases hdvd with ⟨h, hcard_eq⟩
  have hh_pos : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with rfl | hp'
    · rw [mul_zero] at hcard_eq; omega
    · exact hp'
  have hhasse := shortWeierstrass_hasse_bound hp5 a b hΔ
  have hcard_le : (Fintype.card W.Point : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by
    linarith [(abs_le.mp hhasse).2]
  have h2sqrt_lt : 2 * Real.sqrt (p : ℝ) < (2 * (n : ℝ) - ((p : ℝ) + 1)) := by
    have hdiff_nn : 0 ≤ 2 * (n : ℝ) - ((p : ℝ) + 1) := by
      have : ((p + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_le.mpr hle
      push_cast at this; linarith
    have hsq_r : (2 * Real.sqrt (p : ℝ)) ^ 2 < (2 * (n : ℝ) - ((p : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      have hcast : ((4 * p : ℕ) : ℝ) < (((2 * n - (p + 1)) ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hsq
      rw [Nat.cast_pow, Nat.cast_sub hle] at hcast
      push_cast at hcast ⊢
      linarith
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have hcard_lt_2n : Fintype.card W.Point < 2 * n := by
    have hlt_r : (Fintype.card W.Point : ℝ) < (2 * n : ℕ) := by
      push_cast; linarith
    exact Nat.cast_lt.mp hlt_r
  have hh1 : h = 1 := by
    by_contra hne
    have hh2 : 2 ≤ h := by omega
    have hge : 2 * n ≤ n * h := by nlinarith
    omega
  have hcard_n : Fintype.card W.Point = n := by rw [hcard_eq, hh1, mul_one]
  have htop : AddSubgroup.zmultiples G = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [hsub_card, Nat.card_eq_fintype_card, hcard_n]
  have hno_root : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0 := by
    intro x hx0
    have heq : W.Equation x 0 := (shortWeierstrass_equation_iff a b x 0).mpr (by rw [hx0]; ring)
    have hns : W.Nonsingular x 0 :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq
    let P : W.Point := .some x 0 hns
    have hP_ne : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns
    have h2P : 2 • P = 0 := by
      rw [two_nsmul]
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      rw [shortWeierstrass_negY, neg_zero]
    have hordP : addOrderOf P = 2 :=
      addOrderOf_eq_prime_of_nsmul_eq_zero Nat.prime_two hP_ne h2P
    have h2dvd : 2 ∣ Fintype.card W.Point := by
      rw [← hordP]
      exact addOrderOf_dvd_card (x := P)
    rw [hcard_n] at h2dvd
    have h2eq : 2 = n := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn.out).mp h2dvd
    omega
  exact ⟨hcard_n, htop, hno_root⟩

/-- Helper: universal identity at the doubling point `x = x_R` matching `F(x_R) = 2(x_R³ + a x_R + b)`
and `Q_4(x_R; x_R) = (3 x_R² + a)² - 4(x_R³ + a x_R + b)(3 x_R + c)`. -/
private lemma shift_F_and_Q4_at_xR {R : Type*} [CommRing R] (xR a b c : R) :
    let F := -xR ^ 3 + (3 * xR - c) * xR ^ 2 + (2 * c * xR + a) * xR + (2 * b + a * xR - c * xR ^ 2)
    let Q4 := xR ^ 4 + (2 * c - 4 * xR) * xR ^ 3 + (c ^ 2 - 2 * a - 6 * c * xR) * xR ^ 2
              - (2 * c ^ 2 * xR + 4 * a * xR + 2 * a * c + 8 * b) * xR
              + (c ^ 2 * xR ^ 2 - 2 * a * c * xR - 4 * b * xR + a ^ 2 - 4 * b * c)
    F = 2 * (xR ^ 3 + a * xR + b) ∧
    Q4 = (3 * xR ^ 2 + a) ^ 2 - 4 * (xR ^ 3 + a * xR + b) * (3 * xR + c) := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- Monic quartic shift polynomial `Q_4(X; x_R, a, b, c) ∈ R[X]`. -/
noncomputable def shiftQ4Poly {R : Type*} [CommRing R] (xR a b c : R) : R[X] :=
  X ^ 4 + C (2 * c - 4 * xR) * X ^ 3 + C (c ^ 2 - 2 * a - 6 * c * xR) * X ^ 2 -
    C (2 * c ^ 2 * xR + 4 * a * xR + 2 * a * c + 8 * b) * X +
    C (c ^ 2 * xR ^ 2 - 2 * a * c * xR - 4 * b * xR + a ^ 2 - 4 * b * c)

lemma shiftQ4Poly_monic_and_deg4 {F : Type*} [Field F] (xR a b c : F) :
    (shiftQ4Poly xR a b c).Monic ∧ (shiftQ4Poly xR a b c).natDegree = 4 := by
  let rest : F[X] :=
    C (2 * c - 4 * xR) * X ^ 3 + C (c ^ 2 - 2 * a - 6 * c * xR) * X ^ 2 -
      C (2 * c ^ 2 * xR + 4 * a * xR + 2 * a * c + 8 * b) * X +
      C (c ^ 2 * xR ^ 2 - 2 * a * c * xR - 4 * b * xR + a ^ 2 - 4 * b * c)
  have hrew : shiftQ4Poly xR a b c = X ^ 4 + rest := by
    unfold shiftQ4Poly; dsimp only [rest]; ring
  have hdeg_C_mul : ∀ (k : F) (P : F[X]), (C k * P).degree ≤ P.degree := fun k P => by
    calc (C k * P).degree ≤ (C k).degree + P.degree := degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + P.degree := add_le_add degree_C_le le_rfl
      _ = P.degree := zero_add _
  have hlt4 : rest.degree < ((X ^ 4 : F[X])).degree := by
    rw [degree_X_pow]
    have h1 : (C (2 * c - 4 * xR) * X ^ 3 : F[X]).degree < (4 : ℕ) :=
      (hdeg_C_mul _ _).trans_lt (by rw [degree_X_pow]; norm_cast)
    have h2 : (C (c ^ 2 - 2 * a - 6 * c * xR) * X ^ 2 : F[X]).degree < (4 : ℕ) :=
      (hdeg_C_mul _ _).trans_lt (by rw [degree_X_pow]; norm_cast)
    have h3 : (C (2 * c ^ 2 * xR + 4 * a * xR + 2 * a * c + 8 * b) * X : F[X]).degree < (4 : ℕ) :=
      (hdeg_C_mul _ _).trans_lt (by rw [degree_X]; norm_cast)
    have h4 : (C (c ^ 2 * xR ^ 2 - 2 * a * c * xR - 4 * b * xR + a ^ 2 - 4 * b * c) : F[X]).degree < (4 : ℕ) :=
      degree_C_le.trans_lt (by norm_cast)
    dsimp only [rest]
    exact (degree_add_le _ _).trans_lt (max_lt
      ((degree_sub_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt h1 h2)) h3)) h4)
  rw [hrew]
  refine ⟨(monic_X_pow 4).add_of_left hlt4, ?_⟩
  exact natDegree_eq_of_degree_eq_some
    (by rw [degree_add_eq_left_of_degree_lt hlt4, degree_X_pow])

lemma shiftQ4Poly_eval {R : Type*} [CommRing R] (xR a b c x : R) :
    (shiftQ4Poly xR a b c).eval x =
      x ^ 4 + (2 * c - 4 * xR) * x ^ 3 + (c ^ 2 - 2 * a - 6 * c * xR) * x ^ 2 -
        (2 * c ^ 2 * xR + 4 * a * xR + 2 * a * c + 8 * b) * x +
        (c ^ 2 * xR ^ 2 - 2 * a * c * xR - 4 * b * xR + a ^ 2 - 4 * b * c) := by
  unfold shiftQ4Poly; simp

/-- `[ADVANCE]` **Real Group-Law 4-Element Shift Fiber Proof:**
For EVERY smooth short Weierstrass curve `W : y² = x³ + a x + b` over `ZMod p` (`p ≥ 5`) with
generator `G` of odd prime order `n ≥ 3` (`y(k • G) ≠ 0` for `1 ≤ k ≤ n - 1`), and EVERY
`c ≠ 0` and `d ≠ 0`:
the set `S` of scalars `k₁ ∈ [1, n - 1]` with `x((k₁ + d) • G) = x(k₁ • G) + c` (including BOTH
chord additions `k₁ ≠ d` AND the doubling case `k₁ = d`!) injects into the roots of the monic
degree-4 polynomial `shiftQ4Poly x_R a b c`, hence **`S.card ≤ 4`**! -/
theorem shortWeierstrass_shift_fiber_le_four
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (_hn3 : 3 ≤ n)
    (a b : ZMod p) (G : (shortWeierstrass a b).toAffine.Point)
    (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hno_root : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0)
    (c : ZMod p) (_hc : c ≠ 0) (d : ZMod n) (hd : d ≠ 0)
    (S : Finset ℕ)
    (hS : ∀ k₁ ∈ S, k₁ ∈ Finset.Icc 1 (n - 1) ∧
      ∃ k₂ ∈ Finset.Icc 1 (n - 1),
        affPointX (k₂ • G) = affPointX (k₁ • G) + c ∧
        (k₂ : ZMod n) - (k₁ : ZMod n) = d) :
    S.card ≤ 4 := by
  classical
  let W := (shortWeierstrass a b).toAffine
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hord : addOrderOf G = n := addOrderOf_eq_prime_of_nsmul_eq_zero hn.out hG_ne hnG
  have hsmul_ne0 : ∀ k ∈ Finset.Icc 1 (n - 1), k • G ≠ 0 := fun k hk h0 => by
    have hk' := Finset.mem_Icc.mp hk
    have hdvd : n ∣ k := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsmul_eq_iff : ∀ k₁ k₂ : ℕ, k₁ • G = k₂ • G ↔ (k₁ : ZMod n) = (k₂ : ZMod n) := by
    intro k₁ k₂
    rw [ZMod.natCast_eq_natCast_iff]
    have hrem : ∀ m : ℕ, m • G = (m % n) • G := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m n]
      rw [add_nsmul, mul_nsmul, hnG, nsmul_zero, zero_add]
    constructor
    · intro h
      rw [Nat.ModEq]
      have h1 : (k₁ % n) • G = (k₂ % n) • G := by rw [← hrem k₁, ← hrem k₂, h]
      have hl1 : k₁ % n < n := Nat.mod_lt k₁ hn.out.pos
      have hl2 : k₂ % n < n := Nat.mod_lt k₂ hn.out.pos
      rcases le_total (k₁ % n) (k₂ % n) with hle | hle
      · have hsub : (k₂ % n - k₁ % n) • G = 0 := by
          have : (k₂ % n - k₁ % n) • G + (k₁ % n) • G = (k₂ % n) • G := by
            rw [← add_nsmul, Nat.sub_add_cancel hle]
          rw [h1] at this
          exact add_right_cancel (this.trans (zero_add _).symm)
        have hdvd : addOrderOf G ∣ k₂ % n - k₁ % n := addOrderOf_dvd_of_nsmul_eq_zero hsub
        rw [hord] at hdvd
        rcases Nat.eq_zero_or_pos (k₂ % n - k₁ % n) with h0 | hpos
        · omega
        · have := Nat.le_of_dvd hpos hdvd; omega
      · have hsub : (k₁ % n - k₂ % n) • G = 0 := by
          have : (k₁ % n - k₂ % n) • G + (k₂ % n) • G = (k₁ % n) • G := by
            rw [← add_nsmul, Nat.sub_add_cancel hle]
          rw [← h1] at this
          exact add_right_cancel (this.trans (zero_add _).symm)
        have hdvd : addOrderOf G ∣ k₁ % n - k₂ % n := addOrderOf_dvd_of_nsmul_eq_zero hsub
        rw [hord] at hdvd
        rcases Nat.eq_zero_or_pos (k₁ % n - k₂ % n) with h0 | hpos
        · omega
        · have := Nat.le_of_dvd hpos hdvd; omega
    · intro hmod
      rw [hrem k₁, hrem k₂, hmod]
  -- Extract coordinates of `R := d.val • G`:
  have hd_mem : d.val ∈ Finset.Icc 1 (n - 1) := by
    have hpos : 0 < d.val := ZMod.val_pos.mpr hd
    have hlt : d.val < n := d.val_lt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hR_ne0 : d.val • G ≠ 0 := hsmul_ne0 d.val hd_mem
  cases hR_eq : d.val • G with
  | zero => exact absurd hR_eq hR_ne0
  | some xR yR hR_ns =>
    have hyR_sq : yR ^ 2 = xR ^ 3 + a * xR + b :=
      (shortWeierstrass_equation_iff a b xR yR).mp hR_ns.1
    have hyR_ne0 : yR ≠ 0 := fun h0 => hno_root xR (by rw [← hyR_sq, h0, zero_pow two_ne_zero])
    have h2yR_ne0 : (2 : ZMod p) * yR ≠ 0 := mul_ne_zero h2_ne hyR_ne0
    let Fval : ZMod p → ZMod p := fun x =>
      -x ^ 3 + (3 * xR - c) * x ^ 2 + (2 * c * xR + a) * x + (2 * b + a * xR - c * xR ^ 2)
    -- Key claim: EVERY `k₁ ∈ S` has `2 * y * yR = Fval x` AND `Q4.eval x = 0`!
    have hkey : ∀ k₁ ∈ S,
        2 * affPointY (k₁ • G) * yR = Fval (affPointX (k₁ • G)) ∧
        (shiftQ4Poly xR a b c).eval (affPointX (k₁ • G)) = 0 := by
      intro k₁ hk₁
      obtain ⟨hk₁_mem, k₂, hk₂_mem, hx_shift, hdiff⟩ := hS k₁ hk₁
      have hk₁_ne0 : k₁ • G ≠ 0 := hsmul_ne0 k₁ hk₁_mem
      have hk₂_ne0 : k₂ • G ≠ 0 := hsmul_ne0 k₂ hk₂_mem
      have hk₂_add : k₂ • G = k₁ • G + d.val • G := by
        rw [← add_nsmul, hsmul_eq_iff]
        have hcast : ((k₁ + d.val : ℕ) : ZMod n) = (k₁ : ZMod n) + d := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hcast]
        linear_combination hdiff
      cases hP_eq : k₁ • G with
      | zero => exact absurd hP_eq hk₁_ne0
      | some x y hP_ns =>
        have hy_sq : y ^ 2 = x ^ 3 + a * x + b :=
          (shortWeierstrass_equation_iff a b x y).mp hP_ns.1
        have hy_ne0 : y ≠ 0 := fun h0 => hno_root x (by rw [← hy_sq, h0, zero_pow two_ne_zero])
        rw [hP_eq, hR_eq] at hk₂_add
        simp only [affPointX_some, affPointY_some]
        rw [hP_eq, affPointX_some] at hx_shift
        by_cases hxx : x = xR
        · -- Case `x = xR`: cannot have `y = -yR` (else `k₂ • G = 0`), so `y = yR` (doubling!).
          have hyy : y = yR := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hP_ns.1 hR_ns.1 hxx with heq | hneg
            · exact heq
            · exfalso
              have h0 : WeierstrassCurve.Affine.Point.some x y hP_ns +
                  WeierstrassCurve.Affine.Point.some xR yR hR_ns = 0 :=
                WeierstrassCurve.Affine.Point.add_of_Y_eq hxx hneg
              rw [h0] at hk₂_add
              exact hk₂_ne0 hk₂_add
          subst hxx; subst hyy
          have hy_neg : y ≠ W.negY x y := by
            rw [shortWeierstrass_negY]
            intro heq
            have : (2 : ZMod p) * y = 0 := by linear_combination heq
            exact h2yR_ne0 (by linear_combination this)
          have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hy_neg (h₁ := hP_ns) (h₂ := hR_ns)
          rw [hadd] at hk₂_add
          rw [hk₂_add, affPointX_some, shortWeierstrass_addX] at hx_shift
          have hsl : W.slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg, shortWeierstrass_negY]
            change (3 * x ^ 2 + 2 * 0 * x + a - 0 * y) / (y - -y) = (3 * x ^ 2 + a) / (2 * y)
            congr 1 <;> ring
          rw [hsl] at hx_shift
          have hmul : (3 * x ^ 2 + a) ^ 2 = (2 * y) ^ 2 * (3 * x + c) := by
            have h1 : ((3 * x ^ 2 + a) / (2 * y)) ^ 2 = 3 * x + c := by linear_combination hx_shift
            rw [div_pow] at h1
            have hden : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 h2yR_ne0
            linear_combination (div_eq_iff hden).mp h1
          obtain ⟨hF_xR, hQ4_xR⟩ := shift_F_and_Q4_at_xR x a b c
          refine ⟨?_, ?_⟩
          · dsimp only [Fval]; rw [hF_xR, ← hy_sq]; ring
          · rw [shiftQ4Poly_eval, hQ4_xR, ← hy_sq]
            linear_combination hmul
        · -- Case `x ≠ xR`: chord addition `λ = (y - yR) / (x - xR)`.
          have hadd := WeierstrassCurve.Affine.Point.add_some (fun h => hxx h.1)
            (h₁ := hP_ns) (h₂ := hR_ns)
          rw [hadd] at hk₂_add
          rw [hk₂_add, affPointX_some, shortWeierstrass_addX] at hx_shift
          have hsl : W.slope x xR y yR = (y - yR) / (x - xR) :=
            WeierstrassCurve.Affine.slope_of_X_ne hxx
          rw [hsl] at hx_shift
          have hsub_ne : x - xR ≠ 0 := sub_ne_zero.mpr hxx
          have hsub2_ne : (x - xR) ^ 2 ≠ 0 := pow_ne_zero 2 hsub_ne
          have hchord : (y - yR) ^ 2 = (2 * x + xR + c) * (x - xR) ^ 2 := by
            have h1 : ((y - yR) / (x - xR)) ^ 2 = 2 * x + xR + c := by linear_combination hx_shift
            rw [div_pow] at h1
            exact (div_eq_iff hsub2_ne).mp h1
          have hF_eq : 2 * y * yR = Fval x := by
            dsimp only [Fval]
            linear_combination -hchord + hy_sq + hyR_sq
          have hQ4_zero : (shiftQ4Poly xR a b c).eval x = 0 := by
            have huniv := weierstrass_shift_q4_universal x xR a b c
            have hlhs0 : Fval x ^ 2 - 4 * (xR ^ 3 + a * xR + b) * (x ^ 3 + a * x + b) = 0 := by
              rw [← hF_eq, ← hy_sq, ← hyR_sq]; ring
            have hprod0 : (x - xR) ^ 2 * (shiftQ4Poly xR a b c).eval x = 0 := by
              rw [shiftQ4Poly_eval]
              exact huniv.symm.trans hlhs0
            exact mul_left_cancel₀ hsub2_ne (hprod0.trans (mul_zero _).symm)
          exact ⟨hF_eq, hQ4_zero⟩
    -- Injectivity of `k₁ ↦ affPointX (k₁ • G)` on `S`:
    have hinj : Set.InjOn (fun k₁ => affPointX (k₁ • G)) (S : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hx_eq
      dsimp only at hx_eq
      have hF₁ := (hkey k₁ hk₁).1
      have hF₂ := (hkey k₂ hk₂).1
      have hy_eq : affPointY (k₁ • G) = affPointY (k₂ • G) := by
        have hmul : (2 * yR) * affPointY (k₁ • G) = (2 * yR) * affPointY (k₂ • G) := by
          calc (2 * yR) * affPointY (k₁ • G) = 2 * affPointY (k₁ • G) * yR := by ring
            _ = Fval (affPointX (k₁ • G)) := hF₁
            _ = Fval (affPointX (k₂ • G)) := by rw [hx_eq]
            _ = 2 * affPointY (k₂ • G) * yR := hF₂.symm
            _ = (2 * yR) * affPointY (k₂ • G) := by ring
        exact mul_left_cancel₀ h2yR_ne0 hmul
      have hne1 : k₁ • G ≠ 0 := hsmul_ne0 k₁ (hS k₁ hk₁).1
      have hne2 : k₂ • G ≠ 0 := hsmul_ne0 k₂ (hS k₂ hk₂).1
      have hpt_eq : k₁ • G = k₂ • G := by
        cases h1 : k₁ • G with
        | zero => exact absurd h1 hne1
        | some x₁ y₁ hns1 =>
          cases h2 : k₂ • G with
          | zero => exact absurd h2 hne2
          | some x₂ y₂ hns2 =>
            rw [h1, h2] at hx_eq hy_eq
            simp only [affPointX_some, affPointY_some] at hx_eq hy_eq
            subst hx_eq; subst hy_eq; rfl
      have hcast_eq : (k₁ : ZMod n) = (k₂ : ZMod n) := (hsmul_eq_iff k₁ k₂).mp hpt_eq
      have hk1_lt : k₁ < n := by have := Finset.mem_Icc.mp (hS k₁ hk₁).1; omega
      have hk2_lt : k₂ < n := by have := Finset.mem_Icc.mp (hS k₂ hk₂).1; omega
      have hval := congrArg ZMod.val hcast_eq
      rwa [ZMod.val_natCast_of_lt hk1_lt, ZMod.val_natCast_of_lt hk2_lt] at hval
    -- Every `x ∈ S.image (affPointX (· • G))` is a root of the monic deg-4 polynomial `shiftQ4Poly`:
    obtain ⟨hQ_mon, hQ_deg⟩ := shiftQ4Poly_monic_and_deg4 xR a b c
    have hsub : S.image (fun k₁ => affPointX (k₁ • G)) ⊆ (shiftQ4Poly xR a b c).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k₁, hk₁, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hQ_mon.ne_zero, IsRoot]
      exact (hkey k₁ hk₁).2
    calc S.card = (S.image (fun k₁ => affPointX (k₁ • G))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (shiftQ4Poly xR a b c).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (shiftQ4Poly xR a b c).roots.card := Multiset.toFinset_card_le _
      _ ≤ (shiftQ4Poly xR a b c).natDegree := card_roots' _
      _ = 4 := hQ_deg

/-- `[ADVANCE]` **General Unconditional Weierstrass Group-Law Bridge (`weierstrassGroupToFixedGen`):**
Constructs a genuine `PrimeWeierstrassFixedGen p n` instance directly from ANY smooth short
Weierstrass elliptic curve `W : y² = x³ + a x + b` over `ZMod p` (`p ≥ 5` prime) and ANY point
`G : W.toAffine.Point` of odd prime order `n ≥ 3` satisfying the Hasse cofactor-1 inequality
`p + 1 + 2 √p < 2 n` — with `ptX k = affPointX (k • G)` and `ptY k = affPointY (k • G)`! -/
noncomputable def weierstrassGroupToFixedGen
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    PrimeWeierstrassFixedGen p n := by
  have hcof := shortWeierstrass_cofactor_one_of_hasse hp5 hn3 a b hΔ G hG_ne hnG hle hsq
  have htop : AddSubgroup.zmultiples G = ⊤ := hcof.2.1
  have hno_root : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0 := hcof.2.2
  have hord : addOrderOf G = n := addOrderOf_eq_prime_of_nsmul_eq_zero hn.out hG_ne hnG
  have hsmul_ne0 : ∀ k ∈ Finset.Icc 1 (n - 1), k • G ≠ 0 := fun k hk h0 => by
    have hk' := Finset.mem_Icc.mp hk
    have hdvd : n ∣ k := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle' := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsmul_inj : ∀ k₁ k₂ : ℕ, k₁ < n → k₂ < n → k₁ • G = k₂ • G → k₁ = k₂ := by
    intro k₁ k₂ hk1 hk2 heq
    rcases le_total k₁ k₂ with hle' | hle'
    · have hsub : (k₂ - k₁) • G = 0 := by
        have : (k₂ - k₁) • G + k₁ • G = k₂ • G := by rw [← add_nsmul, Nat.sub_add_cancel hle']
        rw [heq] at this; exact add_right_cancel (this.trans (zero_add _).symm)
      have hdvd : n ∣ k₂ - k₁ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (k₂ - k₁) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
    · have hsub : (k₁ - k₂) • G = 0 := by
        have : (k₁ - k₂) • G + k₂ • G = k₁ • G := by rw [← add_nsmul, Nat.sub_add_cancel hle']
        rw [← heq] at this; exact add_right_cancel (this.trans (zero_add _).symm)
      have hdvd : n ∣ k₁ - k₂ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (k₁ - k₂) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
  have hneg_smul : ∀ k ∈ Finset.Icc 1 (n - 1), (n - k) • G = -(k • G) := fun k hk => by
    have hk' := Finset.mem_Icc.mp hk
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul, Nat.sub_add_cancel (by omega), hnG]
  have hon : ∀ k ∈ Finset.Icc 1 (n - 1),
      (affPointY (k • G)) ^ 2 = (affPointX (k • G)) ^ 3 + a * affPointX (k • G) + b := by
    intro k hk
    have hne := hsmul_ne0 k hk
    cases hP : k • G with
    | zero => exact absurd hP hne
    | some x y hns =>
      simp only [affPointX_some, affPointY_some]
      exact (shortWeierstrass_equation_iff a b x y).mp hns.1
  have hy_ne : ∀ k ∈ Finset.Icc 1 (n - 1), affPointY (k • G) ≠ 0 := by
    intro k hk h0
    have h1 := hon k hk
    rw [h0, zero_pow two_ne_zero] at h1
    exact hno_root (affPointX (k • G)) h1.symm
  have hneg_x : ∀ k ∈ Finset.Icc 1 (n - 1), affPointX ((n - k) • G) = affPointX (k • G) := by
    intro k hk
    rw [hneg_smul k hk]
    cases hP : k • G with
    | zero => exact absurd hP (hsmul_ne0 k hk)
    | some x y hns => rw [WeierstrassCurve.Affine.Point.neg_some]; rfl
  have hneg_y : ∀ k ∈ Finset.Icc 1 (n - 1), affPointY ((n - k) • G) = -affPointY (k • G) := by
    intro k hk
    rw [hneg_smul k hk]
    cases hP : k • G with
    | zero => exact absurd hP (hsmul_ne0 k hk)
    | some x y hns =>
      rw [WeierstrassCurve.Affine.Point.neg_some, affPointY_some, affPointY_some,
        shortWeierstrass_negY]
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by
    rcases hn.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
  refine
    { hp5 := hp5
      hn3 := hn3
      a_c := a
      b_c := b
      ptX := fun k => affPointX (k • G)
      ptY := fun k => affPointY (k • G)
      on_curve := hon
      y_ne_zero := hy_ne
      neg_sym_x := hneg_x
      neg_sym_y := hneg_y
      x_inj_half := ?_
      x_surj_qr := ?_
      cubic_no_root := hno_root
      shift_fiber_le_four := shortWeierstrass_shift_fiber_le_four hp5 hn3 a b G hG_ne hnG hno_root }
  · -- `x_inj_half`:
    intro k₁ hk₁ k₂ hk₂ hx_eq
    dsimp only at hx_eq
    have h1 := Finset.mem_Icc.mp hk₁
    have h2 := Finset.mem_Icc.mp hk₂
    have hk1_full : k₁ ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
    have hk2_full : k₂ ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨h2.1, by omega⟩
    have hy_sq : (affPointY (k₁ • G)) ^ 2 = (affPointY (k₂ • G)) ^ 2 := by
      rw [hon k₁ hk1_full, hon k₂ hk2_full, hx_eq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_eq | hy_neg
    · have hpt_eq : k₁ • G = k₂ • G := by
        cases hP1 : k₁ • G with
        | zero => exact absurd hP1 (hsmul_ne0 k₁ hk1_full)
        | some x₁ y₁ hns1 =>
          cases hP2 : k₂ • G with
          | zero => exact absurd hP2 (hsmul_ne0 k₂ hk2_full)
          | some x₂ y₂ hns2 =>
            rw [hP1, hP2] at hx_eq hy_eq
            simp only [affPointX_some, affPointY_some] at hx_eq hy_eq
            subst hx_eq; subst hy_eq; rfl
      exact hsmul_inj k₁ k₂ (by omega) (by omega) hpt_eq
    · exfalso
      have hpt_eq : k₁ • G = (n - k₂) • G := by
        have hnk2_full : n - k₂ ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        cases hP1 : k₁ • G with
        | zero => exact absurd hP1 (hsmul_ne0 k₁ hk1_full)
        | some x₁ y₁ hns1 =>
          cases hP2 : (n - k₂) • G with
          | zero => exact absurd hP2 (hsmul_ne0 (n - k₂) hnk2_full)
          | some x₂ y₂ hns2 =>
            have hx2 : affPointX ((n - k₂) • G) = affPointX (k₁ • G) := by
              rw [hneg_x k₂ hk2_full, hx_eq]
            have hy2 : affPointY ((n - k₂) • G) = affPointY (k₁ • G) := by
              rw [hneg_y k₂ hk2_full, hy_neg]
            rw [hP1, hP2] at hx2 hy2
            simp only [affPointX_some, affPointY_some] at hx2 hy2
            subst hx2; subst hy2; rfl
      have heq_nat := hsmul_inj k₁ (n - k₂) (by omega) (by omega) hpt_eq
      omega
  · -- `x_surj_qr`:
    intro x hchi
    have hsq_u : IsSquare (x ^ 3 + a * x + b) :=
      (quadraticChar_one_iff_isSquare (hno_root x)).mp hchi
    rcases hsq_u with ⟨y, hy⟩
    have heq : (shortWeierstrass a b).toAffine.Equation x y :=
      (shortWeierstrass_equation_iff a b x y).mpr (by rw [sq, ← hy])
    have hns : (shortWeierstrass a b).toAffine.Nonsingular x y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq
    let P : (shortWeierstrass a b).toAffine.Point := .some x y hns
    have hmem : P ∈ AddSubgroup.zmultiples G := by rw [htop]; trivial
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨z, hz⟩
    let k : ℕ := (z : ZMod n).val
    have hk_eq : k • G = P := by
      have hmod : ((k : ℤ) - z) ≡ 0 [ZMOD (n : ℤ)] := by
        have h1 : (((k : ℤ) - z : ℤ) : ZMod n) = 0 := by
          dsimp only [k]; push_cast; simp
        rw [Int.modEq_zero_iff_dvd]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp h1
      rcases Int.modEq_zero_iff_dvd.mp hmod with ⟨t, ht⟩
      have hz_eq : (k : ℤ) = z + t * (n : ℤ) := by
        have : (n : ℤ) * t = t * (n : ℤ) := mul_comm _ _
        omega
      have h1 : k • G = (k : ℤ) • G := (natCast_zsmul G k).symm
      rw [h1, hz_eq, add_zsmul, mul_zsmul, natCast_zsmul, hnG, zsmul_zero, add_zero, hz]
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      rw [hk0, zero_nsmul] at hk_eq
      exact WeierstrassCurve.Affine.Point.some_ne_zero hns hk_eq.symm
    have hk_lt : k < n := ZMod.val_lt _
    have hk_full : k ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hx_k : affPointX (k • G) = x := by rw [hk_eq]; rfl
    by_cases hhalf : k ≤ (n - 1) / 2
    · exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, hhalf⟩, hx_k⟩
    · refine ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hneg_x k hk_full, hx_k]

end Section1WeierstrassBridge

/-! ## Section 2: Concrete Bitcoin `secp256k1` Cofactor-1 Certificate & Direct Wiring -/

section Section2ConcreteSecp256k1

private lemma secp256k1_curve_eq_short :
    Secp256k1.curve = shortWeierstrass (0 : ZMod Secp256k1.p) 7 := rfl

/-- `[ADVANCE]` **Unconditional Bitcoin `secp256k1` Exact Group Order (`cofactor = 1`) &
Cubic Non-Vanishing Certificate (Zero `sorry`, Zero `native_decide`!):**
Proves directly on Mathlib's `Secp256k1.affCurve.Point`:
1. **`Fintype.card Secp256k1.affCurve.Point = Secp256k1.n`** (exact cofactor `h = 1`),
2. **`AddSubgroup.zmultiples Secp256k1.G = ⊤`** (every `𝔽_p`-point of `secp256k1` is a multiple of `G`),
3. **`∀ x : ZMod Secp256k1.p, x ^ 3 + 7 ≠ 0`**! -/
theorem secp256k1_card_eq_n_and_cofactor_one :
    Nat.card Secp256k1.affCurve.Point = Secp256k1.n ∧
    AddSubgroup.zmultiples Secp256k1.G = ⊤ ∧
    ∀ x : ZMod Secp256k1.p, x ^ 3 + 7 ≠ 0 := by
  have hp5 : 5 ≤ Secp256k1.p := by norm_num [Secp256k1.p]
  have hn3 : 3 ≤ Secp256k1.n := by norm_num [Secp256k1.n]
  have hle : Secp256k1.p + 1 ≤ 2 * Secp256k1.n := by norm_num [Secp256k1.p, Secp256k1.n]
  have hsq : 4 * Secp256k1.p < (2 * Secp256k1.n - (Secp256k1.p + 1)) ^ 2 := by
    norm_num [Secp256k1.p, Secp256k1.n]
  have h := shortWeierstrass_cofactor_one_of_hasse hp5 hn3 (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G hle hsq
  refine ⟨?_, h.2.1, fun x => ?_⟩
  · exact (Nat.card_eq_fintype_card
      (α := (shortWeierstrass (0 : ZMod Secp256k1.p) 7).toAffine.Point)).trans h.1
  · simpa using h.2.2 x

/-- Exact cardinality of Bitcoin's `secp256k1(𝔽_p)` equals `Secp256k1.n` (for ANY `Fintype` instance). -/
theorem secp256k1_card_eq_n [Fintype Secp256k1.affCurve.Point] :
    Fintype.card Secp256k1.affCurve.Point = Secp256k1.n := by
  rw [← Nat.card_eq_fintype_card]
  exact secp256k1_card_eq_n_and_cofactor_one.1

/-- The `secp256k1` cubic `x³ + 7` has ZERO roots in `ZMod Secp256k1.p`. -/
theorem secp256k1_cubic_no_root : ∀ x : ZMod Secp256k1.p, x ^ 3 + 7 ≠ 0 :=
  secp256k1_card_eq_n_and_cofactor_one.2.2

/-- Every point on Bitcoin's `secp256k1` over `𝔽_p` is a unique `ZMod n` multiple of `Secp256k1.G`. -/
theorem secp256k1_all_points_unique_smul_G (P : Secp256k1.affCurve.Point) :
    ∃! k : ZMod Secp256k1.n, k.val • Secp256k1.G = P := by
  have hmem : P ∈ AddSubgroup.zmultiples Secp256k1.G := by
    rw [secp256k1_card_eq_n_and_cofactor_one.2.1]; trivial
  obtain ⟨k, hk⟩ := Secp256k1.smul_gen_bijective.2 ⟨P, hmem⟩
  refine ⟨k, ?_, ?_⟩
  · have hval := congrArg Subtype.val hk
    simpa [Secp256k1.zmod_smul_gen_val] using hval
  · intro k' hk'
    apply Secp256k1.smul_gen_bijective.1
    ext
    change k'.val • Secp256k1.G = k.val • Secp256k1.G
    have hval := congrArg Subtype.val hk
    rw [Secp256k1.zmod_smul_gen_val] at hval
    rw [hk', hval]

/-- `[ADVANCE]` **Concrete Bitcoin `secp256k1` `PrimeWeierstrassFixedGen` Instance:**
Eliminates the abstract record gap by instantiating `PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n`
directly from Mathlib's `Secp256k1.curve` (`y² = x³ + 7`) and Satoshi's concrete generator
`Secp256k1.G = (Gx, Gy)`! -/
noncomputable def secp256k1FixedGen : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n :=
  weierstrassGroupToFixedGen
    (by norm_num [Secp256k1.p])
    (by norm_num [Secp256k1.n])
    (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero
    Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n])
    (by norm_num [Secp256k1.p, Secp256k1.n])

@[simp] theorem secp256k1FixedGen_a_c : secp256k1FixedGen.a_c = 0 := rfl
@[simp] theorem secp256k1FixedGen_b_c : secp256k1FixedGen.b_c = 7 := rfl
@[simp] theorem secp256k1FixedGen_ptX (k : ℕ) :
    secp256k1FixedGen.ptX k = affPointX (k • Secp256k1.G) := rfl
@[simp] theorem secp256k1FixedGen_ptY (k : ℕ) :
    secp256k1FixedGen.ptY k = affPointY (k • Secp256k1.G) := rfl

theorem secp256k1FixedGen_ptX_one :
    secp256k1FixedGen.ptX 1 = (Secp256k1.Gx : ZMod Secp256k1.p) := by
  simp [Secp256k1.G]

theorem secp256k1FixedGen_ptY_one :
    secp256k1FixedGen.ptY 1 = (Secp256k1.Gy : ZMod Secp256k1.p) := by
  simp [Secp256k1.G]

/-- `[ADVANCE]` **Concrete-Generator Bitcoin `secp256k1` Weil-Transfer Floor (Zero Abstract Record!):**
Direct instantiation of `FixedGenWeilTransferFloor.secp256k1_fixed_G_weil_transfer_floor` on
`secp256k1FixedGen` (literal `k • Secp256k1.G` coordinates on `Secp256k1.curve`)! -/
theorem secp256k1_concrete_G_weil_transfer_floor
    (hWeil_cos : HasXSWeilConvolutionBound Secp256k1.p Secp256k1.n
      (secp256k1FixedGen.centeredShiftMeasure (fun _ => 1)) 96)
    (hWeil_ey : ∀ η : ZMod Secp256k1.p, η ≠ 0 →
      HasXSWeilConvolutionBound Secp256k1.p Secp256k1.n
        (curveShiftMeasure Secp256k1.p Secp256k1.n secp256k1FixedGen.ptX
          (secp256k1FixedGen.cosYSign η)) 112)
    (hWeil_rs : HasXSWeilConvolutionBound Secp256k1.p Secp256k1.n
      (curveShiftMeasure Secp256k1.p Secp256k1.n secp256k1FixedGen.ptX
        (secp256k1FixedGen.rampYEvenSign (Secp256k1.p / 16))) 22520)
    (hWeil_rm : HasXSWeilConvolutionBound Secp256k1.p Secp256k1.n
      (curveShiftMeasure Secp256k1.p Secp256k1.n secp256k1FixedGen.ptX
        (secp256k1FixedGen.rampYEvenSign (Secp256k1.p / 128))) 75150)
    (hCc : secp256k1FixedGen.HasCcCosYWeilBound 12) :
    ((∀ F : Fin (2 ^ 227) → Fin (2 ^ 28) → Bool,
        (∀ u v, secp256k1FixedGen.isValidX (boxX Secp256k1.p 227 28 u v) →
          F u v = secp256k1FixedGen.xOnlyLsb (boxX Secp256k1.p 227 28 u v)) →
        1608 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 228)) (Fin (2 ^ 27))),
        (∀ u v, secp256k1FixedGen.isValidX (boxX Secp256k1.p 228 27 u v) →
          C.eval u v = secp256k1FixedGen.xOnlyLsb (boxX Secp256k1.p 228 27 u v)) →
        116 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 228)) (Fin (2 ^ 27))),
        (∀ u v, secp256k1FixedGen.isValidX (boxX Secp256k1.p 228 27 u v) →
          C.eval u v = secp256k1FixedGen.xOnlyLsb (boxX Secp256k1.p 228 27 u v)) →
        7 ≤ s)) ∧
    ((∀ F : Fin (2 ^ 228) → Fin (2 ^ 27) → Bool,
        (∀ u v, secp256k1FixedGen.isValidX (boxX Secp256k1.p 228 27 u v) →
          F u v = secp256k1FixedGen.yEvenLsb (boxX Secp256k1.p 228 27 u v)) →
        633 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 230)) (Fin (2 ^ 25))),
        (∀ u v, secp256k1FixedGen.isValidX (boxX Secp256k1.p 230 25 u v) →
          C.eval u v = secp256k1FixedGen.yEvenLsb (boxX Secp256k1.p 230 25 u v)) →
        45 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 230)) (Fin (2 ^ 25))),
        (∀ u v, secp256k1FixedGen.isValidX (boxX Secp256k1.p 230 25 u v) →
          C.eval u v = secp256k1FixedGen.yEvenLsb (boxX Secp256k1.p 230 25 u v)) →
        6 ≤ s)) :=
  secp256k1_fixed_G_weil_transfer_floor secp256k1FixedGen
    hWeil_cos hWeil_ey hWeil_rs hWeil_rm hCc

end Section2ConcreteSecp256k1

/-! ## Section 3: Unconditional Pure-Abscissa `E1` (`3√p`) & `G4` (`12√p` / `9√p`) Discharge -/

section Section3UnconditionalPureAbscissa

/-- Helper: in `F[X]`, if `f` is squarefree and `f ∣ g * g`, then `f ∣ g`. -/
private lemma squarefree_dvd_of_dvd_mul_self {F : Type*} [Field F] {f g : F[X]}
    (hf : Squarefree f) (hdvd : f ∣ g * g) : f ∣ g := by
  classical
  by_cases hf0 : f = 0
  · subst hf0
    have h0 : g * g = 0 := zero_dvd_iff.mp hdvd
    rcases mul_eq_zero.mp h0 with rfl | rfl <;> exact dvd_refl 0
  · set d := EuclideanDomain.gcd f g
    have hd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f g
    have hd_g : d ∣ g := EuclideanDomain.gcd_dvd_right f g
    rcases hd_f with ⟨f₁, hf_eq⟩
    rcases hd_g with ⟨g₁, hg_eq⟩
    have hd0 : d ≠ 0 := fun h0 => hf0 (by rw [hf_eq, h0, zero_mul])
    have hcop_fg : IsCoprime f₁ g₁ := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
      refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
      have hmul : d * (EuclideanDomain.gcdA f g * f₁ + EuclideanDomain.gcdB f g * g₁) = d * 1 := by
        calc d * (EuclideanDomain.gcdA f g * f₁ + EuclideanDomain.gcdB f g * g₁)
            = (d * f₁) * EuclideanDomain.gcdA f g + (d * g₁) * EuclideanDomain.gcdB f g := by ring
          _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by rw [← hf_eq, ← hg_eq]
          _ = d := hbez.symm
          _ = d * 1 := (mul_one d).symm
      exact mul_left_cancel₀ hd0 hmul
    have hcop_fd : IsCoprime f₁ d := by
      set e := EuclideanDomain.gcd f₁ d
      have he_f₁ : e ∣ f₁ := EuclideanDomain.gcd_dvd_left f₁ d
      have he_d : e ∣ d := EuclideanDomain.gcd_dvd_right f₁ d
      have he2 : e * e ∣ f := by rw [hf_eq]; exact mul_dvd_mul he_d he_f₁
      have hu : IsUnit e := hf e he2
      rcases hu.exists_right_inv with ⟨einv, heinv⟩
      refine ⟨EuclideanDomain.gcdA f₁ d * einv, EuclideanDomain.gcdB f₁ d * einv, ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab f₁ d
      calc EuclideanDomain.gcdA f₁ d * einv * f₁ + EuclideanDomain.gcdB f₁ d * einv * d
          = (f₁ * EuclideanDomain.gcdA f₁ d + d * EuclideanDomain.gcdB f₁ d) * einv := by ring
        _ = e * einv := by rw [← hbez]
        _ = 1 := heinv
    have hf1_dvd : f₁ ∣ d * g₁ * g₁ := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : d * (d * g₁ * g₁) = d * (f₁ * k) := by
        calc d * (d * g₁ * g₁) = (d * g₁) * (d * g₁) := by ring
          _ = g * g := by rw [← hg_eq]
          _ = f * k := hk
          _ = d * f₁ * k := by rw [hf_eq]
          _ = d * (f₁ * k) := by ring
      exact mul_left_cancel₀ hd0 h1
    have hcop_prod : IsCoprime f₁ (d * g₁ * g₁) :=
      (hcop_fd.mul_right hcop_fg).mul_right hcop_fg
    have hf1_unit : IsUnit f₁ := isUnit_of_dvd_one (hcop_prod.dvd_of_dvd_mul_left (by
      rcases hf1_dvd with ⟨q, hq⟩
      exact ⟨q, by rw [mul_one]; exact hq⟩))
    rcases hf1_unit.exists_right_inv with ⟨u, hu⟩
    refine ⟨u * g₁, ?_⟩
    calc g = d * g₁ := hg_eq
      _ = d * (f₁ * u) * g₁ := by rw [hu, mul_one]
      _ = (d * f₁) * (u * g₁) := by ring
      _ = f * (u * g₁) := by rw [← hf_eq]

/-- `[ADVANCE]` **Universal Smooth Shifted-Cubic Non-Squareness (ALL Short Weierstrass Curves):**
For EVERY prime `p ≥ 5`, EVERY smooth depressed cubic `H(X) = X³ + a X + b` (`4 a³ + 27 b² ≠ 0`,
covering BOTH `secp256k1` `a = 0` AND NIST `P-521` `a = -3`!), and EVERY `c ≠ 0`,
`H(X) * H(X + C c)` is monic of exact degree `6` and **NOT a square** in `(ZMod p)[X]`! -/
theorem smooth_shifted_cubic_prod_not_isSquare {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b c : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hc : c ≠ 0) :
    let H₁ : (ZMod p)[X] := X ^ 3 + C a * X + C b
    let H₂ : (ZMod p)[X] := (X + C c) ^ 3 + C a * (X + C c) + C b
    (H₁ * H₂).Monic ∧ (H₁ * H₂).natDegree = 6 ∧ ¬ IsSquare (H₁ * H₂) := by
  intro H₁ H₂
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨hH₁_mon, hH₁_deg, _⟩ := cubic_monic_deg3_not_isSquare a b
  have hH₂_exp : H₂ = X ^ 3 + C (3 * c) * X ^ 2 + C (3 * c ^ 2 + a) * X + C (c ^ 3 + a * c + b) := by
    dsimp only [H₂]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hH₂_low : (C (3 * c) * X ^ 2 + C (3 * c ^ 2 + a) * X + C (c ^ 3 + a * c + b) : (ZMod p)[X]).degree <
      ((X ^ 3 : (ZMod p)[X])).degree := by
    rw [degree_X_pow]
    have hdeg_C_mul : ∀ (k : ZMod p) (P : (ZMod p)[X]), (C k * P).degree ≤ P.degree := fun k P => by
      calc (C k * P).degree ≤ (C k).degree + P.degree := degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + P.degree := add_le_add degree_C_le le_rfl
        _ = P.degree := zero_add _
    have h2 : (C (3 * c) * X ^ 2 : (ZMod p)[X]).degree < (3 : ℕ) :=
      (hdeg_C_mul _ _).trans_lt (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide))
    have h1 : (C (3 * c ^ 2 + a) * X : (ZMod p)[X]).degree < (3 : ℕ) :=
      (hdeg_C_mul _ _).trans_lt (by rw [degree_X]; exact WithBot.coe_lt_coe.mpr (by decide))
    have h0 : (C (c ^ 3 + a * c + b) : (ZMod p)[X]).degree < (3 : ℕ) :=
      degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
    exact (degree_add_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt h2 h1)) h0)
  have hH₂_rew : H₂ = X ^ 3 + (C (3 * c) * X ^ 2 + C (3 * c ^ 2 + a) * X + C (c ^ 3 + a * c + b)) := by
    rw [hH₂_exp]; ring
  have hH₂_mon : H₂.Monic := by
    rw [hH₂_rew]; exact (monic_X_pow 3).add_of_left hH₂_low
  have hH₂_deg : H₂.natDegree = 3 := by
    rw [hH₂_rew]
    exact natDegree_eq_of_degree_eq_some
      (by rw [degree_add_eq_left_of_degree_lt hH₂_low, degree_X_pow])
  refine ⟨hH₁_mon.mul hH₂_mon, ?_, ?_⟩
  · rw [natDegree_mul hH₁_mon.ne_zero hH₂_mon.ne_zero, hH₁_deg, hH₂_deg]
  · -- Prove `H₁` is separable (hence squarefree) via the explicit depressed-cubic Bézout identity!
    have hderiv : derivative H₁ = 3 * X ^ 2 + C a := by
      dsimp only [H₁]
      simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X, mul_one, add_zero, Nat.cast_ofNat, map_ofNat]
    have hbezout :
        (-(C (18 * a) * X - C (27 * b))) * H₁ +
        (C (6 * a) * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)) * derivative H₁ =
        C (4 * a ^ 3 + 27 * b ^ 2) := by
      rw [hderiv]
      dsimp only [H₁]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    have hsep : H₁.Separable := by
      rw [Polynomial.Separable]
      let invD : ZMod p := (4 * a ^ 3 + 27 * b ^ 2)⁻¹
      refine ⟨C invD * (-(C (18 * a) * X - C (27 * b))),
        C invD * (C (6 * a) * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)), ?_⟩
      calc C invD * (-(C (18 * a) * X - C (27 * b))) * H₁ +
            C invD * (C (6 * a) * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)) * derivative H₁
          = C invD * ((-(C (18 * a) * X - C (27 * b))) * H₁ +
              (C (6 * a) * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)) * derivative H₁) := by ring
        _ = C invD * C (4 * a ^ 3 + 27 * b ^ 2) := by rw [hbezout]
        _ = C (invD * (4 * a ^ 3 + 27 * b ^ 2)) := (map_mul C _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ hdisc, map_one]
    have hsqf : Squarefree H₁ := hsep.squarefree
    -- If `H₁ * H₂ = g * g`, then `H₁ ∣ g` by squarefreeness, forcing `H₂ = H₁`, contradicting `coeff 2`!
    rintro ⟨g, hg⟩
    have hH₁_dvd_g : H₁ ∣ g := squarefree_dvd_of_dvd_mul_self hsqf ⟨H₂, hg.symm⟩
    rcases hH₁_dvd_g with ⟨q, rfl⟩
    have hH₂_eq : H₂ = H₁ * q ^ 2 := by
      have h1 : H₁ * H₂ = H₁ * (H₁ * q ^ 2) := by linear_combination hg
      exact mul_left_cancel₀ hH₁_mon.ne_zero h1
    have hq_ne : q ≠ 0 := fun h0 => hH₂_mon.ne_zero (by rw [hH₂_eq, h0, zero_pow two_ne_zero, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hd := congrArg natDegree hH₂_eq
      rw [hH₂_deg, natDegree_mul hH₁_mon.ne_zero (pow_ne_zero 2 hq_ne), hH₁_deg, natDegree_pow] at hd
      omega
    have hq_lc : q.leadingCoeff ^ 2 = 1 := by
      have hlc := congrArg leadingCoeff hH₂_eq
      rw [hH₂_mon.leadingCoeff, leadingCoeff_mul, hH₁_mon.leadingCoeff, one_mul, leadingCoeff_pow] at hlc
      exact hlc.symm
    have hq2_one : q ^ 2 = 1 := by
      have hq_C : q = C q.leadingCoeff := by
        rw [leadingCoeff, hq_deg]
        exact eq_C_of_natDegree_eq_zero hq_deg
      rw [hq_C, ← map_pow, hq_lc, map_one]
    have heq_H : H₂ = H₁ := by rw [hH₂_eq, hq2_one, mul_one]
    have hc2 := congrArg (fun P : (ZMod p)[X] => P.coeff 2) heq_H
    have hc2_H₁ : H₁.coeff 2 = 0 := by
      dsimp only [H₁]
      simp [coeff_X_pow]
    have hc2_H₂ : H₂.coeff 2 = 3 * c := by
      rw [hH₂_exp, coeff_add, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow,
        coeff_C_mul_X, coeff_C]
      simp
    rw [hc2_H₂, hc2_H₁] at hc2
    exact mul_ne_zero h3_ne hc hc2

/-- Exact 2-to-1 abscissa summation identity on any `E : PrimeWeierstrassFixedGen p n`:
`∑ k ∈ Icc 1 (n - 1), F (E.ptX k) = ∑ x : ZMod p, (1 + χ(x³ + a x + b)) * F x`. -/
theorem sum_Icc_ptX_eq_sum_one_add_quadraticChar
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (E : PrimeWeierstrassFixedGen p n)
    (F : ZMod p → ℂ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), F (E.ptX k) =
      ∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℂ)) * F x := by
  classical
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  have hsplit : Finset.Icc 1 (n - 1) =
      Finset.Icc 1 ((n - 1) / 2) ∪ Finset.Icc ((n - 1) / 2 + 1) (n - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 ((n - 1) / 2)) (Finset.Icc ((n - 1) / 2 + 1) (n - 1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2; omega
  have hhi_eq : ∑ k ∈ Finset.Icc ((n - 1) / 2 + 1) (n - 1), F (E.ptX k) =
      ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), F (E.ptX k) := by
    refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
    · intro k hk
      have hk_full : k ∈ Finset.Icc 1 (n - 1) := by
        simp only [Finset.mem_Icc] at hk ⊢; omega
      rw [E.neg_sym_x k hk_full]
  have hhalf_img : (Finset.Icc 1 ((n - 1) / 2)).image E.ptX =
      Finset.univ.filter E.isValidX := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (E.isValidX_iff_exists_kHalf x).symm
  have hsum_half : ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), F (E.ptX k) =
      ∑ x ∈ Finset.univ.filter E.isValidX, F x := by
    rw [← hhalf_img, Finset.sum_image (fun a ha b hb h => E.x_inj_half ha hb h)]
  rw [hsplit, Finset.sum_union hdisj, hhi_eq, hsum_half, ← two_mul, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases quadraticChar_dichotomy (E.cubic_no_root x) with h1 | hm1
  · have hv : E.isValidX x := h1
    simp only [hv, ↓reduceIte, h1, Int.cast_one]
    ring
  · have hnv : ¬ E.isValidX x := fun hv => by
      have : (1 : ℤ) = -1 := hv.symm.trans hm1; omega
    simp only [hnv, ↓reduceIte, hm1, Int.cast_neg, Int.cast_one, add_neg_cancel, zero_mul]

/-- `[ADVANCE]` **Unconditional Discharge of `HasLangSheafEllipticBound` (`E1`) at `α = 0, η = 0, ξ ≠ 0`:**
For EVERY `E : PrimeWeierstrassFixedGen p n` and EVERY `ξ ≠ 0`,
`‖∑ k ∈ Icc 1 (n - 1), e_p(ξ * E.ptX k)‖ ≤ 3 * Real.sqrt p` — matching `E1`'s exact `3 √p` constant! -/
theorem langSheafElliptic_alpha0_eta0_unconditional
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (E : PrimeWeierstrassFixedGen p n)
    {ξ : ZMod p} (hξ : ξ ≠ 0) :
    ‖∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (ξ * E.ptX k) : ℂ)‖ ≤
      3 * Real.sqrt (p : ℝ) := by
  rw [sum_Icc_ptX_eq_sum_one_add_quadraticChar E (fun x => (ZMod.stdAddChar (ξ * x) : ℂ))]
  have hsplit : ∑ x : ZMod p,
        (1 + (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℂ)) *
          (ZMod.stdAddChar (ξ * x) : ℂ) =
      (∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ)) +
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℂ) *
        (ZMod.stdAddChar (ξ * x) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit, sum_stdAddChar_mul ξ, ite_eq_right (fun h => absurd h hξ), zero_add]
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := cubic_monic_deg3_not_isSquare E.a_c E.b_c
  have hweil := norm_sum_quadraticChar_eval_mul_stdAddChar_le (p := p)
    (by have := E.hp5; omega) hf_mon hf_nsq ξ
  simp only [hξ, ↓reduceIte, hf_deg] at hweil
  have heval : ∀ x : ZMod p,
      (X ^ 3 + C E.a_c * X + C E.b_c : (ZMod p)[X]).eval x = x ^ 3 + E.a_c * x + E.b_c := fun x => by
    simp
  simp_rw [heval] at hweil
  simpa using hweil

/-- Exact 2-shift abscissa decomposition on any `E : PrimeWeierstrassFixedGen p n`:
`∑ k₁, ∑ k₂, 1[ptX k₂ = ptX k₁ + c] * F (ptX k₁) = ∑ x, (1 + χ(H(x))) (1 + χ(H(x + c))) F x`. -/
theorem sum_2shift_ptX_eq_sum_prod_quadraticChar
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (E : PrimeWeierstrassFixedGen p n)
    (c : ZMod p) (F : ZMod p → ℂ) :
    (∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then F (E.ptX k₁) else 0) =
      ∑ x : ZMod p,
        (1 + (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℂ)) *
        (1 + (quadraticChar (ZMod p) ((x + c) ^ 3 + E.a_c * (x + c) + E.b_c) : ℂ)) * F x := by
  have hinner : ∀ x : ZMod p,
      (∑ k₂ ∈ Finset.Icc 1 (n - 1), if E.ptX k₂ = x + c then F x else 0) =
        (1 + (quadraticChar (ZMod p) ((x + c) ^ 3 + E.a_c * (x + c) + E.b_c) : ℂ)) * F x := by
    intro x
    have h := sum_Icc_ptX_eq_sum_one_add_quadraticChar E (fun y => if y = x + c then F x else 0)
    rw [h, Finset.sum_eq_single (x + c)]
    · simp
    · intro y _ hy; simp [hy]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  calc (∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if E.ptX k₂ = E.ptX k₁ + c then F (E.ptX k₁) else 0)
      = ∑ k₁ ∈ Finset.Icc 1 (n - 1),
          (1 + (quadraticChar (ZMod p) ((E.ptX k₁ + c) ^ 3 + E.a_c * (E.ptX k₁ + c) + E.b_c) : ℂ)) *
            F (E.ptX k₁) :=
        Finset.sum_congr rfl fun k₁ _ => hinner (E.ptX k₁)
    _ = ∑ x : ZMod p,
          (1 + (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℂ)) *
          ((1 + (quadraticChar (ZMod p) ((x + c) ^ 3 + E.a_c * (x + c) + E.b_c) : ℂ)) * F x) :=
        sum_Icc_ptX_eq_sum_one_add_quadraticChar E
          (fun x => (1 + (quadraticChar (ZMod p) ((x + c) ^ 3 + E.a_c * (x + c) + E.b_c) : ℂ)) * F x)
    _ = ∑ x : ZMod p,
          (1 + (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℂ)) *
          (1 + (quadraticChar (ZMod p) ((x + c) ^ 3 + E.a_c * (x + c) + E.b_c) : ℂ)) * F x :=
        Finset.sum_congr rfl fun x _ => by ring

/-- `[ADVANCE]` **Unconditional Discharge of `HasLangSheafGenus4Bound` (`G4`) at
`α = 0, β = 0, η₁ = 0, η₂ = 0, ξ ≠ 0` (Exact `12 √p` Constant!):**
For EVERY smooth `E : PrimeWeierstrassFixedGen p n` (`4 a³ + 27 b² ≠ 0`), EVERY `c ≠ 0`, and
EVERY `ξ ≠ 0`, the pure-abscissa 2-shift character sum satisfies `≤ 12 * Real.sqrt p` —
discharging the exact `ξ ≠ 0` constant of `Track6.HasLangSheafGenus4Bound` unconditionally! -/
theorem langSheafGenus4_alpha0_beta0_eta0_unconditional
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (E : PrimeWeierstrassFixedGen p n)
    (hdisc : 4 * E.a_c ^ 3 + 27 * E.b_c ^ 2 ≠ 0)
    {c ξ : ZMod p} (hc : c ≠ 0) (hξ : ξ ≠ 0) :
    ‖∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) else 0‖ ≤
      12 * Real.sqrt (p : ℝ) := by
  have hp3 : 3 ≤ p := by have := E.hp5; omega
  rw [sum_2shift_ptX_eq_sum_prod_quadraticChar E c (fun x => (ZMod.stdAddChar (ξ * x) : ℂ))]
  let h₁ : ZMod p → ZMod p := fun x => x ^ 3 + E.a_c * x + E.b_c
  let h₂ : ZMod p → ZMod p := fun x => (x + c) ^ 3 + E.a_c * (x + c) + E.b_c
  have hexp :
      ∑ x : ZMod p,
          (1 + (quadraticChar (ZMod p) (h₁ x) : ℂ)) *
          (1 + (quadraticChar (ZMod p) (h₂ x) : ℂ)) * (ZMod.stdAddChar (ξ * x) : ℂ) =
        (∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ)) +
        (∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) +
        (∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) +
        (∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul (quadraticChar (ZMod p)), Int.cast_mul]; ring
  change ‖∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (h₁ x) : ℂ)) *
      (1 + (quadraticChar (ZMod p) (h₂ x) : ℂ)) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤ _
  rw [hexp, sum_stdAddChar_mul ξ, ite_eq_right (fun h => absurd h hξ), zero_add]
  -- Term 1: `≤ 3 √p`
  obtain ⟨h1_mon, h1_deg, h1_nsq⟩ := cubic_monic_deg3_not_isSquare E.a_c E.b_c
  have hT1 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤
      3 * Real.sqrt (p : ℝ) := by
    have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (p := p) hp3 h1_mon h1_nsq ξ
    simp only [hξ, ↓reduceIte, h1_deg] at hw
    have hev : ∀ x : ZMod p, (X ^ 3 + C E.a_c * X + C E.b_c : (ZMod p)[X]).eval x = h₁ x := fun x => by
      dsimp only [h₁]; simp
    simp_rw [hev] at hw
    simpa using hw
  -- Term 2: shift `u = x + c`, factor out unit-norm `e_p(-ξ c)`, get `≤ 3 √p`!
  have hT2 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤
      3 * Real.sqrt (p : ℝ) := by
    have hshift :
        (∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) =
        (ZMod.stdAddChar (-(ξ * c)) : ℂ) *
          ∑ u : ZMod p, (quadraticChar (ZMod p) (h₁ u) : ℂ) * (ZMod.stdAddChar (ξ * u) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.addRight c) (fun _ => by simp) fun x _ => ?_
      simp only [Equiv.coe_addRight, h₁, h₂]
      rw [show (ZMod.stdAddChar (-(ξ * c)) : ℂ) *
            ((quadraticChar (ZMod p) ((x + c) ^ 3 + E.a_c * (x + c) + E.b_c) : ℂ) *
              (ZMod.stdAddChar (ξ * (x + c)) : ℂ)) =
            (quadraticChar (ZMod p) ((x + c) ^ 3 + E.a_c * (x + c) + E.b_c) : ℂ) *
            ((ZMod.stdAddChar (-(ξ * c)) : ℂ) * (ZMod.stdAddChar (ξ * (x + c)) : ℂ)) by ring]
      rw [← AddChar.map_add_eq_mul]
      congr 2; ring
    rw [hshift, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
    exact hT1
  -- Term 3: `H₁ * H₂` is monic of degree `6` and non-square, so `≤ 6 √p`!
  obtain ⟨hP_mon, hP_deg, hP_nsq⟩ := smooth_shifted_cubic_prod_not_isSquare E.hp5 hdisc hc
  have hT3 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤
      6 * Real.sqrt (p : ℝ) := by
    have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (p := p) hp3 hP_mon hP_nsq ξ
    simp only [hξ, ↓reduceIte, hP_deg] at hw
    have hev : ∀ x : ZMod p,
        ((X ^ 3 + C E.a_c * X + C E.b_c) *
          ((X + C c) ^ 3 + C E.a_c * (X + C c) + C E.b_c) : (ZMod p)[X]).eval x =
        h₁ x * h₂ x := fun x => by
      dsimp only [h₁, h₂]; simp
    simp_rw [hev] at hw
    simpa using hw
  calc ‖(∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) +
          (∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) +
          (∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ))‖
      ≤ ‖(∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) +
          (∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ))‖ +
        ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ +
        ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ +
        ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 3 * Real.sqrt (p : ℝ) + 3 * Real.sqrt (p : ℝ) + 6 * Real.sqrt (p : ℝ) :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ = 12 * Real.sqrt (p : ℝ) := by ring

/-- `[ADVANCE]` **Unconditional 2-Shift Curve Point-Count Bound (`|N_c - p| ≤ 9 √p`):**
For EVERY smooth `E : PrimeWeierstrassFixedGen p n` (`4 a³ + 27 b² ≠ 0`) and EVERY `c ≠ 0`,
the number of affine 2-shift pairs `(k₁, k₂) ∈ [1, n - 1]²` with `E.ptX k₂ = E.ptX k₁ + c`
satisfies `|N_c - p| ≤ 9 * Real.sqrt p`! -/
theorem langSheafGenus4_pointCount_unconditional
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (E : PrimeWeierstrassFixedGen p n)
    (hdisc : 4 * E.a_c ^ 3 + 27 * E.b_c ^ 2 ≠ 0) {c : ZMod p} (hc : c ≠ 0) :
    |(∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then (1 : ℝ) else 0) - (p : ℝ)| ≤
      9 * Real.sqrt (p : ℝ) := by
  have hp3 : 3 ≤ p := by have := E.hp5; omega
  have hC := sum_2shift_ptX_eq_sum_prod_quadraticChar E c (fun _ => (1 : ℂ))
  let h₁ : ZMod p → ZMod p := fun x => x ^ 3 + E.a_c * x + E.b_c
  let h₂ : ZMod p → ZMod p := fun x => (x + c) ^ 3 + E.a_c * (x + c) + E.b_c
  have hcast_lhs : ((∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then (1 : ℝ) else 0 : ℝ) : ℂ) =
      ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then (1 : ℂ) else 0 := by
    push_cast
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    split_ifs <;> simp
  have hexp :
      ∑ x : ZMod p,
          (1 + (quadraticChar (ZMod p) (h₁ x) : ℂ)) *
          (1 + (quadraticChar (ZMod p) (h₂ x) : ℂ)) * 1 =
        (p : ℂ) +
        (∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ)) +
        (∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ)) +
        (∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ)) := by
    have hp_sum : (∑ _x : ZMod p, (1 : ℂ)) = (p : ℂ) := by simp [ZMod.card]
    rw [← hp_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Int.cast_mul]; ring
  have hdiff_C : (((∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then (1 : ℝ) else 0) - (p : ℝ) : ℝ) : ℂ) =
      (∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ)) +
      (∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ)) +
      (∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, hcast_lhs, hC]
    change (∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (h₁ x) : ℂ)) *
        (1 + (quadraticChar (ZMod p) (h₂ x) : ℂ)) * 1) - (p : ℂ) = _
    rw [hexp]; ring
  have hnorm_eq :
      |(∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if E.ptX k₂ = E.ptX k₁ + c then (1 : ℝ) else 0) - (p : ℝ)| =
      ‖(∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ)) +
        (∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ)) +
        (∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ))‖ := by
    rw [← hdiff_C, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  obtain ⟨h1_mon, h1_deg, h1_nsq⟩ := cubic_monic_deg3_not_isSquare E.a_c E.b_c
  have hT1 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ)‖ ≤ 2 * Real.sqrt (p : ℝ) := by
    have hw := norm_sum_quadraticChar_eval_le (p := p) hp3 h1_mon h1_nsq
    rw [h1_deg] at hw
    have hev : ∀ x : ZMod p, (X ^ 3 + C E.a_c * X + C E.b_c : (ZMod p)[X]).eval x = h₁ x := fun x => by
      dsimp only [h₁]; simp
    simp_rw [hev] at hw
    simpa using hw
  have hT2 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ)‖ ≤ 2 * Real.sqrt (p : ℝ) := by
    have hshift : (∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ)) =
        ∑ u : ZMod p, (quadraticChar (ZMod p) (h₁ u) : ℂ) :=
      Finset.sum_equiv (Equiv.addRight c) (fun _ => by simp) fun _ _ => rfl
    rw [hshift]; exact hT1
  obtain ⟨hP_mon, hP_deg, hP_nsq⟩ := smooth_shifted_cubic_prod_not_isSquare E.hp5 hdisc hc
  have hT3 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ)‖ ≤ 5 * Real.sqrt (p : ℝ) := by
    have hw := norm_sum_quadraticChar_eval_le (p := p) hp3 hP_mon hP_nsq
    rw [hP_deg] at hw
    have hev : ∀ x : ZMod p,
        ((X ^ 3 + C E.a_c * X + C E.b_c) *
          ((X + C c) ^ 3 + C E.a_c * (X + C c) + C E.b_c) : (ZMod p)[X]).eval x =
        h₁ x * h₂ x := fun x => by
      dsimp only [h₁, h₂]; simp
    simp_rw [hev] at hw
    simpa using hw
  calc ‖(∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ)) +
          (∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ)) +
          (∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ))‖
      ≤ ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x) : ℂ)‖ +
        ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₂ x) : ℂ)‖ +
        ‖∑ x : ZMod p, (quadraticChar (ZMod p) (h₁ x * h₂ x) : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * Real.sqrt (p : ℝ) + 2 * Real.sqrt (p : ℝ) + 5 * Real.sqrt (p : ℝ) :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ = 9 * Real.sqrt (p : ℝ) := by ring

/-- Concrete Bitcoin `secp256k1` specialization of ALL unconditional pure-abscissa `E1` (`3√p`),
`G4` (`12√p`), and 2-shift point-count (`9√p`) theorems on literal `k • Secp256k1.G`! -/
theorem secp256k1_concrete_pure_abscissa_E1_G4_unconditional :
    (∀ ξ : ZMod Secp256k1.p, ξ ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
          (ZMod.stdAddChar (ξ * affPointX (k • Secp256k1.G)) : ℂ)‖ ≤
        3 * Real.sqrt (Secp256k1.p : ℝ)) ∧
    (∀ c ξ : ZMod Secp256k1.p, c ≠ 0 → ξ ≠ 0 →
      ‖∑ k₁ ∈ Finset.Icc 1 (Secp256k1.n - 1), ∑ k₂ ∈ Finset.Icc 1 (Secp256k1.n - 1),
          if affPointX (k₂ • Secp256k1.G) = affPointX (k₁ • Secp256k1.G) + c then
            (ZMod.stdAddChar (ξ * affPointX (k₁ • Secp256k1.G)) : ℂ)
          else 0‖ ≤
        12 * Real.sqrt (Secp256k1.p : ℝ)) ∧
    (∀ c : ZMod Secp256k1.p, c ≠ 0 →
      |(∑ k₁ ∈ Finset.Icc 1 (Secp256k1.n - 1), ∑ k₂ ∈ Finset.Icc 1 (Secp256k1.n - 1),
          if affPointX (k₂ • Secp256k1.G) = affPointX (k₁ • Secp256k1.G) + c then (1 : ℝ) else 0) -
        (Secp256k1.p : ℝ)| ≤
        9 * Real.sqrt (Secp256k1.p : ℝ)) := by
  have hdisc : 4 * secp256k1FixedGen.a_c ^ 3 + 27 * secp256k1FixedGen.b_c ^ 2 ≠ 0 := by
    rw [secp256k1FixedGen_a_c, secp256k1FixedGen_b_c]
    intro h0
    have h1 : (1323 : ZMod Secp256k1.p) = 0 := by linear_combination h0
    have hdvd : Secp256k1.p ∣ 1323 := (ZMod.natCast_eq_zero_iff 1323 Secp256k1.p).mp h1
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hgt : 1323 < Secp256k1.p := by norm_num [Secp256k1.p]
    omega
  refine ⟨fun ξ hξ => ?_, fun c ξ hc hξ => ?_, fun c hc => ?_⟩
  · exact langSheafElliptic_alpha0_eta0_unconditional secp256k1FixedGen hξ
  · exact langSheafGenus4_alpha0_beta0_eta0_unconditional secp256k1FixedGen hdisc hc hξ
  · exact langSheafGenus4_pointCount_unconditional secp256k1FixedGen hdisc hc

end Section3UnconditionalPureAbscissa

/-! ## Section 4: Bombieri (1973) Auxiliary-Function Engine, Concrete Genus-1 Elliptic
    Coordinate Ring, & Exact Lang–Frobenius–Trace Sequence Over `𝔽_{p^m}` -/

section Section4ABombieri1973Engine

open scoped Classical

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
  rw [sub_eq_add_neg]
  exact (B.degInf_add_le a (-b)).trans (by rw [B.degInf_neg])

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
    rw [pow_succ, B.degInf_mul, degInf_pow_nat B ha m, ha]
    norm_cast; ring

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

/-- Pole-bounded `F`-subspace `L(m) = {a ∈ R | degInf a ≤ m}`. -/
def space (B : BombieriCurveRing F R) (m : ℕ) : Submodule F R where
  carrier := {a : R | B.degInf a ≤ (m : ℕ)}
  add_mem' ha hb := (B.degInf_add_le _ _).trans (max_le ha hb)
  zero_mem' := by simp [B.degInf_zero]
  smul_mem' c _ ha := (B.degInf_smul_le c _).trans ha

/-- Natural-number degree `natDegInf a` (`0` if `a = 0`). -/
noncomputable def natDegInf (B : BombieriCurveRing F R) (a : R) : ℕ :=
  (B.degInf a).unbotD 0

lemma degInf_eq_natDegInf (B : BombieriCurveRing F R) {a : R} (ha : a ≠ 0) :
    B.degInf a = (B.natDegInf a : ℕ) := by
  unfold natDegInf
  cases h : B.degInf a with
  | bot => exact absurd ((B.degInf_eq_bot_iff a).mp h) ha
  | coe n => rfl

/-- Ultrametric sum with a unique strictly maximal nonzero term is nonzero. -/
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

/-- Weierstrass non-gap set `S_m = {d ≤ m | ∃ a ∈ R, degInf a = d}`. -/
noncomputable def nonGaps (B : BombieriCurveRing F R) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (m + 1)).filter fun d => ∃ a : R, B.degInf a = (d : ℕ)

/-- `[ADVANCE]` **Weierstrass Non-Gap Basis & Automatic Pole-Space Dimension Bound:**
For EVERY `m : ℕ`, `B.space m` is finite-dimensional over `F`, has an explicit basis indexed by
`B.nonGaps m` whose elements have **pairwise distinct** `degInf` equal to `(d : ℕ)` (`d ≤ m`),
and satisfies **`Module.finrank F (B.space m) = (B.nonGaps m).card ≤ m + 1`**! -/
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
        by_contra hne
        exact hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hc0, zero_smul]
    have hd₀_ne : c d₀ • (u d₀ : R) ≠ 0 := by
      intro h0
      have hd := B.degInf_smul (Finset.mem_filter.mp hd₀_T).2 (u d₀ : R)
      rw [h0, B.degInf_zero, hu_deg d₀] at hd
      exact WithBot.bot_ne_coe hd
    have hne0 := B.sum_ne_zero_of_unique_max_degInf T (fun d => c d • (u d : R)) hd₀_T hd₀_ne
      (fun d hd hne => by
        rw [B.degInf_smul (Finset.mem_filter.mp hd).2, B.degInf_smul (Finset.mem_filter.mp hd₀_T).2,
          hu_deg d, hu_deg d₀]
        have hle := hd₀_max d hd
        have hval_ne : (d : ℕ) ≠ (d₀ : ℕ) := fun e => hne (Subtype.ext e)
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne))
    exact hne0 hsum0
  have hspan : Submodule.span F (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    -- Strong induction on `n : ℕ` for every `x ∈ B.space m` with `B.degInf x ≤ n`:
    have hind : ∀ n : ℕ, ∀ x : B.space m, B.degInf (x : R) ≤ (n : ℕ) →
        x ∈ Submodule.span F (Set.range u) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hx
        by_cases hx0 : (x : R) = 0
        · have hx_eq : x = 0 := Subtype.ext hx0
          rw [hx_eq]; exact Submodule.zero_mem _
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
    intro x _
    exact hind m x x.2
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
  have hle : (B.nonGaps m).card ≤ m + 1 := by
    calc (B.nonGaps m).card ≤ (Finset.range (m + 1)).card := Finset.card_filter_le _ _
      _ = m + 1 := Finset.card_range (m + 1)
  exact ⟨hfin, hrank, hrank ▸ hle⟩

/-- `[ADVANCE]` **Bombieri's 4-Line Ultrametric Frobenius Linear Independence Over `R^Q`:**
If `u : ι → R` have pairwise distinct degrees `d i < Q`, then `∑ i, u i * (g i) ^ Q = 0`
implies `∀ i, g i = 0`! (Zero Hasse derivatives, works in EVERY integral domain with `degInf`!) -/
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
    rw [B.degInf_mul, hu i, B.degInf_pow_nat (B.degInf_eq_natDegInf hgi) Q]
    norm_cast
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
  have hne0 := B.sum_ne_zero_of_unique_max_degInf T (fun i => u i * (g i) ^ Q) hi₀_T hti₀_ne
    (fun i hi hne => by
      rw [hterm_deg i hi, hterm_deg i₀ hi₀_T]
      have hle := hi₀_max i hi
      have hval_ne : wdeg i ≠ wdeg i₀ := fun e => hne (hwdeg_inj hi hi₀_T e)
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne))
  exact hne0 hsumT

/-- `[ADVANCE]` **Bombieri's (1973) Elementary Stepanov Upper Bound for Arbitrary Genus `g` (100% Unconditional!):**
Over ANY finite field `F` of prime characteristic `p` with `|F| = Q^2` (`Q = p ^ k`, `k ≥ 1`),
for ANY `BombieriCurveRing F R` of genus `g` (`Q > g^2 + 3g + 1`, Riemann–Roch lower bounds
`finrank L(Q - 1) ≥ Q - g` and `finrank L(Q + 2g) ≥ Q + g + 1`) and ANY finite set `S` of
`F`-rational evaluations `R →ₐ[F] F` satisfying Bezout zero-counting:
1. There exists a **nonzero** auxiliary function `W ∈ L(Q^2 + (2g + 1) Q - 1)` vanishing at EVERY `P ∈ S`;
2. **`S.card ≤ Q ^ 2 + (2 * g + 1) * Q - 1`**! -/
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
  -- Linear map `Φ : (nonGaps D × nonGaps L → F) →ₗ[F] B.space M` sending `a ↦ ∑ a_{ij} u_i^Q v_j`:
  have hmemM : ∀ (i : B.nonGaps D) (j : B.nonGaps L),
      (u i : R) ^ Q * (v j : R) ∈ B.space M := fun i j => by
    change B.degInf ((u i : R) ^ Q * (v j : R)) ≤ (M : ℕ)
    rw [B.degInf_mul, B.degInf_pow_nat (hu_deg i) Q, hv_deg j]
    have hi_le : (i : ℕ) ≤ D := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega
    have hj_le : (j : ℕ) ≤ L := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp j.2).1; omega
    norm_cast
    calc Q * (i : ℕ) + (j : ℕ) ≤ Q * D + L := Nat.add_le_add (Nat.mul_le_mul_left Q hi_le) hj_le
      _ = M := rfl
  let Φ : (B.nonGaps D × B.nonGaps L → F) →ₗ[F] B.space M :=
    { toFun := fun a =>
        ∑ ij : B.nonGaps D × B.nonGaps L,
          a ij • ⟨(u ij.1 : R) ^ Q * (v ij.2 : R), hmemM ij.1 ij.2⟩
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  -- Dimension inequality: `finrank (dom Φ) > finrank (B.space M)`!
  have hrank_lt : Module.finrank F (B.space M) <
      Module.finrank F (B.nonGaps D × B.nonGaps L → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe, Module.finrank_self, smul_eq_mul, mul_one]
    have hD_ge : Q - g ≤ (B.nonGaps D).card := hfinD.2.1 ▸ hRR1
    have hL_ge : Q + g + 1 ≤ (B.nonGaps L).card := hfinL.2.1 ▸ hRR2
    have hM_le : Module.finrank F (B.space M) ≤ Q ^ 2 + 2 * g + 1 := hM_eq ▸ hfinM.2.2
    have hprod_gt : Q ^ 2 + 2 * g + 1 < (Q - g) * (Q + g + 1) := by
      have hg_le : g ≤ Q := by nlinarith
      zify [hg_le]
      nlinarith
    have hmono : (Q - g) * (Q + g + 1) ≤ (B.nonGaps D).card * (B.nonGaps L).card :=
      Nat.mul_le_mul hD_ge hL_ge
    omega
  -- Therefore `ker Φ ≠ ⊥`, yielding a nonzero coefficient matrix `a` with `∑ a_{ij} u_i^Q v_j = 0`!
  have hker_nontriv : ∃ a : B.nonGaps D × B.nonGaps L → F, a ≠ 0 ∧ Φ a = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective Φ := (LinearMap.ker_eq_bot).mp (by
      rw [Submodule.eq_bot_iff]
      intro a ha
      by_contra ha0
      exact h a ha0 ha)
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
  -- Construct Bombieri's auxiliary function `W := ∑ i, u_i * (∑ j, a_{ij} • v_j)^Q`!
  let gfn : B.nonGaps D → R := fun i => ∑ j : B.nonGaps L, (a (i, j)) • (v j : R)
  let W : R := ∑ i : B.nonGaps D, (u i : R) * (gfn i) ^ Q
  -- 1. `W ≠ 0` by Bombieri's 4-line ultrametric Frobenius linear independence!
  have hW_ne0 : W ≠ 0 := by
    intro hW0
    have hg0 : ∀ i : B.nonGaps D, gfn i = 0 :=
      B.bombieri_frob_linIndep (fun i => (u i : R)) (fun i => (i : ℕ)) hu_deg
        (fun i₁ i₂ h => Subtype.ext h)
        (fun i => by have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega)
        gfn hW0
    apply ha_ne0
    ext ⟨i, j⟩
    have hlin : ∑ j' : B.nonGaps L, a (i, j') • v j' = 0 := by
      apply Subtype.ext
      change (B.space L).subtype (∑ j' : B.nonGaps L, a (i, j') • v j') = 0
      rw [map_sum]
      simpa only [Submodule.coe_subtype, SetLike.val_smul] using hg0 i
    exact Fintype.linearIndependent_iff.mp hv_li (fun j' => a (i, j')) hlin j
  -- 2. Degree bound `degInf W ≤ D + Q * L = Q^2 + (2g + 1) Q - 1`!
  have hbound_eq : D + Q * L = Q ^ 2 + (2 * g + 1) * Q - 1 := by
    dsimp only [D, L]
    have h1 : Q * (Q + 2 * g) = Q ^ 2 + 2 * g * Q := by ring
    have h2 : (2 * g + 1) * Q = 2 * g * Q + Q := by ring
    omega
  have hW_deg : B.degInf W ≤ ((Q ^ 2 + (2 * g + 1) * Q - 1 : ℕ) : WithBot ℕ) := by
    rw [← hbound_eq]
    refine B.degInf_sum_le Finset.univ _ _ fun i _ => ?_
    by_cases hgi0 : gfn i = 0
    · have hQ_ne : Q ≠ 0 := by omega
      rw [hgi0, zero_pow hQ_ne, mul_zero, B.degInf_zero]; exact bot_le
    · have hgi_le : B.degInf (gfn i) ≤ (L : ℕ) := by
        refine B.degInf_sum_le Finset.univ _ _ fun j _ =>
          (B.degInf_smul_le _ _).trans (v j).2
      have hgi_nat : B.natDegInf (gfn i) ≤ L := by
        rw [B.degInf_eq_natDegInf hgi0] at hgi_le; exact_mod_cast hgi_le
      rw [B.degInf_mul, hu_deg i, B.degInf_pow_nat (B.degInf_eq_natDegInf hgi0) Q]
      have hi_le : (i : ℕ) ≤ D := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega
      norm_cast
      exact Nat.add_le_add hi_le (Nat.mul_le_mul_left Q hgi_nat)
  -- 3. Vanishing at EVERY `P ∈ S`: `(P W)^Q = P(∑ a_{ij} u_i^Q v_j) = 0`!
  have hsum_pow_Q : ∀ (s : Finset (B.nonGaps D)) (f : B.nonGaps D → F),
      (∑ x ∈ s, f x) ^ Q = ∑ x ∈ s, (f x) ^ Q := fun s f => by
    induction s using Finset.induction with
    | empty => simp [zero_pow (by omega : Q ≠ 0)]
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, add_pow_char_pow, ih]
  have hpow_Q2 : ∀ x : F, (x ^ Q) ^ Q = x := fun x => by
    rw [← pow_mul, ← sq, ← hcard, FiniteField.pow_card]
  have hW_vanish : ∀ P ∈ S, P W = 0 := by
    intro P _
    have hPQ : (P W) ^ Q = 0 := by
      have hPW : P W = ∑ i : B.nonGaps D, P (u i : R) * (∑ j : B.nonGaps L, a (i, j) * P (v j : R)) ^ Q := by
        dsimp only [W, gfn]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, map_sum]
        congr 2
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
  -- 4. Apply Bezout zero-counting to conclude `S.card ≤ Q^2 + (2g + 1) Q - 1`!
  have hfilt_eq : (S.filter fun P => P W = 0) = S :=
    Finset.filter_true_of_mem hW_vanish
  have hcard_le := hbezout W hW_ne0 (Q ^ 2 + (2 * g + 1) * Q - 1) hW_deg
  rw [hfilt_eq] at hcard_le
  exact ⟨⟨W, hW_ne0, hW_deg, hW_vanish⟩, hcard_le⟩

end BombieriCurveRing

end Section4ABombieri1973Engine

/-! ### 4B. Concrete 100%-Unconditional Instantiation of Bombieri (1973) on Smooth Short
    Weierstrass Elliptic Curves `y² = c_lead (x³ + a x + b)` (`g = 1`) Over `𝔽_{p^{2k}}`! -/

section Section4BConcreteEllipticBombieri

open scoped Classical

/-- Concrete affine coordinate ring `F[X][Y] / (Y² - c_lead (X³ + a X + b))` represented
explicitly as pairs `(f, g) : F[X] × F[X]` (`f + Y g`), avoiding quotient overhead. -/
@[ext]
structure EllipticCoordRing (F : Type*) [Field F] (c_lead a b : F) where
  fst : F[X]
  snd : F[X]

namespace EllipticCoordRing

variable {F : Type*} [Field F] {c_lead a b : F}

/-- The cubic polynomial `H(X) = c_lead * (X³ + a X + b)`. -/
noncomputable def H (c_lead a b : F) : F[X] :=
  C c_lead * (X ^ 3 + C a * X + C b)

lemma H_natDegree (hc : c_lead ≠ 0) : (H c_lead a b).natDegree = 3 := by
  obtain ⟨_, hdeg, _⟩ := cubic_monic_deg3_not_isSquare a b
  unfold H
  rw [natDegree_C_mul hc, hdeg]

lemma H_ne_zero (hc : c_lead ≠ 0) : H c_lead a b ≠ 0 := by
  obtain ⟨hmon, _, _⟩ := cubic_monic_deg3_not_isSquare a b
  unfold H
  exact mul_ne_zero (C_ne_zero.mpr hc) hmon.ne_zero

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
        H c_lead a b * u.snd * (v.fst * w.snd + v.snd * w.fst)
      ring
    · change (u.fst * v.fst + H c_lead a b * u.snd * v.snd) * w.snd +
        (u.fst * v.snd + u.snd * v.fst) * w.fst =
        u.fst * (v.fst * w.snd + v.snd * w.fst) +
        u.snd * (v.fst * w.fst + H c_lead a b * v.snd * w.snd)
      ring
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
        (u.fst * w.fst + H c_lead a b * u.snd * w.snd)
      ring
    · change u.fst * (v.snd + w.snd) + u.snd * (v.fst + w.fst) =
        (u.fst * v.snd + u.snd * v.fst) + (u.fst * w.snd + u.snd * w.fst)
      ring
  right_distrib u v w := by
    apply EllipticCoordRing.ext
    · change (u.fst + v.fst) * w.fst + H c_lead a b * (u.snd + v.snd) * w.snd =
        (u.fst * w.fst + H c_lead a b * u.snd * w.snd) +
        (v.fst * w.fst + H c_lead a b * v.snd * w.snd)
      ring
    · change (u.fst + v.fst) * w.snd + (u.snd + v.snd) * w.fst =
        (u.fst * w.snd + u.snd * w.fst) + (v.fst * w.snd + v.snd * w.fst)
      ring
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
        v.fst * u.fst + H c_lead a b * v.snd * u.snd
      ring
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
  commutes' := fun r u => mul_comm _ _
  smul_def' := fun r u => by
    apply EllipticCoordRing.ext
    · change C r * u.fst = C r * u.fst + H c_lead a b * 0 * u.snd; ring
    · change C r * u.snd = C r * u.snd + 0 * u.fst; ring

/-- Algebraic norm `N(f + Y g) = f² - H g² ∈ F[X]` on `EllipticCoordRing`. -/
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
  unfold normPoly
  change (C r : F[X]) ^ 2 - H c_lead a b * 0 ^ 2 = C (r ^ 2)
  simp

/-- Parity-separation lemma: `deg(f²)` (even) and `deg(H g²)` (odd) can never match! -/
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
    · simp only [hf, hg, ↓reduceIte, zero_pow two_ne_zero, zero_sub, degree_neg, bot_le,
        max_eq_right]
      have hne : H c_lead a b * u.snd ^ 2 ≠ 0 := mul_ne_zero hH_ne (pow_ne_zero 2 hg)
      rw [degree_eq_natDegree hne, natDegree_mul hH_ne (pow_ne_zero 2 hg), hH_deg, natDegree_pow]
      congr 1; omega
  · by_cases hg : u.snd = 0
    · simp only [hf, hg, ↓reduceIte, zero_pow two_ne_zero, mul_zero, sub_zero, bot_le,
        max_eq_left]
      have hne : u.fst ^ 2 ≠ 0 := pow_ne_zero 2 hf
      rw [degree_eq_natDegree hne, natDegree_pow]
    · simp only [hf, hg, ↓reduceIte]
      have h1_ne : u.fst ^ 2 ≠ 0 := pow_ne_zero 2 hf
      have h2_ne : H c_lead a b * u.snd ^ 2 ≠ 0 := mul_ne_zero hH_ne (pow_ne_zero 2 hg)
      have hd1 : (u.fst ^ 2).degree = ((2 * u.fst.natDegree : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree h1_ne, natDegree_pow]
      have hd2 : (H c_lead a b * u.snd ^ 2).degree = ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree h2_ne, natDegree_mul hH_ne (pow_ne_zero 2 hg), hH_deg, natDegree_pow]
        congr 1; omega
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
    apply EllipticCoordRing.ext <;> [exact hf; exact hg]
  · rintro rfl; exact normPoly_zero

/-- `EllipticCoordRing F c_lead a b` is an integral domain whenever `c_lead ≠ 0`! -/
lemma isDomain_of_ne_zero (hc : c_lead ≠ 0) : IsDomain (EllipticCoordRing F c_lead a b) := by
  have : Nontrivial (EllipticCoordRing F c_lead a b) :=
    ⟨⟨1, 0, fun h => one_ne_zero (congrArg EllipticCoordRing.fst h)⟩⟩
  have : NoZeroDivisors (EllipticCoordRing F c_lead a b) := ⟨fun {u v} huv => by
    have hN : normPoly u * normPoly v = 0 := by rw [← normPoly_mul, huv, normPoly_zero]
    rcases mul_eq_zero.mp hN with hu | hv
    · exact Or.inl ((normPoly_eq_zero_iff hc u).mp hu)
    · exact Or.inr ((normPoly_eq_zero_iff hc v).mp hv)⟩
  exact NoZeroDivisors.to_isDomain _

/-- Concrete `BombieriCurveRing` instance on `EllipticCoordRing F c_lead a b` with
`degInf u := (normPoly u).degree`! -/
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
      degInf_algebraMap := fun r hr => by
        rw [normPoly_algebraMap, degree_C (pow_ne_zero 2 hr)]
      degInf_cancel := ?_ }
  · -- `degInf_add_le`:
    intro u v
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
            have hd := natDegree_add_le u.fst v.fst
            rcases le_max_iff.mp hd with h1 | h2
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
            have hd := natDegree_add_le u.snd v.snd
            rcases le_max_iff.mp hd with h1 | h2
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.snd + v.snd).natDegree + 3 ≤ 2 * u.snd.natDegree + 3)) (le_max_left _ _)
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.snd + v.snd).natDegree + 3 ≤ 2 * v.snd.natDegree + 3)) (le_max_right _ _)
    exact max_le
      (hfst.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))))
      (hsnd.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))))
  · -- `degInf_cancel`:
    intro u v n hu hv
    rw [normPoly_degree_eq_max hc u] at hu
    rw [normPoly_degree_eq_max hc v] at hv
    -- Split by parity of `n`: even `n` comes from `fst`, odd `n` comes from `snd`!
    by_cases hev : n % 2 = 0
    · -- Even `n`: both `u.fst, v.fst` are nonzero of degree `n / 2`, while `u.snd, v.snd` have `< n`!
      have hu_snd_lt : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hg : u.snd = 0
        · rw [ite_eq_left hg]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hg)]
          have hle : ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_right (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
              (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hu, ite_eq_right (fun h' => absurd h' hg)] at h1
            exact h1
          have hnat : 2 * u.snd.natDegree + 3 ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * u.snd.natDegree + 3 < n)
      have hv_snd_lt : (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hg : v.snd = 0
        · rw [ite_eq_left hg]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hg)]
          have hle : ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_right (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
              (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hv, ite_eq_right (fun h' => absurd h' hg)] at h1
            exact h1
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
      · -- `fst` cancels leading term:
        change (if u.fst - C c * v.fst = 0 then ⊥ else ((2 * (u.fst - C c * v.fst).natDegree : ℕ) : WithBot ℕ)) < (n : ℕ)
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
            rw [heq] at hlc_ne
            exact hlc_ne hcoeff
          exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
      · -- `snd` stays `< n`:
        change (if u.snd - C c * v.snd = 0 then ⊥ else ((2 * (u.snd - C c * v.snd).natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.snd - C c * v.snd = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          have hsub_le := natDegree_sub_le u.snd (C c * v.snd)
          rcases le_max_iff.mp hsub_le with h1 | h2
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
              rw [hvs', mul_zero, sub_zero]
              exact_mod_cast hu_nat
            · rw [ite_eq_right (fun h => absurd h hvs')] at hv_snd_lt
              have hv_nat : 2 * v.snd.natDegree + 3 < n := by exact_mod_cast hv_snd_lt
              have hle' := h2.trans (natDegree_C_mul_le c v.snd)
              exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)
    · -- Odd `n`: both `u.snd, v.snd` are nonzero of degree `(n - 3) / 2`, while `u.fst, v.fst` have `< n`!
      have hu_fst_lt : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hf : u.fst = 0
        · rw [ite_eq_left hf]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hf)]
          have hle : ((2 * u.fst.natDegree : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_left (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
              (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hu, ite_eq_right (fun h' => absurd h' hf)] at h1
            exact h1
          have hnat : 2 * u.fst.natDegree ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * u.fst.natDegree < n)
      have hv_fst_lt : (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hf : v.fst = 0
        · rw [ite_eq_left hf]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hf)]
          have hle : ((2 * v.fst.natDegree : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_left (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
              (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hv, ite_eq_right (fun h' => absurd h' hf)] at h1
            exact h1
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
      · -- `fst` stays `< n`:
        change (if u.fst - C c * v.fst = 0 then ⊥ else ((2 * (u.fst - C c * v.fst).natDegree : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.fst - C c * v.fst = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          have hsub_le := natDegree_sub_le u.fst (C c * v.fst)
          rcases le_max_iff.mp hsub_le with h1 | h2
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
              rw [hvf, mul_zero, sub_zero]
              exact_mod_cast hu_nat
            · rw [ite_eq_right (fun h => absurd h hvf)] at hv_fst_lt
              have hv_nat : 2 * v.fst.natDegree < n := by exact_mod_cast hv_fst_lt
              have hle' := h2.trans (natDegree_C_mul_le c v.fst)
              exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
      · -- `snd` cancels leading term:
        change (if u.snd - C c * v.snd = 0 then ⊥ else ((2 * (u.snd - C c * v.snd).natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ)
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
            rw [heq] at hlc_ne
            exact hlc_ne hcoeff
          exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)

/-- Exact genus-1 Riemann–Roch dimension: for EVERY `m ≥ 1`, `finrank F (L m) = m`! -/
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
      refine ⟨?_, hlt⟩
      intro hd1; subst hd1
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
    · rintro ⟨hd1, hlt⟩
      refine ⟨hlt, ?_⟩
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
  rw [hng, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

/-- Point evaluation `ev_{(x, y)} : EllipticCoordRing F c_lead a b →ₐ[F] F` for any affine point
`(x, y)` on `y² = c_lead (x³ + a x + b)`. -/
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
  commutes' r := by
    change (C r : F[X]).eval x + y * (0 : F[X]).eval x = r; simp

lemma evalAlgHom_injective {x₁ y₁ x₂ y₂ : F}
    (h₁ : y₁ ^ 2 = c_lead * (x₁ ^ 3 + a * x₁ + b))
    (h₂ : y₂ ^ 2 = c_lead * (x₂ ^ 3 + a * x₂ + b))
    (heq : evalAlgHom h₁ = evalAlgHom h₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx := congrArg (fun φ : EllipticCoordRing F c_lead a b →ₐ[F] F => φ ⟨X, 0⟩) heq
  have hy := congrArg (fun φ : EllipticCoordRing F c_lead a b →ₐ[F] F => φ ⟨0, 1⟩) heq
  change X.eval x₁ + y₁ * (0 : F[X]).eval x₁ = X.eval x₂ + y₂ * (0 : F[X]).eval x₂ at hx
  change (0 : F[X]).eval x₁ + y₁ * (1 : F[X]).eval x₁ = (0 : F[X]).eval x₂ + y₂ * (1 : F[X]).eval x₂ at hy
  simp at hx hy
  exact ⟨hx, hy⟩

/-- `[ADVANCE]` **Direct Bombieri (1973) Upper Bound on ANY Twisted Elliptic Curve `y² = c_lead(x³ + ax + b)` Over `𝔽_{p^{2k}}`:**
Uses ONLY `EllipticCoordRing`, `normPoly` Bezout zero-counting, and `bombieri_stepanov_point_bound_any_genus` (`g = 1`) — ZERO `L`-series! -/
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
  -- Verify Bezout zero-counting on `S` via `normPoly W`:
  have hbezout : ∀ W : EllipticCoordRing F c_lead a b, W ≠ 0 → ∀ d : ℕ, B.degInf W ≤ (d : ℕ) →
      (S.filter fun P => P W = 0).card ≤ d := by
    intro W hW0 d hWd
    have hN_ne0 : normPoly W ≠ 0 := mt (normPoly_eq_zero_iff hc W).mp hW0
    have hN_deg : (normPoly W).natDegree ≤ d := by
      have h1 : (normPoly W).degree ≤ (d : ℕ) := hWd
      rw [degree_eq_natDegree hN_ne0] at h1
      exact WithBot.coe_le_coe.mp h1
    -- Biject `S.filter (P W = 0)` back to `Z := Pts.filter (W.fst.eval x + y * W.snd.eval x = 0)`:
    let Z : Finset (F × F) := Pts.filter fun xy => W.fst.eval xy.1 + xy.2 * W.snd.eval xy.1 = 0
    have hcard_Z : (S.filter fun P => P W = 0).card ≤ Z.card := by
      have hsub : S.filter (fun P => P W = 0) ⊆
          Z.attach.image (fun q => evalAlgHom (x := q.1.1) (y := q.1.2)
            (by have h := q.2; simp only [Z, Pts, Finset.mem_filter] at h; exact h.1.2)) := by
        intro P hP
        rcases Finset.mem_filter.mp hP with ⟨hPS, hPW⟩
        rcases Finset.mem_image.mp hPS with ⟨q, _, rfl⟩
        refine Finset.mem_image.mpr ⟨⟨q.1, Finset.mem_filter.mpr ⟨q.2, hPW⟩⟩, Finset.mem_attach _ _, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
    -- Group `Z` by first coordinate `x ∈ (normPoly W).roots.toFinset`:
    have hZ_root : ∀ xy ∈ Z, xy.1 ∈ (normPoly W).roots.toFinset := fun xy hxy => by
      rcases Finset.mem_filter.mp hxy with ⟨hPt, hWxy⟩
      have heq : xy.2 ^ 2 = (H c_lead a b).eval xy.1 := by
        unfold H; simp [(Finset.mem_filter.mp hPt).2]
      rw [Multiset.mem_toFinset, mem_roots hN_ne0, IsRoot]
      unfold normPoly
      simp only [eval_sub, eval_pow, eval_mul, ← heq]
      linear_combination (W.fst.eval xy.1 - xy.2 * W.snd.eval xy.1) * hWxy
    have hfiber_le : ∀ x : F, (Z.filter fun xy => xy.1 = x).card ≤ (normPoly W).roots.count x := by
      intro x
      set F_x := Z.filter fun xy => xy.1 = x
      by_cases h0 : F_x.card = 0
      · omega
      · have hne : F_x.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        rcases hne with ⟨⟨x₀, y₀⟩, hmem₀⟩
        have hx₀ : x₀ = x := (Finset.mem_filter.mp hmem₀).2
        subst x₀
        have hmemZ₀ : (x, y₀) ∈ Z := (Finset.mem_filter.mp hmem₀).1
        have hPt₀ : (x, y₀) ∈ Pts := (Finset.mem_filter.mp hmemZ₀).1
        have hW₀ : W.fst.eval x + y₀ * W.snd.eval x = 0 := (Finset.mem_filter.mp hmemZ₀).2
        -- Every `(x, y) ∈ F_x` has `y = y₀ ∨ y = -y₀`, so `F_x.card ≤ 2`!
        have hsub2 : F_x ⊆ {(x, y₀), (x, -y₀)} := by
          intro ⟨x', y'⟩ hmem
          have hx' : x' = x := (Finset.mem_filter.mp hmem).2
          subst x'
          have hPt' : (x, y') ∈ Pts := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
          have hy2 : y' ^ 2 = y₀ ^ 2 :=
            (Finset.mem_filter.mp hPt').2.trans (Finset.mem_filter.mp hPt₀).2.symm
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl <;> simp
        have hcard_le2 : F_x.card ≤ 2 := (Finset.card_le_card hsub2).trans (Finset.card_le_two)
        by_cases h1 : F_x.card = 1
        · rw [h1]
          have hrt : x ∈ (normPoly W).roots := Multiset.mem_toFinset.mp (hZ_root (x, y₀) hmemZ₀)
          exact Multiset.count_pos.mpr hrt
        · have hcard2 : F_x.card = 2 := by omega
          -- Both `(x, y₀)` and `(x, -y₀)` are in `F_x` with `y₀ ≠ -y₀`, so `W.fst(x) = W.snd(x) = 0`!
          have hne_neg : y₀ ≠ -y₀ := by
            intro heq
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
          have hf0 : W.fst.eval x = 0 := by
            have : (2 : F) * W.fst.eval x = 0 := by linear_combination hW₀ + hW_neg
            exact (mul_eq_zero.mp this).resolve_left h2_ne
          have hy0_ne : y₀ ≠ 0 := fun h => hne_neg (by rw [h, neg_zero])
          have hg0 : W.snd.eval x = 0 := by
            have : y₀ * W.snd.eval x = 0 := by linear_combination hW₀ - hf0
            exact (mul_eq_zero.mp this).resolve_left hy0_ne
          have hdvd_f : X - C x ∣ W.fst := dvd_iff_isRoot.mpr hf0
          have hdvd_g : X - C x ∣ W.snd := dvd_iff_isRoot.mpr hg0
          have hdvd_N : (X - C x) ^ 2 ∣ normPoly W :=
            dvd_sub (pow_dvd_pow_of_dvd hdvd_f 2)
              (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd_g 2) _)
          rw [hcard2, count_roots, le_rootMultiplicity_iff hN_ne0]
          exact hdvd_N
    have hZ_card_le : Z.card ≤ (normPoly W).natDegree := by
      calc Z.card = ∑ x ∈ (normPoly W).roots.toFinset, (Z.filter fun xy => xy.1 = x).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext xy
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun h => ⟨xy.1, hZ_root xy h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
            · intro x₁ _ x₂ _ hne
              exact Finset.disjoint_left.mpr fun xy h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ x ∈ (normPoly W).roots.toFinset, (normPoly W).roots.count x :=
            Finset.sum_le_sum fun x _ => hfiber_le x
        _ = (normPoly W).roots.card := Multiset.toFinset_sum_count_eq _
        _ ≤ (normPoly W).natDegree := card_roots' _
    exact hcard_Z.trans (hZ_card_le.trans hN_deg)
  -- Plug into `bombieri_stepanov_point_bound_any_genus` at `g = 1`!
  have hRR1 : p ^ k - 1 ≤ Module.finrank F (B.space (p ^ k - 1)) := by
    rw [ellBombieri_finrank_eq hc (by omega)]
  have hRR2 : p ^ k + 1 + 1 ≤ Module.finrank F (B.space (p ^ k + 2 * 1)) := by
    rw [ellBombieri_finrank_eq hc (by omega)]
  have hB := B.bombieri_stepanov_point_bound_any_genus (g := 1) hk hcard (by omega) hRR1 hRR2 S
    (fun W hW0 d hWd => by convert hbezout W hW0 d hWd)
  rw [← hS_card]
  simpa using hB.2

/-- `[ADVANCE]` **Direct Unconditional Bombieri (1973) Two-Sided Point-Counting Bound for ALL
Smooth Short Weierstrass Elliptic Curves Over `𝔽_{p^{2k}}` (ZERO `L`-Series, ZERO Cohomology!):**
Combines `bombieri_twisted_elliptic_affine_le` on `E : y² = x³ + a x + b` AND on its quadratic
twist `E_d : y² = d (x³ + a x + b)` to prove
`|(Fintype.card (shortWeierstrass a b).toAffine.Point : ℝ) - ((p ^ k) ^ 2 + 1)| ≤ 3 * (p ^ k)`! -/
theorem bombieri_elliptic_card_bounds
    {p k : ℕ} [hp : Fact p.Prime] [Fintype F] [DecidableEq F] [CharP F p]
    (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hcard : Fintype.card F = (p ^ k) ^ 2)
    (hQ6 : 6 ≤ p ^ k) (a b : F) (hΔ : (shortWeierstrass a b).Δ ≠ 0) :
    |(Fintype.card (shortWeierstrass a b).toAffine.Point : ℝ) - (((p ^ k) ^ 2 : ℕ) + 1 : ℝ)| ≤
      3 * ((p ^ k : ℕ) : ℝ) := by
  classical
  have h2_ne : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  -- Upper bound on affine points `c_lead = 1`:
  have hup := bombieri_twisted_elliptic_affine_le (F := F) (c_lead := 1) (a := a) (b := b)
    hp5 hk hcard hQ6 one_ne_zero
  -- Existence of a non-square `d ∈ F` (`d ≠ 0`, `¬ IsSquare d`):
  have hex_ns : ∃ d : F, d ≠ 0 ∧ ¬ IsSquare d := by
    have hrc : ringChar F ≠ 2 := by
      rw [ringChar.eq F p]; omega
    have hex := FiniteField.exists_nonsquare (F := F) hrc
    rcases hex with ⟨d, hd⟩
    refine ⟨d, fun h0 => hd (h0 ▸ ⟨0, by simp⟩), hd⟩
  rcases hex_ns with ⟨d, hd_ne, hd_ns⟩
  have hup_tw := bombieri_twisted_elliptic_affine_le (F := F) (c_lead := d) (a := a) (b := b)
    hp5 hk hcard hQ6 hd_ne
  -- Exact sum of curve + quadratic-twist affine points equals `2 * |F|`:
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
    rw [hgroup 1, hgroup d]
    push_cast
    rw [← Finset.sum_add_distrib]
    calc ∑ x : F, (((Finset.univ.filter fun y : F => y ^ 2 = 1 * (x ^ 3 + a * x + b)).card : ℤ) +
            ((Finset.univ.filter fun y : F => y ^ 2 = d * (x ^ 3 + a * x + b)).card : ℤ))
        = ∑ x : F, ((1 + (quadraticChar F (1 * (x ^ 3 + a * x + b)) : ℤ)) +
            (1 + (quadraticChar F (d * (x ^ 3 + a * x + b)) : ℤ))) :=
          Finset.sum_congr rfl fun x _ => by
            rw [card_sq_eq_one_add_quadraticChar h2_ne, card_sq_eq_one_add_quadraticChar h2_ne]
      _ = ∑ _x : F, (2 : ℤ) :=
          Finset.sum_congr rfl fun x _ => by
            rw [one_mul, map_mul (quadraticChar F), hchi_d]; ring
      _ = 2 * (Fintype.card F : ℤ) := by simp [mul_comm]
  -- Relate `Fintype.card (shortWeierstrass a b).toAffine.Point` to `1 + affine_card`:
  have hcard_eq : Fintype.card (shortWeierstrass a b).toAffine.Point =
      1 + (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = 1 * (xy.1 ^ 3 + a * xy.1 + b)).card := by
    rw [Fintype.card_congr (affPointEquivOption (shortWeierstrass a b).toAffine),
      Fintype.card_option, add_comm, Fintype.card_subtype]
    congr 2; ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul,
      ← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
      shortWeierstrass_equation_iff]
  rw [hcard_eq]
  set N1 := (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = 1 * (xy.1 ^ 3 + a * xy.1 + b)).card
  set Nd := (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = d * (xy.1 ^ 3 + a * xy.1 + b)).card
  have hup_z : (N1 : ℤ) ≤ ((p ^ k) ^ 2 : ℕ) + 3 * (p ^ k : ℤ) - 1 := by
    have h1 : 1 ≤ (p ^ k) ^ 2 + 3 * p ^ k := by nlinarith
    zify [h1] at hup
    exact hup
  have htw_z : (Nd : ℤ) ≤ ((p ^ k) ^ 2 : ℕ) + 3 * (p ^ k : ℤ) - 1 := by
    have h1 : 1 ≤ (p ^ k) ^ 2 + 3 * p ^ k := by nlinarith
    zify [h1] at hup_tw
    exact hup_tw
  rw [hcard] at hsum_aff
  have hlo_z : (((p ^ k) ^ 2 : ℕ) : ℤ) - 3 * (p ^ k : ℤ) + 1 ≤ (N1 : ℤ) := by linarith
  rw [abs_le]
  have hup_r : (N1 : ℝ) ≤ (((p ^ k) ^ 2 : ℕ) : ℝ) + 3 * ((p ^ k : ℕ) : ℝ) - 1 := by exact_mod_cast hup_z
  have hlo_r : (((p ^ k) ^ 2 : ℕ) : ℝ) - 3 * ((p ^ k : ℕ) : ℝ) + 1 ≤ (N1 : ℝ) := by exact_mod_cast hlo_z
  push_cast at hup_r hlo_r ⊢
  constructor <;> linarith

end EllipticCoordRing

end Section4BConcreteEllipticBombieri

/-! ### 4C. Exact Lang–Frobenius–Trace Sequence on `WeierstrassCurve.Affine.Point` Over `𝔽_{p^m}`,
    Bridge to Track 6's `(U_z, B_z)` Polynomials, & Bombieri's Galois-Twist Cancellation -/

section Section4CLangFrobeniusSequence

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

/-- Exact Frobenius fixed-field characterization: `x ^ p = x ↔ x ∈ range (algebraMap (ZMod p) K)`. -/
theorem frob_fix_iff_mem_zmod {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (x : K) :
    x ^ p = x ↔ ∃ c : ZMod p, algebraMap (ZMod p) K c = x := by
  constructor
  · intro hxp
    let P : K[X] := X ^ p - X
    have hP_deg : P.natDegree = p := by
      have hlt : (X : K[X]).degree < ((X ^ p : K[X])).degree := by
        rw [degree_X, degree_X_pow]; exact_mod_cast hp.out.one_lt
      exact natDegree_eq_of_degree_eq_some
        (by dsimp only [P]; rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt (by rwa [degree_neg]),
          degree_X_pow])
    have hP_ne0 : P ≠ 0 := fun h0 => by
      rw [h0, natDegree_zero] at hP_deg; have := hp.out.pos; omega
    let img : Finset K := Finset.univ.image (algebraMap (ZMod p) K)
    have himg_card : img.card = p := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective,
        Finset.card_univ, ZMod.card]
    have himg_sub : img ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot]
      dsimp only [P]
      rw [eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
    have hrt_le : P.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP_deg.le)
    have heq_sets : img = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hx_rt : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot]
      dsimp only [P]
      rw [eval_sub, eval_pow, eval_X, hxp, sub_self]
    rw [← heq_sets] at hx_rt
    rcases Finset.mem_image.mp hx_rt with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    rw [← map_pow, ZMod.pow_card]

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

/-- The Lang isogeny `L(Q) = Frob_p(Q) - Q` as an additive group endomorphism of `W(K)`. -/
noncomputable def langPt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    ((shortWeierstrass a b).toAffine.baseChange K).Point →+
      ((shortWeierstrass a b).toAffine.baseChange K).Point :=
  frobPt (a := a) (b := b) K - AddMonoidHom.id _

/-- Helper: `i`-th iterate of an additive monoid endomorphism is an `AddMonoidHom`. -/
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
  map_add' P Q := by
    simp only [addMonoidHom_iterate_add, Finset.sum_add_distrib]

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
      exact (WeierstrassCurve.Affine.Point.some_ne_zero _ hPQ.symm).elim
  | some x₁ y₁ hns₁ =>
    cases Q with
    | zero =>
      change baseChangePt K (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁) = baseChangePt K 0 at hPQ
      rw [map_zero] at hPQ
      dsimp only [baseChangePt] at hPQ
      rw [WeierstrassCurve.Affine.Point.map_some] at hPQ
      exact (WeierstrassCurve.Affine.Point.some_ne_zero _ hPQ).elim
    | some x₂ y₂ hns₂ =>
      simp only [baseChangePt, WeierstrassCurve.Affine.Point.map_some] at hPQ
      have hx : algebraMap (ZMod p) K x₁ = algebraMap (ZMod p) K x₂ :=
        congrArg affPointX hPQ
      have hy : algebraMap (ZMod p) K y₁ = algebraMap (ZMod p) K y₂ :=
        congrArg affPointY hPQ
      have hx' := (algebraMap (ZMod p) K).injective hx
      have hy' := (algebraMap (ZMod p) K).injective hy
      subst hx'; subst hy'; rfl

lemma frobPt_iter_coords {p : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    (P : ((shortWeierstrass a b).toAffine.baseChange K).Point) :
    ∀ i : ℕ,
      (((frobPt (a := a) (b := b) K)^[i]) P = 0 ↔ P = 0) ∧
      affPointX (((frobPt (a := a) (b := b) K)^[i]) P) = (affPointX P) ^ (p ^ i) ∧
      affPointY (((frobPt (a := a) (b := b) K)^[i]) P) = (affPointY P) ^ (p ^ i)
  | 0 => by simp
  | i + 1 => by
    obtain ⟨h0, hx, hy⟩ := frobPt_iter_coords K P i
    rw [Function.iterate_succ_apply']
    cases hQ : ((frobPt (a := a) (b := b) K)^[i]) P with
    | zero =>
      rw [hQ] at h0 hx hy
      have hP0 : P = 0 := h0.mp rfl
      subst hP0
      have hne : p ^ (i + 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
      change (frobPt K 0 = 0 ↔ (0 : _) = 0) ∧ affPointX (frobPt K 0) = affPointX (0 : _) ^ p ^ (i + 1) ∧
        affPointY (frobPt K 0) = affPointY (0 : _) ^ p ^ (i + 1)
      rw [map_zero]
      simp [zero_pow hne]
    | some x y hns =>
      rw [hQ] at h0 hx hy
      simp only [affPointX_some, affPointY_some] at hx hy
      have hP_ne : P ≠ 0 := fun hP0 =>
        WeierstrassCurve.Affine.Point.some_ne_zero hns (h0.mpr hP0)
      dsimp only [frobPt]
      rw [WeierstrassCurve.Affine.Point.map_some]
      refine ⟨⟨fun h => (WeierstrassCurve.Affine.Point.some_ne_zero _ h).elim,
        fun h => (hP_ne h).elim⟩, ?_, ?_⟩
      · simp only [affPointX_some, frobAlgHom_apply, hx, ← pow_mul, ← pow_succ]
      · simp only [affPointY_some, frobAlgHom_apply, hy, ← pow_mul, ← pow_succ]

lemma frobPt_iter_card {p m : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    (P : ((shortWeierstrass a b).toAffine.baseChange K).Point) :
    ((frobPt (a := a) (b := b) K)^[m]) P = P := by
  obtain ⟨h0, hx, hy⟩ := frobPt_iter_coords (a := a) (b := b) K P m
  rw [← hcard, FiniteField.pow_card] at hx hy
  cases hQ : ((frobPt (a := a) (b := b) K)^[m]) P with
  | zero => exact (h0.mp hQ).symm
  | some x₁ y₁ hns₁ =>
    cases P with
    | zero => exact (WeierstrassCurve.Affine.Point.some_ne_zero hns₁ (hQ.symm.trans (h0.mpr rfl))).elim
    | some x₂ y₂ hns₂ =>
      rw [hQ] at hx hy
      simp only [affPointX_some, affPointY_some] at hx hy
      subst hx; subst hy; rfl

/-- Exact kernel of the Lang isogeny `L = Frob_p - id` over `K` equals `W(𝔽_p)` (`baseChangePt.range`)! -/
theorem ker_langPt_eq_range_baseChange {p : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    (langPt (a := a) (b := b) K).ker = (baseChangePt (a := a) (b := b) K).range := by
  ext P
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, langPt, AddMonoidHom.sub_apply,
    AddMonoidHom.id_apply, sub_eq_zero]
  constructor
  · intro hfix
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hns =>
      dsimp only [frobPt] at hfix
      rw [WeierstrassCurve.Affine.Point.map_some] at hfix
      have hxp : x ^ p = x := congrArg affPointX hfix
      have hyp : y ^ p = y := congrArg affPointY hfix
      obtain ⟨x₀, hx₀⟩ := (frob_fix_iff_mem_zmod x).mp hxp
      obtain ⟨y₀, hy₀⟩ := (frob_fix_iff_mem_zmod y).mp hyp
      have heqK : y ^ 2 = x ^ 3 + algebraMap (ZMod p) K a * x + algebraMap (ZMod p) K b := by
        have h := hns.1
        rw [WeierstrassCurve.Affine.equation_iff] at h
        change y ^ 2 + algebraMap (ZMod p) K 0 * x * y + algebraMap (ZMod p) K 0 * y =
          x ^ 3 + algebraMap (ZMod p) K 0 * x ^ 2 + algebraMap (ZMod p) K a * x +
            algebraMap (ZMod p) K b at h
        simp only [map_zero, zero_mul, add_zero] at h
        exact h
      have heq0 : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by
        apply (algebraMap (ZMod p) K).injective
        simp only [map_pow, map_add, map_mul, hx₀, hy₀]
        exact heqK
      have hΔ0 : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Δ ≠ 0 := by
        have : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)) = (shortWeierstrass a b).toAffine := by
          cases (shortWeierstrass a b).toAffine; rfl
        rw [this]; exact hΔ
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
    | zero =>
      change frobPt K (baseChangePt K 0) = baseChangePt K 0
      rw [map_zero, map_zero]
    | some x₀ y₀ hns₀ =>
      dsimp only [baseChangePt, frobPt]
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
      have hx : frobAlgHom p K (Algebra.ofId (ZMod p) K x₀) = Algebra.ofId (ZMod p) K x₀ :=
        (frobAlgHom p K).commutes x₀
      have hy : frobAlgHom p K (Algebra.ofId (ZMod p) K y₀) = Algebra.ofId (ZMod p) K y₀ :=
        (frobAlgHom p K).commutes y₀
      simp only [hx, hy]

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
        ((frobPt (a := a) (b := b) K)^[r]) Q - Q := by
    intro r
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
  rw [hcomm, sub_eq_zero] at h0
  exact h0

lemma tracePt_baseChange {p m : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    (P₀ : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point) :
    tracePt (a := a) (b := b) K m (baseChangePt (a := a) (b := b) K P₀) =
      m • baseChangePt (a := a) (b := b) K P₀ := by
  have hfix : frobPt (a := a) (b := b) K (baseChangePt (a := a) (b := b) K P₀) =
      baseChangePt (a := a) (b := b) K P₀ := by
    cases P₀ with
    | zero =>
      change frobPt K (baseChangePt K 0) = baseChangePt K 0
      rw [map_zero, map_zero]
    | some x₀ y₀ hns₀ =>
      dsimp only [baseChangePt, frobPt]
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
      have hx : frobAlgHom p K (Algebra.ofId (ZMod p) K x₀) = Algebra.ofId (ZMod p) K x₀ :=
        (frobAlgHom p K).commutes x₀
      have hy : frobAlgHom p K (Algebra.ofId (ZMod p) K y₀) = Algebra.ofId (ZMod p) K y₀ :=
        (frobAlgHom p K).commutes y₀
      simp only [hx, hy]
  have hiter : ∀ i : ℕ, ((frobPt (a := a) (b := b) K)^[i]) (baseChangePt (a := a) (b := b) K P₀) =
      baseChangePt (a := a) (b := b) K P₀ := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, hfix]
  change ∑ i ∈ Finset.range m, ((frobPt (a := a) (b := b) K)^[i]) (baseChangePt K P₀) = _
  simp only [hiter, Finset.sum_const, Finset.card_range]

/-- Helper: first isomorphism theorem cardinality identity `Nat.card f.range * Nat.card f.ker = Nat.card A`. -/
private lemma addMonoidHom_natCard_range_mul_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) :
    Nat.card f.range * Nat.card f.ker = Nat.card A := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h2 : Nat.card (A ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [← h2, ← h1]

/-- `[ADVANCE]` **Exact Lang–Frobenius–Trace Sequence & Exact Lang Fiber Count Over `𝔽_{p^m}` (`n ∤ m`):**
For ANY smooth short Weierstrass curve `W` over `ZMod p` of prime order `n` and ANY finite field
extension `K / ZMod p` of cardinality `p ^ m` with `¬ (n ∣ m)`:
1. `(tracePt K m).range = (baseChangePt K).range` (trace is surjective onto `W(𝔽_p)`!),
2. `(langPt K).range = (tracePt K m).ker` (**EXACT** Lang sequence: `Tr_m(P) = 0 ↔ ∃ Q, Frob_p(Q) - Q = P`!),
3. **Exact Lang Fiber Cardinality:** For EVERY `P ∈ W(K)` and EVERY `R₀ ∈ W(𝔽_p)`:
   `#{Q ∈ W(K) : langPt K Q = P - baseChangePt K R₀} = if tracePt K m P = m • baseChangePt K R₀ then n else 0`! -/
theorem lang_exact_sequence_of_not_dvd
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] {a b : ZMod p}
    (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (hcard_base : Fintype.card ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point = n)
    (hndvd : ¬ n ∣ m)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcardK : Fintype.card K = p ^ m) :
    (tracePt (a := a) (b := b) K m).range = (baseChangePt (a := a) (b := b) K).range ∧
    (langPt (a := a) (b := b) K).range = (tracePt (a := a) (b := b) K m).ker ∧
    (∀ (P : ((shortWeierstrass a b).toAffine.baseChange K).Point)
        (R₀ : ((shortWeierstrass a b).toAffine.baseChange (ZMod p)).Point),
      (Finset.univ.filter fun Q =>
          langPt (a := a) (b := b) K Q = P - baseChangePt (a := a) (b := b) K R₀).card =
        if tracePt (a := a) (b := b) K m P = m • baseChangePt (a := a) (b := b) K R₀ then n else 0) := by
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
  -- 2. Since `n ∤ m` and `n` is prime, `m • ·` is bijective on `ι.range` (size `n`), so `ι.range ≤ T.range`!
  have hTr_ge : ι.range ≤ T.range := by
    rintro _ ⟨P₀, rfl⟩
    have hcop : Nat.Coprime m n := (hn.out.coprime_iff_not_dvd.mpr hndvd).symm
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (m * u) % n = 1 := by
      let u0 : ZMod n := (m : ZMod n)⁻¹
      have hm_ne : (m : ZMod n) ≠ 0 := by
        intro h0; exact hndvd ((ZMod.natCast_eq_zero_iff m n).mp h0)
      refine ⟨u0.val, ?_⟩
      have h1 : ((m * u0.val : ℕ) : ZMod n) = 1 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hm_ne]
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    have hnP0 : n • P₀ = 0 := by
      rw [← hcard_base]; exact card_nsmul_eq_zero
    have hmul_eq : (m * u) • P₀ = P₀ := by
      conv_lhs => rw [← Nat.div_add_mod (m * u) n, hu]
      rw [add_nsmul, mul_nsmul, hnP0, nsmul_zero, zero_add, one_nsmul]
    refine ⟨ι (u • P₀), ?_⟩
    rw [tracePt_baseChange K, ← map_nsmul, ← mul_nsmul', hmul_eq]
  have hTr_eq : T.range = ι.range := le_antisymm hTr_le hTr_ge
  -- 3. `L.range ≤ T.ker`, and both have the same cardinality `|W(K)| / n`, hence `L.range = T.ker`!
  have hLr_le : L.range ≤ T.ker := by
    rintro _ ⟨Q, rfl⟩
    exact tracePt_langPt_eq_zero K hcardK Q
  have hcard_L : Nat.card L.range * Nat.card L.ker =
      Nat.card ((shortWeierstrass a b).toAffine.baseChange K).Point :=
    addMonoidHom_natCard_range_mul_ker L
  have hcard_T : Nat.card T.range * Nat.card T.ker =
      Nat.card ((shortWeierstrass a b).toAffine.baseChange K).Point :=
    addMonoidHom_natCard_range_mul_ker T
  have hkerL_card : Nat.card L.ker = n := by
    rw [hkerL, Nat.card_eq_fintype_card, hrange_card]
  have hTr_card : Nat.card T.range = n := by
    rw [hTr_eq, Nat.card_eq_fintype_card, hrange_card]
  have hLr_card_eq : Nat.card L.range = Nat.card T.ker := by
    have hmul : n * Nat.card L.range = n * Nat.card T.ker := by
      calc n * Nat.card L.range = Nat.card L.range * Nat.card L.ker := by
            rw [hkerL_card, mul_comm]
        _ = Nat.card T.range * Nat.card T.ker := hcard_L.trans hcard_T.symm
        _ = n * Nat.card T.ker := by rw [hTr_card]
    exact Nat.eq_of_mul_eq_mul_left hn.out.pos hmul
  have hLr_eq : L.range = T.ker :=
    AddSubgroup.eq_of_le_of_card_ge hLr_le hLr_card_eq.ge
  -- 4. Exact fiber count:
  refine ⟨hTr_eq, hLr_eq, fun P R₀ => ?_⟩
  have hT_sub : T (P - ι R₀) = T P - m • ι R₀ := by
    rw [map_sub, tracePt_baseChange K]
  by_cases hcond : T P = m • ι R₀
  · rw [ite_eq_left hcond]
    have hmem_ker : P - ι R₀ ∈ T.ker := by rw [AddMonoidHom.mem_ker, hT_sub, hcond, sub_self]
    rw [← hLr_eq] at hmem_ker
    rcases hmem_ker with ⟨Q₀, hQ₀⟩
    have hfib : (Finset.univ.filter fun Q => L Q = P - ι R₀) =
        Finset.univ.image (fun K0 : L.ker => Q₀ + (K0 : _)) := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hLQ
        have hdiff : Q - Q₀ ∈ L.ker := by
          rw [AddMonoidHom.mem_ker, map_sub, hLQ, hQ₀, sub_self]
        exact ⟨⟨Q - Q₀, hdiff⟩, add_sub_cancel Q₀ Q⟩
      · rintro ⟨⟨K0, hK0⟩, rfl⟩
        rw [map_add, hQ₀, AddMonoidHom.mem_ker.mp hK0, add_zero]
    rw [hfib, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (add_left_cancel h)),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hkerL_card]
  · rw [ite_eq_right (fun h => absurd h hcond)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Q _ hLQ
    have hmem : P - ι R₀ ∈ L.range := ⟨Q, hLQ⟩
    rw [hLr_eq, AddMonoidHom.mem_ker, hT_sub, sub_eq_zero] at hmem
    exact hcond hmem

/-- Short Weierstrass cubic `H(X) = X³ + a X + b` over `K` (matching Track 6's `langWeierstrassH`). -/
noncomputable def bsWeierstrassH {K : Type*} [CommRing K] (a b : K) : K[X] :=
  X ^ 3 + C a * X + C b

/-- Lang-isogeny `x`-fiber polynomial `U_z(X)` (matching Track 6's `langPolyU`). -/
noncomputable def bsLangPolyU {K : Type*} [CommRing K] (p : ℕ) (a b z : K) : K[X] :=
  bsWeierstrassH a b * (bsWeierstrassH a b ^ ((p - 1) / 2) + 1) ^ 2 -
    (C z + X ^ p + X) * (X ^ p - X) ^ 2

/-- Artin–Schreier twist-killing polynomial `B_z(S) = (S^p - S)² - H(z)` (matching Track 6's `langPolyB`). -/
noncomputable def bsLangPolyB {K : Type*} [CommRing K] (p : ℕ) (a b z : K) : K[X] :=
  (X ^ p - X) ^ 2 - C ((bsWeierstrassH a b).eval z)

/-- `[ADVANCE]` **Direct Bridge Between Track 6's `(U_z, B_z)` Polynomials & Mathlib's Real
Elliptic-Curve Group Law `langPt K Q = Frob_p(Q) - Q` Over ANY Extension `K / 𝔽_p`:**
1. For ANY point `Q = .some Y W hQ ∈ W(K)` with `Y^p ≠ Y`, if `langPt K Q = .some z y_z hP`,
   then `(bsLangPolyU p a_K b_K z).eval Y = 0` AND
   `y_z = ((W^p + W) / (Y^p - Y)) * (Y^p - z) - W^p`!
2. Conversely, whenever `W.Δ ≠ 0`, `Y^p ≠ Y`, `(bsLangPolyU p a_K b_K z).eval Y = 0`,
   `(bsLangPolyB p a_K b_K z).eval S = 0`, and `z^3 + a_K * z + b_K ≠ 0`,
   there EXISTS a genuine curve point `Q ∈ W(K)` with `affPointX Q = Y` and
   `langPt K Q = .some z (S^p - S) _`! -/
theorem langPt_bridge_to_langPolyU_and_B
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) {a b : ZMod p}
    (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    (∀ {Y W z yz : K} (hQ : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular Y W)
        (hP : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular z yz),
      Y ^ p ≠ Y →
      langPt (a := a) (b := b) K (WeierstrassCurve.Affine.Point.some Y W hQ) =
        WeierstrassCurve.Affine.Point.some z yz hP →
      (bsLangPolyU p aK bK z).eval Y = 0 ∧
      yz = ((W ^ p + W) / (Y ^ p - Y)) * (Y ^ p - z) - W ^ p) ∧
    (∀ (z Y S : K),
      Y ^ p ≠ Y →
      (bsLangPolyU p aK bK z).eval Y = 0 →
      (bsLangPolyB p aK bK z).eval S = 0 →
      z ^ 3 + aK * z + bK ≠ 0 →
      ∃ (Q : ((shortWeierstrass a b).toAffine.baseChange K).Point)
        (hP : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular z (S ^ p - S)),
        affPointX Q = Y ∧
        langPt (a := a) (b := b) K Q = WeierstrassCurve.Affine.Point.some z (S ^ p - S) hP) := by
  intro aK bK
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have h2half : 2 * ((p - 1) / 2) + 1 = p := by rcases hp_odd with ⟨m, rfl⟩; omega
  have hWK_eq : (shortWeierstrass a b).toAffine.baseChange K = (shortWeierstrass aK bK).toAffine := by
    have hbase : (shortWeierstrass a b).baseChange K = shortWeierstrass aK bK := by
      unfold shortWeierstrass WeierstrassCurve.baseChange WeierstrassCurve.map
      simp [aK, bK]
    exact congrArg WeierstrassCurve.toAffine hbase
  have hΔK : ((shortWeierstrass a b).toAffine.baseChange K).Δ ≠ 0 := by
    have hmap : ((shortWeierstrass a b).toAffine.baseChange K).Δ =
        algebraMap (ZMod p) K (shortWeierstrass a b).Δ := by
      rw [hWK_eq]
      change (shortWeierstrass aK bK).Δ = algebraMap (ZMod p) K (shortWeierstrass a b).Δ
      rw [shortWeierstrass_Δ, shortWeierstrass_Δ]
      simp only [aK, bK, map_neg, map_mul, map_add, map_pow, map_ofNat]
    rw [hmap]
    exact (map_ne_zero (algebraMap (ZMod p) K)).mpr hΔ
  have hnegY : ∀ x y : K, ((shortWeierstrass a b).toAffine.baseChange K).negY x y = -y := fun x y => by
    rw [hWK_eq]; exact shortWeierstrass_negY aK bK x y
  have haddX : ∀ x₁ x₂ ℓ : K, ((shortWeierstrass a b).toAffine.baseChange K).addX x₁ x₂ ℓ =
      ℓ ^ 2 - x₁ - x₂ := fun x₁ x₂ ℓ => by
    rw [hWK_eq]; exact shortWeierstrass_addX aK bK x₁ x₂ ℓ
  have haddY : ∀ x₁ x₂ y₁ ℓ : K, ((shortWeierstrass a b).toAffine.baseChange K).addY x₁ x₂ y₁ ℓ =
      -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := fun x₁ x₂ y₁ ℓ => by
    rw [hWK_eq]; exact shortWeierstrass_addY aK bK x₁ x₂ y₁ ℓ
  have heq_iff : ∀ x y : K,
      ((shortWeierstrass a b).toAffine.baseChange K).Equation x y ↔ y ^ 2 = x ^ 3 + aK * x + bK := fun x y => by
    rw [hWK_eq]; exact shortWeierstrass_equation_iff aK bK x y
  have hlang_some : ∀ {Y W : K} (hQ : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular Y W),
      Y ^ p ≠ Y →
      let ℓ := (W ^ p + W) / (Y ^ p - Y)
      let z := ℓ ^ 2 - Y ^ p - Y
      let yz := ℓ * (Y ^ p - z) - W ^ p
      ∃ hP, langPt (a := a) (b := b) K (WeierstrassCurve.Affine.Point.some Y W hQ) =
        WeierstrassCurve.Affine.Point.some z yz hP := by
    intro Y W hQ hYp ℓ z yz
    unfold langPt
    rw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_add_neg]
    dsimp only [frobPt]
    rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.neg_some]
    have hx_ne : frobAlgHom p K Y ≠ Y := hYp
    rw [WeierstrassCurve.Affine.Point.add_some (fun h => hx_ne h.1)]
    have hsl : ((shortWeierstrass a b).toAffine.baseChange K).slope (frobAlgHom p K Y) Y
        (frobAlgHom p K W) (((shortWeierstrass a b).toAffine.baseChange K).negY Y W) = ℓ := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, hnegY, frobAlgHom_apply, frobAlgHom_apply,
        sub_neg_eq_add]
    have hX : ((shortWeierstrass a b).toAffine.baseChange K).addX (frobAlgHom p K Y) Y ℓ = z := by
      rw [haddX, frobAlgHom_apply]
    have hY : ((shortWeierstrass a b).toAffine.baseChange K).addY (frobAlgHom p K Y) Y
        (frobAlgHom p K W) ℓ = yz := by
      rw [haddY, frobAlgHom_apply, frobAlgHom_apply]
      dsimp only [yz, z]; ring
    generalize_proofs hP_add
    have hP_z : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular z yz := by
      rwa [hsl, hX, hY] at hP_add
    exact ⟨hP_z, by simp only [hsl, hX, hY]⟩
  refine ⟨?_, ?_⟩
  · -- Direction 1: `langPt (.some Y W) = .some z yz` implies `U_z(Y) = 0` and exact `yz`:
    intro Y W z yz hQ hP hYp hlang
    obtain ⟨hP', hEq⟩ := hlang_some hQ hYp
    rw [hEq] at hlang
    have hz_eq : ((W ^ p + W) / (Y ^ p - Y)) ^ 2 - Y ^ p - Y = z := congrArg affPointX hlang
    have hyz_eq : ((W ^ p + W) / (Y ^ p - Y)) * (Y ^ p - (((W ^ p + W) / (Y ^ p - Y)) ^ 2 - Y ^ p - Y)) - W ^ p = yz :=
      congrArg affPointY hlang
    have hW2 : W ^ 2 = (bsWeierstrassH aK bK).eval Y := by
      unfold bsWeierstrassH; simp [(heq_iff Y W).mp hQ.1]
    have hWp : W ^ p = W * (bsWeierstrassH aK bK).eval Y ^ ((p - 1) / 2) := by
      rw [← hW2, ← pow_mul, ← pow_succ', h2half]
    have hden2 : (Y ^ p - Y) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hYp)
    refine ⟨?_, ?_⟩
    · unfold bsLangPolyU
      simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_one, eval_C, eval_X]
      have hnum : (W ^ p + W) ^ 2 = (bsWeierstrassH aK bK).eval Y *
          ((bsWeierstrassH aK bK).eval Y ^ ((p - 1) / 2) + 1) ^ 2 := by
        rw [hWp, ← mul_add_one, mul_pow, hW2]
      rw [← hnum]
      have h1 : (W ^ p + W) ^ 2 / (Y ^ p - Y) ^ 2 = z + Y ^ p + Y := by
        rw [← div_pow]; linear_combination hz_eq
      have h2 := (div_eq_iff hden2).mp h1
      linear_combination h2
    · rw [← hz_eq]; exact hyz_eq.symm
  · -- Direction 2: `U_z(Y) = 0 ∧ B_z(S) = 0 ∧ H(z) ≠ 0` lifts to a genuine `Q ∈ W(K)` with `langPt Q = (z, S^p - S)`!
    intro z Y S hYp hUz hBz hHz
    have haK : aK ^ p = aK := by dsimp only [aK]; rw [← map_pow, ZMod.pow_card]
    have hbK : bK ^ p = bK := by dsimp only [bK]; rw [← map_pow, ZMod.pow_card]
    set h : K := (bsWeierstrassH aK bK).eval Y
    set s : K := h ^ ((p - 1) / 2)
    set lam0 : K := (s + 1) / (Y ^ p - Y)
    set R : K := lam0 * (Y ^ p - z) - s
    have hden : Y ^ p - Y ≠ 0 := sub_ne_zero.mpr hYp
    have hden2 : (Y ^ p - Y) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have hh_eval : h = Y ^ 3 + aK * Y + bK := by dsimp only [h, bsWeierstrassH]; simp
    have hHz_eval : (bsWeierstrassH aK bK).eval z = z ^ 3 + aK * z + bK := by
      unfold bsWeierstrassH; simp
    -- Universal ordinate-square identity `h * R² = H(z)`:
    have hhs2 : h * s ^ 2 = (Y ^ p) ^ 3 + aK * Y ^ p + bK := by
      have h1 : h * s ^ 2 = h ^ p := by
        dsimp only [s]; rw [← pow_mul, mul_comm ((p - 1) / 2) 2, ← pow_succ', h2half]
      have h2 : h ^ p = (Y ^ p) ^ 3 + aK * Y ^ p + bK := by
        rw [hh_eval, add_pow_char, add_pow_char, mul_pow, haK, hbK, ← pow_mul, mul_comm 3 p, pow_mul]
      exact h1.trans h2
    have hs_def : s + 1 = lam0 * (Y ^ p - Y) := by dsimp only [lam0]; exact (div_mul_cancel₀ _ hden).symm
    have ha_id : h * (s - 1) * lam0 = (Y ^ p) ^ 2 + Y ^ p * Y + Y ^ 2 + aK := by
      have hdiff : h * (s - 1) * (s + 1) = (Y ^ p - Y) * ((Y ^ p) ^ 2 + Y ^ p * Y + Y ^ 2 + aK) := by
        linear_combination hhs2 - hh_eval
      rw [hs_def] at hdiff
      exact mul_left_cancel₀ hden (by linear_combination hdiff)
    have hz_id : z = h * lam0 ^ 2 - Y ^ p - Y := by
      unfold bsLangPolyU at hUz
      simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_one, eval_C, eval_X] at hUz
      have h1 : h * (lam0 * (Y ^ p - Y)) ^ 2 = (z + Y ^ p + Y) * (Y ^ p - Y) ^ 2 := by
        rw [← hs_def]; exact sub_eq_zero.mp hUz
      have h3 : h * lam0 ^ 2 = z + Y ^ p + Y := mul_left_cancel₀ hden2 (by linear_combination h1)
      linear_combination -h3
    have hid : h * R ^ 2 = z ^ 3 + aK * z + bK := by
      have hs_sub : s = lam0 * (Y ^ p - Y) - 1 := by linear_combination hs_def
      have ha_sub : aK = h * (s - 1) * lam0 - (Y ^ p) ^ 2 - Y ^ p * Y - Y ^ 2 := by
        linear_combination -ha_id
      have hb_sub : bK = h - Y ^ 3 - aK * Y := by linear_combination -hh_eval
      dsimp only [R]; rw [hb_sub, hz_id, ha_sub, hs_sub]; ring
    have hR_ne : R ≠ 0 := fun h0 => hHz (by rw [← hid, h0, zero_pow two_ne_zero, mul_zero])
    have hS_sq : (S ^ p - S) ^ 2 = z ^ 3 + aK * z + bK := by
      unfold bsLangPolyB at hBz
      simp only [eval_sub, eval_pow, eval_X, eval_C, hHz_eval] at hBz
      exact sub_eq_zero.mp hBz
    let W : K := (S ^ p - S) / R
    have hW2 : W ^ 2 = Y ^ 3 + aK * Y + bK := by
      dsimp only [W]
      rw [div_pow, hS_sq, ← hid, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR_ne), hh_eval]
    have hQ_ns : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular Y W :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔK).mp ((heq_iff Y W).mpr hW2)
    have hP_ns : ((shortWeierstrass a b).toAffine.baseChange K).Nonsingular z (S ^ p - S) :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔK).mp ((heq_iff z (S ^ p - S)).mpr hS_sq)
    have hW2h : W ^ 2 = h := hW2.trans hh_eval.symm
    have hWp : W ^ p = W * s := by
      dsimp only [s]; rw [← hW2h, ← pow_mul, ← pow_succ', h2half]
    have hlam : (W ^ p + W) / (Y ^ p - Y) = W * lam0 := by
      dsimp only [lam0]; rw [hWp, ← mul_add_one, mul_div_assoc]
    obtain ⟨hP', hEq⟩ := hlang_some hQ_ns hYp
    have hx_eq : ((W ^ p + W) / (Y ^ p - Y)) ^ 2 - Y ^ p - Y = z := by
      rw [hlam, mul_pow, hW2, ← hh_eval, hz_id]
    have hy_eq : ((W ^ p + W) / (Y ^ p - Y)) * (Y ^ p - z) - W ^ p = S ^ p - S := by
      rw [hlam, hWp]
      calc W * lam0 * (Y ^ p - z) - W * s = W * R := by dsimp only [R]; ring
        _ = S ^ p - S := div_mul_cancel₀ _ hR_ne
    refine ⟨WeierstrassCurve.Affine.Point.some Y W hQ_ns, hP_ns, rfl, ?_⟩
    rw [hEq]
    simp only [hx_eq, hy_eq]

/-- `[ADVANCE]` **Bombieri's Exact Galois-Twist Cancellation Theorem (100% Unconditional!):**
Given ANY finite twist group/index set `ι`, real twist point counts `N : ι → ℝ` bounded above by
`M` (`∀ g, N g ≤ M`), and ANY nontrivial unit-modulus character `χ : ι → ℂ` (`∑ g, χ g = 0`):
1. **Two-Sided Character-Sum Bound:** `‖∑ g, (N g : ℂ) * χ g‖ ≤ |ι| * M - ∑ g, N g`;
2. **One-Sided Lower Bound on Every Twist:** `(∑ g, N g) - (|ι| - 1) * M ≤ N g₀`!
*(This converts Bombieri's one-sided upper bound on EVERY Galois twist into BOTH the two-sided
character-sum bound AND the one-sided lower bound `N_m(1) ≥ p^m - C p^{m/2}` needed for
Dirichlet simultaneous-approximation descent!)* -/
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
        _ = ((Finset.univ.erase g₀).card : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * M := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ]
    linarith

end Section4CLangFrobeniusSequence

/-! ## Section 5: Bombieri–Stepanov Step 3 — Power-Sum Root Descent (Two-Sided Cesàro &
    One-Sided Dirichlet Simultaneous Approximation on `d₀ k`), Master Assembly Isolating
    the Sharpest Remaining Fence, & `#print axioms` Audit -/

section Section5Step3PowerSumDescent

open scoped Classical

/-- `[ADVANCE]` **Bombieri–Stepanov Step 3A — Two-Sided Cesàro Power-Sum Root Descent on
ANY Arithmetic Progression `m = d₀ * k` (`d₀ ≥ 1`, `k ≥ k₀`):**
If a finite multiset `R : Multiset ℂ` satisfies
`‖(R.map fun ω => ω ^ (d₀ * k)).sum‖ ≤ A * (Real.sqrt p) ^ (d₀ * k)` for all `k ≥ k₀`,
then EVERY `ω ∈ R` satisfies `‖ω‖ ≤ Real.sqrt p`, and hence at `m = 1`:
`‖(R.map fun ω => ω).sum‖ ≤ R.card * Real.sqrt p` (ZERO loss from `A`, `d₀`, or `k₀`!)! -/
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
      dsimp only [z]
      rw [norm_div, norm_pow, hθ_norm]
      exact (div_le_one (by positivity)).mpr
        (pow_le_pow_left₀ (norm_nonneg _) (hω₀_max ω (Multiset.mem_toFinset.mpr hω)) d₀)
    have hz_ω₀ : z ω₀ = 1 := div_self hθ_ne
    set R₁ := R.filter (fun ω => z ω = 1)
    set R₂ := R.filter (fun ω => z ω ≠ 1)
    have hR_split : R = R₁ + R₂ := (Multiset.filter_add_not (fun ω => z ω = 1) R).symm
    have hR₁_pos : 1 ≤ R₁.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨ω₀, Multiset.mem_filter.mpr ⟨hω₀_mem, hz_ω₀⟩⟩
    set B : ℝ := (R₂.map fun ω => 2 / ‖z ω - 1‖).sum
    have hB_nn : 0 ≤ B := Multiset.sum_nonneg fun x hx => by
      obtain ⟨ω, _, rfl⟩ := Multiset.mem_map.mp hx; positivity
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
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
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
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
      have hsplit_eq : ∑ j ∈ Finset.range N, (R.map fun ω => (z ω) ^ (k₀ + j)).sum =
          (R₁.card : ℂ) * (N : ℂ) + (R₂.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum := by
        rw [hswap, hR_split, Multiset.map_add, Multiset.sum_add]
        congr 1
        have h1 : R₁.map (fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)) =
            Multiset.replicate R₁.card (N : ℂ) := by
          refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy => ?_⟩
          obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hy
          rw [(Multiset.mem_filter.mp hω).2]
          simp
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
        rw [sub_neg_eq_add, norm_neg, h1] at h2
        linarith
      linarith
    set N₀ : ℕ := Nat.ceil (B + A * r ^ k₀ / (1 - r)) + 1
    have hcontra := hN_bound N₀
    have hR1_ge : (1 : ℝ) ≤ (R₁.card : ℝ) := Nat.one_le_cast.mpr hR₁_pos
    have hN0_gt : B + A * r ^ k₀ / (1 - r) < (N₀ : ℝ) := by
      have hceil := Nat.le_ceil (B + A * r ^ k₀ / (1 - r))
      dsimp only [N₀]; push_cast; linarith
    have hmul_ge : (N₀ : ℝ) ≤ (R₁.card : ℝ) * (N₀ : ℝ) := by
      have hN0_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
      nlinarith
    linarith
  refine ⟨hroots, ?_⟩
  have hms_norm : ∀ S : Multiset ℂ, (∀ ω ∈ S, ‖ω‖ ≤ Real.sqrt (p : ℝ)) →
      ‖(S.map fun ω => ω).sum‖ ≤ (S.card : ℝ) * Real.sqrt (p : ℝ) := by
    intro S hS
    induction S using Multiset.induction with
    | empty => simp
    | cons ω s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hS ω (Multiset.mem_cons_self _ _)
      have h2 := ih fun u hu => hS u (Multiset.mem_cons_of_mem hu)
      calc ‖ω + (s.map fun ω => ω).sum‖ ≤ ‖ω‖ + ‖(s.map fun ω => ω).sum‖ := norm_add_le _ _
        _ ≤ Real.sqrt (p : ℝ) + (s.card : ℝ) * Real.sqrt (p : ℝ) := add_le_add h1 h2
        _ = ((s.card : ℝ) + 1) * Real.sqrt (p : ℝ) := by ring
  exact hms_norm R hroots

/-- Helper: elementary `11 × 11` box-pigeonhole Dirichlet simultaneous approximation on the unit
circle in `ℂ` (zero `Real.arg`, zero trigonometry!): for ANY finite set `D ⊆ ℂ` of unit-modulus
complex numbers, there exists `s ≥ 1` such that `∀ u ∈ D, ‖u ^ s - 1‖ ≤ 1 / 2`! -/
private lemma dirichlet_unit_circle_simultaneous_approx
    (D : Finset ℂ) (hu : ∀ u ∈ D, ‖u‖ = 1) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ u ∈ D, ‖u ^ s - 1‖ ≤ 1 / 2 := by
  let box : ℂ → Fin 11 × Fin 11 := fun z =>
    (⟨min 10 (Nat.floor (5 * (z.re + 1))), by omega⟩,
     ⟨min 10 (Nat.floor (5 * (z.im + 1))), by omega⟩)
  have hbox_close : ∀ z₁ z₂ : ℂ, ‖z₁‖ = 1 → ‖z₂‖ = 1 → box z₁ = box z₂ → ‖z₁ - z₂‖ ≤ 1 / 2 := by
    intro z₁ z₂ hz1 hz2 hbeq
    have hre1 : -1 ≤ z₁.re ∧ z₁.re ≤ 1 := by
      have h := Complex.abs_re_le_norm z₁; rw [hz1] at h; exact abs_le.mp h
    have him1 : -1 ≤ z₁.im ∧ z₁.im ≤ 1 := by
      have h := Complex.abs_im_le_norm z₁; rw [hz1] at h; exact abs_le.mp h
    have hre2 : -1 ≤ z₂.re ∧ z₂.re ≤ 1 := by
      have h := Complex.abs_re_le_norm z₂; rw [hz2] at h; exact abs_le.mp h
    have him2 : -1 ≤ z₂.im ∧ z₂.im ≤ 1 := by
      have h := Complex.abs_im_le_norm z₂; rw [hz2] at h; exact abs_le.mp h
    have hcoord_close : ∀ x₁ x₂ : ℝ, -1 ≤ x₁ → x₁ ≤ 1 → -1 ≤ x₂ → x₂ ≤ 1 →
        min 10 (Nat.floor (5 * (x₁ + 1))) = min 10 (Nat.floor (5 * (x₂ + 1))) →
        |x₁ - x₂| ≤ 1 / 5 := by
      intro x₁ x₂ hx1lo hx1hi hx2lo hx2hi hmin
      have h1_le : Nat.floor (5 * (x₁ + 1)) ≤ 10 := Nat.floor_le_of_le (by push_cast; linarith)
      have h2_le : Nat.floor (5 * (x₂ + 1)) ≤ 10 := Nat.floor_le_of_le (by push_cast; linarith)
      rw [min_eq_right h1_le, min_eq_right h2_le] at hmin
      have h1a := Nat.floor_le (by linarith : (0 : ℝ) ≤ 5 * (x₁ + 1))
      have h1b := Nat.lt_floor_add_one (5 * (x₁ + 1))
      have h2a := Nat.floor_le (by linarith : (0 : ℝ) ≤ 5 * (x₂ + 1))
      have h2b := Nat.lt_floor_add_one (5 * (x₂ + 1))
      rw [hmin] at h1a h1b
      rw [abs_le]
      constructor <;> linarith
    have hre_eq : min 10 (Nat.floor (5 * (z₁.re + 1))) = min 10 (Nat.floor (5 * (z₂.re + 1))) :=
      congrArg (fun p : Fin 11 × Fin 11 => p.1.val) hbeq
    have him_eq : min 10 (Nat.floor (5 * (z₁.im + 1))) = min 10 (Nat.floor (5 * (z₂.im + 1))) :=
      congrArg (fun p : Fin 11 × Fin 11 => p.2.val) hbeq
    have hdre : |z₁.re - z₂.re| ≤ 1 / 5 := hcoord_close z₁.re z₂.re hre1.1 hre1.2 hre2.1 hre2.2 hre_eq
    have hdim : |z₁.im - z₂.im| ≤ 1 / 5 := hcoord_close z₁.im z₂.im him1.1 him1.2 him2.1 him2.2 him_eq
    have hsq_re : (z₁.re - z₂.re) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdre 2
    have hsq_im : (z₁.im - z₂.im) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdim 2
    have hnsq : ‖z₁ - z₂‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith
    nlinarith [norm_nonneg (z₁ - z₂)]
  let N := Fintype.card (D → Fin 11 × Fin 11)
  let f : Fin (N + 1) → (D → Fin 11 × Fin 11) := fun t u => box (u.1 ^ t.val)
  have hlt : Fintype.card (D → Fin 11 × Fin 11) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self N
  obtain ⟨t₁, t₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval_ne : t₁.val ≠ t₂.val := fun e => hne (Fin.ext e)
  have hstep : ∀ (a b : ℕ), a < b → (∀ u : D, box (u.1 ^ a) = box (u.1 ^ b)) →
      ∃ s : ℕ, 1 ≤ s ∧ ∀ u ∈ D, ‖u ^ s - 1‖ ≤ 1 / 2 := by
    intro a b hab heq
    refine ⟨b - a, by omega, fun u huD => ?_⟩
    have hclose := hbox_close (u ^ a) (u ^ b)
      (by rw [norm_pow, hu u huD, one_pow])
      (by rw [norm_pow, hu u huD, one_pow])
      (heq ⟨u, huD⟩)
    have hfac : u ^ b - u ^ a = u ^ a * (u ^ (b - a) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hab.le]
    have hnorm_eq : ‖u ^ (b - a) - 1‖ = ‖u ^ a - u ^ b‖ := by
      rw [norm_sub_rev (u ^ a) (u ^ b), hfac, norm_mul, norm_pow, hu u huD, one_pow, one_mul]
    rw [hnorm_eq]
    exact hclose
  rcases lt_or_gt_of_ne hval_ne with hlt' | hgt'
  · exact hstep t₁.val t₂.val hlt' (fun u => congrFun hfeq u)
  · exact hstep t₂.val t₁.val hgt' (fun u => (congrFun hfeq u).symm)

/-- `[ADVANCE]` **Bombieri–Stepanov Step 3B — ONE-SIDED Dirichlet Simultaneous-Approximation
Power-Sum Root Descent on ANY Arithmetic Progression `m = d₀ * k` (`d₀ ≥ 1`, `k ≥ k₀`):**
Even with ONLY the **ONE-SIDED** real upper bound
`((R.map fun ω => ω ^ (d₀ * k)).sum).re ≤ A * (Real.sqrt p) ^ (d₀ * k)` for all `k ≥ k₀`
(such as arises directly from Bombieri's Galois-twist inequality `p^m ≤ N_m(1) + C p^{m/2}`
as used in Bombieri 1973 and `evtrapper` Note 2 §2.2!):
EVERY `ω ∈ R` satisfies **`‖ω‖ ≤ Real.sqrt p`**, recovering the sharp `m = 1` bound
**`‖(R.map fun ω => ω).sum‖ ≤ R.card * Real.sqrt p`** with ZERO loss from `A`, `d₀`, or `k₀`! -/
theorem norm_le_sqrt_of_one_sided_power_sum_bound
    (R : Multiset ℂ) {p d₀ : ℕ} (hp_pos : 0 < p) (hd₀ : 1 ≤ d₀) (A : ℝ) (k₀ : ℕ)
    (hbound : ∀ k ≥ k₀,
      ((R.map fun ω => ω ^ (d₀ * k)).sum).re ≤ A * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) :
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
    set S := R.filter (fun ω => ‖ω‖ = M)
    set T := R.filter (fun ω => ‖ω‖ ≠ M)
    have hR_split : R = S + T := (Multiset.filter_add_not (fun ω => ‖ω‖ = M) R).symm
    have hS_pos : 1 ≤ S.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨ω₀, Multiset.mem_filter.mpr ⟨hω₀_mem, rfl⟩⟩
    -- Strict sub-maximal radius `M' < M` bounding every `ω ∈ T`:
    have hM'_ex : ∃ M' : ℝ, 0 ≤ M' ∧ M' < M ∧ ∀ ω ∈ T, ‖ω‖ ≤ M' := by
      by_cases hT : T.toFinset.Nonempty
      · obtain ⟨ω₁, hω₁_fs, hω₁_max⟩ := Finset.exists_max_image T.toFinset (fun ω => ‖ω‖) hT
        have hω₁_T : ω₁ ∈ T := Multiset.mem_toFinset.mp hω₁_fs
        have hω₁_R : ω₁ ∈ R := (Multiset.mem_filter.mp hω₁_T).1
        have hω₁_ne : ‖ω₁‖ ≠ M := (Multiset.mem_filter.mp hω₁_T).2
        have hω₁_le : ‖ω₁‖ ≤ M := hω₀_max ω₁ (Multiset.mem_toFinset.mpr hω₁_R)
        exact ⟨‖ω₁‖, norm_nonneg _, lt_of_le_of_ne hω₁_le hω₁_ne,
          fun ω hω => hω₁_max ω (Multiset.mem_toFinset.mpr hω)⟩
      · refine ⟨0, le_rfl, hM_pos, fun ω hω => ?_⟩
        exact (hT ⟨ω, Multiset.mem_toFinset.mpr hω⟩).elim
    obtain ⟨M', hM'_nn, hM'_lt, hT_le⟩ := hM'_ex
    set ρ : ℝ := max (M' / M) (Real.sqrt (p : ℝ) / M)
    have hρ_nn : 0 ≤ ρ := le_trans (by positivity) (le_max_left _ _)
    have hρ_lt : ρ < 1 := max_lt ((div_lt_one hM_pos).mpr hM'_lt) ((div_lt_one hM_pos).mpr hM_gt)
    -- Pick `K_big ≥ max 1 k₀` so `(|T| + |A|) * ρ ^ K_big < 1 / 2`:
    set C_err : ℝ := (T.card : ℝ) + |A| + 1
    have hC_pos : 0 < C_err := by positivity
    obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 / 2) / C_err by positivity) hρ_lt
    set K_big : ℕ := max (max 1 k₀) K₁
    have hK_ge1 : 1 ≤ K_big := le_trans (le_max_left 1 k₀) (le_max_left _ _)
    have hK_gek0 : k₀ ≤ K_big := le_trans (le_max_right 1 k₀) (le_max_left _ _)
    have hK_geK1 : K₁ ≤ K_big := le_max_right _ _
    -- Apply box-pigeonhole Dirichlet simultaneous approximation to `D = {ω^{d₀ * K_big} / M^{d₀ * K_big} | ω ∈ S}`:
    let u : ℂ → ℂ := fun ω => ω ^ d₀ / ((M : ℂ) ^ d₀)
    have hu_norm : ∀ ω ∈ S, ‖u ω‖ = 1 := fun ω hω => by
      dsimp only [u]
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
        (Multiset.mem_filter.mp hω).2, div_self (pow_ne_zero d₀ hM_pos.ne')]
    let D : Finset ℂ := S.toFinset.image (fun ω => (u ω) ^ K_big)
    have hD_norm : ∀ z ∈ D, ‖z‖ = 1 := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
      rw [norm_pow, hu_norm ω (Multiset.mem_toFinset.mp hω), one_pow]
    obtain ⟨s, hs1, hs_approx⟩ := dirichlet_unit_circle_simultaneous_approx D hD_norm
    set k : ℕ := K_big * s
    have hk_gek0 : k₀ ≤ k := le_trans hK_gek0 (Nat.le_mul_of_pos_right K_big (by omega))
    have hk_geK1 : K₁ ≤ d₀ * k := by
      have h1 : K₁ ≤ k := le_trans hK_geK1 (Nat.le_mul_of_pos_right K_big (by omega))
      exact le_trans h1 (Nat.le_mul_of_pos_left k (by omega))
    -- 1. Lower bound on `((S.map (· ^ (d₀ * k))).sum).re ≥ (1/2) * M ^ (d₀ * k)`:
    have hS_re_ge : ∀ ω ∈ S, (1 / 2 : ℝ) * M ^ (d₀ * k) ≤ (ω ^ (d₀ * k)).re := fun ω hω => by
      have hclose : ‖(u ω) ^ k - 1‖ ≤ 1 / 2 := by
        have hmem : (u ω) ^ K_big ∈ D := Finset.mem_image.mpr ⟨ω, Multiset.mem_toFinset.mpr hω, rfl⟩
        have h := hs_approx ((u ω) ^ K_big) hmem
        rwa [← pow_mul] at h
      have hre_ge : (1 / 2 : ℝ) ≤ ((u ω) ^ k).re := by
        have h1 : 1 - ((u ω) ^ k).re ≤ ‖(u ω) ^ k - 1‖ := by
          have h2 := Complex.abs_re_le_norm (1 - (u ω) ^ k)
          rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at h2
          exact (le_abs_self _).trans h2
        linarith
      have hω_eq : ω ^ (d₀ * k) = ((M ^ (d₀ * k) : ℝ) : ℂ) * (u ω) ^ k := by
        dsimp only [u]
        rw [div_pow, ← pow_mul, ← pow_mul]
        have hM_ne : ((M : ℂ) ^ (d₀ * k)) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hM_pos.ne')
        rw [Complex.ofReal_pow, mul_div_cancel₀ _ hM_ne]
      rw [hω_eq, Complex.re_ofReal_mul]
      have hMpow_nn : 0 ≤ M ^ (d₀ * k) := pow_nonneg hM_pos.le _
      nlinarith
    have hS_sum_ge : (1 / 2 : ℝ) * M ^ (d₀ * k) ≤ ((S.map fun ω => ω ^ (d₀ * k)).sum).re := by
      have hms_re : ∀ U : Multiset ℂ, (∀ ω ∈ U, (1 / 2 : ℝ) * M ^ (d₀ * k) ≤ (ω ^ (d₀ * k)).re) →
          (U.card : ℝ) * ((1 / 2 : ℝ) * M ^ (d₀ * k)) ≤ ((U.map fun ω => ω ^ (d₀ * k)).sum).re := by
        intro U hU
        induction U using Multiset.induction with
        | empty => simp
        | cons ω u' ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one, Complex.add_re]
          have h1 := hU ω (Multiset.mem_cons_self _ _)
          have h2 := ih fun x hx => hU x (Multiset.mem_cons_of_mem hx)
          linarith
      have h1 := hms_re S hS_re_ge
      have hS_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hS_pos
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * M ^ (d₀ * k) := by positivity
      nlinarith
    -- 2. Upper bound on `|((T.map (· ^ (d₀ * k))).sum).re| ≤ T.card * M' ^ (d₀ * k)`:
    have hT_sum_le : -((T.card : ℝ) * M' ^ (d₀ * k)) ≤ ((T.map fun ω => ω ^ (d₀ * k)).sum).re := by
      have hms_le : ∀ U : Multiset ℂ, (∀ ω ∈ U, ‖ω‖ ≤ M') →
          ‖(U.map fun ω => ω ^ (d₀ * k)).sum‖ ≤ (U.card : ℝ) * M' ^ (d₀ * k) := by
        intro U hU
        induction U using Multiset.induction with
        | empty => simp
        | cons ω u' ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one]
          have h1 : ‖ω ^ (d₀ * k)‖ ≤ M' ^ (d₀ * k) := by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hU ω (Multiset.mem_cons_self _ _)) _
          have h2 := ih fun x hx => hU x (Multiset.mem_cons_of_mem hx)
          calc ‖ω ^ (d₀ * k) + (u'.map fun ω => ω ^ (d₀ * k)).sum‖
              ≤ ‖ω ^ (d₀ * k)‖ + ‖(u'.map fun ω => ω ^ (d₀ * k)).sum‖ := norm_add_le _ _
            _ ≤ M' ^ (d₀ * k) + (u'.card : ℝ) * M' ^ (d₀ * k) := add_le_add h1 h2
            _ = ((u'.card : ℝ) + 1) * M' ^ (d₀ * k) := by ring
      have h1 := Complex.abs_re_le_norm ((T.map fun ω => ω ^ (d₀ * k)).sum)
      have h2 := (abs_le.mp (h1.trans (hms_le T hT_le))).1
      exact h2
    -- 3. Combine with `hbound k hk_gek0` and divide by `M ^ (d₀ * k) > 0`!
    have htot := hbound k hk_gek0
    rw [hR_split, Multiset.map_add, Multiset.sum_add, Complex.add_re] at htot
    have hineq : (1 / 2 : ℝ) * M ^ (d₀ * k) ≤
        (T.card : ℝ) * M' ^ (d₀ * k) + |A| * (Real.sqrt (p : ℝ)) ^ (d₀ * k) := by
      have hA_le : A * (Real.sqrt (p : ℝ)) ^ (d₀ * k) ≤ |A| * (Real.sqrt (p : ℝ)) ^ (d₀ * k) :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
      linarith
    have hMpow_pos : 0 < M ^ (d₀ * k) := pow_pos hM_pos _
    have hdiv : (1 / 2 : ℝ) ≤
        (T.card : ℝ) * (M' / M) ^ (d₀ * k) + |A| * (Real.sqrt (p : ℝ) / M) ^ (d₀ * k) := by
      rw [div_pow, div_pow]
      have h1 := div_le_div_of_nonneg_right hineq hMpow_pos.le
      rw [mul_div_cancel_right₀ _ hMpow_pos.ne', add_div, mul_div_assoc, mul_div_assoc] at h1
      exact h1
    have hρ_bound :
        (T.card : ℝ) * (M' / M) ^ (d₀ * k) + |A| * (Real.sqrt (p : ℝ) / M) ^ (d₀ * k) ≤
          C_err * ρ ^ (d₀ * k) := by
      have h1 : (M' / M) ^ (d₀ * k) ≤ ρ ^ (d₀ * k) :=
        pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
      have h2 : (Real.sqrt (p : ℝ) / M) ^ (d₀ * k) ≤ ρ ^ (d₀ * k) :=
        pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
      have h3 : (T.card : ℝ) * (M' / M) ^ (d₀ * k) ≤ (T.card : ℝ) * ρ ^ (d₀ * k) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have h4 : |A| * (Real.sqrt (p : ℝ) / M) ^ (d₀ * k) ≤ |A| * ρ ^ (d₀ * k) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h5 : 0 ≤ ρ ^ (d₀ * k) := pow_nonneg hρ_nn _
      dsimp only [C_err]
      linarith
    have hρ_pow_le : ρ ^ (d₀ * k) ≤ ρ ^ K₁ :=
      pow_le_pow_of_le_one hρ_nn hρ_lt.le hk_geK1
    have hfinal_lt : C_err * ρ ^ (d₀ * k) < 1 / 2 := by
      calc C_err * ρ ^ (d₀ * k) ≤ C_err * ρ ^ K₁ := mul_le_mul_of_nonneg_left hρ_pow_le hC_pos.le
        _ < C_err * ((1 / 2) / C_err) := mul_lt_mul_of_pos_left hK₁ hC_pos
        _ = 1 / 2 := mul_div_cancel₀ _ hC_pos.ne'
    linarith
  refine ⟨hroots, ?_⟩
  have hms_norm : ∀ S : Multiset ℂ, (∀ ω ∈ S, ‖ω‖ ≤ Real.sqrt (p : ℝ)) →
      ‖(S.map fun ω => ω).sum‖ ≤ (S.card : ℝ) * Real.sqrt (p : ℝ) := by
    intro S hS
    induction S using Multiset.induction with
    | empty => simp
    | cons ω s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hS ω (Multiset.mem_cons_self _ _)
      have h2 := ih fun u hu => hS u (Multiset.mem_cons_of_mem hu)
      calc ‖ω + (s.map fun ω => ω).sum‖ ≤ ‖ω‖ + ‖(s.map fun ω => ω).sum‖ := norm_add_le _ _
        _ ≤ Real.sqrt (p : ℝ) + (s.card : ℝ) * Real.sqrt (p : ℝ) := add_le_add h1 h2
        _ = ((s.card : ℝ) + 1) * Real.sqrt (p : ℝ) := by ring
  exact hms_norm R hroots

/-- `[ADVANCE]` **Bombieri–Stepanov End-to-End Master Assembly (Explicitly Isolating the
Sharpest Remaining Fence for `HasLangSheafEllipticBound` & `HasLangSheafGenus4Bound`):**
Given ANY character sum `S : ℕ → ℂ` indexed by extension degree `m ≥ 1` (e.g. `B_c^{(m)}` on `C_c`
or `A_α^{(m)}` on `E`) and target `L`-function degree `D` (`D ∈ {3, 4}` for `E1`; `D ∈ {6, 12, 14}`
for `G4`), IF:
1. **(Remaining Fence 1 — `L`-Function Polynomiality):** `∃ R : Multiset ℂ` with `R.card ≤ D`
   and `∀ m ≥ 1, S m = -(R.map fun ω => ω ^ m).sum`, AND
2. **(Remaining Fence 2 — Twist Upper Bound on `m = d₀ * k`, `k ≥ k₀`):** along some progression
   `m = d₀ * k` (`d₀ ≥ 1`, e.g. `d₀ = 2` via `bombieri_stepanov_point_bound_any_genus` on each
   Galois twist `g ∈ ι` of the Lang + Artin–Schreier cover!), there is a finite twist group `ι`
   with twist counts `N_k : ι → ℝ` (`∀ g, N_k g ≤ p ^ (d₀ * k) + C * (√p) ^ (d₀ * k)`),
   base sum `∑ g, N_k g ≥ |ι| * (p ^ (d₀ * k) - C₀ * (√p) ^ (d₀ * k))`, and nontrivial unit
   character `χ_k : ι → ℂ` (`∑ g, χ_k g = 0`) representing `S (d₀ * k) = (1 / |ι|) * ∑ g, N_k g * χ_k g`,
THEN unconditionally (via `galois_twist_upper_to_charSum_and_lower` +
`norm_le_sqrt_of_power_sum_arithProg_bound`) we get the **EXACT SHARP `m = 1` WEIL BOUND**:
**`‖S 1‖ ≤ (D : ℝ) * Real.sqrt p`** (ZERO loss from `C`, `C₀`, `d₀`, `k₀`, or `|ι|`!)! -/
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
    rw [hL_trace (d₀ * k) hdm1, norm_neg] at hS_norm
    exact hS_norm
  have hdesc := (norm_le_sqrt_of_power_sum_arithProg_bound R hp_pos hd₀ (C + C₀) (max 1 k₀) hbound).2
  have hS1 := hL_trace 1 le_rfl
  rw [hS1, norm_neg]
  have hpow1 : (R.map fun ω => ω ^ 1) = R.map (fun ω => ω) := by
    congr 1; ext ω; exact pow_one ω
  rw [hpow1]
  exact hdesc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR_card) (Real.sqrt_nonneg _))

end Section5Step3PowerSumDescent

/-! ## Section 6: `#print axioms` Audit -/

section AxiomAudit

#print axioms shortWeierstrass_card_eq_sum_quadraticChar
#print axioms shortWeierstrass_hasse_bound
#print axioms shortWeierstrass_cofactor_one_of_hasse
#print axioms shortWeierstrass_shift_fiber_le_four
#print axioms weierstrassGroupToFixedGen
#print axioms secp256k1_card_eq_n_and_cofactor_one
#print axioms secp256k1_card_eq_n
#print axioms secp256k1_cubic_no_root
#print axioms secp256k1_all_points_unique_smul_G
#print axioms secp256k1FixedGen
#print axioms secp256k1_concrete_G_weil_transfer_floor
#print axioms smooth_shifted_cubic_prod_not_isSquare
#print axioms langSheafElliptic_alpha0_eta0_unconditional
#print axioms langSheafGenus4_alpha0_beta0_eta0_unconditional
#print axioms langSheafGenus4_pointCount_unconditional
#print axioms secp256k1_concrete_pure_abscissa_E1_G4_unconditional
#print axioms BombieriCurveRing.exists_distinct_degInf_basis
#print axioms BombieriCurveRing.bombieri_frob_linIndep
#print axioms BombieriCurveRing.bombieri_stepanov_point_bound_any_genus
#print axioms EllipticCoordRing.ellBombieri_finrank_eq
#print axioms EllipticCoordRing.bombieri_twisted_elliptic_affine_le
#print axioms EllipticCoordRing.bombieri_elliptic_card_bounds
#print axioms frob_fix_iff_mem_zmod
#print axioms ker_langPt_eq_range_baseChange
#print axioms lang_exact_sequence_of_not_dvd
#print axioms langPt_bridge_to_langPolyU_and_B
#print axioms galois_twist_upper_to_charSum_and_lower
#print axioms norm_le_sqrt_of_power_sum_arithProg_bound
#print axioms norm_le_sqrt_of_one_sided_power_sum_bound
#print axioms bombieri_stepanov_langSheaf_master_assembly

end AxiomAudit

end RhoFloor.Frontier.Track11
