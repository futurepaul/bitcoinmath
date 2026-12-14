module

public import Mathlib
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.Frontier.Track21
public import RhoFloor.Frontier.Track22
public import RhoFloor.Frontier.Track27

/-!
# Track 32 Frontier Formalization:
## Multi-Child BIP-32 `r`-Pole Genus-1 `E1` Sharp Weil Bounds (`|S_r| ≤ (4 m_y + 3 m_x) √p`, ZERO `G4`!) & Unconditional `r`-Child BIP-32 Joint Pseudorandomness / XOR-Parity Circuit Floors on Literal `secp256k1` and `NIST P-521`

Every theorem in this module is **100% UNCONDITIONAL** (zero unproved analytic, primality,
cofactor, `E1`, or `G4` hypotheses; standard Lean foundations strictly within
`[propext, Classical.choice, Quot.sound]`; importing ONLY `Mathlib`,
`RhoFloor.P521UnconditionalECPP` (Ben Carman, PR #2, commit `b46194d`),
`RhoFloor.Frontier.Track21`, `RhoFloor.Frontier.Track22`, and `RhoFloor.Frontier.Track27`).

### Architecture
1. **Section 1 (Front A, Stage 1 — Fence 1):**
   * Translation automorphism `τField` on `FractionRing (EllipticCoordRing L 1 a b)` with exact
     local Laurent equivariance `ιField h2 P (τField h2 Q₀ z) = ιField h2 (P + Q₀) z`.
   * Purely algebraic shift-invariance lemma for finite-pole coordinate sums via `quotTrace_X`
     and `quotTrace_Y` (zero differentials, zero Weil residue theorem).
   * `r`-pole Frobenius-invariant divisor sums on `U = E \ {-S_j}`, closed-point Euler product,
     exact Newton recurrence, unconditional vanishing `c_d = 0` for all `d > 4 m_y + 3 m_x`,
     and `L`-polynomial root extraction (`R.card ≤ 4 m_y + 3 m_x`).
2. **Section 2 (Front A, Stage 2 — Fence 2 & Sharp Weil Assembly):**
   * Multi-pole Lang–Artin–Schreier rational function `F_{R₀, c}` with `t · n` poles of orders
     `d_j ∈ {2, 3}`, single `K`-rational denominator `H`, and numerator `NP0 = H^{mMax} * F_{R₀, c}`.
   * Bundled `RMPSetup` extending Track 21's Multi-Pole Bombieri–Stepanov engine to `t` distinct
     base poles of mixed orders `{2, 3}`, proving the sharp bound `‖S_r‖ ≤ (4 m_y + 3 m_x) √p`
     (exact pole-only exclusion) and `≤ (4 m_y + 3 m_x) √p + (r - m_y - m_x)` (all-`r` exclusion)
     on all smooth curves, all cofactor-1 prime-order curves, literal `secp256k1`, and literal
     `NIST P-521`.
3. **Section 3 (Front B — `r`-Child BIP-32 Quantitative XOR-Bias & Exponential Circuit Floors):**
   * Unconditional `r`-child BIP-32 quantitative XOR-bias, smooth product-sine correlation, and
     unweighted `±1` sign-matrix spectral operator-norm bounds.
   * Universal `r`-child product-sine witness & product-minorant master floor theorem for ALL
     `r ≥ 1`, plus 24 concrete zero-hypothesis instantiations (`r ∈ {2, 3, 4, 8, 16, 32}`) on BOTH
     literal `secp256k1` and literal `NIST P-521`, together with universal bijection transport to
     public-key `xpub` BIP-32 chains and fixed-coefficient MuSig2/FROST multi-nonce XOR parity
     (explicitly instantiated at `r = 2` in the named literal transport flagship).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 2048
set_option linter.concreteInstances false

namespace RhoFloor.Frontier.Track32

open scoped BigOperators Matrix Polynomial
open Finset Polynomial
open RhoFloor.Primality
open RhoFloor.CircuitDefs
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.PTFFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.WeilCharSumEngine
open RhoFloor.FixedGenWeilTransferFloor
open RhoFloor.Secp256k1
open RhoFloor.Frontier.Track21

/-! ## Section 1 (Front A, Stage 1 — Fence 1): Translation Automorphism, Elementary Finite-Pole
    Shift Invariance, `r`-Pole Euler Product / Newton Identities, & `L`-Polynomial Degree
    `D₀ = 4 m_y + 3 m_x` -/

section Section1FrontAFence1

open scoped Classical

local instance instIsDomainE0_t32 {K : Type*} [Field K] {a b : K} :
    IsDomain (EllipticCoordRing K 1 a b) :=
  EllipticCoordRing.isDomain_of_ne_zero one_ne_zero

/-! ### 1A. Translation Automorphism `τField` on `FractionRing (EllipticCoordRing K 1 a b)`
    & Exact Local Laurent Equivariance -/

/-- Extensionality for `K`-algebra homomorphisms out of `EllipticCoordRing K 1 a b`:
two `K`-algebra homs agreeing on `X = ⟨X, 0⟩` and `Y = ⟨0, 1⟩` are equal everywhere. -/
lemma ellAlgHom_ext {K R : Type*} [Field K] [CommRing R] [Algebra K R] {a b : K}
    {φ₁ φ₂ : EllipticCoordRing K 1 a b →ₐ[K] R}
    (hX : φ₁ ⟨X, 0⟩ = φ₂ ⟨X, 0⟩) (hY : φ₁ ⟨0, 1⟩ = φ₂ ⟨0, 1⟩) :
    φ₁ = φ₂ := by
  ext u
  have hpoly : ∀ f : K[X], φ₁ ⟨f, 0⟩ = φ₂ ⟨f, 0⟩ := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hadd : (⟨p + q, 0⟩ : EllipticCoordRing K 1 a b) = ⟨p, 0⟩ + ⟨q, 0⟩ := by
        apply EllipticCoordRing.ext
        · change p + q = p + q; rfl
        · change (0 : K[X]) = 0 + 0; ring
      rw [hadd, map_add, map_add, ihp, ihq]
    | monomial n c =>
      have hpow : ∀ k : ℕ, (⟨X ^ k, 0⟩ : EllipticCoordRing K 1 a b) = ⟨X, 0⟩ ^ k := fun k => by
        induction k with
        | zero =>
          apply EllipticCoordRing.ext
          · change (X : K[X]) ^ 0 = 1; rw [pow_zero]
          · change (0 : K[X]) = 0; rfl
        | succ k ih =>
          rw [pow_succ, pow_succ, ← ih]; apply EllipticCoordRing.ext
          · change X ^ k * X = X ^ k * X + EllipticCoordRing.H 1 a b * 0 * 0; ring
          · change (0 : K[X]) = X ^ k * 0 + 0 * X; ring
      have hmon : (⟨Polynomial.monomial n c, 0⟩ : EllipticCoordRing K 1 a b) = algebraMap K _ c * ⟨X, 0⟩ ^ n := by
        rw [← hpow n, ← Polynomial.C_mul_X_pow_eq_monomial]; apply EllipticCoordRing.ext
        · change C c * X ^ n = C c * X ^ n + EllipticCoordRing.H 1 a b * 0 * 0; ring
        · change (0 : K[X]) = C c * 0 + 0 * X ^ n; ring
      rw [hmon, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, map_pow, map_pow, hX]
  have hdecomp : u = ⟨u.fst, 0⟩ + ⟨0, 1⟩ * ⟨u.snd, 0⟩ := by
    apply EllipticCoordRing.ext
    · change u.fst = u.fst + (0 * u.snd + EllipticCoordRing.H 1 a b * 1 * 0); ring
    · change u.snd = 0 + (0 * 0 + 1 * u.snd); ring
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [map_add, map_add, map_mul, map_mul, hpoly u.fst, hY, hpoly u.snd]

private lemma generic_point_spec {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    let FE := FractionRing (EllipticCoordRing K 1 a b); let Xg : FE := algebraMap (EllipticCoordRing K 1 a b) FE ⟨X, 0⟩
    let Yg : FE := algebraMap (EllipticCoordRing K 1 a b) FE ⟨0, 1⟩
    (shortWeierstrass (algebraMap K FE a) (algebraMap K FE b)).toAffine.Nonsingular Xg Yg := by
  intro FE Xg Yg; rw [shortWeierstrass_nonsingular_iff]
  have hX2 : (⟨X, 0⟩ : EllipticCoordRing K 1 a b) ^ 2 = ⟨X ^ 2, 0⟩ := by
    rw [pow_two]; apply EllipticCoordRing.ext
    · change X * X + EllipticCoordRing.H 1 a b * 0 * 0 = X ^ 2; ring
    · change X * 0 + 0 * X = 0; ring
  have hX3 : (⟨X, 0⟩ : EllipticCoordRing K 1 a b) ^ 3 = ⟨X ^ 3, 0⟩ := by
    rw [pow_succ, hX2]; apply EllipticCoordRing.ext
    · change X ^ 2 * X + EllipticCoordRing.H 1 a b * 0 * 0 = X ^ 3; ring
    · change X ^ 2 * 0 + 0 * X = 0; ring
  have hY2 : (⟨0, 1⟩ : EllipticCoordRing K 1 a b) ^ 2 = ⟨X ^ 3 + C a * X + C b, 0⟩ := by
    rw [pow_two]; apply EllipticCoordRing.ext
    · change (0 : K[X]) * 0 + EllipticCoordRing.H 1 a b * 1 * 1 = X ^ 3 + C a * X + C b; unfold EllipticCoordRing.H; simp
    · change (0 : K[X]) * 1 + 1 * 0 = 0; ring
  refine ⟨?_, Or.inr ?_⟩
  · rw [IsScalarTower.algebraMap_apply K (EllipticCoordRing K 1 a b) FE,
      IsScalarTower.algebraMap_apply K (EllipticCoordRing K 1 a b) FE]
    dsimp only [Xg, Yg]; rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add, hY2, hX3]; congr 1; apply EllipticCoordRing.ext
    · change X ^ 3 + C a * X + C b = (X ^ 3 + (C a * X + EllipticCoordRing.H 1 a b * 0 * 0)) + C b; ring
    · change (0 : K[X]) = (0 + (C a * 0 + 0 * X)) + 0; ring
  · have h2FE : (2 : FE) ≠ 0 := by
      have : (2 : FE) = algebraMap K FE 2 := (map_ofNat (algebraMap K FE) 2).symm; rw [this]; exact (map_ne_zero_iff _ (algebraMap K FE).injective).mpr h2
    have hY_ne : Yg ≠ 0 := by
      intro h0; have h1 : (⟨0, 1⟩ : EllipticCoordRing K 1 a b) = 0 := IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
      exact one_ne_zero (congrArg EllipticCoordRing.snd h1)
    exact mul_ne_zero h2FE hY_ne

/-- Existence and exact local Laurent equivariance of the translation automorphism `τField h2 Q₀`
on `FractionRing (EllipticCoordRing K 1 a b)` induced by `P ↦ P + Q₀`. -/
theorem exists_translation_aut {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (Q₀ : (shortWeierstrass a b).toAffine.Point) :
    ∃ τ : FractionRing (EllipticCoordRing K 1 a b) →ₐ[K] FractionRing (EllipticCoordRing K 1 a b), Function.Injective τ ∧ ∀ (P : (shortWeierstrass a b).toAffine.Point)
        (z : FractionRing (EllipticCoordRing K 1 a b)),
        ιField h2 P (τ z) = ιField h2 (P + Q₀) z := by
  let E0 := EllipticCoordRing K 1 a b; let FE := FractionRing E0; let Xg : FE := algebraMap E0 FE ⟨X, 0⟩; let Yg : FE := algebraMap E0 FE ⟨0, 1⟩
  let Pgen : (shortWeierstrass (algebraMap K FE a) (algebraMap K FE b)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some Xg Yg (generic_point_spec h2 a b)
  let Q₀FE : (shortWeierstrass (algebraMap K FE a) (algebraMap K FE b)).toAffine.Point := shortWeierstrassPointMap (algebraMap K FE) a b Q₀; let Psh := Pgen + Q₀FE
  -- Mapping `Psh` along `ιField h2 P` produces `laurentPt h2 (P + Q₀)`!
  have hmap_Psh : ∀ P : (shortWeierstrass a b).toAffine.Point, castWeierstrassMap (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C])
          (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C])
          (shortWeierstrassPointMap (ιField h2 P).toRingHom (algebraMap K FE a) (algebraMap K FE b))
          Psh =
        laurentPt h2 (P + Q₀) := by
    intro P
    have ha_eq : (ιField h2 P).toRingHom (algebraMap K FE a) = HahnSeries.C a := by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C]
    have hb_eq : (ιField h2 P).toRingHom (algebraMap K FE b) = HahnSeries.C b := by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C]
    dsimp only [Psh]; rw [map_add]
    have h1 : castWeierstrassMap ha_eq hb_eq (shortWeierstrassPointMap (ιField h2 P).toRingHom (algebraMap K FE a) (algebraMap K FE b)) Pgen =
        laurentPt h2 P := by
      obtain ⟨hnsL, hLP⟩ := laurentPt_eq_some h2 P; rw [hLP]
      have hX_im : (ιField h2 P).toRingHom Xg = laurentPtX h2 P := by
        dsimp only [Xg]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ιField_algebraMap, ιRing_X]
      have hY_im : (ιField h2 P).toRingHom Yg = laurentPtY h2 P := by
        dsimp only [Yg]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ιField_algebraMap, ιRing_Y]
      dsimp only [Pgen]; rw [castWeierstrassMap_some ha_eq hb_eq _ _ _ _ _ (by rwa [hX_im, hY_im]) rfl]; simp only [hX_im, hY_im]
    have h2' : castWeierstrassMap ha_eq hb_eq (shortWeierstrassPointMap (ιField h2 P).toRingHom (algebraMap K FE a) (algebraMap K FE b)) Q₀FE =
        shortWeierstrassPointMap (HahnSeries.C : K →+* LaurentSeries K) a b Q₀ := by
      cases Q₀ with
      | zero =>
        change castWeierstrassMap ha_eq hb_eq _ (shortWeierstrassPointMap _ _ _ 0) = shortWeierstrassPointMap _ _ _ 0; simp only [map_zero]
      | some x₀ y₀ hns₀ =>
        have hx_im : (ιField h2 P).toRingHom (algebraMap K FE x₀) = HahnSeries.C x₀ := by
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C]
        have hy_im : (ιField h2 P).toRingHom (algebraMap K FE y₀) = HahnSeries.C y₀ := by
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C]
        have hnsC : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular
            (HahnSeries.C x₀) (HahnSeries.C y₀) :=
          (shortWeierstrass_nonsingular_map_iff (HahnSeries.C : K →+* LaurentSeries K) a b x₀ y₀).mpr hns₀
        dsimp only [Q₀FE, shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [castWeierstrassMap_some ha_eq hb_eq _ _ _ _ _ (by rwa [hx_im, hy_im]) rfl]; simp only [hx_im, hy_im]
    rw [h1, h2']; unfold laurentPt; rw [map_add, add_assoc]
  have hPsh_ne : Psh ≠ 0 := by intro h0; have h := hmap_Psh 0; rw [h0, map_zero, zero_add] at h; exact laurentPt_ne_zero h2 Q₀ h.symm
  cases hPsh_eq : Psh with
  | zero => exact absurd hPsh_eq hPsh_ne
  | some Xtr Ytr hns_tr =>
    have htr_eq : Ytr ^ 2 = Xtr ^ 3 + algebraMap K FE a * Xtr + algebraMap K FE b := (shortWeierstrass_equation_iff _ _ _ _).mp hns_tr.1
    let τR : E0 →ₐ[K] FE := ellLift htr_eq
    have hcomp_ring : ∀ P : (shortWeierstrass a b).toAffine.Point, (ιField h2 P).comp τR = ιRing h2 (P + Q₀) := fun P => by
      have ha_eq : (ιField h2 P).toRingHom (algebraMap K FE a) = HahnSeries.C a := by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C]
      have hb_eq : (ιField h2 P).toRingHom (algebraMap K FE b) = HahnSeries.C b := by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C]
      have hm := hmap_Psh P; rw [hPsh_eq] at hm; obtain ⟨hnsPQ, hLPQ⟩ := laurentPt_eq_some h2 (P + Q₀)
      have hns_im : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular
          ((ιField h2 P).toRingHom Xtr) ((ιField h2 P).toRingHom Ytr) := by
        have h := (shortWeierstrass_nonsingular_map_iff (ιField h2 P).toRingHom _ _ Xtr Ytr).mpr hns_tr; rwa [ha_eq, hb_eq] at h
      rw [castWeierstrassMap_some ha_eq hb_eq _ _ _ _ _ hns_im rfl, hLPQ] at hm
      rcases WeierstrassCurve.Affine.Point.some.inj hm with ⟨hXeq, hYeq⟩
      apply ellAlgHom_ext
      · rw [AlgHom.comp_apply, ellLift_X, ιRing_X]; exact hXeq
      · rw [AlgHom.comp_apply, ellLift_Y, ιRing_Y]; exact hYeq
    have hτR_inj : Function.Injective τR := by
      intro u v huv; have h := congrArg (ιField h2 0) huv; change ((ιField h2 0).comp τR) u = ((ιField h2 0).comp τR) v at h
      rw [hcomp_ring 0, zero_add] at h; exact ιRing_injective h2 Q₀ h
    let τ : FE →ₐ[K] FE := IsFractionRing.liftAlgHom hτR_inj
    have hτ_alg : ∀ u : E0, τ (algebraMap E0 FE u) = τR u := fun u => by simp [τ, IsFractionRing.liftAlgHom]
    have hτ_compat : ∀ (P : (shortWeierstrass a b).toAffine.Point) (z : FE), ιField h2 P (τ z) = ιField h2 (P + Q₀) z := by
      intro P z; obtain ⟨⟨A, ⟨B, hB_mem⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors E0) z; have hB_ne : B ≠ 0 := nonZeroDivisors.ne_zero hB_mem
      have hBP_ne : ιRing h2 (P + Q₀) B ≠ 0 := fun h0 => hB_ne (ιRing_injective h2 (P + Q₀) (h0.trans (map_zero _).symm))
      have h1 := congrArg (fun w => ιField h2 P (τ w)) hz
      rw [map_mul, map_mul, hτ_alg, hτ_alg] at h1; change ιField h2 P (τ z) * ((ιField h2 P).comp τR) B = ((ιField h2 P).comp τR) A at h1
      rw [hcomp_ring P] at h1; have h2' := congrArg (ιField h2 (P + Q₀)) hz; rw [map_mul, ιField_algebraMap, ιField_algebraMap] at h2'
      exact mul_right_cancel₀ hBP_ne (h1.trans h2'.symm)
    have hτ_inj : Function.Injective τ := fun x y hxy => by
      have h := congrArg (ιField h2 0) hxy; rw [hτ_compat 0 x, hτ_compat 0 y, zero_add] at h; exact (ιField h2 Q₀).injective h
    exact ⟨τ, hτ_inj, hτ_compat⟩

/-! ### 1B. Purely Algebraic Finite-Pole Shift Invariance via `τField`, `product_formula`, & `quotTrace` -/

/-- Helper: in `EllipticCoordRing L 1 a b` over algebraically closed `L`, a nonzero element `z`
of `FractionRing` having `orderTop = 0` at every point `P ∈ E(L)` (affine AND `0`) is a nonzero
constant `algebraMap L FE c`. -/
private lemma eq_algebraMap_of_forall_orderTop_zero {L : Type*} [Field L] [IsAlgClosed L]
    (h2 : (2 : L) ≠ 0) {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    {z : FractionRing (EllipticCoordRing L 1 a b)}
    (hord : ∀ P : (shortWeierstrass a b).toAffine.Point, (ιField h2 P z).orderTop = ((0 : ℤ) : WithTop ℤ)) :
    ∃ c : L, z = algebraMap L (FractionRing (EllipticCoordRing L 1 a b)) c := by
  let E0 := EllipticCoordRing L 1 a b; let FE := FractionRing E0; obtain ⟨⟨A, ⟨B, hB_mem⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors E0) z
  have hB_ne : B ≠ 0 := nonZeroDivisors.ne_zero hB_mem
  have hdvd : B ∣ A := by
    refine dvd_of_forall_orderTop_le h2 hΔ hB_ne fun P => ?_
    have hmul := congrArg (ιField h2 P.1) hz; rw [map_mul, ιField_algebraMap, ιField_algebraMap] at hmul
    have htop := congrArg HahnSeries.orderTop hmul; rw [HahnSeries.orderTop_mul, hord P.1] at htop
    have hB_ne_l : ιRing h2 P.1 B ≠ 0 := fun h0 => hB_ne (ιRing_injective h2 P.1 (h0.trans (map_zero _).symm))
    rw [laurent_orderTop_eq_order hB_ne_l, ← WithTop.coe_add, zero_add] at htop; rw [← htop, laurent_orderTop_eq_order hB_ne_l]
  rcases hdvd with ⟨u, hu⟩
  have hB_FE : algebraMap E0 FE B ≠ 0 := fun h0 => hB_ne (IsFractionRing.injective E0 FE (h0.trans (map_zero _).symm))
  have hz_eq : z = algebraMap E0 FE u := by apply mul_right_cancel₀ hB_FE; rw [hz, hu, map_mul, mul_comm]
  have hu_ne : u ≠ 0 := by intro h0; have h := hord 0; rw [hz_eq, h0, map_zero, map_zero, HahnSeries.orderTop_zero] at h; exact WithTop.top_ne_coe h
  have hu_ord0 : (ιRing h2 0 u).orderTop = ((0 : ℤ) : WithTop ℤ) := by have h := hord 0; rwa [hz_eq, ιField_algebraMap] at h
  rw [ιRing_zero_orderTop h2 hu_ne] at hu_ord0
  have hnat0 : (EllipticCoordRing.normPoly u).natDegree = 0 := by
    have h0' : ((-(EllipticCoordRing.normPoly u).natDegree : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) := hu_ord0; have h := WithTop.coe_injective h0'; omega
  have hdeg0 : (EllipticCoordRing.normPoly u).degree ≤ (0 : ℕ) := by
    have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero u).mp hu_ne; rw [Polynomial.degree_eq_natDegree hne, hnat0]
  have hu_const : u = algebraMap L E0 (EllipticCoordRing.coeffE u 0) := by
    have hsum := EllipticCoordRing.eq_sum_coeffE_of_degInf_le (u := u) (M := 0) hdeg0; have hset : (Finset.range 1).erase 1 = {0} := by decide
    rw [hset, Finset.sum_singleton, EllipticCoordRing.eBasis_zero, Algebra.smul_def, mul_one] at hsum; exact hsum
  refine ⟨EllipticCoordRing.coeffE u 0, ?_⟩; rw [hz_eq]
  conv_lhs => rw [hu_const]
  rw [← IsScalarTower.algebraMap_apply L E0 FE]

/-- Helper: for two monic elements `h₁, h₂` of the SAME degree `N ≥ 2`, the ratio
`h₂ / h₁` at `∞` (`P = 0`) has `orderTop = 0` and `coeff 0 = 1`. -/
private lemma monic_ratio_zero_ord_and_c0 {L : Type*} [Field L] (h2 : (2 : L) ≠ 0) {a b : L}
    {h₁ h₂ : EllipticCoordRing L 1 a b} {N : ℕ}
    (hh₁ : EllipticCoordRing.IsMonicDeg h₁ N) (hh₂ : EllipticCoordRing.IsMonicDeg h₂ N) :
    let FE := FractionRing (EllipticCoordRing L 1 a b); let r : FE := algebraMap _ FE h₂ / algebraMap _ FE h₁
    (ιField h2 0 r).orderTop = ((0 : ℤ) : WithTop ℤ) ∧
    (ιField h2 0 r).coeff 0 = 1 := by
  intro FE r; have hh₁_ne : h₁ ≠ 0 := hh₁.ne_zero; have hh₂_ne : h₂ ≠ 0 := hh₂.ne_zero
  have h1_nat : (EllipticCoordRing.normPoly h₁).natDegree = N := by
    have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero h₁).mp hh₁_ne
    have hd := hh₁.2.1; rw [Polynomial.degree_eq_natDegree hne] at hd; exact WithBot.coe_injective hd
  have h2_nat : (EllipticCoordRing.normPoly h₂).natDegree = N := by
    have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero h₂).mp hh₂_ne
    have hd := hh₂.2.1; rw [Polynomial.degree_eq_natDegree hne] at hd; exact WithBot.coe_injective hd
  have hord1 : (ιRing h2 0 h₁).orderTop = ((-(N : ℤ) : ℤ) : WithTop ℤ) := by rw [ιRing_zero_orderTop h2 hh₁_ne, h1_nat]; rfl
  have hord2 : (ιRing h2 0 h₂).orderTop = ((-(N : ℤ) : ℤ) : WithTop ℤ) := by rw [ιRing_zero_orderTop h2 hh₂_ne, h2_nat]; rfl
  have hdiff_deg : (EllipticCoordRing.normPoly (h₂ - h₁)).degree < (N : ℕ) := by
    have hle : (EllipticCoordRing.normPoly (h₂ - h₁)).degree ≤ (N : ℕ) := by
      rw [sub_eq_add_neg]; refine (EllipticCoordRing.degInf_add_le _ _).trans (max_le hh₂.2.1.le ?_); have hneg : -h₁ = (-1 : L) • h₁ := by simp
      rw [hneg, Algebra.smul_def, EllipticCoordRing.normPoly_mul, Polynomial.degree_mul, EllipticCoordRing.normPoly_algebraMap]; have h1' : ((-1 : L) ^ 2) = 1 := by ring
      rw [h1', Polynomial.degree_C one_ne_zero, zero_add]; exact hh₁.2.1.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hcN : EllipticCoordRing.coeffE (h₂ - h₁) N = 0 := by rw [EllipticCoordRing.coeffE_sub, hh₂.2.2, hh₁.2.2, sub_self]
      have hne_sub : h₂ - h₁ ≠ 0 := by intro h0; rw [h0, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero] at heq; exact WithBot.bot_ne_coe heq
      have hnat_sub : (EllipticCoordRing.normPoly (h₂ - h₁)).natDegree = N := by
        have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hne_sub; rw [Polynomial.degree_eq_natDegree hne] at heq; exact WithBot.coe_injective heq
      have hdeg_lt : (EllipticCoordRing.normPoly (h₂ - h₁)).degree < (N : ℕ) := by
        have hsum := EllipticCoordRing.eq_sum_coeffE_of_degInf_le (u := h₂ - h₁) (M := N) hle
        have hset : (Finset.range (N + 1)).erase 1 = insert N ((Finset.range N).erase 1) := by
          ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; have := hh₁.1; omega
        rw [hset, Finset.sum_insert (by simp)] at hsum; rw [hcN, zero_smul, zero_add] at hsum; rw [hsum]
        have hsub_le : ∀ s : Finset ℕ, (∀ m ∈ s, m < N) → (EllipticCoordRing.normPoly (∑ m ∈ s, EllipticCoordRing.coeffE (h₂ - h₁) m •
              EllipticCoordRing.eBasis a b m)).degree < (N : ℕ) := fun s hs => by
          induction s using Finset.induction with
          | empty => simp [EllipticCoordRing.normPoly_zero]
          | insert k t hk ih =>
            rw [Finset.sum_insert hk]
            refine (EllipticCoordRing.degInf_add_le _ _).trans_lt (max_lt ?_ (ih fun m hm => hs m (Finset.mem_insert_of_mem hm)))
            by_cases hck : EllipticCoordRing.coeffE (h₂ - h₁) k = 0
            · rw [hck, zero_smul, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
            · have hk1 : k ≠ 1 := fun h1 => by subst h1; exact hck (by simp [EllipticCoordRing.coeffE])
              rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, Polynomial.degree_mul, EllipticCoordRing.normPoly_algebraMap, Polynomial.degree_C (pow_ne_zero 2 hck),
                zero_add, EllipticCoordRing.degInf_eBasis hk1]
              exact WithBot.coe_lt_coe.mpr (hs k (Finset.mem_insert_self k t))
        exact hsub_le _ (fun m hm => Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
      exact lt_irrefl _ (heq ▸ hdeg_lt)
  have hsub_ord : ((1 : ℤ) : WithTop ℤ) ≤ (ιField h2 0 (r - 1)).orderTop := by
    have h1_ne : ιRing h2 0 h₁ ≠ 0 := fun h0 => hh₁_ne (ιRing_injective h2 0 (h0.trans (map_zero _).symm))
    have hreq : ιField h2 0 (r - 1) = ιRing h2 0 (h₂ - h₁) / ιRing h2 0 h₁ := by
      dsimp only [r]; rw [map_sub, map_div₀, map_one, ιField_algebraMap, ιField_algebraMap, map_sub]; field_simp [h1_ne]
    rw [hreq]
    by_cases hsub0 : h₂ - h₁ = 0
    · rw [hsub0, map_zero, zero_div, HahnSeries.orderTop_zero]; exact le_top
    · have hnat_lt : (EllipticCoordRing.normPoly (h₂ - h₁)).natDegree < N := by
        have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hsub0; rw [Polynomial.degree_eq_natDegree hne] at hdiff_deg
        exact WithBot.coe_lt_coe.mp hdiff_deg
      have hnum_ge : ((-((N - 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (ιRing h2 0 (h₂ - h₁)).orderTop := by
        rw [ιRing_zero_orderTop h2 hsub0]
        change ((-((N - 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ ((-(EllipticCoordRing.normPoly (h₂ - h₁)).natDegree : ℤ) : WithTop ℤ)
        exact WithTop.coe_le_coe.mpr (by omega)
      have hdiv := orderTop_div_ge hnum_ge hord1; refine le_trans ?_ hdiv; apply WithTop.coe_le_coe.mpr; have := hh₁.1; omega
  have hr_rew : ιField h2 0 r = 1 + ιField h2 0 (r - 1) := by rw [map_sub, map_one]; ring
  constructor
  · rw [hr_rew]; have h1_ord : (1 : LaurentSeries L).orderTop = ((0 : ℤ) : WithTop ℤ) := by simp
    exact (HahnSeries.orderTop_add_eq_left (by
      rw [h1_ord]; exact lt_of_lt_of_le (by decide) hsub_ord)).trans h1_ord
  · rw [hr_rew, HahnSeries.coeff_add, HahnSeries.coeff_one, ite_eq_left rfl,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hsub_ord), add_zero]

/-- **Core Elementary Finite-Pole Shift-Invariance Theorem (ZERO Differentials, ZERO Residues!):**
Given a finite pole `Q₀ : AffPt aL bL`, two effective divisors `D₁, D₂` of the SAME degree `d`
and SAME Abel–Jacobi sum avoiding `Q₀`, an auxiliary multiset `E_ex` with `divSum (D_i + E_ex) = 0`,
and monic generators `g₁, g₂` of the SAME degree `N` with `divIdeal (D_i + E_ex) = span {g_i}`:
if `v_{Q₀}(g₂ / g₁ - 1) ≥ d₀ + 1` (with `2 ≤ d₀` and `d₀ + 1 ≤ d`), then:
1. `∑_{P ∈ D₂} x(P - Q₀) = ∑_{P ∈ D₁} x(P - Q₀)`, and
2. if `3 ≤ d₀`, `∑_{P ∈ D₂} y(P - Q₀) = ∑_{P ∈ D₁} y(P - Q₀)`! -/
theorem shifted_divCoordSum_eq_of_val_sub_ge
    {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (Q₀ : AffPt a b)
    {D₁ D₂ E_ex : Multiset (AffPt a b)}
    (hcard : D₁.card = D₂.card)
    (hsum_eq : AffPt.divSum D₁ = AffPt.divSum D₂)
    (hQ₁ : Q₀ ∉ D₁) (hQ₂ : Q₀ ∉ D₂)
    (_hsum₁ : AffPt.divSum (D₁ + E_ex) = 0) (_hsum₂ : AffPt.divSum (D₂ + E_ex) = 0)
    {g₁ g₂ : EllipticCoordRing L 1 a b} {N : ℕ}
    (hg₁ : EllipticCoordRing.IsMonicDeg g₁ N) (hg₂ : EllipticCoordRing.IsMonicDeg g₂ N)
    (hsp₁ : Ideal.span ({EllipticCoordRing.toCoordRing a b g₁} : Set _) = AffPt.divIdeal (D₁ + E_ex))
    (hsp₂ : Ideal.span ({EllipticCoordRing.toCoordRing a b g₂} : Set _) = AffPt.divIdeal (D₂ + E_ex))
    {d₀ : ℕ} (hd₀2 : 2 ≤ d₀) (hd_ge : d₀ + 1 ≤ D₁.card)
    (hval : ((d₀ + 1 : ℤ) : WithTop ℤ) ≤ (ιField h2 Q₀.1 (algebraMap (EllipticCoordRing L 1 a b) (FractionRing (EllipticCoordRing L 1 a b)) g₂ /
        algebraMap (EllipticCoordRing L 1 a b) (FractionRing (EllipticCoordRing L 1 a b)) g₁ - 1)).orderTop) :
    (D₂.map fun P => affPointX (P.1 - Q₀.1)).sum = (D₁.map fun P => affPointX (P.1 - Q₀.1)).sum ∧
    (3 ≤ d₀ → (D₂.map fun P => affPointY (P.1 - Q₀.1)).sum = (D₁.map fun P => affPointY (P.1 - Q₀.1)).sum) := by
  let E0 := EllipticCoordRing L 1 a b; let FE := FractionRing E0
  -- 1. Build translated affine divisors `D₁', D₂'` (`P ↦ P - Q₀`):
  let shiftAff : ∀ P : AffPt a b, P ≠ Q₀ → AffPt a b := fun P hP =>
    ⟨P.1 - Q₀.1, sub_ne_zero.mpr (fun h => hP (Subtype.ext h))⟩
  let D₁' : Multiset (AffPt a b) := D₁.pmap shiftAff (fun P hP hEq => hQ₁ (hEq ▸ hP))
  let D₂' : Multiset (AffPt a b) := D₂.pmap shiftAff (fun P hP hEq => hQ₂ (hEq ▸ hP))
  have hD₁'_card : D₁'.card = D₁.card := Multiset.card_pmap _ _ _; have hD₂'_card : D₂'.card = D₂.card := Multiset.card_pmap _ _ _
  have hD'_sum_gen : ∀ (D : Multiset (AffPt a b)) (hQ : Q₀ ∉ D),
      AffPt.divSum (D.pmap shiftAff (fun P hP hEq => hQ (hEq ▸ hP))) = AffPt.divSum D - D.card • Q₀.1 := fun D hQ => by
    induction D using Multiset.induction with
    | empty => simp [AffPt.divSum]
    | cons P T ih =>
      have hPT : P ≠ Q₀ := fun h => hQ (h ▸ Multiset.mem_cons_self P T)
      have hQT : Q₀ ∉ T := fun h => hQ (Multiset.mem_cons_of_mem h)
      rw [Multiset.pmap_cons, AffPt.divSum_cons, AffPt.divSum_cons, Multiset.card_cons, succ_nsmul, ih hQT]; dsimp only [shiftAff]; abel
  have hD'_sum_eq : AffPt.divSum D₁' = AffPt.divSum D₂' := by rw [hD'_sum_gen D₁ hQ₁, hD'_sum_gen D₂ hQ₂, hsum_eq, hcard]
  have hD'_count : ∀ (D : Multiset (AffPt a b)) (hQ : Q₀ ∉ D) (P : AffPt a b),
      (D.pmap shiftAff (fun R hR hEq => hQ (hEq ▸ hR))).count P = if h : P.1 + Q₀.1 = 0 then 0 else D.count ⟨P.1 + Q₀.1, h⟩ := by
    intro D hQ P
    induction D using Multiset.induction with
    | empty => simp
    | cons R T ih =>
      have hRT : R ≠ Q₀ := fun h => hQ (h ▸ Multiset.mem_cons_self R T)
      have hQT : Q₀ ∉ T := fun h => hQ (Multiset.mem_cons_of_mem h)
      rw [Multiset.pmap_cons, Multiset.count_cons, ih hQT]
      by_cases h0 : P.1 + Q₀.1 = 0
      · rw [dite_eq_left h0, dite_eq_left h0, zero_add]
        have hne : P ≠ shiftAff R hRT := by
          intro heq; have hv : P.1 = R.1 - Q₀.1 := congrArg Subtype.val heq
          have hR0 : R.1 = 0 := by
            have : P.1 + Q₀.1 = R.1 := by rw [hv]; abel
            exact this.symm.trans h0
          exact R.2 hR0
        rw [ite_eq_right hne]
      · rw [dite_eq_right h0, dite_eq_right h0, Multiset.count_cons]
        have hiff : P = shiftAff R hRT ↔ (⟨P.1 + Q₀.1, h0⟩ : AffPt a b) = R := by
          constructor
          · intro h; apply Subtype.ext; have hv := congrArg Subtype.val h; change P.1 = R.1 - Q₀.1 at hv; change P.1 + Q₀.1 = R.1; rw [hv]; abel
          · intro h; apply Subtype.ext; have hv := congrArg Subtype.val h; change P.1 + Q₀.1 = R.1 at hv; change P.1 = R.1 - Q₀.1; rw [← hv]; abel
        by_cases hp : P = shiftAff R hRT
        · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
        · rw [ite_eq_right hp, ite_eq_right (mt hiff.mpr hp)]
  -- 2. Complete `D₁', D₂'` to zero-sum divisors `D₁' + E'`, `D₂' + E'` of the same degree `N' ≥ d₀ + 1 ≥ 3`:
  let E' : Multiset (AffPt a b) := if h : AffPt.divSum D₁' = 0 then 0 else {AffPt.neg ⟨AffPt.divSum D₁', h⟩}
  have hE'_sum1 : AffPt.divSum (D₁' + E') = 0 := by
    dsimp only [E']; split_ifs with h
    · rw [add_zero]; exact h
    · rw [AffPt.divSum_add]; change AffPt.divSum D₁' + AffPt.divSum (AffPt.neg ⟨AffPt.divSum D₁', h⟩ ::ₘ 0) = 0
      rw [AffPt.divSum_cons, AffPt.divSum_zero, add_zero, AffPt.neg_val]; exact add_neg_cancel _
  have hE'_sum2 : AffPt.divSum (D₂' + E') = 0 := by rw [AffPt.divSum_add, ← hD'_sum_eq, ← AffPt.divSum_add]; exact hE'_sum1
  set N' : ℕ := (D₁' + E').card; have hN'_eq2 : (D₂' + E').card = N' := by dsimp only [N']; rw [Multiset.card_add, Multiset.card_add, hD₁'_card, hD₂'_card, hcard]
  have hN'_ge : d₀ + 1 ≤ N' := by dsimp only [N']; rw [Multiset.card_add, hD₁'_card]; omega
  obtain ⟨h₁, hh₁_deg, hh₁_c, hh₁_sp, hh₁_tx, hh₁_ty⟩ := AffPt.exists_monic_of_divSum_eq_zero (D₁' + E') hE'_sum1
  obtain ⟨h₂, hh₂_deg, hh₂_c, hh₂_sp, hh₂_tx, hh₂_ty⟩ := AffPt.exists_monic_of_divSum_eq_zero (D₂' + E') hE'_sum2
  have hh₁_m : EllipticCoordRing.IsMonicDeg h₁ N' := ⟨by omega, hh₁_deg, hh₁_c⟩
  have hh₂_m : EllipticCoordRing.IsMonicDeg h₂ N' := ⟨by omega, by rwa [hN'_eq2] at hh₂_deg, by rwa [hN'_eq2] at hh₂_c⟩
  -- 3. Compare `z₁ := τField Q₀ (g₂ / g₁)` and `z₂ := h₂ / h₁` at EVERY point `P ∈ E(L)`!
  obtain ⟨τ, _, hτ_compat⟩ := exists_translation_aut h2 Q₀.1; let r_g : FE := algebraMap E0 FE g₂ / algebraMap E0 FE g₁; let z₁ : FE := τ r_g
  let z₂ : FE := algebraMap E0 FE h₂ / algebraMap E0 FE h₁
  have hg₁_FE : algebraMap E0 FE g₁ ≠ 0 := fun h0 => hg₁.ne_zero (IsFractionRing.injective E0 FE (h0.trans (map_zero _).symm))
  have hg₂_FE : algebraMap E0 FE g₂ ≠ 0 := fun h0 => hg₂.ne_zero (IsFractionRing.injective E0 FE (h0.trans (map_zero _).symm))
  have hh₁_FE : algebraMap E0 FE h₁ ≠ 0 := fun h0 => hh₁_m.ne_zero (IsFractionRing.injective E0 FE (h0.trans (map_zero _).symm))
  have hh₂_FE : algebraMap E0 FE h₂ ≠ 0 := fun h0 => hh₂_m.ne_zero (IsFractionRing.injective E0 FE (h0.trans (map_zero _).symm))
  have hord_rg : ∀ P : (shortWeierstrass a b).toAffine.Point,
      (ιField h2 P r_g).orderTop = (((if h : P = 0 then (0 : ℤ) else ((D₂.count ⟨P, h⟩ : ℤ) - (D₁.count ⟨P, h⟩ : ℤ))) : ℤ) : WithTop ℤ) := by
    intro P
    by_cases hP0 : P = 0
    · subst hP0; rw [dite_eq_left rfl]; exact (monic_ratio_zero_ord_and_c0 h2 hg₁ hg₂).1
    · rw [dite_eq_right hP0]; let Paff : AffPt a b := ⟨P, hP0⟩; have h1 := ιRing_orderTop_eq_count h2 hsp₁ Paff
      have h2' := ιRing_orderTop_eq_count h2 hsp₂ Paff; dsimp only [r_g]; rw [map_div₀, ιField_algebraMap, ιField_algebraMap]
      have hg1_l : ιRing h2 P g₁ ≠ 0 := fun h0 => hg₁.ne_zero (ιRing_injective h2 P (h0.trans (map_zero _).symm))
      have hg2_l : ιRing h2 P g₂ ≠ 0 := fun h0 => hg₂.ne_zero (ιRing_injective h2 P (h0.trans (map_zero _).symm))
      have hdiv_ne : ιRing h2 P g₂ / ιRing h2 P g₁ ≠ 0 := div_ne_zero hg2_l hg1_l; rw [laurent_orderTop_eq_order hdiv_ne]
      have hmul : (ιRing h2 P g₂ / ιRing h2 P g₁) * ιRing h2 P g₁ = ιRing h2 P g₂ := div_mul_cancel₀ _ hg1_l; have htop := congrArg HahnSeries.orderTop hmul
      rw [HahnSeries.orderTop_mul, laurent_orderTop_eq_order hdiv_ne, h1, h2', ← WithTop.coe_add] at htop; have heq := WithTop.coe_injective htop
      simp only [Multiset.count_add] at heq; dsimp only [Paff] at heq; apply WithTop.coe_eq_coe.mpr; omega
  have hord_z₂ : ∀ P : (shortWeierstrass a b).toAffine.Point,
      (ιField h2 P z₂).orderTop = (((if h : P = 0 then (0 : ℤ) else ((D₂'.count ⟨P, h⟩ : ℤ) - (D₁'.count ⟨P, h⟩ : ℤ))) : ℤ) : WithTop ℤ) := by
    intro P
    by_cases hP0 : P = 0
    · subst hP0; rw [dite_eq_left rfl]; exact (monic_ratio_zero_ord_and_c0 h2 hh₁_m hh₂_m).1
    · rw [dite_eq_right hP0]; let Paff : AffPt a b := ⟨P, hP0⟩; have h1 := ιRing_orderTop_eq_count h2 hh₁_sp Paff
      have h2' := ιRing_orderTop_eq_count h2 hh₂_sp Paff; dsimp only [z₂]; rw [map_div₀, ιField_algebraMap, ιField_algebraMap]
      have hh1_l : ιRing h2 P h₁ ≠ 0 := fun h0 => hh₁_m.ne_zero (ιRing_injective h2 P (h0.trans (map_zero _).symm))
      have hh2_l : ιRing h2 P h₂ ≠ 0 := fun h0 => hh₂_m.ne_zero (ιRing_injective h2 P (h0.trans (map_zero _).symm))
      have hdiv_ne : ιRing h2 P h₂ / ιRing h2 P h₁ ≠ 0 := div_ne_zero hh2_l hh1_l; rw [laurent_orderTop_eq_order hdiv_ne]
      have hmul : (ιRing h2 P h₂ / ιRing h2 P h₁) * ιRing h2 P h₁ = ιRing h2 P h₂ := div_mul_cancel₀ _ hh1_l; have htop := congrArg HahnSeries.orderTop hmul
      rw [HahnSeries.orderTop_mul, laurent_orderTop_eq_order hdiv_ne, h1, h2', ← WithTop.coe_add] at htop; have heq := WithTop.coe_injective htop
      simp only [Multiset.count_add] at heq; dsimp only [Paff] at heq; apply WithTop.coe_eq_coe.mpr; omega
  have hord_eq : ∀ P : (shortWeierstrass a b).toAffine.Point, (ιField h2 P (z₂ / z₁)).orderTop = ((0 : ℤ) : WithTop ℤ) := by
    intro P
    have hz1_ord : (ιField h2 P z₁).orderTop = (ιField h2 P z₂).orderTop := by
      dsimp only [z₁]; rw [hτ_compat P r_g, hord_rg (P + Q₀.1), hord_z₂ P]
      by_cases hP0 : P = 0
      · subst hP0; rw [dite_eq_left rfl, zero_add, dite_eq_right Q₀.2]; have hc1 : D₁.count Q₀ = 0 := Multiset.count_eq_zero.mpr hQ₁
        have hc2 : D₂.count Q₀ = 0 := Multiset.count_eq_zero.mpr hQ₂; change (((D₂.count Q₀ : ℤ) - (D₁.count Q₀ : ℤ) : ℤ) : WithTop ℤ) = _; rw [hc1, hc2]; simp
      · rw [dite_eq_right hP0, hD'_count D₁ hQ₁ ⟨P, hP0⟩, hD'_count D₂ hQ₂ ⟨P, hP0⟩]
        by_cases hPQ : P + Q₀.1 = 0
        · rw [dite_eq_left hPQ, dite_eq_left hPQ, dite_eq_left hPQ]; simp
        · rw [dite_eq_right hPQ, dite_eq_right hPQ, dite_eq_right hPQ]
    have hz1_ne : ιField h2 P z₁ ≠ 0 := by
      intro h0; rw [h0, HahnSeries.orderTop_zero] at hz1_ord; rw [hord_z₂ P] at hz1_ord; exact WithTop.top_ne_coe hz1_ord
    have hz2_ne : ιField h2 P z₂ ≠ 0 := by intro h0; have h := hord_z₂ P; rw [h0, HahnSeries.orderTop_zero] at h; exact WithTop.top_ne_coe h
    rw [map_div₀]; have hdiv_ne : ιField h2 P z₂ / ιField h2 P z₁ ≠ 0 := div_ne_zero hz2_ne hz1_ne
    have hmul : (ιField h2 P z₂ / ιField h2 P z₁) * ιField h2 P z₁ = ιField h2 P z₂ := div_mul_cancel₀ _ hz1_ne; have htop := congrArg HahnSeries.orderTop hmul
    rw [HahnSeries.orderTop_mul, hz1_ord, laurent_orderTop_eq_order hdiv_ne, laurent_orderTop_eq_order hz2_ne, ← WithTop.coe_add] at htop
    have heq := WithTop.coe_injective htop; rw [laurent_orderTop_eq_order hdiv_ne]; exact WithTop.coe_eq_coe.mpr (by omega)
  obtain ⟨c, hc⟩ := eq_algebraMap_of_forall_orderTop_zero h2 hΔ hord_eq
  -- 4. Identify `c = 1` by comparing constant terms at `P = 0`!
  have hz1_ne0 : z₁ ≠ 0 := by
    intro h0; have h := hord_rg Q₀.1; have h1 := hτ_compat 0 r_g; change ιField h2 0 z₁ = _ at h1; rw [h0, map_zero, zero_add] at h1
    rw [← h1, HahnSeries.orderTop_zero] at h; exact WithTop.top_ne_coe h
  have hz2_eq_c : z₂ = algebraMap L FE c * z₁ := by have h := congrArg (· * z₁) hc; rwa [div_mul_cancel₀ _ hz1_ne0] at h
  have hz1_sub : ((d₀ + 1 : ℤ) : WithTop ℤ) ≤ (ιField h2 0 (z₁ - 1)).orderTop := by
    dsimp only [z₁]; rw [map_sub, map_one, hτ_compat 0 r_g, zero_add, ← map_one (ιField h2 Q₀.1), ← map_sub]; exact hval
  have hz1_c0 : (ιField h2 0 z₁).coeff 0 = 1 ∧ ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2 0 z₁).orderTop := by
    have hrew : ιField h2 0 z₁ = 1 + ιField h2 0 (z₁ - 1) := by rw [map_sub, map_one]; ring
    have hge1 : ((1 : ℤ) : WithTop ℤ) ≤ (ιField h2 0 (z₁ - 1)).orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega)) hz1_sub; rw [hrew]
    refine ⟨?_, orderTop_add_ge (by simp) (le_trans (by decide) hge1)⟩
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one, ite_eq_left rfl, HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hge1), add_zero]
  have hc1 : c = 1 := by
    have h0 := congrArg (fun w => (ιField h2 0 w).coeff 0) hz2_eq_c
    rw [map_mul, AlgHom.commutes, algebraMap_laurent_eq_C, laurent_coeff_zero_mul (orderTop_C_ge_zero c) hz1_c0.2,
      (monic_ratio_zero_ord_and_c0 h2 hh₁_m hh₂_m).2, hz1_c0.1, mul_one,
      HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl] at h0
    exact h0.symm
  have hz2_eq_z1 : z₂ = z₁ := by rw [hz2_eq_c, hc1, map_one, one_mul]
  -- 5. Deduce `degInf (h₂ - h₁) ≤ N' - (d₀ + 1)`, so top `d₀` coefficients of `h₂` and `h₁` match!
  have hdiff_deg_le : (EllipticCoordRing.normPoly (h₂ - h₁)).degree ≤ ((N' - (d₀ + 1) : ℕ) : WithBot ℕ) := by
    by_cases hsub0 : h₂ - h₁ = 0
    · rw [hsub0, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero]; exact bot_le
    · have h1_nat : (EllipticCoordRing.normPoly h₁).natDegree = N' := by
        have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero h₁).mp hh₁_m.ne_zero
        have hd := hh₁_m.2.1; rw [Polynomial.degree_eq_natDegree hne] at hd; exact WithBot.coe_injective hd
      have hord1 : (ιRing h2 0 h₁).orderTop = ((-(N' : ℤ) : ℤ) : WithTop ℤ) := by rw [ιRing_zero_orderTop h2 hh₁_m.ne_zero, h1_nat]; rfl
      have hmul_eq : ιRing h2 0 (h₂ - h₁) = ιRing h2 0 h₁ * ιField h2 0 (z₁ - 1) := by
        rw [← hz2_eq_z1]; dsimp only [z₂]; rw [map_sub, map_sub, map_div₀, map_one, ιField_algebraMap, ιField_algebraMap]
        have h1_l : ιRing h2 0 h₁ ≠ 0 := fun h0 => hh₁_m.ne_zero (ιRing_injective h2 0 (h0.trans (map_zero _).symm))
        field_simp [h1_l]
      have hge := orderTop_mul_ge (le_of_eq hord1.symm) hz1_sub; rw [← hmul_eq, ιRing_zero_orderTop h2 hsub0] at hge
      have hge' : (((-(N' : ℤ) + (d₀ + 1 : ℤ) : ℤ)) : WithTop ℤ) ≤ ((-(EllipticCoordRing.normPoly (h₂ - h₁)).natDegree : ℤ) : WithTop ℤ) := hge
      have hle_z := WithTop.coe_le_coe.mp hge'; have hnat_le : (EllipticCoordRing.normPoly (h₂ - h₁)).natDegree ≤ N' - (d₀ + 1) := by omega
      have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hsub0; rw [Polynomial.degree_eq_natDegree hne]; exact WithBot.coe_le_coe.mpr hnat_le
  have hcf_eq : ∀ m : ℕ, N' - (d₀ + 1) < m → EllipticCoordRing.coeffE h₂ m = EllipticCoordRing.coeffE h₁ m := fun m hm => by
    have h0 := EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt hdiff_deg_le hm; rw [EllipticCoordRing.coeffE_sub] at h0; exact sub_eq_zero.mp h0
  -- 6. Apply `quotTrace_X` and `quotTrace_Y`!
  have htr_X_eq : EllipticCoordRing.quotTrace h₂ (EllipticCoordRing.eBasis a b 2) =
      EllipticCoordRing.quotTrace h₁ (EllipticCoordRing.eBasis a b 2) := by
    rw [EllipticCoordRing.quotTrace_X hh₂_m, EllipticCoordRing.quotTrace_X hh₁_m, hcf_eq (N' - 1) (by omega), hcf_eq (N' - 2) (by omega)]
  have hsumX_D' : (D₂'.map AffPt.x).sum = (D₁'.map AffPt.x).sum := by
    have h1 := hh₁_tx.symm.trans (htr_X_eq.symm.trans hh₂_tx); simp only [Multiset.map_add, Multiset.sum_add] at h1; exact (add_right_cancel h1).symm
  have hmap_x : ∀ (D : Multiset (AffPt a b)) (hQ : Q₀ ∉ D),
      ((D.pmap shiftAff (fun P hP hEq => hQ (hEq ▸ hP))).map AffPt.x).sum = (D.map fun P => affPointX (P.1 - Q₀.1)).sum := fun D hQ => by
    induction D using Multiset.induction with
    | empty => simp
    | cons P T ih =>
      have hQT : Q₀ ∉ T := fun h => hQ (Multiset.mem_cons_of_mem h)
      rw [Multiset.pmap_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih hQT]; rfl
  have hmap_y : ∀ (D : Multiset (AffPt a b)) (hQ : Q₀ ∉ D),
      ((D.pmap shiftAff (fun P hP hEq => hQ (hEq ▸ hP))).map AffPt.y).sum = (D.map fun P => affPointY (P.1 - Q₀.1)).sum := fun D hQ => by
    induction D using Multiset.induction with
    | empty => simp
    | cons P T ih =>
      have hQT : Q₀ ∉ T := fun h => hQ (Multiset.mem_cons_of_mem h)
      rw [Multiset.pmap_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih hQT]; rfl
  refine ⟨by rw [← hmap_x D₂ hQ₂, ← hmap_x D₁ hQ₁]; exact hsumX_D', fun hd₀3 => ?_⟩
  have htr_Y_eq : EllipticCoordRing.quotTrace h₂ (EllipticCoordRing.eBasis a b 3) =
      EllipticCoordRing.quotTrace h₁ (EllipticCoordRing.eBasis a b 3) := by
    rw [EllipticCoordRing.quotTrace_Y hh₂_m, EllipticCoordRing.quotTrace_Y hh₁_m, hcf_eq (N' - 1) (by omega), hcf_eq (N' - 2) (by omega), hcf_eq (N' - 3) (by omega)]
  have hsumY_D' : (D₂'.map AffPt.y).sum = (D₁'.map AffPt.y).sum := by
    have h1 := hh₁_ty.symm.trans (htr_Y_eq.symm.trans hh₂_ty); simp only [Multiset.map_add, Multiset.sum_add] at h1; exact (add_right_cancel h1).symm
  rw [← hmap_y D₂ hQ₂, ← hmap_y D₁ hQ₁]; exact hsumY_D'

/-! ### 1C. `r`-Pole Normalized Setup, Frobenius-Invariant Divisor Sums, Euler Product,
    Newton's Identities, & Unconditional Fence 1 Vanishing (`c_d = 0` for `d > 4 m_y + 3 m_x`) -/

/-- Exact pole order at index `j`: `3` if `η j ≠ 0`, `2` if `η j = 0`. -/
def poleOrd {p t : ℕ} (η : Fin t → ZMod p) (j : Fin t) : ℕ :=
  if η j ≠ 0 then 3 else 2

/-- Upper degree bound `D₀ = ∑ j, (poleOrd η j + 1) = 4 m_y + 3 m_x` for the `r`-pole `L`-polynomial (`R.card ≤ D₀`). -/
def rPoleDeg {p t : ℕ} (η : Fin t → ZMod p) : ℕ :=
  ∑ j : Fin t, (poleOrd η j + 1)

lemma rPoleDeg_eq_four_three {p t : ℕ} (ξ η : Fin t → ZMod p)
    (hact : ∀ j : Fin t, ξ j ≠ 0 ∨ η j ≠ 0) :
    rPoleDeg η = 4 * (Finset.univ.filter fun j : Fin t => η j ≠ 0).card +
      3 * (Finset.univ.filter fun j : Fin t => η j = 0 ∧ ξ j ≠ 0).card := by
  unfold rPoleDeg poleOrd
  have hsplit : (Finset.univ : Finset (Fin t)) = (Finset.univ.filter fun j : Fin t => η j ≠ 0) ∪
      (Finset.univ.filter fun j : Fin t => η j = 0 ∧ ξ j ≠ 0) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    by_cases hη : η j ≠ 0
    · exact Or.inl hη
    · push Not at hη; exact Or.inr ⟨hη, (hact j).resolve_right (not_not.mpr hη)⟩
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin t => η j ≠ 0)
      (Finset.univ.filter fun j : Fin t => η j = 0 ∧ ξ j ≠ 0) := by
    rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hdisj]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin t => η j ≠ 0), ((if η j ≠ 0 then 3 else 2) + 1) =
      4 * (Finset.univ.filter fun j : Fin t => η j ≠ 0).card := by
    have : ∀ j ∈ Finset.univ.filter (fun j : Fin t => η j ≠ 0), ((if η j ≠ 0 then 3 else 2) + 1) = 4 :=
      fun j hj => by rw [ite_eq_left (Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin t => η j = 0 ∧ ξ j ≠ 0), ((if η j ≠ 0 then 3 else 2) + 1) =
      3 * (Finset.univ.filter fun j : Fin t => η j = 0 ∧ ξ j ≠ 0).card := by
    have : ∀ j ∈ Finset.univ.filter (fun j : Fin t => η j = 0 ∧ ξ j ≠ 0), ((if η j ≠ 0 then 3 else 2) + 1) = 3 :=
      fun j hj => by rw [ite_eq_right (not_not.mpr (Finset.mem_filter.mp hj).2.1)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, h2]

/-- Multi-pole additive evaluation over any extension field `K` of `ZMod p`:
`P ↦ ∑_j (ξ_j x(P + S_j) + η_j y(P + S_j))`. -/
noncomputable def multiPoleEvalK {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (ξ η : Fin t → ZMod p)
    (P : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) : K :=
  ∑ j : Fin t, (algebraMap (ZMod p) K (ξ j) * affPointX (P + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)) + algebraMap (ZMod p) K (η j) *
        affPointY (P + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)))

/-- Multi-pole Lang-twisted exponential sum over a finite extension `K / 𝔽_p` (`|K| = p^m`),
summing over all `P ∈ E(K)` avoiding the `t` poles `{-S_j}`. -/
noncomputable def multiPoleLangCharSum {p t : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] (m : ℕ)
    (a b : ZMod p) (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p) : ℂ :=
  let WK := (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine
  let SK : Fin t → WK.Point := fun j => shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)
  ∑ P ∈ Finset.univ.filter (fun P : WK.Point => ∀ j : Fin t, P + SK j ≠ 0),
    χ (tracePtBase (a := a) (b := b) K m P) *
      (ZMod.stdAddChar (fieldFrobTrace (p := p) m (multiPoleEvalK K S ξ η P)) : ℂ)

/-- Canonical `m`-th multi-pole Lang-twisted exponential sum sequence over `𝔽_{p^m}` (`m ≥ 1`). -/
noncomputable def multiPoleLangSumSeq {p t : ℕ} [Fact p.Prime]
    (a b : ZMod p) (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p) (m : ℕ) : ℂ :=
  if m = 1 then
    multiPoleLangCharSum (ZMod p) 1 a b χ S ξ η
  else if 1 ≤ m then
    letI : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    multiPoleLangCharSum (GaloisField p m) m a b χ S ξ η
  else 0

lemma multiPoleLangCharSum_one {p t : ℕ} [Fact p.Prime]
    (a b : ZMod p) (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p) :
    multiPoleLangCharSum (ZMod p) 1 a b χ S ξ η = ∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin t, P + S j ≠ 0),
        χ P * (ZMod.stdAddChar (∑ j : Fin t,
          (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ) := by
  unfold multiPoleLangCharSum multiPoleEvalK
  have hmap_id : ∀ Q : (shortWeierstrass a b).toAffine.Point, shortWeierstrassPointMap (RingHom.id (ZMod p)) a b Q = Q := fun Q => by
    cases Q <;> rfl
  have htr1 : ∀ P : (shortWeierstrass a b).toAffine.Point, tracePtBase (a := a) (b := b) (ZMod p) 1 P = P := fun P => by
    apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (ZMod p)) a b
    rw [shortWeierstrassPointMap_tracePtBase (ZMod p) (by rw [ZMod.card, pow_one]) le_rfl]; dsimp only [tracePtK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; simp [hmap_id]
  have hfrob1 : ∀ x : ZMod p, fieldFrobTrace (p := p) 1 x = x := fun x => by
    apply (algebraMap (ZMod p) (ZMod p)).injective; rw [algebraMap_fieldFrobTrace (p := p) (K := ZMod p) le_rfl (by rw [ZMod.card, pow_one])]; simp
  refine Finset.sum_congr (by ext P; simp [hmap_id]) fun P _ => ?_
  rw [htr1 P, hfrob1]; congr 2; refine Finset.sum_congr rfl fun j _ => by simp [hmap_id]

/-- Field-isomorphism invariance of `multiPoleLangCharSum`. -/
lemma multiPoleLangCharSum_congr {p m t : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {K₁ K₂ : Type*} [Field K₁] [Fintype K₁] [DecidableEq K₁] [Algebra (ZMod p) K₁]
    [Field K₂] [Fintype K₂] [DecidableEq K₂] [Algebra (ZMod p) K₂]
    (h1 : Fintype.card K₁ = p ^ m) (h2 : Fintype.card K₂ = p ^ m)
    (e : K₁ ≃ₐ[ZMod p] K₂) (a b : ZMod p)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p) :
    multiPoleLangCharSum K₁ m a b χ S ξ η = multiPoleLangCharSum K₂ m a b χ S ξ η := by
  unfold multiPoleLangCharSum; let W₁ := (shortWeierstrass (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b)).toAffine
  let W₂ := (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine; let eR : K₁ →+* K₂ := e.toRingHom
  have heR : ∀ x : K₁, eR x = e x := fun _ => rfl
  have hea : eR (algebraMap (ZMod p) K₁ a) = algebraMap (ZMod p) K₂ a := e.commutes a; have heb : eR (algebraMap (ZMod p) K₁ b) = algebraMap (ZMod p) K₂ b := e.commutes b
  let ePt : W₁.Point →+ W₂.Point := castWeierstrassMap hea heb (shortWeierstrassPointMap eR _ _)
  have hePt_inj : Function.Injective ePt := castWeierstrassMap_injective hea heb (shortWeierstrassPointMap_injective eR _ _)
  have hePt_surj : Function.Surjective ePt := by
    intro Q
    cases Q with
    | zero => exact ⟨0, map_zero ePt⟩
    | some x₂ y₂ hns₂ =>
      let x₁ := e.symm x₂; let y₁ := e.symm y₂; have hx12 : eR x₁ = x₂ := e.apply_symm_apply x₂; have hy12 : eR y₁ = y₂ := e.apply_symm_apply y₂
      have hns₁ : W₁.Nonsingular x₁ y₁ := by
        have h := (shortWeierstrass_nonsingular_map_iff eR (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b) x₁ y₁).mp; apply h; rwa [hea, heb, hx12, hy12]
      refine ⟨WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁, ?_⟩; dsimp only [ePt]
      rw [castWeierstrassMap_some hea heb _ _ _ _ _ (by rwa [hx12, hy12]) rfl]; simp only [hx12, hy12]
  have hePt_base : ∀ Q : (shortWeierstrass a b).toAffine.Point,
      ePt (shortWeierstrassPointMap (algebraMap (ZMod p) K₁) a b Q) = shortWeierstrassPointMap (algebraMap (ZMod p) K₂) a b Q := fun Q => by
    cases Q with
    | zero =>
      change ePt (shortWeierstrassPointMap _ _ _ 0) = shortWeierstrassPointMap _ _ _ 0; simp only [map_zero]
    | some x₀ y₀ hns₀ =>
      have hns₂ : W₂.Nonsingular (algebraMap (ZMod p) K₂ x₀) (algebraMap (ZMod p) K₂ y₀) := (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) K₂) a b x₀ y₀).mpr hns₀
      have hx0 : eR (algebraMap (ZMod p) K₁ x₀) = algebraMap (ZMod p) K₂ x₀ := e.commutes x₀
      have hy0 : eR (algebraMap (ZMod p) K₁ y₀) = algebraMap (ZMod p) K₂ y₀ := e.commutes y₀; dsimp only [ePt, shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [castWeierstrassMap_some hea heb _ _ _ _ _ (by rwa [hx0, hy0]) rfl]; simp only [hx0, hy0]
  have hePt_frob : ∀ P : W₁.Point, ePt (frobPtK K₁ P) = frobPtK K₂ (ePt P) := fun P => by
    cases P with
    | zero => change ePt (frobPtK K₁ 0) = frobPtK K₂ (ePt 0); simp only [map_zero]
    | some x y hns =>
      have hns1 : W₁.Nonsingular (x ^ p) (y ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p K₁) _ _ x y).mpr hns
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      have hns2 : W₂.Nonsingular (e x) (e y) := by have h := (shortWeierstrass_nonsingular_map_iff eR _ _ x y).mpr hns; rwa [hea, heb, heR, heR] at h
      have hns2p : W₂.Nonsingular (e x ^ p) (e y ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p K₂) _ _ (e x) (e y)).mpr hns2
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      rw [frobPtK_some K₁ hns hns1]
      have hL : ePt (WeierstrassCurve.Affine.Point.some x y hns) =
          WeierstrassCurve.Affine.Point.some (e x) (e y) hns2 :=
        castWeierstrassMap_some hea heb _ _ _ _ _ hns2 rfl
      rw [hL, frobPtK_some K₂ hns2 hns2p]; have hx : eR (x ^ p) = e x ^ p := map_pow e x p; have hy : eR (y ^ p) = e y ^ p := map_pow e y p
      dsimp only [ePt]; rw [castWeierstrassMap_some hea heb _ _ _ _ _ (by rwa [hx, hy]) rfl]; simp only [hx, hy]
  have hePt_iter : ∀ i (P : W₁.Point), ePt (((frobPtK K₁)^[i]) P) = ((frobPtK K₂)^[i]) (ePt P) := fun i P => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hePt_frob, ih]
  have hePt_X : ∀ P : W₁.Point, e (affPointX P) = affPointX (ePt P) := fun P => by
    cases P with
    | zero => change e 0 = affPointX (ePt 0); rw [map_zero, map_zero]; rfl
    | some x y hns =>
      have hns2 : W₂.Nonsingular (e x) (e y) := by have h := (shortWeierstrass_nonsingular_map_iff eR _ _ x y).mpr hns; rwa [hea, heb, heR, heR] at h
      have h1 : ePt (WeierstrassCurve.Affine.Point.some x y hns) =
          WeierstrassCurve.Affine.Point.some (e x) (e y) hns2 :=
        castWeierstrassMap_some hea heb _ _ _ _ _ hns2 rfl
      rw [h1]; rfl
  have hePt_Y : ∀ P : W₁.Point, e (affPointY P) = affPointY (ePt P) := fun P => by
    cases P with
    | zero => change e 0 = affPointY (ePt 0); rw [map_zero, map_zero]; rfl
    | some x y hns =>
      have hns2 : W₂.Nonsingular (e x) (e y) := by have h := (shortWeierstrass_nonsingular_map_iff eR _ _ x y).mpr hns; rwa [hea, heb, heR, heR] at h
      have h1 : ePt (WeierstrassCurve.Affine.Point.some x y hns) =
          WeierstrassCurve.Affine.Point.some (e x) (e y) hns2 :=
        castWeierstrassMap_some hea heb _ _ _ _ _ hns2 rfl
      rw [h1]; rfl
  refine Finset.sum_bij (fun P _ => ePt P) ?_ ?_ ?_ ?_
  · intro P hP; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j h0 => ?_⟩
    dsimp only at h0; rw [← hePt_base (S j), ← map_add] at h0; exact (Finset.mem_filter.mp hP).2 j (hePt_inj (h0.trans (map_zero ePt).symm))
  · intro P₁ _ P₂ _ h; exact hePt_inj h
  · intro Q hQ; obtain ⟨P, rfl⟩ := hePt_surj Q; refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j h0 => ?_⟩, rfl⟩
    apply (Finset.mem_filter.mp hQ).2 j; dsimp only at h0 ⊢; rw [← hePt_base (S j), ← map_add, h0, map_zero]
  · intro P _; congr 1
    · congr 1; apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) K₂) a b
      rw [← hePt_base, shortWeierstrassPointMap_tracePtBase K₁ h1 hm, shortWeierstrassPointMap_tracePtBase K₂ h2 hm]
      dsimp only [tracePtK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hePt_iter i P
    · congr 2; apply (algebraMap (ZMod p) K₂).injective
      rw [algebraMap_fieldFrobTrace (p := p) (K := K₂) hm h2, ← e.commutes, algebraMap_fieldFrobTrace (p := p) (K := K₁) hm h1, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow]; congr 1; unfold multiPoleEvalK; rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_mul, map_mul, e.commutes, e.commutes, hePt_X, hePt_Y, map_add, hePt_base]

/-- Multi-pole evaluation on `AffPt (ι a) (ι b)` over `L = AlgebraicClosure (ZMod p)`. -/
noncomputable def multiPoleEvalL {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    AlgebraicClosure (ZMod p) :=
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  ∑ j : Fin t, (ι (ξ j) * affPointX (P.1 + shortWeierstrassPointMap ι a b (S j)) + ι (η j) * affPointY (P.1 + shortWeierstrassPointMap ι a b (S j)))

private lemma frobAlgClos_affPointX_add {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (P : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Point) :
    frobAlgClos p (affPointX P) = affPointX (frobPt a b P) ∧
    frobAlgClos p (affPointY P) = affPointY (frobPt a b P) := by
  cases P with
  | zero =>
    change frobAlgClos p 0 = affPointX (frobPt a b 0) ∧ frobAlgClos p 0 = affPointY (frobPt a b 0); simp only [map_zero]; exact ⟨rfl, rfl⟩
  | some x y hns =>
    have h := pointAutOfFixed_some (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)
      ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
    change frobPt a b (WeierstrassCurve.Affine.Point.some x y hns) = _ at h; rw [h]; exact ⟨rfl, rfl⟩

private lemma frobAlgClos_multiPoleEvalL {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    frobAlgClos p (multiPoleEvalL S ξ η P) = multiPoleEvalL S ξ η (frobAffPt a b P) := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)); unfold multiPoleEvalL; rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_mul, map_mul, frobAlgClos_algebraMap, frobAlgClos_algebraMap, (frobAlgClos_affPointX_add _).1, (frobAlgClos_affPointX_add _).2, map_add]
  have hSfix : frobPt a b (shortWeierstrassPointMap ι a b (S j)) =
      shortWeierstrassPointMap ι a b (S j) :=
    (frobPt_fixed_iff_mem_base _).mpr ⟨S j, rfl⟩
  have hPstep : frobPt a b P.1 = (frobAffPt a b P).1 := pointAutOfFixed_some (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b) P; rw [hSfix, hPstep]

private lemma multiPoleEvalL_frobIter {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    (i : ℕ) (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    (multiPoleEvalL S ξ η P) ^ (p ^ i) = multiPoleEvalL S ξ η ((frobAffPt a b)^[i] P) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, Function.iterate_succ_apply', ← frobAlgClos_apply, frobAlgClos_multiPoleEvalL]

lemma multiPole_divSum_fixed {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {M : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hM : M.map (frobAffPt a b) = M) :
    frobAlgClos p (M.map (multiPoleEvalL S ξ η)).sum = (M.map (multiPoleEvalL S ξ η)).sum := by
  rw [map_multiset_sum, Multiset.map_map]
  have hcomp : (frobAlgClos p ∘ multiPoleEvalL S ξ η) = (multiPoleEvalL S ξ η ∘ frobAffPt a b) := funext (frobAlgClos_multiPoleEvalL S ξ η); rw [hcomp, ← Multiset.map_map, hM]

/-- Base-field trace of `multiPoleEvalL` over any Frobenius-invariant multiset `M`. -/
noncomputable def multiPoleDivTrace {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {d : ℕ} (D : FrobInvDiv a b d) : ZMod p :=
  ((frobAlgClos_fixed_iff _).mp (multiPole_divSum_fixed S ξ η D.2.2)).choose

lemma algebraMap_multiPoleDivTrace {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {d : ℕ} (D : FrobInvDiv a b d) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (multiPoleDivTrace S ξ η D) =
      (D.1.map (multiPoleEvalL S ξ η)).sum :=
  ((frobAlgClos_fixed_iff _).mp (multiPole_divSum_fixed S ξ η D.2.2)).choose_spec

/-- Orbit trace `∑_{i < m} multiPoleEvalL(Frob^i(P)) ∈ ZMod p` for `P : FixPt a b m`. -/
lemma multiPole_orbit_fixed {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {m : ℕ} (hm : 1 ≤ m) (P : FixPt a b m) :
    frobAlgClos p (∑ i ∈ Finset.range m, (multiPoleEvalL S ξ η P.1) ^ (p ^ i)) =
      ∑ i ∈ Finset.range m, (multiPoleEvalL S ξ η P.1) ^ (p ^ i) := by
  let Q := P.1; have hQm : (frobAffPt a b)^[m] Q = Q := P.2
  change frobAlgClos p (∑ i ∈ Finset.range m, (multiPoleEvalL S ξ η Q) ^ (p ^ i)) = ∑ i ∈ Finset.range m, (multiPoleEvalL S ξ η Q) ^ (p ^ i)
  simp_rw [multiPoleEvalL_frobIter]; rw [map_sum]; simp_rw [frobAlgClos_multiPoleEvalL, ← Function.iterate_succ_apply' (frobAffPt a b)]; have hm1 : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm1, Finset.sum_range_succ, show (m - 1).succ = m by omega, hQm]
  conv_rhs => rw [hm1, Finset.sum_range_succ', Function.iterate_zero_apply]

noncomputable def multiPoleOrbitTrace {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {m : ℕ} (hm : 1 ≤ m) (P : FixPt a b m) : ZMod p :=
  ((frobAlgClos_fixed_iff _).mp (multiPole_orbit_fixed S ξ η hm P)).choose

lemma algebraMap_multiPoleOrbitTrace {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {m : ℕ} (hm : 1 ≤ m) (P : FixPt a b m) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (multiPoleOrbitTrace S ξ η hm P) =
      ∑ i ∈ Finset.range m, (multiPoleEvalL S ξ η P.1) ^ (p ^ i) :=
  ((frobAlgClos_fixed_iff _).mp (multiPole_orbit_fixed S ξ η hm P)).choose_spec

/-- Predicate that an affine point `P ∈ E_aff(L)` avoids all finite poles `{-S_j : j : Fin t}`. -/
def avoidsPolesL {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) : Prop :=
  ∀ j : Fin t, P.1 + shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b (S j) ≠ 0

lemma avoidsPolesL_frobAffPt {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    avoidsPolesL S (frobAffPt a b P) ↔ avoidsPolesL S P := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hP : (frobAffPt a b P).1 = frobPt a b P.1 := (pointAutOfFixed_some (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b) P).symm
  have hS : ∀ j, frobPt a b (shortWeierstrassPointMap ι a b (S j)) = shortWeierstrassPointMap ι a b (S j) := fun j => (frobPt_fixed_iff_mem_base _).mpr ⟨S j, rfl⟩
  have hfrob_eq0 : ∀ Q, frobPt a b Q = 0 → Q = 0 := fun Q hQ => by
    cases Q with
    | zero => rfl
    | some x y hns =>
      have h1 := pointAutOfFixed_some (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)
        ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
      exact absurd (h1.symm.trans hQ) (affPtAut _ _ _ _).2
  constructor <;> intro h j h0
  · apply h j; rw [hP, ← hS j, ← map_add, h0, map_zero]
  · apply h j; rw [hP, ← hS j, ← map_add] at h0; exact hfrob_eq0 _ h0

/-- Effective-divisor `r`-pole Lang-twisted `L`-series coefficient `c_d` over divisors supported
on `U = E_aff \ {-S_j}` (assuming `S ⟨0, _⟩ = 0` so `∞` is already excluded!). -/
noncomputable def multiPoleDivCharSum {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p) (d : ℕ) : ℂ :=
  letI : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
  ∑ D ∈ Finset.univ.filter (fun D : FrobInvDiv a b d => ∀ P ∈ D.1, avoidsPolesL S P), χ (divSumBase D) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D) : ℂ)

lemma multiPoleDivCharSum_zero {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p) :
    multiPoleDivCharSum hp5 hΔ χ S ξ η 0 = 1 := by
  unfold multiPoleDivCharSum; let _ : Fintype (FrobInvDiv a b 0) := fintypeFrobInvDiv hp5 hΔ 0; let D0 : FrobInvDiv a b 0 := ⟨0, rfl, by simp⟩
  have huniq : ∀ D : FrobInvDiv a b 0, D = D0 := fun D => Subtype.ext (Multiset.card_eq_zero.mp D.2.1)
  have h0s : divSumBase D0 = 0 := by
    apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
    rw [shortWeierstrassPointMap_divSumBase, map_zero]; exact AffPt.divSum_zero
  have h0t : multiPoleDivTrace S ξ η D0 = 0 := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective; rw [algebraMap_multiPoleDivTrace, map_zero]; simp [D0]
  rw [Finset.sum_eq_single D0]
  · rw [h0s, h0t]; simp
  · intro D _ hne; exact absurd (huniq D) hne
  · intro hnot; exfalso; apply hnot; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P hP => absurd hP (Multiset.notMem_zero P)⟩

/-- `multiPoleLangSumSeq` equals the `FixPt` sum over points avoiding all poles (when `S 0 = 0`)! -/
theorem multiPoleLangSumSeq_eq_fixPt_sum {p t : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point) (hS0 : S ⟨0, ht⟩ = 0)
    (ξ η : Fin t → ZMod p) {m : ℕ} (hm : 1 ≤ m) :
    let hKm := fixedSubfield_fintype_and_card (p := p) hm
    letI : Fintype (fixedSubfield p m) := hKm.choose
    letI : Fintype (FixPt a b m) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ m).symm
    multiPoleLangSumSeq a b χ S ξ η m = ∑ P ∈ Finset.univ.filter (fun P : FixPt a b m => avoidsPolesL S P.1),
        χ (ptOrbitSumBase hm P) * (ZMod.stdAddChar (multiPoleOrbitTrace S ξ η hm P) : ℂ) := by
  intro hKm; let _ : Fintype (fixedSubfield p m) := hKm.choose; have hcard_Km : Fintype.card (fixedSubfield p m) = p ^ m := hKm.choose_spec
  let _ : Fintype (FixPt a b m) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ m).symm
  have hKm_eq : multiPoleLangSumSeq a b χ S ξ η m = multiPoleLangCharSum (fixedSubfield p m) m a b χ S ξ η := by
    unfold multiPoleLangSumSeq
    by_cases hm1 : m = 1
    · subst hm1; rw [ite_eq_left rfl]
      let e1 : ZMod p ≃ₐ[ZMod p] fixedSubfield p 1 :=
        AlgEquiv.ofBijective (Algebra.ofId (ZMod p) (fixedSubfield p 1))
          ⟨fun x y h => (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (congrArg Subtype.val h),
           fun z => by
             have hfix : frobAlgClos p z.1 = z.1 := by
               have hz := z.2; change frobPow p 1 z.1 = z.1 at hz; rw [frobPow_apply, pow_one, ← frobAlgClos_apply] at hz; exact hz
             rcases (frobAlgClos_fixed_iff z.1).mp hfix with ⟨c, hc⟩
             exact ⟨c, Subtype.ext hc⟩⟩
      exact multiPoleLangCharSum_congr le_rfl (by rw [ZMod.card, pow_one]) hcard_Km e1 a b χ S ξ η
    · rw [ite_eq_right hm1, ite_eq_left hm]; let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
      have hcard_G : Fintype.card (GaloisField p m) = p ^ m := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m (by omega)
      let eG : fixedSubfield p m ≃ₐ[ZMod p] GaloisField p m := GaloisField.algEquivGaloisFieldOfFintype p m hcard_Km
      exact (multiPoleLangCharSum_congr hm hcard_Km hcard_G eG a b χ S ξ η).symm
  rw [hKm_eq]; let Km := fixedSubfield p m; let sub : Km →+* AlgebraicClosure (ZMod p) := Km.subtype
  let WK := (shortWeierstrass (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b)).toAffine
  let embPt : WK.Point →+ (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Point :=
    shortWeierstrassPointMap sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b)
  have hemb_base : ∀ Q : (shortWeierstrass a b).toAffine.Point, embPt (shortWeierstrassPointMap (algebraMap (ZMod p) Km) a b Q) =
        shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b Q := fun Q => by
    cases Q <;> rfl
  have hemb_frob : ∀ P : WK.Point, embPt (frobPtK Km P) = frobPt a b (embPt P) := fun P => by
    cases P with
    | zero => change embPt (frobPtK Km 0) = frobPt a b (embPt 0); rw [map_zero, map_zero, map_zero]
    | some x y hns =>
      have hns1 : WK.Nonsingular (x ^ p) (y ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p Km) (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b) x y).mpr hns
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      rw [frobPtK_some Km hns hns1]; have hx : (frobAlgClos p).toRingHom (sub x) = sub (x ^ p) := by change frobAlgClos p x.1 = (x ^ p).1; rw [frobAlgClos_apply]; rfl
      have hy : (frobAlgClos p).toRingHom (sub y) = sub (y ^ p) := by change frobAlgClos p y.1 = (y ^ p).1; rw [frobAlgClos_apply]; rfl
      have hnsL : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Nonsingular (sub x) (sub y) :=
        (shortWeierstrass_nonsingular_map_iff sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b) x y).mpr hns
      have hnsLp : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Nonsingular (sub (x ^ p)) (sub (y ^ p)) :=
        (shortWeierstrass_nonsingular_map_iff sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b) (x ^ p) (y ^ p)).mpr hns1
      have hnsF : (shortWeierstrass ((frobAlgClos p).toRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a))
          ((frobAlgClos p).toRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))).toAffine.Nonsingular
          (sub (x ^ p)) (sub (y ^ p)) := by
        rw [← hx, ← hy]; exact (shortWeierstrass_nonsingular_map_iff (frobAlgClos p).toRingHom _ _ (sub x) (sub y)).mpr hnsL
      have h1 : shortWeierstrassPointMap (frobAlgClos p).toRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)
          (WeierstrassCurve.Affine.Point.some (sub x) (sub y) hnsL) =
          WeierstrassCurve.Affine.Point.some (sub (x ^ p)) (sub (y ^ p)) hnsF := by
        dsimp only [shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; simp only [hx, hy]
      exact (castWeierstrassHom_some (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b) _ _ _ _ hnsF hnsLp h1).symm
  have hemb_iter : ∀ i (P : WK.Point), embPt (((frobPtK Km)^[i]) P) = ((frobPt a b)^[i]) (embPt P) := fun i P => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hemb_frob, ih]
  have hfrob_aff_iter : ∀ i (Q : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)),
      ((frobAffPt a b)^[i] Q).1 = ((frobPt a b)^[i]) Q.1 := fun i Q => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact (pointAutOfFixed_some (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b) _).symm
  have hemb_X : ∀ Q : WK.Point, sub (affPointX Q) = affPointX (embPt Q) := fun Q => by
    cases Q <;> rfl
  have hemb_Y : ∀ Q : WK.Point, sub (affPointY Q) = affPointY (embPt Q) := fun Q => by
    cases Q <;> rfl
  let toPt : FixPt a b m → WK.Point := fun P =>
    let xy := (fixPtEquivCurve hp5 hΔ m P).1
    have hns : WK.Nonsingular xy.1 xy.2 := (shortWeierstrass_nonsingular_map_iff sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b) xy.1 xy.2).mp P.1.ns
    WeierstrassCurve.Affine.Point.some xy.1 xy.2 hns
  have htoPt_emb : ∀ P : FixPt a b m, embPt (toPt P) = P.1.1 := fun P => by
    dsimp only [toPt, embPt, shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [AffPt.pt_eq_some P.1]; rfl
  unfold multiPoleLangCharSum; symm; refine Finset.sum_bij (fun P _ => toPt P) ?_ ?_ ?_ ?_
  · intro P hP; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j h0 => ?_⟩
    have h1 := congrArg embPt h0; rw [map_add, map_zero, htoPt_emb, hemb_base] at h1; exact (Finset.mem_filter.mp hP).2 j h1
  · intro P₁ _ P₂ _ h; have h1 := congrArg embPt h; rw [htoPt_emb, htoPt_emb] at h1; exact Subtype.ext (Subtype.ext h1)
  · intro Q hQ; have hQne0 : Q ≠ 0 := by have h0 := (Finset.mem_filter.mp hQ).2 ⟨0, ht⟩; dsimp only at h0; rwa [hS0, map_zero, add_zero] at h0
    cases Q with
    | zero => exact absurd rfl hQne0
    | some x y hns =>
      have heq : y ^ 2 = x ^ 3 + algebraMap (ZMod p) Km a * x + algebraMap (ZMod p) Km b := (shortWeierstrass_equation_iff _ _ x y).mp hns.1
      let P : FixPt a b m := (fixPtEquivCurve hp5 hΔ m).symm ⟨(x, y), heq⟩
      have htoQ : toPt P = WeierstrassCurve.Affine.Point.some x y hns := by
        apply shortWeierstrassPointMap_injective sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b)
        change embPt (toPt P) = embPt (WeierstrassCurve.Affine.Point.some x y hns); rw [htoPt_emb]
        dsimp only [P, fixPtEquivCurve, Equiv.coe_fn_symm_mk, embPt, shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rfl
      refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j h0 => ?_⟩, htoQ⟩
      apply (Finset.mem_filter.mp hQ).2 j; apply shortWeierstrassPointMap_injective sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b)
      change embPt (WeierstrassCurve.Affine.Point.some x y hns + _) = embPt 0; rw [← htoQ, map_add, map_zero, htoPt_emb, hemb_base]; exact h0
  · intro P _; congr 1
    · congr 1; apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
      rw [shortWeierstrassPointMap_ptOrbitSumBase, ← hemb_base, shortWeierstrassPointMap_tracePtBase Km hcard_Km hm]
      dsimp only [tracePtK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hfrob_aff_iter, hemb_iter, htoPt_emb]
    · congr 2; apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective; rw [algebraMap_multiPoleOrbitTrace]
      have htr_Km := algebraMap_fieldFrobTrace (p := p) (K := Km) hm hcard_Km (multiPoleEvalK Km S ξ η (toPt P))
      have hval := congrArg Subtype.val htr_Km; rw [algebraMap_fixedSubfield_val] at hval; rw [hval]
      have hsum_sub : (∑ i ∈ Finset.range m, (multiPoleEvalK Km S ξ η (toPt P)) ^ (p ^ i) : Km).1 =
          ∑ i ∈ Finset.range m, ((multiPoleEvalK Km S ξ η (toPt P)) ^ (p ^ i) : Km).1 :=
        map_sum Km.subtype _ _
      rw [hsum_sub]
      have hev_eq : (multiPoleEvalK Km S ξ η (toPt P) : AlgebraicClosure (ZMod p)) = multiPoleEvalL S ξ η P.1 := by
        change sub (multiPoleEvalK Km S ξ η (toPt P)) = _; unfold multiPoleEvalK multiPoleEvalL; rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, map_mul, map_mul, hemb_X, hemb_Y, map_add, htoPt_emb, hemb_base]; rfl
      refine Finset.sum_congr rfl fun i _ => by
        symm; change sub (multiPoleEvalK Km S ξ η (toPt P) ^ (p ^ i)) = _; rw [map_pow]; exact congrArg (· ^ (p ^ i)) hev_eq

/-- Multi-pole closed-point character weight on Frobenius orbits avoiding the finite poles. -/
noncomputable def multiPolePlaceChar {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    (𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))) : ℂ :=
  if hf : 𝔭.val.map (frobAffPt a b) = 𝔭.val then
    χ (((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hf)).choose) *
    (ZMod.stdAddChar (((frobAlgClos_fixed_iff _).mp (multiPole_divSum_fixed S ξ η hf)).choose) : ℂ)
  else 1

private lemma multiPolePlaceChar_eq {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    (𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)))
    (hf : 𝔭.val.map (frobAffPt a b) = 𝔭.val)
    (Q₀ : (shortWeierstrass a b).toAffine.Point)
    (hQ₀ : shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b Q₀ = AffPt.divSum 𝔭.val)
    (c : ZMod p)
    (hc : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c = ∑ Q ∈ 𝔭, multiPoleEvalL S ξ η Q) :
    multiPolePlaceChar χ S ξ η 𝔭 = χ Q₀ * (ZMod.stdAddChar c : ℂ) := by
  unfold multiPolePlaceChar; rw [dite_eq_left hf]; congr 1
  · congr 1; apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
    rw [((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hf)).choose_spec, hQ₀]
  · congr 2; apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    rw [((frobAlgClos_fixed_iff _).mp (multiPole_divSum_fixed S ξ η hf)).choose_spec, hc]; rfl

/-- Closed points of degree `≤ N` on `U = E_aff \ {-S_j}`. -/
noncomputable def placesLeAway {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (N : ℕ) :
    Finset (Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))) :=
  (placesLe hp5 hΔ N).filter fun 𝔭 => ∀ P ∈ 𝔭, avoidsPolesL S P

private lemma multiPole_logDeriv_coeff {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point) (hS0 : S ⟨0, ht⟩ = 0)
    (ξ η : Fin t → ZMod p) {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (∑ 𝔭 ∈ placesLeAway hp5 hΔ S N,
      if k ≠ 0 ∧ 𝔭.card ∣ k then (𝔭.card : ℂ) * (multiPolePlaceChar χ S ξ η 𝔭) ^ (k / 𝔭.card) else 0) =
    multiPoleLangSumSeq a b χ S ξ η k := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)); have hKm := fixedSubfield_fintype_and_card (p := p) hk1
  let _ : Fintype (fixedSubfield p k) := hKm.choose; let _ : Fintype (FixPt a b k) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ k).symm
  rw [multiPoleLangSumSeq_eq_fixPt_sum hp5 hΔ χ ht S hS0 ξ η hk1]; have hk0 : k ≠ 0 := by omega
  let Sfilt := (placesLeAway hp5 hΔ S N).filter (fun 𝔭 => 𝔭.card ∣ k)
  have hlhs_filt :
      (∑ 𝔭 ∈ placesLeAway hp5 hΔ S N, if k ≠ 0 ∧ 𝔭.card ∣ k then (𝔭.card : ℂ) * (multiPolePlaceChar χ S ξ η 𝔭) ^ (k / 𝔭.card) else 0) =
      ∑ 𝔭 ∈ Sfilt, (𝔭.card : ℂ) * (multiPolePlaceChar χ S ξ η 𝔭) ^ (k / 𝔭.card) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun 𝔭 _ => by simp [hk0]
  rw [hlhs_filt]
  have hQ_fix : ∀ 𝔭 ∈ Sfilt, ∀ Q ∈ 𝔭, (frobAffPt a b)^[k] Q = Q := by
    intro 𝔭 h𝔭 Q hQ; have h𝔭P := (Finset.mem_filter.mp (Finset.mem_filter.mp h𝔭).1).1; have hdvd := (Finset.mem_filter.mp h𝔭).2
    rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭P with ⟨P, hP, _, rfl⟩
    rw [frobOrbit_card] at hdvd
    rcases Finset.mem_image.mp hQ with ⟨r, _, rfl⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, (frobAffPt_iterate_eq_iff_dvd hP k).mpr hdvd]
  have hQ_val : ∀ 𝔭 (h𝔭 : 𝔭 ∈ Sfilt), ∀ Q (hQ : Q ∈ 𝔭), (multiPolePlaceChar χ S ξ η 𝔭) ^ (k / 𝔭.card) = χ (ptOrbitSumBase hk1 ⟨Q, hQ_fix 𝔭 h𝔭 Q hQ⟩) *
        (ZMod.stdAddChar (multiPoleOrbitTrace S ξ η hk1 ⟨Q, hQ_fix 𝔭 h𝔭 Q hQ⟩) : ℂ) := by
    intro 𝔭 h𝔭 Q hQ; have h𝔭P := (Finset.mem_filter.mp (Finset.mem_filter.mp h𝔭).1).1; have hdvd : 𝔭.card ∣ k := (Finset.mem_filter.mp h𝔭).2
    have hQper : ∃ m : ℕ, 1 ≤ m ∧ (frobAffPt a b)^[m] Q = Q := ⟨k, hk1, hQ_fix 𝔭 h𝔭 Q hQ⟩
    have h𝔭_eq : 𝔭 = frobOrbit hQper := by
      rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭P with ⟨P, hP, _, rfl⟩
      exact (frobOrbit_eq_of_mem hP hQper hQ).symm
    have hr_eq : degPt hQper = 𝔭.card := by rw [h𝔭_eq, frobOrbit_card]
    set r := 𝔭.card; set q := k / r; have hk_eq : r * q = k := Nat.mul_div_cancel' hdvd; have hfrob_𝔭 : 𝔭.val.map (frobAffPt a b) = 𝔭.val := placesLe_val_frob hp5 hΔ h𝔭P
    let Q𝔭 := ((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hfrob_𝔭)).choose
    have hQ𝔭 := ((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hfrob_𝔭)).choose_spec
    let c𝔭 : ZMod p := ((frobAlgClos_fixed_iff _).mp (multiPole_divSum_fixed S ξ η hfrob_𝔭)).choose
    have hc𝔭 : ι c𝔭 = ∑ R ∈ 𝔭, multiPoleEvalL S ξ η R := ((frobAlgClos_fixed_iff _).mp (multiPole_divSum_fixed S ξ η hfrob_𝔭)).choose_spec
    have hinj_orb : Set.InjOn (fun i => (frobAffPt a b)^[i] Q) (Finset.range (degPt hQper) : Set ℕ) := by
      intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hdiff : (frobAffPt a b)^[j - i] Q = Q := by
          have hiter : (frobAffPt a b)^[i] ((frobAffPt a b)^[j - i] Q) = (frobAffPt a b)^[i] Q := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij.symm
          exact (frobAffPt a b).injective.iterate i hiter
        have hdv : degPt hQper ∣ (j - i) := (frobAffPt_iterate_eq_iff_dvd hQper (j - i)).mp hdiff; have := Nat.le_of_dvd (by omega) hdv; omega
      · have hdiff : (frobAffPt a b)^[i - j] Q = Q := by
          have hiter : (frobAffPt a b)^[j] ((frobAffPt a b)^[i - j] Q) = (frobAffPt a b)^[j] Q := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij
          exact (frobAffPt a b).injective.iterate j hiter
        have hdv : degPt hQper ∣ (i - j) := (frobAffPt_iterate_eq_iff_dvd hQper (i - j)).mp hdiff; have := Nat.le_of_dvd (by omega) hdv; omega
    rw [multiPolePlaceChar_eq χ S ξ η 𝔭 hfrob_𝔭 Q𝔭 hQ𝔭 c𝔭 hc𝔭, mul_pow, ← AddChar.map_nsmul_eq_pow, stdAddChar_pow]; congr 1
    · congr 1; apply shortWeierstrassPointMap_injective ι a b; rw [map_nsmul, hQ𝔭, shortWeierstrassPointMap_ptOrbitSumBase]
      have hsum_orb : AffPt.divSum 𝔭.val = ∑ i ∈ Finset.range r, ((frobAffPt a b)^[i] Q).1 := by
        unfold AffPt.divSum; change ∑ R ∈ 𝔭, R.1 = _
        conv_lhs => rw [h𝔭_eq]; unfold frobOrbit; rw [Finset.sum_image hinj_orb, hr_eq]
      have hblocks : ∀ n : ℕ, ∑ i ∈ Finset.range (r * n), ((frobAffPt a b)^[i] Q).1 =
          n • ∑ i ∈ Finset.range r, ((frobAffPt a b)^[i] Q).1 := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 1
          rw [Function.iterate_add_apply]; have hfix_rn : (frobAffPt a b)^[r * n] Q = Q := (frobAffPt_iterate_eq_iff_dvd hQper (r * n)).mpr (hr_eq ▸ dvd_mul_right r n)
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix_rn]
      rw [hsum_orb, ← hblocks q, hk_eq]
    · congr 2; apply ι.injective; rw [algebraMap_multiPoleOrbitTrace, map_mul, map_natCast, hc𝔭]
      have hsum_orb : ∑ R ∈ 𝔭, multiPoleEvalL S ξ η R = ∑ i ∈ Finset.range r, multiPoleEvalL S ξ η ((frobAffPt a b)^[i] Q) := by
        conv_lhs => rw [h𝔭_eq]; unfold frobOrbit; rw [Finset.sum_image hinj_orb, hr_eq]
      have hblocks : ∀ n : ℕ, ∑ i ∈ Finset.range (r * n), multiPoleEvalL S ξ η ((frobAffPt a b)^[i] Q) =
          (n : AlgebraicClosure (ZMod p)) * ∑ i ∈ Finset.range r, multiPoleEvalL S ξ η ((frobAffPt a b)^[i] Q) := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 1
          rw [Function.iterate_add_apply]; have hfix_rn : (frobAffPt a b)^[r * n] Q = Q := (frobAffPt_iterate_eq_iff_dvd hQper (r * n)).mpr (hr_eq ▸ dvd_mul_right r n)
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix_rn]
      change (q : AlgebraicClosure (ZMod p)) * (∑ R ∈ 𝔭, multiPoleEvalL S ξ η R) = ∑ i ∈ Finset.range k, (multiPoleEvalL S ξ η Q) ^ (p ^ i)
      simp_rw [multiPoleEvalL_frobIter]; rw [hsum_orb, ← hblocks q, hk_eq]
  let F : AffPt (ι a) (ι b) → ℂ := fun Q =>
    if h : (frobAffPt a b)^[k] Q = Q then
      χ (ptOrbitSumBase hk1 ⟨Q, h⟩) * (ZMod.stdAddChar (multiPoleOrbitTrace S ξ η hk1 ⟨Q, h⟩) : ℂ)
    else 0
  have h1 : ∑ 𝔭 ∈ Sfilt, (𝔭.card : ℂ) * (multiPolePlaceChar χ S ξ η 𝔭) ^ (k / 𝔭.card) = ∑ 𝔭 ∈ Sfilt, ∑ Q ∈ 𝔭, F Q := by
    refine Finset.sum_congr rfl fun 𝔭 h𝔭 => ?_
    have hconst : ∑ Q ∈ 𝔭, F Q = ∑ _Q ∈ 𝔭, (multiPolePlaceChar χ S ξ η 𝔭) ^ (k / 𝔭.card) := Finset.sum_congr rfl fun Q hQ => by
        dsimp only [F]; rw [dite_eq_left (hQ_fix 𝔭 h𝔭 Q hQ), hQ_val 𝔭 h𝔭 Q hQ]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hbi : ∑ x ∈ Sfilt.biUnion id, F x = ∑ 𝔭 ∈ Sfilt, ∑ Q ∈ 𝔭, F Q := Finset.sum_biUnion (fun 𝔭₁ h₁ 𝔭₂ h₂ hne =>
      placesLe_disjoint hp5 hΔ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1 hne)
  rw [h1, ← hbi]
  have hbiU : Sfilt.biUnion id = (Finset.univ.filter (fun P : FixPt a b k => avoidsPolesL S P.1)).image Subtype.val := by
    ext Q; simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨𝔭, h𝔭, hQ⟩
      have hav := (Finset.mem_filter.mp (Finset.mem_filter.mp h𝔭).1).2 Q hQ; exact ⟨⟨Q, hQ_fix 𝔭 h𝔭 Q hQ⟩, hav, rfl⟩
    · rintro ⟨P, hPav, rfl⟩
      have hQper : ∃ m : ℕ, 1 ≤ m ∧ (frobAffPt a b)^[m] P.1 = P.1 := ⟨k, hk1, P.2⟩; have hdvd : degPt hQper ∣ k := (frobAffPt_iterate_eq_iff_dvd hQper k).mp P.2
      have hle : degPt hQper ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hkN
      refine ⟨frobOrbit hQper, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_placesLe_iff hp5 hΔ).mpr ⟨P.1, hQper, hle, rfl⟩, fun R hR => ?_⟩, ?_⟩,
        mem_frobOrbit_self hQper⟩
      · rcases Finset.mem_image.mp hR with ⟨i, _, rfl⟩
        have hiter_av : ∀ n : ℕ, avoidsPolesL S ((frobAffPt a b)^[n] P.1) := fun n => by
          induction n with
          | zero => exact hPav
          | succ n ih => rw [Function.iterate_succ_apply', avoidsPolesL_frobAffPt]; exact ih
        exact hiter_av i
      · rw [frobOrbit_card]; exact hdvd
  change ∑ x ∈ Sfilt.biUnion id, F x = _; rw [hbiU, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  refine Finset.sum_congr rfl fun P _ => by dsimp only [F]; rw [dite_eq_left P.2]

private lemma multiPoleChar_div_add {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {d₁ d₂ : ℕ} (D₁ : FrobInvDiv a b d₁) (D₂ : FrobInvDiv a b d₂)
    (D₁₂ : FrobInvDiv a b (d₁ + d₂)) (hadd : D₁₂.1 = D₁.1 + D₂.1) :
    χ (divSumBase D₁₂) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D₁₂) : ℂ) = (χ (divSumBase D₁) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D₁) : ℂ)) *
      (χ (divSumBase D₂) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D₂) : ℂ)) := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hs : divSumBase D₁₂ = divSumBase D₁ + divSumBase D₂ := by
    apply shortWeierstrassPointMap_injective ι a b
    rw [shortWeierstrassPointMap_divSumBase, map_add, shortWeierstrassPointMap_divSumBase, shortWeierstrassPointMap_divSumBase, hadd, AffPt.divSum_add]
  have ht : multiPoleDivTrace S ξ η D₁₂ = multiPoleDivTrace S ξ η D₁ + multiPoleDivTrace S ξ η D₂ := by
    apply ι.injective
    rw [algebraMap_multiPoleDivTrace, map_add, algebraMap_multiPoleDivTrace, algebraMap_multiPoleDivTrace, hadd, Multiset.map_add, Multiset.sum_add]
  rw [hs, ht, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring

private lemma multiPoleChar_div_nsmul_place {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hfrob : 𝔭.val.map (frobAffPt a b) = 𝔭.val) (m : ℕ)
    (D : FrobInvDiv a b (m * 𝔭.card)) (hD : D.1 = m • 𝔭.val) :
    χ (divSumBase D) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D) : ℂ) =
      (multiPolePlaceChar χ S ξ η 𝔭) ^ m := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)); let Q𝔭 := ((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hfrob)).choose
  have hQ𝔭 := ((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hfrob)).choose_spec
  let c𝔭 : ZMod p := ((frobAlgClos_fixed_iff _).mp (multiPole_divSum_fixed S ξ η hfrob)).choose
  have hc𝔭 : ι c𝔭 = ∑ Q ∈ 𝔭, multiPoleEvalL S ξ η Q := ((frobAlgClos_fixed_iff _).mp (multiPole_divSum_fixed S ξ η hfrob)).choose_spec
  rw [multiPolePlaceChar_eq χ S ξ η 𝔭 hfrob Q𝔭 hQ𝔭 c𝔭 hc𝔭, mul_pow, ← AddChar.map_nsmul_eq_pow, stdAddChar_pow]; congr 1
  · congr 1; apply shortWeierstrassPointMap_injective ι a b; rw [shortWeierstrassPointMap_divSumBase, map_nsmul, hQ𝔭, hD]
    unfold AffPt.divSum; rw [Multiset.map_nsmul, Multiset.sum_nsmul]
  · congr 2; apply ι.injective
    rw [algebraMap_multiPoleDivTrace, map_mul, map_natCast, hc𝔭, hD, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]; rfl

private lemma coeff_prod_placesLe_multiPole_subset {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {N : ℕ} (s : Finset (Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))))
    (hs : s ⊆ placesLe hp5 hΔ N) :
    ∀ d : ℕ,
      letI : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
      PowerSeries.coeff d (∏ 𝔭 ∈ s, geomStepSeries 𝔭.card (multiPolePlaceChar χ S ξ η 𝔭)) = ∑ D ∈ Finset.univ.filter (fun D : FrobInvDiv a b d => ∀ P ∈ D.1, ∃ 𝔭 ∈ s, P ∈ 𝔭),
          χ (divSumBase D) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D) : ℂ) := by
  induction s using Finset.induction with
  | empty =>
    intro d; let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d; rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hd0 : d = 0
    · subst hd0; rw [ite_eq_left rfl]
      have hfilt : (Finset.univ.filter fun D : FrobInvDiv a b 0 => ∀ P ∈ D.1, ∃ 𝔭 ∈ (∅ : Finset (Finset (AffPt _ _))), P ∈ 𝔭) =
          Finset.univ.filter (fun D : FrobInvDiv a b 0 => ∀ P ∈ D.1, avoidsPolesL S P) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have h0 : D.1 = 0 := Multiset.card_eq_zero.mp D.2.1; rw [h0]; simp
      rw [hfilt]; exact (multiPoleDivCharSum_zero hp5 hΔ χ S ξ η).symm
    · rw [ite_eq_right hd0]
      have hemp : (Finset.univ.filter fun D : FrobInvDiv a b d =>
          ∀ P ∈ D.1, ∃ 𝔭 ∈ (∅ : Finset (Finset (AffPt _ _))), P ∈ 𝔭) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro D _ h
        rcases Multiset.exists_mem_of_ne_zero (s := D.1)
          (by intro h0; have hc := D.2.1; rw [h0, Multiset.card_zero] at hc; exact hd0 hc.symm) with ⟨P, hP⟩
        rcases h P hP with ⟨𝔭, h𝔭, _⟩; exact Finset.notMem_empty 𝔭 h𝔭
      rw [hemp, Finset.sum_empty]
  | insert 𝔭 u h𝔭_not ih =>
    intro d; have h𝔭_in : 𝔭 ∈ placesLe hp5 hΔ N := hs (Finset.mem_insert_self 𝔭 u)
    have hu_sub : u ⊆ placesLe hp5 hΔ N := (Finset.subset_insert 𝔭 u).trans hs; have h𝔭_pos : 1 ≤ 𝔭.card := placesLe_card_pos hp5 hΔ h𝔭_in
    have h𝔭_frob : 𝔭.val.map (frobAffPt a b) = 𝔭.val := placesLe_val_frob hp5 hΔ h𝔭_in
    rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭_in with ⟨P₀, hP₀per, _, h𝔭_orb⟩
    have hP₀_mem : P₀ ∈ 𝔭 := h𝔭_orb ▸ mem_frobOrbit_self hP₀per
    have hdisj_u : ∀ 𝔮 ∈ u, Disjoint 𝔭 𝔮 := fun 𝔮 h𝔮 => placesLe_disjoint hp5 hΔ h𝔭_in (hu_sub h𝔮) (fun he => h𝔭_not (he ▸ h𝔮))
    let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d; rw [Finset.prod_insert h𝔭_not, PowerSeries.coeff_mul]; simp_rw [ih hu_sub]; let r := 𝔭.card
    have hlhs_m :
        ∑ ij ∈ HasAntidiagonal.antidiagonal d, PowerSeries.coeff ij.1 (geomStepSeries r (multiPolePlaceChar χ S ξ η 𝔭)) *
            (letI : Fintype (FrobInvDiv a b ij.2) := fintypeFrobInvDiv hp5 hΔ ij.2
             ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b ij.2 => ∀ P ∈ D.1, ∃ 𝔮 ∈ u, P ∈ 𝔮), χ (divSumBase D') * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D') : ℂ)) =
        ∑ m ∈ (Finset.range (d + 1)).filter (fun m => m * r ≤ d),
          (letI : Fintype (FrobInvDiv a b (d - m * r)) := fintypeFrobInvDiv hp5 hΔ (d - m * r)
           ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b (d - m * r) => ∀ P ∈ D.1, ∃ 𝔮 ∈ u, P ∈ 𝔮), (multiPolePlaceChar χ S ξ η 𝔭) ^ m *
               (χ (divSumBase D') * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D') : ℂ))) := by
      have hfilt_anti :
          ∑ ij ∈ HasAntidiagonal.antidiagonal d, PowerSeries.coeff ij.1 (geomStepSeries r (multiPolePlaceChar χ S ξ η 𝔭)) *
              (letI : Fintype (FrobInvDiv a b ij.2) := fintypeFrobInvDiv hp5 hΔ ij.2
               ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b ij.2 => ∀ P ∈ D.1, ∃ 𝔮 ∈ u, P ∈ 𝔮), χ (divSumBase D') * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D') : ℂ)) =
          ∑ ij ∈ (HasAntidiagonal.antidiagonal d).filter (fun ij => r ∣ ij.1), (multiPolePlaceChar χ S ξ η 𝔭) ^ (ij.1 / r) *
              (letI : Fintype (FrobInvDiv a b ij.2) := fintypeFrobInvDiv hp5 hΔ ij.2
               ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b ij.2 => ∀ P ∈ D.1, ∃ 𝔮 ∈ u, P ∈ 𝔮),
                 χ (divSumBase D') * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D') : ℂ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ij _ => by simp only [geomStepSeries, PowerSeries.coeff_mk]; split_ifs <;> ring
      rw [hfilt_anti]; refine Finset.sum_bij (fun ij _ => ij.1 / r) ?_ ?_ ?_ ?_
      · intro ij hij
        rcases Finset.mem_filter.mp hij with ⟨hanti, hdvd⟩
        have hsum := HasAntidiagonal.mem_antidiagonal.mp hanti; have hmul : ij.1 / r * r = ij.1 := Nat.div_mul_cancel hdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), by omega⟩
      · intro ij₁ h₁ ij₂ h₂ heq
        rcases Finset.mem_filter.mp h₁ with ⟨ha₁, hd₁⟩
        rcases Finset.mem_filter.mp h₂ with ⟨ha₂, hd₂⟩
        have hs₁ := HasAntidiagonal.mem_antidiagonal.mp ha₁; have hs₂ := HasAntidiagonal.mem_antidiagonal.mp ha₂
        have hfst : ij₁.1 = ij₂.1 := by rw [← Nat.div_mul_cancel hd₁, ← Nat.div_mul_cancel hd₂, heq]
        exact Prod.ext hfst (by omega)
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨_, hmr⟩
        refine ⟨(m * r, d - m * r), Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (by omega), dvd_mul_left r m⟩, Nat.mul_div_cancel m (by omega)⟩
      · rintro ⟨a₁, a₂⟩ hij
        rcases Finset.mem_filter.mp hij with ⟨hanti, hdvd⟩
        have hsum : a₁ + a₂ = d := HasAntidiagonal.mem_antidiagonal.mp hanti; have hmul : a₁ / r * r = a₁ := Nat.div_mul_cancel hdvd; have hj : a₂ = d - a₁ / r * r := by omega
        subst a₂; rw [Finset.mul_sum]
    rw [hlhs_m]; let SuppAll := Finset.univ.filter (fun D : FrobInvDiv a b d => ∀ P ∈ D.1, ∃ 𝔮 ∈ insert 𝔭 u, P ∈ 𝔮)
    have hpart :
        ∑ D ∈ SuppAll, χ (divSumBase D) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D) : ℂ) =
        ∑ m ∈ (Finset.range (d + 1)).filter (fun m => m * r ≤ d),
          ∑ D ∈ SuppAll.filter (fun D => D.1.count P₀ = m), χ (divSumBase D) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η D) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun D : FrobInvDiv a b d => D.1.count P₀) (t := (Finset.range (d + 1)).filter (fun m => m * r ≤ d))]
      intro D _; set m := D.1.count P₀
      have hle_mr : m * r ≤ d := by
        have hsub : m • 𝔭.val ≤ D.1 := by
          rw [Multiset.le_iff_count]; intro Q
          by_cases hQ : Q ∈ 𝔭
          · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem 𝔭.nodup hQ, mul_one]
            exact (frobInv_count_eq_on_orbit D.2.2 hP₀per (h𝔭_orb ▸ hQ)).symm.le
          · rw [Multiset.count_nsmul, Multiset.count_eq_zero.mpr hQ, mul_zero]; exact Nat.zero_le _
        have hcard := Multiset.card_le_card hsub; rw [Multiset.card_nsmul, D.2.1] at hcard; exact hcard
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), hle_mr⟩
    rw [hpart]; refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m * r ≤ d := (Finset.mem_filter.mp hm).2; let _ : Fintype (FrobInvDiv a b (d - m * r)) := fintypeFrobInvDiv hp5 hΔ (d - m * r)
    refine Finset.sum_bij (fun D' _ => ⟨m • 𝔭.val + D'.1, by rw [Multiset.card_add, Multiset.card_nsmul, D'.2.1]; change m * r + (d - m * r) = d; omega,
        by rw [Multiset.map_add, Multiset.map_nsmul, h𝔭_frob, D'.2.2]⟩) ?_ ?_ ?_ ?_
    · intro D' hD'; have hsupp' := (Finset.mem_filter.mp hD').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P hP => ?_⟩, ?_⟩
      · rcases Multiset.mem_add.mp hP with hP1 | hP2
        · exact ⟨𝔭, Finset.mem_insert_self 𝔭 u, Multiset.mem_of_mem_nsmul hP1⟩
        · rcases hsupp' P hP2 with ⟨𝔮, h𝔮u, hP𝔮⟩; exact ⟨𝔮, Finset.mem_insert_of_mem h𝔮u, hP𝔮⟩
      · rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_eq_one_of_mem 𝔭.nodup hP₀_mem, mul_one]
        have hP₀_not : P₀ ∉ D'.1 := fun hmem => by
          rcases hsupp' P₀ hmem with ⟨𝔮, h𝔮u, hP₀𝔮⟩
          exact Finset.disjoint_left.mp (hdisj_u 𝔮 h𝔮u) hP₀_mem hP₀𝔮
        rw [Multiset.count_eq_zero.mpr hP₀_not, add_zero]
    · intro D₁ _ D₂ _ heq; exact Subtype.ext (add_left_cancel (congrArg Subtype.val heq))
    · intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hDall, hcntm⟩
      have hsupp := (Finset.mem_filter.mp hDall).2; let M' := D.1.filter (fun Q => Q ∉ 𝔭)
      have hdecomp : D.1 = m • 𝔭.val + M' := by
        rw [Multiset.ext]; intro Q; rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_filter]
        by_cases hQ : Q ∈ 𝔭
        · rw [ite_eq_right (not_not.mpr hQ), add_zero, Multiset.count_eq_one_of_mem 𝔭.nodup hQ, mul_one]
          exact (frobInv_count_eq_on_orbit D.2.2 hP₀per (h𝔭_orb ▸ hQ)).trans hcntm
        · rw [ite_eq_left hQ, Multiset.count_eq_zero.mpr hQ, mul_zero, zero_add]
      have hM'_card : M'.card = d - m * r := by
        have hc := congrArg Multiset.card hdecomp; rw [D.2.1, Multiset.card_add, Multiset.card_nsmul] at hc; change d = m * r + M'.card at hc; omega
      have hM'_frob : M'.map (frobAffPt a b) = M' := by
        have hmap := congrArg (Multiset.map (frobAffPt a b)) hdecomp; rw [D.2.2, Multiset.map_add, Multiset.map_nsmul, h𝔭_frob] at hmap
        exact add_left_cancel (hmap.symm.trans hdecomp)
      refine ⟨⟨M', hM'_card, hM'_frob⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun Q hQ => ?_⟩, Subtype.ext hdecomp.symm⟩
      rcases hsupp Q (Multiset.mem_filter.mp hQ).1 with ⟨𝔮, h𝔮in, hQ𝔮⟩
      rcases Finset.mem_insert.mp h𝔮in with rfl | h𝔮u
      · exact absurd hQ𝔮 (Multiset.mem_filter.mp hQ).2
      · exact ⟨𝔮, h𝔮u, hQ𝔮⟩
    · intro D' _; let D𝔭 : FrobInvDiv a b (m * r) := ⟨m • 𝔭.val, by rw [Multiset.card_nsmul]; rfl, by rw [Multiset.map_nsmul, h𝔭_frob]⟩
      let Dtot : FrobInvDiv a b (m * r + (d - m * r)) :=
        ⟨m • 𝔭.val + D'.1, by rw [Multiset.card_add, Multiset.card_nsmul, D'.2.1]; rfl, by rw [Multiset.map_add, Multiset.map_nsmul, h𝔭_frob, D'.2.2]⟩
      let Dtot' : FrobInvDiv a b d :=
        ⟨m • 𝔭.val + D'.1, by rw [Multiset.card_add, Multiset.card_nsmul, D'.2.1]; change m * r + (d - m * r) = d; omega,
          by rw [Multiset.map_add, Multiset.map_nsmul, h𝔭_frob, D'.2.2]⟩
      have hmul := multiPoleChar_div_add χ S ξ η D𝔭 D' Dtot rfl; rw [multiPoleChar_div_nsmul_place χ S ξ η h𝔭_frob m D𝔭 rfl] at hmul; rw [← hmul]
      have hs : divSumBase Dtot = divSumBase Dtot' := by
        apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
        rw [shortWeierstrassPointMap_divSumBase, shortWeierstrassPointMap_divSumBase]
      have ht' : multiPoleDivTrace S ξ η Dtot = multiPoleDivTrace S ξ η Dtot' := by
        apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective; rw [algebraMap_multiPoleDivTrace, algebraMap_multiPoleDivTrace]
      rw [hs, ht']

private lemma coeff_prod_placesLeAway_eq {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p)
    {N d : ℕ} (hdN : d ≤ N) :
    PowerSeries.coeff d
      (∏ 𝔭 ∈ placesLeAway hp5 hΔ S N, geomStepSeries 𝔭.card (multiPolePlaceChar χ S ξ η 𝔭)) =
    multiPoleDivCharSum hp5 hΔ χ S ξ η d := by
  rw [coeff_prod_placesLe_multiPole_subset hp5 hΔ χ S ξ η (placesLeAway hp5 hΔ S N) (Finset.filter_subset _ _) d]; unfold multiPoleDivCharSum
  let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d; congr 1; ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h P hP
    rcases h P hP with ⟨𝔭, h𝔭, hP𝔭⟩
    exact (Finset.mem_filter.mp h𝔭).2 P hP𝔭
  · intro hD P hP
    have hiter_mem : ∀ i : ℕ, (frobAffPt a b)^[i] P ∈ D.1.toFinset := fun i => by
      rw [Multiset.mem_toFinset]
      induction i with
      | zero => exact hP
      | succ i ih => rw [Function.iterate_succ_apply', ← D.2.2]; exact Multiset.mem_map_of_mem _ ih
    have hcard_lt : Fintype.card { Q // Q ∈ D.1.toFinset } < Fintype.card (Fin (d + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]; have h1 : D.1.toFinset.card ≤ D.1.card := Multiset.toFinset_card_le D.1; rw [D.2.1] at h1; omega
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (d + 1) => (⟨(frobAffPt a b)^[k.1] P, hiter_mem k.1⟩ : { Q // Q ∈ D.1.toFinset })) hcard_lt
    have hper : ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ (frobAffPt a b)^[k] P = P := by
      have hv : (frobAffPt a b)^[i.1] P = (frobAffPt a b)^[j.1] P := congrArg Subtype.val hij_eq
      rcases lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h)) with hlt | hgt
      · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
        have hiter : (frobAffPt a b)^[i.1] ((frobAffPt a b)^[j.1 - i.1] P) = (frobAffPt a b)^[i.1] P := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hv.symm
        exact (frobAffPt a b).injective.iterate i.1 hiter
      · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
        have hiter : (frobAffPt a b)^[j.1] ((frobAffPt a b)^[i.1 - j.1] P) = (frobAffPt a b)^[j.1] P := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le]; exact hv
        exact (frobAffPt a b).injective.iterate j.1 hiter
    rcases hper with ⟨k, hk1, hkd, hkfix⟩
    have hex : ∃ m : ℕ, 1 ≤ m ∧ (frobAffPt a b)^[m] P = P := ⟨k, hk1, hkfix⟩; have hdeg_le : degPt hex ≤ N := (Nat.find_min' hex ⟨hk1, hkfix⟩).trans (hkd.trans hdN)
    refine ⟨frobOrbit hex, Finset.mem_filter.mpr ⟨(mem_placesLe_iff hp5 hΔ).mpr ⟨P, hex, hdeg_le, rfl⟩, fun Q hQ => ?_⟩, mem_frobOrbit_self hex⟩
    rcases Finset.mem_image.mp hQ with ⟨n, _, rfl⟩
    exact hD _ (Multiset.mem_toFinset.mp (hiter_mem n))

/-- **Exact `r`-Pole Lang-Twisted Newton Recurrence:**
`d * c_d = ∑_{k=1}^d S_k * c_{d - k}` for every `d ≥ 1`! -/
theorem multiPoleDivCharSum_newton_rec {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point) (hS0 : S ⟨0, ht⟩ = 0)
    (ξ η : Fin t → ZMod p) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℂ) * multiPoleDivCharSum hp5 hΔ χ S ξ η d = ∑ k ∈ Finset.Icc 1 d,
        multiPoleLangSumSeq a b χ S ξ η k * multiPoleDivCharSum hp5 hΔ χ S ξ η (d - k) := by
  let F : PowerSeries ℂ := ∏ 𝔭 ∈ placesLeAway hp5 hΔ S d, geomStepSeries 𝔭.card (multiPolePlaceChar χ S ξ η 𝔭)
  let H : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) → PowerSeries ℂ := fun 𝔭 =>
    PowerSeries.mk fun n =>
      if n ≠ 0 ∧ 𝔭.card ∣ n then (𝔭.card : ℂ) * (multiPolePlaceChar χ S ξ η 𝔭) ^ (n / 𝔭.card) else 0
  have heul : eulerOp F = (∑ 𝔭 ∈ placesLeAway hp5 hΔ S d, H 𝔭) * F := eulerOp_finset_prod (placesLeAway hp5 hΔ S d) _ H (fun 𝔭 h𝔭 =>
      eulerOp_geomStepSeries (placesLe_card_pos hp5 hΔ (Finset.mem_filter.mp h𝔭).1)
        (multiPolePlaceChar χ S ξ η 𝔭))
  have hcd := congrArg (PowerSeries.coeff d) heul
  rw [show PowerSeries.coeff d (eulerOp F) = (d : ℂ) * PowerSeries.coeff d F by simp [eulerOp], coeff_prod_placesLeAway_eq hp5 hΔ χ S ξ η le_rfl, PowerSeries.coeff_mul] at hcd
  rw [hcd]
  have hH0 : PowerSeries.coeff 0 (∑ 𝔭 ∈ placesLeAway hp5 hΔ S d, H 𝔭) = 0 := by rw [map_sum]; refine Finset.sum_eq_zero fun 𝔭 _ => by simp [H]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij hne; have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
    have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, hH0, zero_mul] at hne; exact hne rfl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro ij₁ h₁ _ ij₂ h₂ _ heq; have hs₁ := HasAntidiagonal.mem_antidiagonal.mp h₁; have hs₂ := HasAntidiagonal.mem_antidiagonal.mp h₂
    exact Prod.ext heq (by omega)
  · intro k hk hne; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    refine ⟨(k, d - k), HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_, rfl⟩; intro h0
    have hval : PowerSeries.coeff k (∑ 𝔭 ∈ placesLeAway hp5 hΔ S d, H 𝔭) * PowerSeries.coeff (d - k) F =
        multiPoleLangSumSeq a b χ S ξ η k * multiPoleDivCharSum hp5 hΔ χ S ξ η (d - k) := by
      rw [map_sum]
      simp_rw [show ∀ 𝔭, PowerSeries.coeff k (H 𝔭) =
        if k ≠ 0 ∧ 𝔭.card ∣ k then (𝔭.card : ℂ) * (multiPolePlaceChar χ S ξ η 𝔭) ^ (k / 𝔭.card) else 0 from
          fun _ => PowerSeries.coeff_mk _ _]
      rw [multiPole_logDeriv_coeff hp5 hΔ χ ht S hS0 ξ η hk1 hkd, coeff_prod_placesLeAway_eq hp5 hΔ χ S ξ η (Nat.sub_le d k)]
    exact hne (hval.symm.trans h0)
  · intro ij hij hne; have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
    have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, hH0, zero_mul] at hne; exact hne rfl
    have hj : ij.2 = d - ij.1 := by omega
    rw [hj, map_sum]
    simp_rw [show ∀ 𝔭, PowerSeries.coeff ij.1 (H 𝔭) =
      if ij.1 ≠ 0 ∧ 𝔭.card ∣ ij.1 then (𝔭.card : ℂ) * (multiPolePlaceChar χ S ξ η 𝔭) ^ (ij.1 / 𝔭.card) else 0 from
        fun _ => PowerSeries.coeff_mk _ _]
    rw [multiPole_logDeriv_coeff hp5 hΔ χ ht S hS0 ξ η (by omega) (by omega), coeff_prod_placesLeAway_eq hp5 hΔ χ S ξ η (Nat.sub_le d ij.1)]

/-- Construct an `𝔽_p`-rational monic element `v` of EXACT degree `M` whose zero divisor contains
a prescribed base-field effective divisor `B : Multiset (AffPt a b)`, whenever `B.card + 2 ≤ M`! -/
private lemma exists_monic_with_base_vanishing {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (B : Multiset (AffPt a b)) {M : ℕ} (hM : B.card + 2 ≤ M) :
    let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    have h2L : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
      have : CharP (AlgebraicClosure (ZMod p)) p := charP_of_injective_algebraMap ι.injective p; intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p 2).mp (by simpa using h0); have := Nat.le_of_dvd (by decide) hdvd; omega
    ∃ v : EllipticCoordRing (ZMod p) 1 a b, EllipticCoordRing.IsMonicDeg v M ∧
      ∀ Q : AffPt a b, ((B.count Q : ℤ) : WithTop ℤ) ≤ (ιRing h2L (Q.map ι).1 (EllipticCoordRing.mapRingHom ι a b v)).orderTop := by
  intro ι h2L; set k : ℕ := M - B.card; have hk2 : 2 ≤ k := by omega
  let S_B := AffPt.divSum B
  -- Build `C : FrobInvDiv a b k` with `AffPt.divSum C.1 = shortWeierstrassPointMap ι a b (-S_B)`!
  have hex_C : ∃ C : FrobInvDiv a b k, AffPt.divSum C.1 = shortWeierstrassPointMap ι a b (-S_B) := by
    by_cases hSB0 : S_B = 0
    · have hf0 : EllipticCoordRing.IsMonicDeg (EllipticCoordRing.eBasis a b k) k :=
        ⟨hk2, EllipticCoordRing.degInf_eBasis (by omega), by
          rw [EllipticCoordRing.coeffE_eBasis, ite_eq_left ⟨by omega, rfl⟩]⟩
      refine ⟨paramToDiv hp5 hΔ k (Sum.inl ⟨EllipticCoordRing.eBasis a b k, hf0⟩), ?_⟩
      rw [(paramToDiv_inl_spec hp5 hΔ k _).2, hSB0, neg_zero, map_zero]
    · let Qs : AffPt a b := ⟨-S_B, neg_ne_zero.mpr hSB0⟩; let e0 := EllipticCoordRing.eBasis a b (k + 1)
      let c0 : ZMod p := e0.fst.eval Qs.neg.x + Qs.neg.y * e0.snd.eval Qs.neg.x; let f0 := e0 - algebraMap (ZMod p) _ c0
      have hf0_m : EllipticCoordRing.IsMonicDeg f0 (k + 1) := by
        have he0 : EllipticCoordRing.IsMonicDeg e0 (k + 1) :=
          ⟨by omega, EllipticCoordRing.degInf_eBasis (by omega), by
            rw [EllipticCoordRing.coeffE_eBasis, ite_eq_left ⟨by omega, rfl⟩]⟩
        have hc_lt : (EllipticCoordRing.normPoly (-(algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) c0))).degree <
            ((k + 1 : ℕ) : WithBot ℕ) := by
          rw [show -(algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) c0) = algebraMap (ZMod p) _ (-c0) from (map_neg _ _).symm, EllipticCoordRing.normPoly_algebraMap]
          exact Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr (Nat.zero_lt_succ k))
        simpa [f0, sub_eq_add_neg] using isMonicDeg_add_lt he0 hc_lt
      have hf0_v : f0.fst.eval Qs.neg.x + Qs.neg.y * f0.snd.eval Qs.neg.x = 0 := by
        change (e0.fst - C c0).eval Qs.neg.x + Qs.neg.y * (e0.snd - 0).eval Qs.neg.x = 0
        simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_zero, c0]; ring
      refine ⟨paramToDiv hp5 hΔ k (Sum.inr ⟨Qs, ⟨f0, hf0_m, hf0_v⟩⟩), ?_⟩; rw [(paramToDiv_inr_spec hp5 hΔ k Qs ⟨f0, hf0_m, hf0_v⟩).2]; rfl
  obtain ⟨C, hC_sum⟩ := hex_C; let BL : Multiset (AffPt (ι a) (ι b)) := B.map (AffPt.map ι); let Dv_ms : Multiset (AffPt (ι a) (ι b)) := BL + C.1
  have hDv_card : Dv_ms.card = M := by dsimp only [Dv_ms, BL]; rw [Multiset.card_add, Multiset.card_map, C.2.1]; omega
  have hDv_frob : Dv_ms.map (frobAffPt a b) = Dv_ms := by
    dsimp only [Dv_ms, BL]; rw [Multiset.map_add, C.2.2, Multiset.map_map]; congr 1
    have hcomp : frobAffPt a b ∘ AffPt.map ι = AffPt.map ι := funext frobAffPt_map_base; rw [hcomp]
  have hDv_sum : AffPt.divSum Dv_ms = 0 := by dsimp only [Dv_ms, BL]; rw [AffPt.divSum_add, AffPt.divSum_map, hC_sum, map_neg, add_neg_cancel]
  let Dv : FrobInvDiv a b M := ⟨Dv_ms, hDv_card, hDv_frob⟩; obtain ⟨v₀, _, hv_sp⟩ := divToParam_inl_spec (by omega : 1 ≤ M) Dv hDv_sum
  refine ⟨v₀.1, v₀.2, fun Q => ?_⟩
  rw [ιRing_orderTop_eq_count h2L hv_sp (Q.map ι)]; apply WithTop.coe_le_coe.mpr; dsimp only [Dv, Dv_ms, BL]
  rw [Multiset.count_add, Multiset.count_map_eq_count' (AffPt.map ι) B (AffPt.map_injective ι a b)]; omega

/-- Modular shift-core lemma for `multiPoleDivCharSum_eq_zero_of_gt`:
shifting `g₁` by `t_s • v` where `v` is monic of degree `N - d₀` and vanishes to order
`≥ E_ex.count Q_j + (poleOrd η j + 1)` at every finite pole `Q_j = -S_j` (`j ≠ 0`) preserves
pole avoidance and shifts `multiPoleDivTrace` by `c₀ * t_s`! -/
private lemma multiPole_shift_core {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (hS_inj : Function.Injective S) (hS0 : S ⟨0, ht⟩ = 0)
    (ξ η : Fin t → ZMod p)
    {d : ℕ} (hd : rPoleDeg η + 1 ≤ d)
    (E_ex : Multiset (AffPt a b)) (N : ℕ)
    (g₁ v : EllipticCoordRing (ZMod p) 1 a b) (t_s : ZMod p)
    (D₁ D₂ : FrobInvDiv a b d)
    (hg₁ : EllipticCoordRing.IsMonicDeg g₁ N)
    (hv : EllipticCoordRing.IsMonicDeg v (N - poleOrd η ⟨0, ht⟩))
    (hNd : d ≤ N)
    (hsp₁ : Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)
        (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b g₁))) =
      AffPt.divIdeal (D₁.1 + E_ex.map (AffPt.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))
    (hsp₂ : Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)
        (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b (g₁ + t_s • v)))) =
      AffPt.divIdeal (D₂.1 + E_ex.map (AffPt.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))
    (hD₁_av : ∀ P ∈ D₁.1, avoidsPolesL S P)
    (hv_ord : ∀ (j : Fin t) (hj : j ∈ (Finset.univ : Finset (Fin t)).erase ⟨0, ht⟩),
      let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
      have h2L : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
        have : CharP (AlgebraicClosure (ZMod p)) p := charP_of_injective_algebraMap ι.injective p
        intro h0; have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff _ p 2).mp (by simpa using h0)); omega
      have hQne : -S j ≠ 0 := neg_ne_zero.mpr (fun h0 => (Finset.mem_erase.mp hj).1 (hS_inj (h0.trans hS0.symm)))
      let Qj : AffPt a b := ⟨-S j, hQne⟩
      (((E_ex.count Qj + (poleOrd η j + 1) : ℕ) : ℤ) : WithTop ℤ) ≤ (ιRing h2L (Qj.map ι).1 (EllipticCoordRing.mapRingHom ι a b v)).orderTop) :
    (∀ P ∈ D₂.1, avoidsPolesL S P) ∧
    multiPoleDivTrace S ξ η D₂ = multiPoleDivTrace S ξ η D₁ + (if η ⟨0, ht⟩ ≠ 0 then -3 * η ⟨0, ht⟩ else -2 * ξ ⟨0, ht⟩) * t_s := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)); have : CharP (AlgebraicClosure (ZMod p)) p := charP_of_injective_algebraMap ι.injective p
  have h2L : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff _ p 2).mp (by simpa using h0)); omega
  have hΔL : (shortWeierstrass (ι a) (ι b)).Δ ≠ 0 := by
    have hmap : (shortWeierstrass (ι a) (ι b)).Δ = ι (shortWeierstrass a b).Δ := by
      simp only [shortWeierstrass_Δ, map_neg, map_add, map_mul, map_pow, map_ofNat]
    rw [hmap]; exact (map_ne_zero_iff ι ι.injective).mpr hΔ
  let j₀ : Fin t := ⟨0, ht⟩; have hSj₀ : S j₀ = 0 := hS0; let d₀ : ℕ := poleOrd η j₀; have hd₀_range : d₀ = 2 ∨ d₀ = 3 := by dsimp only [d₀, poleOrd]; split_ifs <;> simp
  have hd₀_ge2 : 2 ≤ d₀ := by rcases hd₀_range with h | h <;> omega
  have hd₀_le3 : d₀ ≤ 3 := by rcases hd₀_range with h | h <;> omega
  have hd₀_le_D₀ : d₀ + 1 ≤ rPoleDeg η := Finset.single_le_sum (f := fun j : Fin t => poleOrd η j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
  have hD₀_ge : 3 ≤ rPoleDeg η := by omega
  let finIdx : Finset (Fin t) := Finset.univ.erase j₀
  have hQ_ne : ∀ j ∈ finIdx, -S j ≠ 0 := fun j hj => neg_ne_zero.mpr (fun h0 => (Finset.mem_erase.mp hj).1 (hS_inj (h0.trans hS0.symm)))
  let Qof : ∀ j ∈ finIdx, AffPt a b := fun j hj => ⟨-S j, hQ_ne j hj⟩
  let c₀ : ZMod p := if η j₀ ≠ 0 then -3 * η j₀ else -2 * ξ j₀
  have hav_iff : ∀ P : AffPt (ι a) (ι b), avoidsPolesL S P ↔ ∀ j (hj : j ∈ finIdx), P ≠ (Qof j hj).map ι := by
    intro P; constructor
    · intro hav j hj hEq; apply hav j
      have h1 : P.1 = -(shortWeierstrassPointMap ι a b (S j)) := by rw [hEq]; dsimp only [Qof, AffPt.map]; exact map_neg _ _
      rw [h1, neg_add_cancel]
    · intro hne j h0
      by_cases hj0 : j = j₀
      · subst hj0; rw [hS0, map_zero, add_zero] at h0; exact P.2 h0
      · have hj : j ∈ finIdx := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩; apply hne j hj; apply Subtype.ext; dsimp only [Qof, AffPt.map]
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0
  let g₂ := g₁ + t_s • v; have hv' : EllipticCoordRing.IsMonicDeg v (N - d₀) := hv; have hN_ge : rPoleDeg η + 1 ≤ N := le_trans hd hNd
  have hv_lt : (EllipticCoordRing.normPoly (t_s • v)).degree < (N : ℕ) := by
    by_cases ht0 : t_s = 0
    · rw [ht0, zero_smul, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
    · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, Polynomial.degree_mul,
        EllipticCoordRing.normPoly_algebraMap, Polynomial.degree_C (pow_ne_zero 2 ht0),
        zero_add, hv'.2.1]
      exact Nat.cast_lt.mpr (by omega)
  have hg₂ : EllipticCoordRing.IsMonicDeg g₂ N := isMonicDeg_add_lt hg₁ hv_lt
  have hg₁L : EllipticCoordRing.IsMonicDeg (EllipticCoordRing.mapRingHom ι a b g₁) N := (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr hg₁
  have hg₂L : EllipticCoordRing.IsMonicDeg (EllipticCoordRing.mapRingHom ι a b g₂) N := (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr hg₂
  have hfin_pole : ∀ j (hj : j ∈ finIdx), ((Qof j hj).map ι ∉ D₂.1) ∧ (((poleOrd η j + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (ιField h2L ((Qof j hj).map ι).1
          (algebraMap _ (FractionRing (EllipticCoordRing (AlgebraicClosure (ZMod p)) 1 (ι a) (ι b))) (EllipticCoordRing.mapRingHom ι a b g₂) /
           algebraMap _ (FractionRing (EllipticCoordRing (AlgebraicClosure (ZMod p)) 1 (ι a) (ι b)))
              (EllipticCoordRing.mapRingHom ι a b g₁) - 1)).orderTop := by
    intro j hj; let QjL := (Qof j hj).map ι; have hQj_not1 : QjL ∉ D₁.1 := fun hm => (hav_iff QjL).mp (hD₁_av QjL hm) j hj rfl
    have hord_g1 : (ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b g₁)).orderTop = ((E_ex.count (Qof j hj) : ℤ) : WithTop ℤ) := by
      rw [ιRing_orderTop_eq_count h2L hsp₁ QjL, Multiset.count_add, Multiset.count_eq_zero.mpr hQj_not1, zero_add,
        Multiset.count_map_eq_count' (AffPt.map ι) E_ex (AffPt.map_injective ι a b)]
    have hord_tv : (((E_ex.count (Qof j hj) + (poleOrd η j + 1) : ℕ) : ℤ) : WithTop ℤ) ≤
        (ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b (t_s • v))).orderTop := by
      have hsm : EllipticCoordRing.mapRingHom ι a b (t_s • v) = ι t_s • EllipticCoordRing.mapRingHom ι a b v := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]; congr 1; apply EllipticCoordRing.ext
        · change (Polynomial.C t_s).map ι = Polynomial.C (ι t_s); simp
        · change (0 : (ZMod p)[X]).map ι = 0; simp
      rw [hsm, Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C]
      simpa only [zero_add] using orderTop_mul_ge (dx := 0) (orderTop_C_ge_zero (ι t_s)) (hv_ord j hj)
    have hord_g2 : (ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b g₂)).orderTop = ((E_ex.count (Qof j hj) : ℤ) : WithTop ℤ) := by
      have hadd : ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b g₂) = ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b g₁) +
          ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b (t_s • v)) := by
        dsimp only [g₂]; rw [map_add, map_add]
      rw [hadd]
      have hlt : (ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b g₁)).orderTop <
          (ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b (t_s • v))).orderTop := by
        rw [hord_g1]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hord_tv
      rw [HahnSeries.orderTop_add_eq_left hlt, hord_g1]
    have hQj_not2 : QjL ∉ D₂.1 := by
      rw [ιRing_orderTop_eq_count h2L hsp₂ QjL, Multiset.count_add, Multiset.count_map_eq_count' (AffPt.map ι) E_ex (AffPt.map_injective ι a b)] at hord_g2
      have hcnt := WithTop.coe_injective hord_g2; have hc0 : D₂.1.count QjL = 0 := by omega
      exact Multiset.count_eq_zero.mp hc0
    refine ⟨hQj_not2, ?_⟩
    have hg1_l : ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b g₁) ≠ 0 := fun h0 => hg₁L.ne_zero (ιRing_injective h2L QjL.1 (h0.trans (map_zero _).symm))
    have hreq : ιField h2L QjL.1 (algebraMap _ (FractionRing (EllipticCoordRing (AlgebraicClosure (ZMod p)) 1 (ι a) (ι b))) (EllipticCoordRing.mapRingHom ι a b g₂) /
         algebraMap _ (FractionRing (EllipticCoordRing (AlgebraicClosure (ZMod p)) 1 (ι a) (ι b)))
            (EllipticCoordRing.mapRingHom ι a b g₁) - 1) =
        ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b (t_s • v)) /
        ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b g₁) := by
      rw [map_sub, map_div₀, map_one, ιField_algebraMap, ιField_algebraMap]
      have hg2_eq : ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b g₂) = ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b g₁) +
          ιRing h2L QjL.1 (EllipticCoordRing.mapRingHom ι a b (t_s • v)) := by
        dsimp only [g₂]; rw [map_add, map_add]
      rw [hg2_eq]; field_simp [hg1_l]; ring
    rw [hreq]; have hdiv := orderTop_div_ge hord_tv hord_g1; refine le_trans ?_ hdiv; apply WithTop.coe_le_coe.mpr; push_cast; omega
  have hD₂_av : ∀ P ∈ D₂.1, avoidsPolesL S P := fun P hP => (hav_iff P).mpr fun j hj hEq => (hfin_pole j hj).1 (hEq ▸ hP)
  refine ⟨hD₂_av, ?_⟩; apply ι.injective; rw [algebraMap_multiPoleDivTrace, map_add, algebraMap_multiPoleDivTrace, map_mul]
  have hsplit_sum : ∀ M : Multiset (AffPt (ι a) (ι b)), (M.map (multiPoleEvalL S ξ η)).sum =
        ∑ j : Fin t, (ι (ξ j) * (M.map fun P => affPointX (P.1 + shortWeierstrassPointMap ι a b (S j))).sum +
          ι (η j) * (M.map fun P => affPointY (P.1 + shortWeierstrassPointMap ι a b (S j))).sum) := fun M => by
    induction M using Multiset.induction with
    | empty => simp
    | cons P T ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]; unfold multiPoleEvalL; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]; ring
  rw [hsplit_sum D₂.1, hsplit_sum D₁.1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hsum1_zero : AffPt.divSum (D₁.1 + E_ex.map (AffPt.map ι)) = 0 := by
    obtain ⟨D', hsp', _, hsum'⟩ := AffPt.exists_divIdeal_eq_span h2L hΔL _ hg₁L.ne_zero; rwa [AffPt.divIdeal_injective (hsp₁.symm.trans hsp')]
  have hsum2_zero : AffPt.divSum (D₂.1 + E_ex.map (AffPt.map ι)) = 0 := by
    obtain ⟨D', hsp', _, hsum'⟩ := AffPt.exists_divIdeal_eq_span h2L hΔL _ hg₂L.ne_zero; rwa [AffPt.divIdeal_injective (hsp₂.symm.trans hsp')]
  have hD_sum_eq : AffPt.divSum D₁.1 = AffPt.divSum D₂.1 := by
    rw [AffPt.divSum_add] at hsum1_zero hsum2_zero; exact (eq_neg_of_add_eq_zero_left hsum1_zero).trans (eq_neg_of_add_eq_zero_left hsum2_zero).symm
  have hfin_eq : ∑ j ∈ finIdx, (ι (ξ j) * (D₂.1.map fun P => affPointX (P.1 + shortWeierstrassPointMap ι a b (S j))).sum +
       ι (η j) * (D₂.1.map fun P => affPointY (P.1 + shortWeierstrassPointMap ι a b (S j))).sum) =
      ∑ j ∈ finIdx,
      (ι (ξ j) * (D₁.1.map fun P => affPointX (P.1 + shortWeierstrassPointMap ι a b (S j))).sum +
       ι (η j) * (D₁.1.map fun P => affPointY (P.1 + shortWeierstrassPointMap ι a b (S j))).sum) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    let QjL := (Qof j hj).map ι
    have hsub_eq : ∀ P : AffPt (ι a) (ι b), P.1 + shortWeierstrassPointMap ι a b (S j) = P.1 - QjL.1 := fun P => by
      have hQj : QjL.1 = -(shortWeierstrassPointMap ι a b (S j)) := by dsimp only [QjL, Qof, AffPt.map]; exact map_neg _ _
      rw [hQj, sub_neg_eq_add]
    simp_rw [hsub_eq]; have hQj_not1 : QjL ∉ D₁.1 := fun hm => (hav_iff QjL).mp (hD₁_av QjL hm) j hj rfl
    have hQj_not2 : QjL ∉ D₂.1 := (hfin_pole j hj).1
    have hd_ge_j : poleOrd η j + 1 ≤ D₁.1.card := by
      rw [D₁.2.1]
      have h1 : poleOrd η j + 1 ≤ rPoleDeg η :=
        Finset.single_le_sum (f := fun i : Fin t => poleOrd η i + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hp_ge2 : 2 ≤ poleOrd η j := by unfold poleOrd; split_ifs <;> omega
    have hval_j : (((poleOrd η j + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ _ := (hfin_pole j hj).2
    have hinv := shifted_divCoordSum_eq_of_val_sub_ge h2L hΔL QjL (D₁.2.1.trans D₂.2.1.symm) hD_sum_eq hQj_not1 hQj_not2 hsum1_zero hsum2_zero
      hg₁L hg₂L hsp₁ hsp₂ hp_ge2 hd_ge_j (by simpa only [Nat.cast_add, Nat.cast_one] using hval_j)
    rw [hinv.1]
    by_cases hηj : η j ≠ 0
    · have hp3 : 3 ≤ poleOrd η j := by unfold poleOrd; rw [ite_eq_left hηj]
      rw [hinv.2 hp3]
    · push Not at hηj; rw [hηj, map_zero, zero_mul, zero_mul]
  rw [hfin_eq]
  have hj0_shift : (ι (ξ j₀) * (D₂.1.map fun P => affPointX (P.1 + shortWeierstrassPointMap ι a b (S j₀))).sum +
       ι (η j₀) * (D₂.1.map fun P => affPointY (P.1 + shortWeierstrassPointMap ι a b (S j₀))).sum) =
      (ι (ξ j₀) * (D₁.1.map fun P => affPointX (P.1 + shortWeierstrassPointMap ι a b (S j₀))).sum +
       ι (η j₀) * (D₁.1.map fun P => affPointY (P.1 + shortWeierstrassPointMap ι a b (S j₀))).sum) +
      ι c₀ * ι t_s := by
    simp_rw [hSj₀, map_zero, add_zero]; have htr1 := EllipticCoordRing.quotTrace_of_divIdeal_eq_span hsum1_zero hsp₁
    have htr2 := EllipticCoordRing.quotTrace_of_divIdeal_eq_span hsum2_zero hsp₂; simp only [Multiset.map_add, Multiset.sum_add] at htr1 htr2
    have hx1 : (D₁.1.map fun P => affPointX P.1).sum = EllipticCoordRing.quotTrace (EllipticCoordRing.mapRingHom ι a b g₁) (EllipticCoordRing.eBasis (ι a) (ι b) 2) -
        ((E_ex.map (AffPt.map ι)).map AffPt.x).sum := by
      change (D₁.1.map AffPt.x).sum = _; linear_combination -htr1.1
    have hx2 : (D₂.1.map fun P => affPointX P.1).sum = EllipticCoordRing.quotTrace (EllipticCoordRing.mapRingHom ι a b g₂) (EllipticCoordRing.eBasis (ι a) (ι b) 2) -
        ((E_ex.map (AffPt.map ι)).map AffPt.x).sum := by
      change (D₂.1.map AffPt.x).sum = _; linear_combination -htr2.1
    have hy1 : (D₁.1.map fun P => affPointY P.1).sum = EllipticCoordRing.quotTrace (EllipticCoordRing.mapRingHom ι a b g₁) (EllipticCoordRing.eBasis (ι a) (ι b) 3) -
        ((E_ex.map (AffPt.map ι)).map AffPt.y).sum := by
      change (D₁.1.map AffPt.y).sum = _; linear_combination -htr1.2
    have hy2 : (D₂.1.map fun P => affPointY P.1).sum = EllipticCoordRing.quotTrace (EllipticCoordRing.mapRingHom ι a b g₂) (EllipticCoordRing.eBasis (ι a) (ι b) 3) -
        ((E_ex.map (AffPt.map ι)).map AffPt.y).sum := by
      change (D₂.1.map AffPt.y).sum = _; linear_combination -htr2.2
    rw [hx1, hx2, hy1, hy2, EllipticCoordRing.quotTrace_X_mapRingHom ι hg₁, EllipticCoordRing.quotTrace_X_mapRingHom ι hg₂,
      EllipticCoordRing.quotTrace_Y_mapRingHom ι hg₁, EllipticCoordRing.quotTrace_Y_mapRingHom ι hg₂,
      EllipticCoordRing.quotTrace_X hg₁, EllipticCoordRing.quotTrace_X hg₂,
      EllipticCoordRing.quotTrace_Y hg₁, EllipticCoordRing.quotTrace_Y hg₂]
    simp_rw [ite_eq_right (by omega : N ≠ 2)]
    have hcf_gt : ∀ m, N - d₀ < m → EllipticCoordRing.coeffE v m = 0 := fun m hm => EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt hv'.2.1.le hm
    have hcf1 : EllipticCoordRing.coeffE g₂ (N - 1) = EllipticCoordRing.coeffE g₁ (N - 1) := by
      dsimp only [g₂]; rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, hcf_gt (N - 1) (by omega), mul_zero, add_zero]
    by_cases hη0 : η j₀ ≠ 0
    · have hd0_3 : d₀ = 3 := ite_eq_left hη0; have hc0_eq : c₀ = -3 * η j₀ := ite_eq_left hη0
      have hcf2 : EllipticCoordRing.coeffE g₂ (N - 2) = EllipticCoordRing.coeffE g₁ (N - 2) := by
        dsimp only [g₂]; rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, hcf_gt (N - 2) (by omega), mul_zero, add_zero]
      have hcf3 : EllipticCoordRing.coeffE g₂ (N - 3) = EllipticCoordRing.coeffE g₁ (N - 3) + t_s := by
        dsimp only [g₂]; rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, ← hd0_3, hv.2.2, mul_one]
      rw [hcf1, hcf2, hcf3, hc0_eq]; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
    · push Not at hη0; have hd0_2 : d₀ = 2 := ite_eq_right (not_not.mpr hη0); have hc0_eq : c₀ = -2 * ξ j₀ := ite_eq_right (not_not.mpr hη0)
      have hcf2 : EllipticCoordRing.coeffE g₂ (N - 2) = EllipticCoordRing.coeffE g₁ (N - 2) + t_s := by
        dsimp only [g₂]; rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, ← hd0_2, hv.2.2, mul_one]
      rw [hη0, hcf1, hcf2, hc0_eq]; simp only [map_zero, zero_mul, add_zero, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  rw [hj0_shift]; ring

/-- **UNCONDITIONAL `r`-POLE LANG-TWISTED FENCE 1 VANISHING (`d > 4 m_y + 3 m_x`, EVERY `χ`!):**
For EVERY prime `p ≥ 5`, EVERY smooth elliptic curve `E / 𝔽_p`, EVERY group character `χ`,
ANY `t ≥ 1` pairwise distinct shifts `S : Fin t → E(𝔽_p)` with `S 0 = 0`, and ANY active weights
`ξ η : Fin t → ZMod p` (`∀ j, ξ j ≠ 0 ∨ η j ≠ 0`):
`multiPoleDivCharSum hp5 hΔ χ S ξ η d = 0` for ALL `d > rPoleDeg η` (`= 4 m_y + 3 m_x`)! -/
theorem multiPoleDivCharSum_eq_zero_of_gt {p t : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (hS_inj : Function.Injective S) (hS0 : S ⟨0, ht⟩ = 0)
    (ξ η : Fin t → ZMod p) (hact : ∀ j : Fin t, ξ j ≠ 0 ∨ η j ≠ 0)
    {d : ℕ} (hd : rPoleDeg η + 1 ≤ d) :
    multiPoleDivCharSum hp5 hΔ χ S ξ η d = 0 := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)); have : CharP (AlgebraicClosure (ZMod p)) p := charP_of_injective_algebraMap ι.injective p
  have h2L : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff _ p 2).mp (by simpa using h0)); omega
  let j₀ : Fin t := ⟨0, ht⟩; let d₀ : ℕ := poleOrd η j₀; have hd₀_range : d₀ = 2 ∨ d₀ = 3 := by dsimp only [d₀, poleOrd]; split_ifs <;> simp
  have hd₀_ge2 : 2 ≤ d₀ := by rcases hd₀_range with h | h <;> omega
  have hd₀_le3 : d₀ ≤ 3 := by rcases hd₀_range with h | h <;> omega
  have hd₀_le_D₀ : d₀ + 1 ≤ rPoleDeg η := Finset.single_le_sum (f := fun j : Fin t => poleOrd η j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
  have hD₀_ge : 3 ≤ rPoleDeg η := by omega
  have hd1 : 1 ≤ d := by omega
  let finIdx : Finset (Fin t) := Finset.univ.erase j₀
  have hQ_ne : ∀ j ∈ finIdx, -S j ≠ 0 := fun j hj => neg_ne_zero.mpr (fun h0 => (Finset.mem_erase.mp hj).1 (hS_inj (h0.trans hS0.symm)))
  let Qof : ∀ j ∈ finIdx, AffPt a b := fun j hj => ⟨-S j, hQ_ne j hj⟩
  let B_fin : Multiset (AffPt a b) := finIdx.attach.val.bind fun j => (poleOrd η j.1 + 1) • {Qof j.1 j.2}
  have hB_fin_card : B_fin.card = rPoleDeg η - (d₀ + 1) := by
    dsimp only [B_fin]; rw [Multiset.card_bind]
    have hmap : (finIdx.attach.val.map (Multiset.card ∘ fun j : {x // x ∈ finIdx} =>
          (poleOrd η j.1 + 1) • ({Qof j.1 j.2} : Multiset (AffPt a b)))).sum =
        ∑ j ∈ finIdx, (poleOrd η j + 1) := by
      change ∑ j ∈ finIdx.attach, ((poleOrd η j.1 + 1) • ({Qof j.1 j.2} : Multiset (AffPt a b))).card = _
      simp only [Multiset.card_nsmul, Multiset.card_singleton, mul_one]; exact Finset.sum_attach finIdx (fun j => poleOrd η j + 1)
    rw [hmap]; unfold rPoleDeg; have hsp := Finset.add_sum_erase Finset.univ (fun j : Fin t => poleOrd η j + 1) (Finset.mem_univ j₀)
    change (d₀ + 1) + ∑ j ∈ finIdx, (poleOrd η j + 1) = ∑ j : Fin t, (poleOrd η j + 1) at hsp; omega
  have hB_fin_count : ∀ j (hj : j ∈ finIdx), poleOrd η j + 1 ≤ B_fin.count (Qof j hj) := by
    intro j hj; dsimp only [B_fin]; rw [Multiset.count_bind]
    change poleOrd η j + 1 ≤ ∑ x ∈ finIdx.attach, ((poleOrd η x.1 + 1) • ({Qof x.1 x.2} : Multiset (AffPt a b))).count (Qof j hj)
    have hmem : (⟨j, hj⟩ : {x // x ∈ finIdx}) ∈ finIdx.attach := Finset.mem_attach _ _
    have hle := Finset.single_le_sum (f := fun x : {x // x ∈ finIdx} =>
        ((poleOrd η x.1 + 1) • ({Qof x.1 x.2} : Multiset (AffPt a b))).count (Qof j hj))
      (fun _ _ => Nat.zero_le _) hmem
    have hself : ((poleOrd η j + 1) • ({Qof j hj} : Multiset (AffPt a b))).count (Qof j hj) = poleOrd η j + 1 := by
      rw [Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
    exact hself ▸ hle
  let c₀ : ZMod p := if η j₀ ≠ 0 then -3 * η j₀ else -2 * ξ j₀
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp only [c₀]
    by_cases hη : η j₀ ≠ 0
    · rw [ite_eq_left hη]
      have h3 : (3 : ZMod p) ≠ 0 := fun h0 => by have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)); omega
      exact mul_ne_zero (neg_ne_zero.mpr h3) hη
    · rw [ite_eq_right hη]; have hξ : ξ j₀ ≠ 0 := (hact j₀).resolve_right hη
      have h2 : (2 : ZMod p) ≠ 0 := fun h0 => by have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)); omega
      exact mul_ne_zero (neg_ne_zero.mpr h2) hξ
  unfold multiPoleDivCharSum; let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d; let eP := divEquivParam hp5 hΔ d hd1
  rw [Finset.sum_filter, ← Equiv.sum_comp eP.symm, Fintype.sum_sum_type, Fintype.sum_sigma]
  have heP_symm : ∀ x, eP.symm x = paramToDiv hp5 hΔ d x := fun _ => rfl
  simp_rw [heP_symm]
  -- Part 1 (`Sum.inl`, `Q = 0`, degree `N = d`):
  have hpart1 : ∑ f : MonicDeg a b d,
      (if ∀ P ∈ (paramToDiv hp5 hΔ d (Sum.inl f)).1, avoidsPolesL S P then
        χ (divSumBase (paramToDiv hp5 hΔ d (Sum.inl f))) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inl f))) : ℂ)
      else 0) = 0 := by
    have hM1 : B_fin.card + 2 ≤ d - d₀ := by rw [hB_fin_card]; omega
    obtain ⟨v, hv_m, hv_ord⟩ := exists_monic_with_base_vanishing hp5 hΔ B_fin hM1
    have hv_lt : ∀ t_s : ZMod p, (EllipticCoordRing.normPoly (t_s • v)).degree < (d : ℕ) := fun t_s => by
      by_cases ht0 : t_s = 0
      · rw [ht0, zero_smul, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, Polynomial.degree_mul,
          EllipticCoordRing.normPoly_algebraMap, Polynomial.degree_C (pow_ne_zero 2 ht0),
          zero_add, hv_m.2.1]
        exact Nat.cast_lt.mpr (by omega)
    let Good1 : Finset (MonicDeg a b d) := Finset.univ.filter fun f =>
      ∀ P ∈ (paramToDiv hp5 hΔ d (Sum.inl f)).1, avoidsPolesL S P
    have hrew1 : (∑ f : MonicDeg a b d,
        if ∀ P ∈ (paramToDiv hp5 hΔ d (Sum.inl f)).1, avoidsPolesL S P then
          χ (divSumBase (paramToDiv hp5 hΔ d (Sum.inl f))) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inl f))) : ℂ)
        else 0) =
        ∑ f : {x // x ∈ Good1}, (ZMod.stdAddChar (multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inl f.1))) : ℂ) := by
      rw [← Finset.sum_filter, ← Finset.sum_attach Good1]; refine Finset.sum_congr rfl fun f _ => ?_
      change χ (divSumBase ((divEquivParam hp5 hΔ d hd1).symm (Sum.inl f.1))) * _ = _
      rw [divSumBase_paramToDiv_inl hp5 hΔ hd1 f.1, AddChar.map_zero_eq_one, one_mul]
    rw [hrew1]
    have hsp1_eq : ∀ g : MonicDeg a b d, Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing (ι a) (ι b) (EllipticCoordRing.mapRingHom ι a b g.1))) =
          AffPt.divIdeal ((paramToDiv hp5 hΔ d (Sum.inl g)).1 + (0 : Multiset (AffPt a b)).map (AffPt.map ι)) := fun g => by
      rw [Multiset.map_zero, add_zero]; exact (paramToDiv_inl_spec hp5 hΔ d g).1
    have hstep1 : ∀ (t_s : ZMod p) (f : {x // x ∈ Good1}),
        let f' : MonicDeg a b d := ⟨f.1.1 + t_s • v, isMonicDeg_add_lt f.1.2 (hv_lt t_s)⟩
        f' ∈ Good1 ∧
        multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inl f')) = multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inl f.1)) + c₀ * t_s := by
      intro t_s f f'; have hres := multiPole_shift_core hp5 hΔ ht S hS_inj hS0 ξ η hd 0 d f.1.1 v t_s (paramToDiv hp5 hΔ d (Sum.inl f.1)) (paramToDiv hp5 hΔ d (Sum.inl f'))
        f.1.2 hv_m le_rfl (hsp1_eq f.1) (hsp1_eq f')
        (Finset.mem_filter.mp f.2).2
        (fun j hj => by
          simp only [Multiset.count_zero, zero_add]
          exact le_trans (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (hB_fin_count j hj))) (hv_ord (Qof j hj)))
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres.1⟩, hres.2⟩
    let shift1 : ZMod p → {x // x ∈ Good1} → {x // x ∈ Good1} := fun t_s f =>
      ⟨⟨f.1.1 + t_s • v, isMonicDeg_add_lt f.1.2 (hv_lt t_s)⟩, (hstep1 t_s f).1⟩
    have hbij1 : ∀ t_s : ZMod p, Function.Bijective (shift1 t_s) := fun t_s => Function.bijective_iff_has_inverse.mpr ⟨shift1 (-t_s),
        fun f => Subtype.ext (Subtype.ext (by dsimp only [shift1]; rw [neg_smul, add_neg_cancel_right])),
        fun f => Subtype.ext (Subtype.ext (by dsimp only [shift1]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero]))⟩
    exact sum_stdAddChar_shift_eq_zero shift1 hbij1 _ c₀ hc₀_ne fun t_s f => (hstep1 t_s f).2
  -- Part 2 (`Sum.inr ⟨Q, f⟩`, `Q ∈ AffPt a b`, degree `N = d + 1`):
  have hpart2 : ∑ Q : AffPt a b, ∑ f : MonicDegVanish a b (d + 1) Q.neg,
      (if ∀ P ∈ (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f⟩)).1, avoidsPolesL S P then
        χ (divSumBase (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f⟩))) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f⟩))) : ℂ)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun Q _ => ?_
    let B_Q : Multiset (AffPt a b) := Q.neg ::ₘ B_fin
    have hM2 : B_Q.card + 2 ≤ d + 1 - d₀ := by dsimp only [B_Q]; rw [Multiset.card_cons, hB_fin_card]; omega
    obtain ⟨v, hv_m, hv_ord⟩ := exists_monic_with_base_vanishing hp5 hΔ B_Q hM2
    have hv_vanQ : v.fst.eval Q.neg.x + Q.neg.y * v.snd.eval Q.neg.x = 0 := by
      have h1 := hv_ord Q.neg; have hcnt : 1 ≤ B_Q.count Q.neg := by dsimp only [B_Q]; rw [Multiset.count_cons_self]; omega
      have hge1 : ((1 : ℤ) : WithTop ℤ) ≤ (ιRing h2L (Q.neg.map ι).1 (EllipticCoordRing.mapRingHom ι a b v)).orderTop :=
        le_trans (WithTop.coe_le_coe.mpr (by exact_mod_cast hcnt)) h1
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide : ((0 : ℤ) : WithTop ℤ) < (1 : ℤ)) hge1)
      rw [AffPt.pt_eq_some (Q.neg.map ι), (ιRing_affine_orderTop_and_coeff_zero h2L (Q.neg.map ι).ns _).2] at hc0; apply ι.injective; rw [map_zero, ← hc0]
      change ι (v.fst.eval Q.neg.x + Q.neg.y * v.snd.eval Q.neg.x) =
        (v.fst.map ι).eval (Q.neg.map ι).x + (Q.neg.map ι).y * (v.snd.map ι).eval (Q.neg.map ι).x
      rw [AffPt.map_x, AffPt.map_y, Polynomial.eval_map_apply, Polynomial.eval_map_apply, map_add, map_mul]
    have hv_lt : ∀ t_s : ZMod p, (EllipticCoordRing.normPoly (t_s • v)).degree < ((d + 1 : ℕ) : WithBot ℕ) := fun t_s => by
      by_cases ht0 : t_s = 0
      · rw [ht0, zero_smul, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe (d + 1)
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, Polynomial.degree_mul,
          EllipticCoordRing.normPoly_algebraMap, Polynomial.degree_C (pow_ne_zero 2 ht0),
          zero_add, hv_m.2.1]
        exact Nat.cast_lt.mpr (by omega)
    let GoodQ : Finset (MonicDegVanish a b (d + 1) Q.neg) := Finset.univ.filter fun f =>
      ∀ P ∈ (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f⟩)).1, avoidsPolesL S P
    have hrewQ : (∑ f : MonicDegVanish a b (d + 1) Q.neg,
        if ∀ P ∈ (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f⟩)).1, avoidsPolesL S P then
          χ (divSumBase (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f⟩))) * (ZMod.stdAddChar (multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f⟩))) : ℂ)
        else 0) =
        χ Q.1 * ∑ f : {x // x ∈ GoodQ}, (ZMod.stdAddChar (multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f.1⟩))) : ℂ) := by
      rw [← Finset.sum_filter, ← Finset.sum_attach GoodQ, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_
      change χ (divSumBase ((divEquivParam hp5 hΔ d hd1).symm (Sum.inr ⟨Q, f.1⟩))) * _ = _; rw [divSumBase_paramToDiv_inr hp5 hΔ hd1 Q f.1]
    rw [hrewQ]
    suffices hinner : ∑ f : {x // x ∈ GoodQ}, (ZMod.stdAddChar (multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f.1⟩))) : ℂ) = 0 by
      rw [hinner, mul_zero]
    have hmk_van : ∀ (t_s : ZMod p) (f : MonicDegVanish a b (d + 1) Q.neg),
        (f.1 + t_s • v).fst.eval Q.neg.x + Q.neg.y * (f.1 + t_s • v).snd.eval Q.neg.x = 0 := fun t_s f => by
      change (f.1.fst + C t_s * v.fst).eval Q.neg.x + Q.neg.y * (f.1.snd + C t_s * v.snd).eval Q.neg.x = 0
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination f.2.2 + t_s * hv_vanQ
    have hsp_eq : ∀ g : MonicDegVanish a b (d + 1) Q.neg, Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing (ι a) (ι b) (EllipticCoordRing.mapRingHom ι a b g.1))) =
          AffPt.divIdeal ((paramToDiv hp5 hΔ d (Sum.inr ⟨Q, g⟩)).1 + ({Q.neg} : Multiset (AffPt a b)).map (AffPt.map ι)) := fun g => by
      refine (paramToDiv_inr_spec hp5 hΔ d Q g).1.trans (congrArg AffPt.divIdeal ?_); rw [Multiset.map_singleton]
      exact (Multiset.singleton_add _ _).symm.trans (add_comm _ _)
    have hstepQ : ∀ (t_s : ZMod p) (f : {x // x ∈ GoodQ}),
        let f' : MonicDegVanish a b (d + 1) Q.neg := ⟨f.1.1 + t_s • v, isMonicDeg_add_lt f.1.2.1 (hv_lt t_s), hmk_van t_s f.1⟩
        f' ∈ GoodQ ∧
        multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f'⟩)) =
          multiPoleDivTrace S ξ η (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f.1⟩)) + c₀ * t_s := by
      intro t_s f f'
      have hres := multiPole_shift_core hp5 hΔ ht S hS_inj hS0 ξ η hd {Q.neg} (d + 1) f.1.1 v t_s
        (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f.1⟩)) (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f'⟩))
        f.1.2.1 hv_m (by omega)
        (hsp_eq f.1) (hsp_eq f') (Finset.mem_filter.mp f.2).2
        (fun j hj => by
          have hcnt_BQ : ({Q.neg} : Multiset (AffPt a b)).count (Qof j hj) + (poleOrd η j + 1) ≤ B_Q.count (Qof j hj) := by
            dsimp only [B_Q]; rw [Multiset.count_cons, Multiset.count_singleton]; have := hB_fin_count j hj; split_ifs <;> omega
          exact le_trans (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hcnt_BQ)) (hv_ord (Qof j hj)))
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres.1⟩, hres.2⟩
    let shiftQ : ZMod p → {x // x ∈ GoodQ} → {x // x ∈ GoodQ} := fun t_s f =>
      ⟨⟨f.1.1 + t_s • v, isMonicDeg_add_lt f.1.2.1 (hv_lt t_s), hmk_van t_s f.1⟩, (hstepQ t_s f).1⟩
    have hbijQ : ∀ t_s : ZMod p, Function.Bijective (shiftQ t_s) := fun t_s => Function.bijective_iff_has_inverse.mpr ⟨shiftQ (-t_s),
        fun f => Subtype.ext (Subtype.ext (by dsimp only [shiftQ]; rw [neg_smul, add_neg_cancel_right])),
        fun f => Subtype.ext (Subtype.ext (by dsimp only [shiftQ]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero]))⟩
    exact sum_stdAddChar_shift_eq_zero shiftQ hbijQ _ c₀ hc₀_ne fun t_s f => (hstepQ t_s f).2
  rw [hpart1, hpart2, add_zero]

/-- **UNCONDITIONAL `r`-POLE FENCE 1 DISCHARGE (`R.card ≤ 4 m_y + 3 m_x`, EVERY `χ`!):** -/
theorem exists_multiPole_Lpoly_roots {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (hS_inj : Function.Injective S) (hS0 : S ⟨0, ht⟩ = 0)
    (ξ η : Fin t → ZMod p) (hact : ∀ j : Fin t, ξ j ≠ 0 ∨ η j ≠ 0) :
    ∃ R : Multiset ℂ, R.card ≤ rPoleDeg η ∧
      ∀ m ≥ 1, multiPoleLangSumSeq a b χ S ξ η m = -(R.map (· ^ m)).sum :=
  exists_roots_of_newton_rec
    (multiPoleLangSumSeq a b χ S ξ η)
    (multiPoleDivCharSum hp5 hΔ χ S ξ η) (rPoleDeg η)
    (multiPoleDivCharSum_zero hp5 hΔ χ S ξ η)
    (fun _ hd => multiPoleDivCharSum_eq_zero_of_gt hp5 hΔ χ ht S hS_inj hS0 ξ η hact (by omega))
    (fun _ hd => multiPoleDivCharSum_newton_rec hp5 hΔ χ ht S hS0 ξ η hd)

end Section1FrontAFence1

/-! ## Section 2: Front A Stage 2 — Unconditional `r`-Pole Multi-Pole Bombieri–Stepanov Fence 2
    & Exact Sharp Weil Bounds `|S_r| ≤ (4 m_y + 3 m_x) √p` (ZERO `G4`!) -/

section Section2FrontAFence2

open Polynomial
open scoped Classical

local instance instIsDomainEllipticCoordRingOne_s2 {K : Type*} [Field K] {a b : K} :
    IsDomain (EllipticCoordRing K 1 a b) :=
  EllipticCoordRing.isDomain_of_ne_zero one_ne_zero

noncomputable local instance instAlgebraK_FEL_s2 {K : Type*} [Field K] {a b : AlgebraicClosure K} :
    Algebra K (FractionRing (EllipticCoordRing (AlgebraicClosure K) 1 a b)) :=
  Algebra.compHom _ (algebraMap K (AlgebraicClosure K))

local instance instScalarTowerK_FEL_s2 {K : Type*} [Field K] {a b : AlgebraicClosure K} :
    IsScalarTower K (AlgebraicClosure K) (FractionRing (EllipticCoordRing (AlgebraicClosure K) 1 a b)) :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance instScalarTowerK_ASRing_s2 {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {a b : AlgebraicClosure K} (α : FractionRing (EllipticCoordRing (AlgebraicClosure K) 1 a b)) :
    IsScalarTower K (AlgebraicClosure K) (ASRing p α) :=
  IsScalarTower.of_algebraMap_eq' rfl

private lemma laurentMapHom_ιRing_dec {K K' : Type*} [Field K] [Field K']
    [dK : DecidableEq K] [dK' : DecidableEq K']
    (φ : K →+* K') (h2 : (2 : K) ≠ 0) (h2' : (2 : K') ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) (u : EllipticCoordRing K 1 a b) :
    laurentMapHom φ (ιRing h2 P u) =
      ιRing h2' (shortWeierstrassPointMap φ a b P) (EllipticCoordRing.mapRingHom φ a b u) := by
  obtain rfl : dK = Classical.decEq K := Subsingleton.elim _ _; obtain rfl : dK' = Classical.decEq K' := Subsingleton.elim _ _
  exact laurentMapHom_ιRing φ h2 h2' P u

private lemma castWeierstrassMap_id_comp {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [DecidableEq K₁] [DecidableEq K₂] {a₀ b₀ : K₁} {a₁ b₁ a₂ b₂ : K₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : (shortWeierstrass a₀ b₀).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point)
    (P : (shortWeierstrass a₀ b₀).toAffine.Point) :
    castWeierstrassMap ha hb (AddMonoidHom.id _) (f P) = castWeierstrassMap ha hb f P := by
  subst ha; subst hb; rfl

private lemma shortWeierstrassPointMap_langPtK_dec {p : ℕ} [Fact p.Prime] {F₁ F₂ : Type*}
    [Field F₁] [Field F₂] [d₁ : DecidableEq F₁] [d₂ : DecidableEq F₂]
    [CharP F₁ p] [CharP F₂ p] [Algebra (ZMod p) F₁] [Algebra (ZMod p) F₂]
    (φ : F₁ →+* F₂) (hφ_zmod : ∀ c : ZMod p, φ (algebraMap (ZMod p) F₁ c) = algebraMap (ZMod p) F₂ c)
    {a b : ZMod p}
    (P : (shortWeierstrass (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)).toAffine.Point) :
    castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b))
      (langPtK F₁ P) =
    langPtK F₂ (castWeierstrassMap (hφ_zmod a) (hφ_zmod b) (AddMonoidHom.id _)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b) P)) := by
  rw [castWeierstrassMap_id_comp]; obtain rfl : d₁ = Classical.decEq F₁ := Subsingleton.elim _ _
  obtain rfl : d₂ = Classical.decEq F₂ := Subsingleton.elim _ _; exact shortWeierstrassPointMap_langPtK φ hφ_zmod P

/-! ### 2A. `r`-Pole Lang Rational Function `f_tot = ∑_j f_j`, Total Pole Set `SInf` of Size `t · n`,
    Monic `K`-Rational Denominator `H`, and Numerator `NP0 = H^{mMax} · f_tot` -/

/-- Existence and exact local valuations of the `r`-pole Lang rational function
`f_tot(Q) = ∑_{j : Fin t} (ξ_j x(L(Q) + R₀ + S_j) + η_j y(L(Q) + R₀ + S_j)) + c`
in `FractionRing (EllipticCoordRing K 1 aK bK)`, built directly by summing Track 21's
`exists_langRatFn_spec` over the `t` pairwise distinct shifts `S : Fin t → E(𝔽_p)`! -/
theorem exists_rPole_langRatFn_spec {p t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
    (a b : ZMod p)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point) (hS_inj : Function.Injective S)
    (ξ η : Fin t → ZMod p) (hact : ∀ j : Fin t, ξ j ≠ 0 ∨ η j ≠ 0) (c : K) :
    let aK := algebraMap (ZMod p) K a; let bK := algebraMap (ZMod p) K b; let L := AlgebraicClosure K; let aL := algebraMap K L aK; let bL := algebraMap K L bK
    have h2L : (2 : L) ≠ 0 := by
      have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p; intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0); have := Nat.le_of_dvd (by decide) hdvd; omega
    ∃ f_tot : FractionRing (EllipticCoordRing K 1 aK bK), ∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        let SL : Fin t → (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          fun j => shortWeierstrassPointMap (algebraMap (ZMod p) L) a b (S j)
        (∀ j₀ : Fin t, langPtK L P_zmod + R₀_zmod + SL j₀ = 0 → (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).orderTop = ((-(poleOrd η j₀ : ℤ) : ℤ) : WithTop ℤ)) ∧
        ((∀ j : Fin t, langPtK L P_zmod + R₀_zmod + SL j ≠ 0) → ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).orderTop ∧
          (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).coeff 0 = (∑ j : Fin t, (algebraMap (ZMod p) L (ξ j) * affPointX (langPtK L P_zmod + R₀_zmod + SL j) +
               algebraMap (ZMod p) L (η j) * affPointY (langPtK L P_zmod + R₀_zmod + SL j))) +
            algebraMap K L c) := by
  intro aK bK L aL bL h2L; have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hKL_zmod : ∀ r : ZMod p, algebraMap K L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) L r := fun r => (IsScalarTower.algebraMap_apply (ZMod p) K L r).symm
  have haL_eq : aL = algebraMap (ZMod p) L a := hKL_zmod a; have hbL_eq : bL = algebraMap (ZMod p) L b := hKL_zmod b; let j_zero : Fin t := ⟨0, ht⟩
  let SK : Fin t → (shortWeierstrass aK bK).toAffine.Point := fun j => shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)
  let cJ : Fin t → K := fun j => if j = j_zero then c else 0
  have hex_j : ∀ j : Fin t, ∃ fj : FractionRing (EllipticCoordRing K 1 aK bK), ∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod := castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _) P
        let Rj_zmod := castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) (R₀ + SK j)
        (langPtK L P_zmod + Rj_zmod = 0 → (ιField h2L P (mapFracHom (algebraMap K L) aK bK fj)).orderTop = ((-(poleOrd η j : ℤ) : ℤ) : WithTop ℤ)) ∧
        (∀ xS yS hS, langPtK L P_zmod + Rj_zmod = WeierstrassCurve.Affine.Point.some xS yS hS →
          ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK fj)).orderTop ∧
          (ιField h2L P (mapFracHom (algebraMap K L) aK bK fj)).coeff 0 =
            algebraMap (ZMod p) L (ξ j) * xS + algebraMap (ZMod p) L (η j) * yS + algebraMap K L (cJ j)) :=
    fun j => exists_langRatFn_spec hp5 a b (R₀ + SK j) (ξ j) (η j) (hact j) (cJ j)
  choose fj hfj using hex_j
  -- Compatibility: `cast (map (K→L) (SK j)) = map (ZMod p → L) (S j)`.
  have hSK_to_L : ∀ j : Fin t, castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) (SK j) =
        shortWeierstrassPointMap (algebraMap (ZMod p) L) a b (S j) := fun j => by
    cases hSj : S j with
    | zero =>
      dsimp only [SK]; rw [hSj]
      change castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK)
          (shortWeierstrassPointMap (algebraMap (ZMod p) K) a b 0) =
        shortWeierstrassPointMap (algebraMap (ZMod p) L) a b 0
      simp only [map_zero]
    | some x₀ y₀ hns₀ =>
      dsimp only [SK]; rw [hSj]; have hnsL : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
          (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) :=
        (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) L) a b x₀ y₀).mpr hns₀
      change castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK)
          (WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) K x₀) (algebraMap (ZMod p) K y₀) _) =
        WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) hnsL
      rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ (by rw [hKL_zmod, hKL_zmod]; exact hnsL) rfl]; simp only [hKL_zmod]
  refine ⟨∑ j : Fin t, fj j, fun P => ?_⟩
  intro P_zmod R₀_zmod SL
  have hshift_eq : ∀ j : Fin t, langPtK L P_zmod + castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) (R₀ + SK j) =
      langPtK L P_zmod + R₀_zmod + SL j := fun j => by
    rw [map_add, hSK_to_L j, add_assoc]
  have hι_sum : ιField h2L P (mapFracHom (algebraMap K L) aK bK (∑ j : Fin t, fj j)) =
      ∑ j : Fin t, ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j)) := by
    rw [map_sum, map_sum]
  have hSL_inj : Function.Injective SL := (shortWeierstrassPointMap_injective (algebraMap (ZMod p) L) a b).comp hS_inj
  have hreg_j : ∀ j : Fin t, langPtK L P_zmod + R₀_zmod + SL j ≠ 0 → ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j))).orderTop ∧
      (ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j))).coeff 0 = algebraMap (ZMod p) L (ξ j) * affPointX (langPtK L P_zmod + R₀_zmod + SL j) +
        algebraMap (ZMod p) L (η j) * affPointY (langPtK L P_zmod + R₀_zmod + SL j) +
        algebraMap K L (cJ j) := fun j hne => by
    cases hPt : langPtK L P_zmod + R₀_zmod + SL j with
    | zero => exact absurd hPt hne
    | some xS yS hS =>
      have hspec := (hfj j P).2 xS yS hS ((hshift_eq j).trans hPt); exact ⟨hspec.1, hspec.2⟩
  constructor
  · intro j₀ hj₀; rw [hι_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hmain : (ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j₀))).orderTop =
        ((-(poleOrd η j₀ : ℤ) : ℤ) : WithTop ℤ) :=
      (hfj j₀ P).1 ((hshift_eq j₀).trans hj₀)
    have hrest_ge0 : ∀ s : Finset (Fin t), (∀ j ∈ s, j ≠ j₀) →
        ((0 : ℤ) : WithTop ℤ) ≤ (∑ j ∈ s, ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j))).orderTop := fun s hs => by
      induction s using Finset.induction with
      | empty => simp [HahnSeries.orderTop_zero]
      | insert a t' hat ih =>
        rw [Finset.sum_insert hat]
        have ha_ne : langPtK L P_zmod + R₀_zmod + SL a ≠ 0 := by
          intro h0; have heq : SL a = SL j₀ := add_left_cancel (h0.trans hj₀.symm); exact hs a (Finset.mem_insert_self a t') (hSL_inj heq)
        exact orderTop_add_ge (hreg_j a ha_ne).1 (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
    have hrest := hrest_ge0 (Finset.univ.erase j₀) (fun j hj => (Finset.mem_erase.mp hj).1)
    have hp_pos : (0 : ℤ) < (poleOrd η j₀ : ℤ) := by unfold poleOrd; split_ifs <;> omega
    have hlt : (ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j₀))).orderTop <
        (∑ j ∈ Finset.univ.erase j₀, ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j))).orderTop := by
      rw [hmain]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hrest
    rw [HahnSeries.orderTop_add_eq_left hlt, hmain]
  · intro hall; rw [hι_sum]; constructor
    · have hsum_ge0 : ∀ s : Finset (Fin t),
          ((0 : ℤ) : WithTop ℤ) ≤ (∑ j ∈ s, ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j))).orderTop := fun s => by
        induction s using Finset.induction with
        | empty => simp [HahnSeries.orderTop_zero]
        | insert a t' hat ih =>
          rw [Finset.sum_insert hat]; exact orderTop_add_ge (hreg_j a (hall a)).1 ih
      exact hsum_ge0 Finset.univ
    · have hsum_c0 : ∀ s : Finset (Fin t),
          (∑ j ∈ s, ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j))).coeff 0 =
          ∑ j ∈ s, (ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j))).coeff 0 := fun s => by
        induction s using Finset.induction with
        | empty => simp
        | insert a t' hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, HahnSeries.coeff_add, ih]
      rw [hsum_c0 Finset.univ]
      have hterm : ∀ j : Fin t, (ιField h2L P (mapFracHom (algebraMap K L) aK bK (fj j))).coeff 0 =
            (algebraMap (ZMod p) L (ξ j) * affPointX (langPtK L P_zmod + R₀_zmod + SL j) + algebraMap (ZMod p) L (η j) * affPointY (langPtK L P_zmod + R₀_zmod + SL j)) +
            algebraMap K L (cJ j) := fun j => (hreg_j j (hall j)).2
      simp_rw [hterm]; rw [Finset.sum_add_distrib]; congr 1
      have hc_sum : ∑ j : Fin t, algebraMap K L (cJ j) = algebraMap K L c := by
        rw [Finset.sum_eq_single j_zero]
        · dsimp only [cJ]; rw [ite_eq_left rfl]
        · intro j _ hne; dsimp only [cJ]; rw [ite_eq_right hne, map_zero]
        · intro hnot; exact absurd (Finset.mem_univ j_zero) hnot
      exact hc_sum

/-- Total `r`-pole set `SInf` of exact size `N = t * n`, its `K`-rational affine sum `QSigmaK`,
and the monic `K`-rational denominator `H ∈ E0_K` vanishing to order `1` on `SInfAff + δ · (-QSigmaK)`. -/
private lemma exists_rPole_SInf_and_H {p t : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (hS_inj : Function.Injective S) :
    let aK := algebraMap (ZMod p) K a; let bK := algebraMap (ZMod p) K b; let L := AlgebraicClosure K; let aL := algebraMap K L aK; let bL := algebraMap K L bK
    let n : ℕ := Fintype.card (shortWeierstrass a b).toAffine.Point
    let SK : Fin t → (shortWeierstrass aK bK).toAffine.Point :=
      fun j => shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)
    have h2L : (2 : L) ≠ 0 := by
      have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p; intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0); have := Nat.le_of_dvd (by decide) hdvd; omega
    ∃ (SInf : Finset (shortWeierstrass aL bL).toAffine.Point)
      (QSigmaK : (shortWeierstrass aK bK).toAffine.Point)
      (H : EllipticCoordRing K 1 aK bK),
      let δ : ℕ := if QSigmaK = 0 then 0 else 1; let eO : ℕ := if ∃ j : Fin t, R₀ + SK j = 0 then 1 else 0
      SInf.card = t * n ∧
      (∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        P ∈ SInf ↔ ∃ j : Fin t, langPtK L P_zmod + R₀_zmod + shortWeierstrassPointMap (algebraMap (ZMod p) L) a b (S j) = 0) ∧
      ((0 : (shortWeierstrass aL bL).toAffine.Point) ∈ SInf ↔ ∃ j : Fin t, R₀ + SK j = 0) ∧
      H ≠ 0 ∧
      (EllipticCoordRing.normPoly H).degree = ((t * n - eO + δ : ℕ) : WithBot ℕ) ∧
      (∀ P : AffPt aL bL, (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).orderTop =
          (((if P.1 ∈ SInf then 1 else 0) +
            (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ)) := by
  intro aK bK L aL bL n SK h2L; have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hKL_zmod : ∀ r : ZMod p, algebraMap K L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) L r := fun r => (IsScalarTower.algebraMap_apply (ZMod p) K L r).symm
  have haL_eq : aL = algebraMap (ZMod p) L a := hKL_zmod a; have hbL_eq : bL = algebraMap (ZMod p) L b := hKL_zmod b
  obtain ⟨mK, _, hcard_K⟩ := FiniteField.card K p
  have hex_Qz : ∀ j : Fin t, ∃ Q_z : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point,
      langPtK L Q_z = -(castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) (R₀ + SK j)) :=
    fun j => exists_langPt_eq_neg_of_mem_K hp5 mK.2 hΔ K hcard_K (R₀ + SK j)
  choose Q_z hQ_z using hex_Qz
  let toZmod : (shortWeierstrass aL bL).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
    castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _)
  let fromZmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point →+
      (shortWeierstrass aL bL).toAffine.Point :=
    castWeierstrassMap haL_eq.symm hbL_eq.symm (AddMonoidHom.id _)
  have hto_from : ∀ P, toZmod (fromZmod P) = P := fun P => by
    cases P with
    | zero => change toZmod (fromZmod 0) = 0; simp
    | some x y hns =>
      have hns1 : (shortWeierstrass aL bL).toAffine.Nonsingular x y := by rwa [haL_eq, hbL_eq]
      dsimp only [toZmod, fromZmod]; rw [castWeierstrassMap_some haL_eq.symm hbL_eq.symm _ _ _ _ _ hns1 rfl, castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hns rfl]
  have hfrom_to : ∀ P, fromZmod (toZmod P) = P := fun P => by
    cases P with
    | zero => change fromZmod (toZmod 0) = 0; simp
    | some x y hns =>
      have hns1 : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular x y := by rwa [← haL_eq, ← hbL_eq]
      dsimp only [toZmod, fromZmod]; rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hns1 rfl, castWeierstrassMap_some haL_eq.symm hbL_eq.symm _ _ _ _ _ hns rfl]
  let embFp : (shortWeierstrass a b).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
    shortWeierstrassPointMap (algebraMap (ZMod p) L) a b
  have hembFp_inj : Function.Injective embFp := shortWeierstrassPointMap_injective _ _ _
  have hSK_to_L : ∀ j : Fin t, castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) (SK j) = embFp (S j) := fun j => by
    cases hSj : S j with
    | zero =>
      dsimp only [SK, embFp]; rw [hSj]
      change castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK)
          (shortWeierstrassPointMap (algebraMap (ZMod p) K) a b 0) =
        shortWeierstrassPointMap (algebraMap (ZMod p) L) a b 0
      simp only [map_zero]
    | some x₀ y₀ hns₀ =>
      dsimp only [SK, embFp]; rw [hSj]; have hnsL : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
          (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) :=
        (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) L) a b x₀ y₀).mpr hns₀
      change castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK)
          (WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) K x₀) (algebraMap (ZMod p) K y₀) _) =
        WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) hnsL
      rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ (by rw [hKL_zmod, hKL_zmod]; exact hnsL) rfl]; simp only [hKL_zmod]
  have hker_lang : ∀ P : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point,
      langPtK L P = 0 ↔ ∃ A : (shortWeierstrass a b).toAffine.Point, embFp A = P := fun P => by
    have hsub : langPtK L P = 0 ↔ frobPtK L P = P := sub_eq_zero; rw [hsub]; constructor
    · intro hfix
      cases P with
      | zero => exact ⟨0, map_zero embFp⟩
      | some x y hns =>
        have hns_p : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (x ^ p) (y ^ p) := by
          have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p L) _ _ x y).mpr hns
          rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
        rw [frobPtK_some L hns hns_p] at hfix
        rcases WeierstrassCurve.Affine.Point.some.inj hfix with ⟨hx, hy⟩
        obtain ⟨x₀, hx₀⟩ := (frob_fix_iff_mem_zmod x).mp hx; obtain ⟨y₀, hy₀⟩ := (frob_fix_iff_mem_zmod y).mp hy
        have hns₀ : (shortWeierstrass a b).toAffine.Nonsingular x₀ y₀ := (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) L) a b x₀ y₀).mp (by rwa [hx₀, hy₀])
        refine ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns₀, ?_⟩
        change WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) _ = _; simp only [hx₀, hy₀]
    · rintro ⟨A, rfl⟩
      cases A with
      | zero => change frobPtK L (embFp 0) = embFp 0; rw [map_zero, map_zero]
      | some x₀ y₀ hns₀ =>
        have hnsL : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) :=
          (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) L) a b x₀ y₀).mpr hns₀
        have hxp : (algebraMap (ZMod p) L x₀) ^ p = algebraMap (ZMod p) L x₀ := by rw [← map_pow, ZMod.pow_card]
        have hyp : (algebraMap (ZMod p) L y₀) ^ p = algebraMap (ZMod p) L y₀ := by rw [← map_pow, ZMod.pow_card]
        have hnsL' : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            ((algebraMap (ZMod p) L x₀) ^ p) ((algebraMap (ZMod p) L y₀) ^ p) := by rwa [hxp, hyp]
        change frobPtK L (WeierstrassCurve.Affine.Point.some _ _ hnsL) = WeierstrassCurve.Affine.Point.some _ _ hnsL; rw [frobPtK_some L hnsL hnsL']
        simp only [hxp, hyp]
  -- Build `SInf_j` and total `SInf = ⋃_j SInf_j`:
  let SInfJ : Fin t → Finset (shortWeierstrass aL bL).toAffine.Point := fun j =>
    Finset.univ.image fun A : (shortWeierstrass a b).toAffine.Point => fromZmod (Q_z j + embFp A)
  let SInf : Finset (shortWeierstrass aL bL).toAffine.Point := Finset.univ.biUnion SInfJ
  have hSInfJ_iff : ∀ j (P : (shortWeierstrass aL bL).toAffine.Point), P ∈ SInfJ j ↔ langPtK L (toZmod P) +
          castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀ +
          embFp (S j) = 0 := fun j P => by
    simp only [SInfJ, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨A, rfl⟩
      rw [hto_from, map_add, (hker_lang (embFp A)).mpr ⟨A, rfl⟩, add_zero, hQ_z j, map_add, hSK_to_L j]; abel
    · intro h0
      have hlang_sub : langPtK L (toZmod P - Q_z j) = 0 := by rw [map_sub, hQ_z j, map_add, hSK_to_L j, sub_neg_eq_add, ← add_assoc]; exact h0
      obtain ⟨A, hA⟩ := (hker_lang _).mp hlang_sub; refine ⟨A, ?_⟩; have hsum : Q_z j + embFp A = toZmod P := by rw [hA]; abel
      rw [hsum, hfrom_to]
  have hSInf_iff : ∀ P : (shortWeierstrass aL bL).toAffine.Point, P ∈ SInf ↔ ∃ j : Fin t,
        langPtK L (toZmod P) + castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀ + embFp (S j) = 0 := fun P => by
    simp only [SInf, Finset.mem_biUnion, Finset.mem_univ, true_and, hSInfJ_iff]
  have hSInfJ_card : ∀ j : Fin t, (SInfJ j).card = n := fun j => by
    rw [Finset.card_image_of_injective]
    · rfl
    · intro A₁ A₂ h; have h1 := congrArg toZmod h; rw [hto_from, hto_from] at h1; exact hembFp_inj (add_left_cancel h1)
  have hSInfJ_disj : (Set.univ : Set (Fin t)).PairwiseDisjoint SInfJ := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro P h1 h2; have e1 := (hSInfJ_iff j₁ P).mp h1
    have e2 := (hSInfJ_iff j₂ P).mp h2; exact hne (hS_inj (hembFp_inj (add_left_cancel (e1.trans e2.symm))))
  have hSInf_card : SInf.card = t * n := by
    dsimp only [SInf]; rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hSInfJ_disj (Set.mem_univ _) (Set.mem_univ _) hne)]
    simp_rw [hSInfJ_card]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Affine part `SInfAff` and `0 ∈ SInf`:
  let SInfAff_fs : Finset (AffPt aL bL) := (SInf.erase 0).attach.image fun P => ⟨P.1, Finset.ne_of_mem_erase P.2⟩
  let SInfAff : Multiset (AffPt aL bL) := SInfAff_fs.val
  have hmem_SInfAff : ∀ P : AffPt aL bL, P ∈ SInfAff ↔ P.1 ∈ SInf := fun P => by
    change P ∈ SInfAff_fs ↔ P.1 ∈ SInf; simp only [SInfAff_fs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]; constructor
    · rintro ⟨x, hx, hEq⟩; rw [← congrArg Subtype.val hEq]; exact Finset.mem_of_mem_erase hx
    · intro hP; exact ⟨P.1, Finset.mem_erase.mpr ⟨P.2, hP⟩, Subtype.ext rfl⟩
  have hcount_SInfAff : ∀ P : AffPt aL bL, SInfAff.count P = if P.1 ∈ SInf then 1 else 0 := fun P => by
    change Multiset.count P SInfAff_fs.val = _
    by_cases h : P.1 ∈ SInf
    · rw [ite_eq_left h, Multiset.count_eq_one_of_mem SInfAff_fs.nodup ((hmem_SInfAff P).mpr h)]
    · rw [ite_eq_right h, Multiset.count_eq_zero_of_notMem (fun hm => h ((hmem_SInfAff P).mp hm))]
  have h0_mem_SInf : (0 : (shortWeierstrass aL bL).toAffine.Point) ∈ SInf ↔ ∃ j : Fin t, R₀ + SK j = 0 := by
    rw [hSInf_iff 0]; have h0z : toZmod 0 = 0 := map_zero toZmod; rw [h0z, map_zero, zero_add]
    have hcomp : ∀ Q : (shortWeierstrass aK bK).toAffine.Point, fromZmod (castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) Q) =
          shortWeierstrassPointMap (algebraMap K L) aK bK Q := fun Q => by
      cases Q with
      | zero =>
        change fromZmod (castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0)) = shortWeierstrassPointMap _ _ _ 0; simp only [map_zero]
      | some x y hns =>
        have hnsL := (shortWeierstrass_nonsingular_map_iff (algebraMap K L) aK bK x y).mpr hns
        have hnsZ : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (algebraMap K L x) (algebraMap K L y) := by rwa [← haL_eq, ← hbL_eq]
        dsimp only [fromZmod]; rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ rfl, castWeierstrassMap_some haL_eq.symm hbL_eq.symm _ _ _ _ _ hnsL rfl]; rfl
    constructor
    · rintro ⟨j, hj⟩
      rw [← hSK_to_L j, ← map_add] at hj; have h1 := congrArg fromZmod hj; rw [hcomp, map_zero] at h1
      exact ⟨j, shortWeierstrassPointMap_injective (algebraMap K L) aK bK (h1.trans (map_zero _).symm)⟩
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩; rw [← hSK_to_L j, ← map_add, hj, map_zero]
  have hSInfAff_card : SInfAff.card = t * n - (if ∃ j : Fin t, R₀ + SK j = 0 then 1 else 0) := by
    change SInfAff_fs.card = _
    have hinj : Function.Injective (fun P : {x // x ∈ SInf.erase 0} => (⟨P.1, Finset.ne_of_mem_erase P.2⟩ : AffPt aL bL)) :=
      fun x y h => Subtype.ext (congrArg (fun q : AffPt aL bL => q.1) h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    by_cases hR0 : ∃ j : Fin t, R₀ + SK j = 0
    · rw [ite_eq_left hR0, Finset.card_erase_of_mem (h0_mem_SInf.mpr hR0), hSInf_card]
    · rw [ite_eq_right hR0, Finset.erase_eq_of_notMem (mt h0_mem_SInf.mp hR0), hSInf_card, Nat.sub_zero]
  -- `frobQAlgClos K` permutes every `SInfJ j`, hence `SInf` and `SInfAff`!
  let σ := frobQAlgClos K; have hσa := frobQAlgClos_algebraMap K aK; have hσb := frobQAlgClos_algebraMap K bK
  have hσ_zmod : ∀ r : ZMod p, σ.toRingHom (algebraMap (ZMod p) L r) = algebraMap (ZMod p) L r := fun r => by
    change σ (algebraMap (ZMod p) L r) = algebraMap (ZMod p) L r; rw [← hKL_zmod r]; exact frobQAlgClos_algebraMap K _
  let σPt := pointAutOfFixed σ hσa hσb; let σAff := affPtAut σ hσa hσb
  have hσ_SInf : ∀ P : (shortWeierstrass aL bL).toAffine.Point, σPt P ∈ SInf ↔ P ∈ SInf := by
    intro P; set τ := castWeierstrassMap (hσ_zmod a) (hσ_zmod b) (shortWeierstrassPointMap σ.toRingHom (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
    have hcomm : toZmod (σPt P) = τ (toZmod P) := by
      cases P with
      | zero => change toZmod (σPt 0) = τ (toZmod 0); simp only [map_zero]
      | some x y hns =>
        have hns1 : (shortWeierstrass aL bL).toAffine.Nonsingular (σ x) (σ y) := by
          have h := (shortWeierstrass_nonsingular_map_iff σ.toRingHom aL bL x y).mpr hns
          rwa [show σ.toRingHom aL = aL from hσa, show σ.toRingHom bL = bL from hσb] at h
        have hnsZ : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular x y := by rwa [← haL_eq, ← hbL_eq]
        have hnsZ1 : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular (σ x) (σ y) := by
          rwa [← haL_eq, ← hbL_eq]
        have hσPt_some : σPt (WeierstrassCurve.Affine.Point.some x y hns) =
            WeierstrassCurve.Affine.Point.some (σ x) (σ y) hns1 :=
          pointAutOfFixed_some σ hσa hσb ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
        rw [hσPt_some]; dsimp only [toZmod, τ]
        rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ1 rfl, castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ rfl,
          castWeierstrassMap_some (hσ_zmod a) (hσ_zmod b) _ _ _ _ _ hnsZ1 rfl]
    have hσK : ∀ Q : (shortWeierstrass aK bK).toAffine.Point, τ (castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) Q) =
          castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) Q := fun Q => by
      cases Q with
      | zero =>
        change τ (castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0)) = castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0)
        simp only [map_zero]
      | some x y hns =>
        have hnsZ : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (algebraMap K L x) (algebraMap K L y) := by
          have h := (shortWeierstrass_nonsingular_map_iff (algebraMap K L) aK bK x y).mpr hns; rwa [hKL_zmod a, hKL_zmod b] at h
        have hnsZσ : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (σ.toRingHom (algebraMap K L x)) (σ.toRingHom (algebraMap K L y)) := by
          change (shortWeierstrass _ _).toAffine.Nonsingular (σ (algebraMap K L x)) (σ (algebraMap K L y))
          rw [frobQAlgClos_algebraMap, frobQAlgClos_algebraMap]; exact hnsZ
        dsimp only [τ]; rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ rfl, castWeierstrassMap_some (hσ_zmod a) (hσ_zmod b) _ _ _ _ _ hnsZσ rfl]
        have hxσ : σ.toRingHom (algebraMap K L x) = algebraMap K L x := frobQAlgClos_algebraMap K x
        have hyσ : σ.toRingHom (algebraMap K L y) = algebraMap K L y := frobQAlgClos_algebraMap K y; simp only [hxσ, hyσ]
    have hτ_lang : τ (langPtK L (toZmod P)) = langPtK L (τ (toZmod P)) := shortWeierstrassPointMap_langPtK σ.toRingHom hσ_zmod (toZmod P)
    have hτ_inj : Function.Injective τ := castWeierstrassMap_injective (hσ_zmod a) (hσ_zmod b) (shortWeierstrassPointMap_injective σ.toRingHom _ _)
    rw [hSInf_iff, hSInf_iff]; refine exists_congr fun j => ?_
    simp_rw [← hSK_to_L j, add_assoc, ← map_add (castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK))]
    conv_lhs => rw [hcomm, ← hτ_lang, ← hσK (R₀ + SK j), ← map_add τ]
    exact ⟨fun h0 => hτ_inj (h0.trans (map_zero τ).symm), fun h0 => by rw [h0, map_zero τ]⟩
  have hSInfAff_frob : SInfAff.map σAff = SInfAff := by
    apply Multiset.ext.mpr; intro P; obtain ⟨Q, rfl⟩ := σAff.bijective.2 P
    rw [Multiset.count_map_eq_count' _ _ σAff.bijective.1, hcount_SInfAff, hcount_SInfAff]
    have hiff : (σAff Q).1 ∈ SInf ↔ Q.1 ∈ SInf := by rw [(pointAutOfFixed_some σ hσa hσb Q).symm]; exact hσ_SInf Q.1
    by_cases hQ : Q.1 ∈ SInf
    · rw [ite_eq_left hQ, ite_eq_left (hiff.mpr hQ)]
    · rw [ite_eq_right hQ, ite_eq_right (mt hiff.mp hQ)]
  -- Descend `QSigma = divSum SInfAff` to `QSigmaK ∈ E(K)` and monic `H` to `E0_K`:
  let QSigma : (shortWeierstrass aL bL).toAffine.Point := AffPt.divSum SInfAff
  have hQSigma_fix : σPt QSigma = QSigma := by dsimp only [QSigma, σPt]; rw [pointAutOfFixed_divSum σ hσa hσb SInfAff, hSInfAff_frob]
  have hex_QSigmaK : ∃ QSigmaK : (shortWeierstrass aK bK).toAffine.Point, shortWeierstrassPointMap (algebraMap K L) aK bK QSigmaK = QSigma := by
    cases hQ : QSigma with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hns =>
      have hQ_fix : σPt (WeierstrassCurve.Affine.Point.some x y hns) = WeierstrassCurve.Affine.Point.some x y hns := by rwa [hQ] at hQSigma_fix
      rw [pointAutOfFixed_some σ hσa hσb ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩] at hQ_fix
      have hQ_fix' : WeierstrassCurve.Affine.Point.some (σ x) (σ y)
            ((affPtAut σ hσa hσb ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩).ns) =
          WeierstrassCurve.Affine.Point.some x y hns := hQ_fix
      rcases WeierstrassCurve.Affine.Point.some.inj hQ_fix' with ⟨hx, hy⟩
      obtain ⟨xK, hxK⟩ := (frobQAlgClos_fixed_iff K x).mp hx; obtain ⟨yK, hyK⟩ := (frobQAlgClos_fixed_iff K y).mp hy
      have hxK' : algebraMap K L xK = x := hxK; have hyK' : algebraMap K L yK = y := hyK
      have hnsK : (shortWeierstrass aK bK).toAffine.Nonsingular xK yK := (shortWeierstrass_nonsingular_map_iff (algebraMap K L) aK bK xK yK).mp (by rwa [hxK', hyK'])
      refine ⟨WeierstrassCurve.Affine.Point.some xK yK hnsK, ?_⟩
      change WeierstrassCurve.Affine.Point.some (algebraMap K L xK) (algebraMap K L yK) _ = _; simp only [hxK', hyK']
  obtain ⟨QSigmaK, hQSigmaK⟩ := hex_QSigmaK
  have hQSigma_eq0 : QSigma = 0 ↔ QSigmaK = 0 := by
    rw [← hQSigmaK]; exact ⟨fun h => shortWeierstrassPointMap_injective _ _ _ (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  let D_H : Multiset (AffPt aL bL) := if h : QSigma = 0 then SInfAff else AffPt.neg ⟨QSigma, h⟩ ::ₘ SInfAff
  have hDH_sum : AffPt.divSum D_H = 0 := by
    dsimp only [D_H]; split_ifs with h
    · exact h
    · rw [AffPt.divSum_cons, AffPt.neg_val]; change -QSigma + QSigma = 0; exact neg_add_cancel QSigma
  have hDH_card : D_H.card = t * n - (if ∃ j : Fin t, R₀ + SK j = 0 then 1 else 0) + (if QSigmaK = 0 then 0 else 1) := by
    dsimp only [D_H]
    by_cases h : QSigma = 0
    · rw [dite_eq_left h, ite_eq_left (hQSigma_eq0.mp h), add_zero, hSInfAff_card]
    · rw [dite_eq_right h, ite_eq_right (mt hQSigma_eq0.mpr h), Multiset.card_cons, hSInfAff_card]
  have hDH_count : ∀ P : AffPt aL bL, D_H.count P =
      (if P.1 ∈ SInf then 1 else 0) +
      (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) := fun P => by
    dsimp only [D_H]
    by_cases h : QSigma = 0
    · have hK0 : QSigmaK = 0 := hQSigma_eq0.mp h
      have h2_0 : (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) = 0 :=
        ite_eq_right (fun hc => hc.1 hK0)
      rw [dite_eq_left h, hcount_SInfAff, h2_0, add_zero]
    · have hKne : QSigmaK ≠ 0 := mt hQSigma_eq0.mpr h; rw [dite_eq_right h, Multiset.count_cons, hcount_SInfAff]; congr 1
      have hneg_eq : (AffPt.neg ⟨QSigma, h⟩).1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) := by
        rw [AffPt.neg_val, map_neg, hQSigmaK]
      by_cases hP : P = AffPt.neg ⟨QSigma, h⟩
      · subst hP; rw [ite_eq_left rfl, ite_eq_left (⟨hKne, hneg_eq⟩ : QSigmaK ≠ 0 ∧ (AffPt.neg ⟨QSigma, h⟩).1 = _)]
      · have hP1 : P.1 ≠ shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) :=
          fun he => hP (Subtype.ext (he.trans hneg_eq.symm))
        rw [ite_eq_right hP, ite_eq_right (fun hc : QSigmaK ≠ 0 ∧ P.1 = _ => hP1 hc.2)]
  have hDH_frob : D_H.map σAff = D_H := by
    dsimp only [D_H]; split_ifs with h
    · exact hSInfAff_frob
    · rw [Multiset.map_cons, hSInfAff_frob]; congr 1; apply Subtype.ext
      rw [(pointAutOfFixed_some σ hσa hσb (AffPt.neg ⟨QSigma, h⟩)).symm, AffPt.neg_val, map_neg, hQSigma_fix]
  have hex_H : ∃ H : EllipticCoordRing K 1 aK bK, (EllipticCoordRing.normPoly H).degree = ((D_H.card : ℕ) : WithBot ℕ) ∧
      Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing aL bL (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H))) =
        AffPt.divIdeal D_H := by
    by_cases hDH0 : D_H = 0
    · refine ⟨1, ?_, ?_⟩
      · rw [hDH0, Multiset.card_zero]; have h1 : (1 : EllipticCoordRing K 1 aK bK) = algebraMap K _ 1 := (map_one _).symm
        rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, Polynomial.degree_C one_ne_zero]; rfl
      · rw [hDH0, AffPt.divIdeal_zero, map_one, map_one]; change Ideal.span {1} = ⊤; exact Ideal.span_singleton_one
    · have hDH_ge2 : 2 ≤ D_H.card := by
        by_contra hlt
        have hle1 : D_H.card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · exact hDH0 (Multiset.card_eq_zero.mp h0)
        · obtain ⟨P, hP⟩ := Multiset.card_eq_one.mp h1; rw [hP, ← Multiset.cons_zero, AffPt.divSum_cons, AffPt.divSum_zero, add_zero] at hDH_sum
          exact P.2 hDH_sum
      obtain ⟨HL, hHL_deg, hHL_coeff, hHL_sp, _, _⟩ := AffPt.exists_monic_of_divSum_eq_zero D_H hDH_sum
      have hHL_monic : EllipticCoordRing.IsMonicDeg HL D_H.card := ⟨hDH_ge2, hHL_deg, hHL_coeff⟩
      obtain ⟨H, hH_map⟩ := frobQ_descent_monic K hHL_monic hHL_sp hDH_frob; refine ⟨H, ?_, ?_⟩
      · rw [← EllipticCoordRing.degInf_mapRingHom (algebraMap K L), hH_map]; exact hHL_deg
      · rw [hH_map]; exact hHL_sp
  obtain ⟨H, hH_deg, hH_sp⟩ := hex_H
  have hH_ne : H ≠ 0 := by intro h0; rw [h0, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero] at hH_deg; exact WithBot.bot_ne_coe hH_deg
  have hH_val : ∀ P : AffPt aL bL, (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).orderTop =
        (((if P.1 ∈ SInf then 1 else 0) +
          (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ) := fun P => by
    rw [ιRing_orderTop_eq_count h2L hH_sp P, hDH_count P]
  refine ⟨SInf, QSigmaK, H, hSInf_card, hSInf_iff, h0_mem_SInf, hH_ne, ?_, hH_val⟩; rw [hH_deg, hDH_card]

/-- Degree bound for `NP0 = H ^ mMax * f_tot` in the `r`-pole setting (`N = t * n`). -/
private lemma rPole_NP0_deg_le {K : Type*} [Field K]
    {aK bK : K} (h2L : (2 : AlgebraicClosure K) ≠ 0)
    {N mMax δ : ℕ} (hN_pos : 1 ≤ N) (eO_eq : Bool)
    {H NP0 : EllipticCoordRing K 1 aK bK} {f_tot : FractionRing (EllipticCoordRing K 1 aK bK)}
    (hH_ne : H ≠ 0)
    (hH_deg : (EllipticCoordRing.normPoly H).degree = (((N - (if eO_eq then 1 else 0) + δ : ℕ) : ℕ) : WithBot ℕ))
    (hNP0_FE : algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) NP0 =
      (algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) H) ^ mMax * f_tot)
    (hf0_ge : ((-(if eO_eq then (mMax : ℤ) else 0) : ℤ) : WithTop ℤ) ≤
      (ιField h2L (0 : (shortWeierstrass (algebraMap K (AlgebraicClosure K) aK) (algebraMap K (AlgebraicClosure K) bK)).toAffine.Point)
        (mapFracHom (algebraMap K (AlgebraicClosure K)) aK bK f_tot)).orderTop) :
    (EllipticCoordRing.normPoly NP0).degree ≤ ((mMax * (N + δ) : ℕ) : WithBot ℕ) := by
  let L := AlgebraicClosure K
  by_cases hN0 : NP0 = 0
  · rw [hN0, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero]; exact bot_le
  have hNP0_L_ne : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0 ≠ 0 := fun h0 => hN0 (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
  have h0_eq : ιRing h2L 0 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0) = (ιRing h2L 0 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)) ^ mMax *
      ιField h2L 0 (mapFracHom (algebraMap K L) aK bK f_tot) := by
    have h1 := congrArg (fun w => ιField h2L 0 (mapFracHom (algebraMap K L) aK bK w)) hNP0_FE
    rw [mapFracHom_algebraMap, map_mul, map_pow, mapFracHom_algebraMap, ιField_algebraMap, map_mul, map_pow, ιField_algebraMap] at h1; exact h1
  have hHL_ne : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H ≠ 0 := fun h0 => hH_ne (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
  set dH : ℕ := N - (if eO_eq then 1 else 0) + δ
  have hH_natDeg : (EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).natDegree = dH := by
    have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hHL_ne
    have hd := (EllipticCoordRing.degInf_mapRingHom (algebraMap K L) H).trans hH_deg; rw [Polynomial.degree_eq_natDegree hne] at hd; exact WithBot.coe_injective hd
  have hH0_ord : (ιRing h2L 0 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).orderTop = ((-(dH : ℤ) : ℤ) : WithTop ℤ) := by
    rw [ιRing_zero_orderTop h2L hHL_ne, hH_natDeg]; push_cast; rfl
  have hH0_pow := orderTop_pow_of_eq hH0_ord mMax
  have hN0_ord : ((-((EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0)).natDegree : ℤ) : ℤ) : WithTop ℤ) =
      (((mMax : ℤ) * -(dH : ℤ) : ℤ) : WithTop ℤ) + (ιField h2L 0 (mapFracHom (algebraMap K L) aK bK f_tot)).orderTop := by
    have h1 := congrArg HahnSeries.orderTop h0_eq; rw [ιRing_zero_orderTop h2L hNP0_L_ne, HahnSeries.orderTop_mul, hH0_pow] at h1; push_cast at h1 ⊢; exact h1
  have hge := add_le_add (le_rfl (a := (((mMax : ℤ) * -(dH : ℤ) : ℤ) : WithTop ℤ))) hf0_ge; rw [← hN0_ord, ← WithTop.coe_add] at hge; have hle_z := WithTop.coe_le_coe.mp hge
  set Ndeg := (EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0)).natDegree
  have hnat_le : Ndeg ≤ mMax * (N + δ) := by
    cases eO_eq with
    | true =>
      have hdH : dH = N - 1 + δ := rfl; have hle1 : (mMax : ℤ) * -((N - 1 + δ : ℕ) : ℤ) + -(mMax : ℤ) ≤ -(Ndeg : ℤ) := by simpa only [hdH, ↓reduceIte] using hle_z
      have hsub : ((N - 1 + δ : ℕ) : ℤ) + 1 = ((N + δ : ℕ) : ℤ) := by omega
      have hprod : (mMax : ℤ) * -((N - 1 + δ : ℕ) : ℤ) + -(mMax : ℤ) = -((mMax * (N + δ) : ℕ) : ℤ) := by rw [Nat.cast_mul, ← hsub]; ring
      rw [hprod] at hle1; omega
    | false =>
      have hdH : dH = N + δ := by dsimp only [dH]; simp
      have hle1 : (mMax : ℤ) * -((N + δ : ℕ) : ℤ) ≤ -(Ndeg : ℤ) := by simpa only [hdH, Bool.false_eq_true, ↓reduceIte, neg_zero, add_zero] using hle_z
      have hprod : (mMax : ℤ) * -((N + δ : ℕ) : ℤ) = -((mMax * (N + δ) : ℕ) : ℤ) := by push_cast; ring
      rw [hprod] at hle1; omega
  rw [← EllipticCoordRing.degInf_mapRingHom (algebraMap K L) NP0]; have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hNP0_L_ne
  rw [Polynomial.degree_eq_natDegree hne]; exact WithBot.coe_le_coe.mpr hnat_le

/-- Complete `r`-pole denominator `H` and numerator `NP0 = H ^ mMax * f_tot` over `K`
(`mMax = if ∃ j, η j ≠ 0 then 3 else 2`), with exact pole orders `d(P) ∈ {2, 3} ≤ mMax` on `SInf`! -/
private lemma exists_rPole_H_and_NP0 {p t : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point) (hS_inj : Function.Injective S)
    (ξ η : Fin t → ZMod p) (hact : ∀ j : Fin t, ξ j ≠ 0 ∨ η j ≠ 0) (c : K) :
    let aK := algebraMap (ZMod p) K a; let bK := algebraMap (ZMod p) K b; let L := AlgebraicClosure K; let aL := algebraMap K L aK; let bL := algebraMap K L bK
    let N : ℕ := t * Fintype.card (shortWeierstrass a b).toAffine.Point
    let mMax : ℕ := if ∃ j : Fin t, η j ≠ 0 then 3 else 2
    let SK : Fin t → (shortWeierstrass aK bK).toAffine.Point :=
      fun j => shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)
    have h2K : (2 : K) ≠ 0 := by
      intro h0; have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0); have := Nat.le_of_dvd (by decide) hdvd; omega
    have h2L : (2 : L) ≠ 0 := by
      have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p; intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0); have := Nat.le_of_dvd (by decide) hdvd; omega
    ∃ (f_tot : FractionRing (EllipticCoordRing K 1 aK bK))
      (SInf : Finset (shortWeierstrass aL bL).toAffine.Point)
      (QSigmaK : (shortWeierstrass aK bK).toAffine.Point)
      (H NP0 : EllipticCoordRing K 1 aK bK),
      let δ : ℕ := if QSigmaK = 0 then 0 else 1; let eO : ℕ := if ∃ j : Fin t, R₀ + SK j = 0 then 1 else 0
      SInf.card = N ∧
      (∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        P ∈ SInf ↔ ∃ j : Fin t, langPtK L P_zmod + R₀_zmod + shortWeierstrassPointMap (algebraMap (ZMod p) L) a b (S j) = 0) ∧
      (∀ P ∈ SInf, ∃ d : ℕ, 0 < d ∧ ¬ p ∣ d ∧ d ≤ mMax ∧ (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).orderTop = ((-(d : ℤ) : ℤ) : WithTop ℤ)) ∧
      (∀ P ∉ SInf,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).orderTop ∧
        (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).coeff 0 = (∑ j : Fin t, (algebraMap (ZMod p) L (ξ j) *
                affPointX (langPtK L P_zmod + R₀_zmod + shortWeierstrassPointMap (algebraMap (ZMod p) L) a b (S j)) +
             algebraMap (ZMod p) L (η j) * affPointY (langPtK L P_zmod + R₀_zmod + shortWeierstrassPointMap (algebraMap (ZMod p) L) a b (S j)))) +
          algebraMap K L c) ∧
      H ≠ 0 ∧
      (EllipticCoordRing.normPoly H).degree = ((N - eO + δ : ℕ) : WithBot ℕ) ∧
      (∀ P : AffPt aL bL, (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).orderTop =
          (((if P.1 ∈ SInf then 1 else 0) +
            (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ)) ∧
      algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) NP0 =
        (algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) H) ^ mMax * f_tot ∧
      (EllipticCoordRing.normPoly NP0).degree ≤ ((mMax * (N + δ) : ℕ) : WithBot ℕ) ∧
      (QSigmaK ≠ 0 → ((mMax : ℤ) : WithTop ℤ) ≤ (ιRing h2K (-QSigmaK) NP0).orderTop) := by
  intro aK bK L aL bL N mMax SK h2K h2L; have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hKL_zmod : ∀ r : ZMod p, algebraMap K L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) L r := fun r => (IsScalarTower.algebraMap_apply (ZMod p) K L r).symm
  have haL_eq : aL = algebraMap (ZMod p) L a := hKL_zmod a; have hbL_eq : bL = algebraMap (ZMod p) L b := hKL_zmod b
  obtain ⟨f_tot, hf_spec⟩ := exists_rPole_langRatFn_spec hp5 a b R₀ ht S hS_inj ξ η hact c
  obtain ⟨SInf, QSigmaK, H, hSInf_card, hSInf_iff, h0_mem_SInf, hH_ne, hH_deg, hH_val⟩ := exists_rPole_SInf_and_H hp5 hΔ R₀ S hS_inj
  have hpole_spec : ∀ P ∈ SInf, ∃ d : ℕ, 0 < d ∧ ¬ p ∣ d ∧ d ≤ mMax ∧
      (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).orderTop = ((-(d : ℤ) : ℤ) : WithTop ℤ) := by
    intro P hP; obtain ⟨j₀, hj₀⟩ := (hSInf_iff P).mp hP; refine ⟨poleOrd η j₀, ?_, ?_, ?_, (hf_spec P).1 j₀ hj₀⟩
    · unfold poleOrd; split_ifs <;> omega
    · unfold poleOrd; split_ifs <;> (intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega)
    · unfold poleOrd; dsimp only [mMax]
      by_cases hη : η j₀ ≠ 0
      · rw [ite_eq_left hη, ite_eq_left ⟨j₀, hη⟩]
      · rw [ite_eq_right hη]; split_ifs <;> omega
  have hreg_spec : ∀ P ∉ SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).orderTop ∧
      (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).coeff 0 = (∑ j : Fin t, (algebraMap (ZMod p) L (ξ j) *
              affPointX (langPtK L (castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _) P) +
                castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀ +
                shortWeierstrassPointMap (algebraMap (ZMod p) L) a b (S j)) +
           algebraMap (ZMod p) L (η j) * affPointY (langPtK L (castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _) P) +
                castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀ +
                shortWeierstrassPointMap (algebraMap (ZMod p) L) a b (S j)))) +
        algebraMap K L c := by
    intro P hP
    have hall : ∀ j : Fin t, langPtK L (castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _) P) +
        castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀ +
        shortWeierstrassPointMap (algebraMap (ZMod p) L) a b (S j) ≠ 0 :=
      fun j h0 => hP ((hSInf_iff P).mpr ⟨j, h0⟩)
    exact (hf_spec P).2 hall
  have hf_ge_all : ∀ P : (shortWeierstrass aL bL).toAffine.Point,
      ((-(if P ∈ SInf then (mMax : ℤ) else 0) : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK f_tot)).orderTop := fun P => by
    by_cases hP : P ∈ SInf
    · obtain ⟨d, _, _, hd_le, hord⟩ := hpole_spec P hP; rw [ite_eq_left hP, hord]; exact WithTop.coe_le_coe.mpr (by omega)
    · rw [ite_eq_right hP, neg_zero]; exact (hreg_spec P hP).1
  obtain ⟨⟨A, ⟨B, hB_mem⟩⟩, hf_eq⟩ := IsLocalization.surj (nonZeroDivisors (EllipticCoordRing K 1 aK bK)) f_tot
  have hf_eq' : f_tot * algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) B =
      algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) A := hf_eq
  have hB_ne : B ≠ 0 := nonZeroDivisors.ne_zero hB_mem
  have hBL_ne : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B ≠ 0 := fun h0 => hB_ne (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
  have hval_prod : ∀ P : AffPt aL bL, (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).orderTop +
        (((if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then mMax else 0 : ℕ) : ℤ) : WithTop ℤ) ≤
      (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK (H ^ mMax * A))).orderTop := by
    intro P
    have hmul_F : ιField h2L P.1 (mapFracHom (algebraMap K L) aK bK f_tot) * ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B) =
        ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK A) := by
      have h1 := congrArg (fun w => ιField h2L P.1 (mapFracHom (algebraMap K L) aK bK w)) hf_eq'
      rw [map_mul, mapFracHom_algebraMap, mapFracHom_algebraMap, map_mul, ιField_algebraMap, ιField_algebraMap] at h1; exact h1
    have hHm : (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK (H ^ mMax))).orderTop =
        (((mMax : ℤ) * ((if P.1 ∈ SInf then 1 else 0) +
          (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ) : WithTop ℤ) := by
      rw [map_pow, map_pow, orderTop_pow_of_eq (hH_val P) mMax]
    rw [map_mul, map_mul, HahnSeries.orderTop_mul, ← hmul_F, HahnSeries.orderTop_mul, hHm]
    have hcomm : ∀ x y z : WithTop ℤ, x + (y + z) = z + (x + y) := fun x y z => by ac_rfl
    rw [hcomm]; refine add_le_add le_rfl ?_
    have hstep := add_le_add (le_rfl (a := (((mMax : ℤ) * ((if P.1 ∈ SInf then 1 else 0) +
      (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ) : WithTop ℤ))) (hf_ge_all P.1)
    refine le_trans ?_ hstep; rw [← WithTop.coe_add]; apply WithTop.coe_le_coe.mpr
    split_ifs <;> push_cast <;> linarith
  have hdvd_L : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B ∣
      EllipticCoordRing.mapRingHom (algebraMap K L) aK bK (H ^ mMax * A) := by
    have hΔL : (shortWeierstrass aL bL).Δ ≠ 0 := by
      have hmapΔ : (shortWeierstrass aL bL).Δ = algebraMap (ZMod p) L (shortWeierstrass a b).Δ := by
        simp only [shortWeierstrass_Δ, haL_eq, hbL_eq, map_neg, map_add, map_mul, map_pow, map_ofNat]
      rw [hmapΔ]; exact (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr hΔ
    refine dvd_of_forall_orderTop_le h2L hΔL hBL_ne fun P => ?_
    have h := hval_prod P
    have hnn : ((0 : ℤ) : WithTop ℤ) ≤
        (((if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then mMax else 0 : ℕ) : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by positivity)
    refine le_trans ?_ h
    calc (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).orderTop
        = (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).orderTop + ((0 : ℤ) : WithTop ℤ) := by
          cases (ιRing h2L P.1 _).orderTop <;> simp
      _ ≤ _ := add_le_add le_rfl hnn
  obtain ⟨NP0, hNP0_mul⟩ := dvd_of_mapRingHom_dvd hdvd_L
  have hNP0_FE : algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) NP0 =
      (algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) H) ^ mMax * f_tot := by
    have hB_FE : algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) B ≠ 0 :=
      fun h0 => hB_ne (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hB_FE; rw [← map_mul, mul_comm NP0 B, ← hNP0_mul, map_mul, map_pow, mul_assoc, hf_eq']
  have hNP0_deg : (EllipticCoordRing.normPoly NP0).degree ≤ ((mMax * (N + (if QSigmaK = 0 then 0 else 1)) : ℕ) : WithBot ℕ) := by
    have hN_pos : 1 ≤ N := Nat.mul_pos ht (Fintype.card_pos_iff.mpr ⟨0⟩)
    have hf0_ge : ((-(if decide (∃ j : Fin t, R₀ + SK j = 0) then (mMax : ℤ) else 0) : ℤ) : WithTop ℤ) ≤
        (ιField h2L 0 (mapFracHom (algebraMap K L) aK bK f_tot)).orderTop := by
      have h0 := hf_ge_all 0
      by_cases hR0 : ∃ j : Fin t, R₀ + SK j = 0
      · simp only [hR0, decide_true, ↓reduceIte]; rwa [ite_eq_left (h0_mem_SInf.mpr hR0)] at h0
      · simp only [hR0, decide_false, Bool.false_eq_true, ↓reduceIte]; rwa [ite_eq_right (mt h0_mem_SInf.mp hR0)] at h0
    have hH_deg' : (EllipticCoordRing.normPoly H).degree =
        (((N - (if decide (∃ j : Fin t, R₀ + SK j = 0) then 1 else 0) + (if QSigmaK = 0 then 0 else 1) : ℕ) : ℕ) : WithBot ℕ) := by
      by_cases hR0 : ∃ j : Fin t, R₀ + SK j = 0
      · have hR0' : ∃ j : Fin t, R₀ + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j) = 0 := hR0
        simp only [hR0, hR0', decide_true, ↓reduceIte] at hH_deg ⊢; exact hH_deg
      · have hR0' : ¬ ∃ j : Fin t, R₀ + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j) = 0 := hR0
        simp only [hR0, hR0', decide_false, Bool.false_eq_true, ↓reduceIte] at hH_deg ⊢; exact hH_deg
    exact rPole_NP0_deg_le h2L hN_pos (decide (∃ j : Fin t, R₀ + SK j = 0)) hH_ne hH_deg' hNP0_FE hf0_ge
  have hNP0_van : QSigmaK ≠ 0 → ((mMax : ℤ) : WithTop ℤ) ≤ (ιRing h2K (-QSigmaK) NP0).orderTop := by
    intro hKne
    have hL_ne : shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) ≠ 0 :=
      fun h0 => hKne (neg_eq_zero.mp (shortWeierstrassPointMap_injective _ _ _ (h0.trans (map_zero _).symm)))
    let P_neg : AffPt aL bL := ⟨shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK), hL_ne⟩; have hval := hval_prod P_neg
    rw [ite_eq_left ⟨hKne, rfl⟩, hNP0_mul, map_mul, map_mul, HahnSeries.orderTop_mul] at hval
    have hB_ord : (ιRing h2L P_neg.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).orderTop =
        ((ιRing h2L P_neg.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).order : ℤ) :=
      laurent_orderTop_eq_order (fun h0 => hBL_ne (ιRing_injective h2L P_neg.1 (h0.trans (map_zero _).symm)))
    rw [← laurentMapHom_orderTop (algebraMap K L), laurentMapHom_ιRing (algebraMap K L) h2K h2L (-QSigmaK) NP0]
    change ((mMax : ℤ) : WithTop ℤ) ≤ (ιRing h2L P_neg.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0)).orderTop
    cases ho : (ιRing h2L P_neg.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0)).orderTop with
    | top => exact le_top
    | coe d =>
      rw [hB_ord, ho, ← WithTop.coe_add, ← WithTop.coe_add] at hval; have := WithTop.coe_le_coe.mp hval; exact WithTop.coe_le_coe.mpr (by omega)
  exact ⟨f_tot, SInf, QSigmaK, H, NP0, hSInf_card, hSInf_iff, hpole_spec, hreg_spec, hH_ne, hH_deg, hH_val, hNP0_FE, hNP0_deg, hNP0_van⟩

/-! ### 2B. `r`-Pole Multi-Pole Bombieri–Stepanov Setup (`RMPSetup`) & Point Upper Bound -/

/-- Bundled `r`-pole multi-pole Bombieri–Stepanov setup for the Artin–Schreier cover
`t^p - t = ∑_{j : Fin t} (ξ_j x(L(Q) + R₀ + S_j) + η_j y(L(Q) + R₀ + S_j)) + c`
with total pole count `N = t * |E(𝔽_p)|` and per-pole exact orders `d(P) ∈ {2, 3} ≤ mMax`. -/
private structure RMPSetup {p t : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
    (a b : ZMod p)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (ξ η : Fin t → ZMod p) (c : K) where
  hp5 : 5 ≤ p
  ht : 0 < t
  hΔ : (shortWeierstrass a b).Δ ≠ 0
  h2K : (2 : K) ≠ 0
  h2L : (2 : AlgebraicClosure K) ≠ 0
  hcharL : CharP (AlgebraicClosure K) p
  hΔL : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a)) (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).Δ ≠ 0
  hN_pos : 1 ≤ t * Fintype.card (shortWeierstrass a b).toAffine.Point
  hmMax_pos : 0 < (if ∃ j : Fin t, η j ≠ 0 then 3 else 2)
  hmMax_ndvd : ¬ p ∣ (if ∃ j : Fin t, η j ≠ 0 then 3 else 2)
  f_tot : FractionRing (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))
  SInf : Finset (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a)) (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).toAffine.Point
  QSigmaK : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point
  H : EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)
  NP0 : EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)
  hSInf_card : SInf.card = t * Fintype.card (shortWeierstrass a b).toAffine.Point
  hSInf_iff : ∀ P : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
        (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).toAffine.Point,
      P ∈ SInf ↔ ∃ j : Fin t, langPtK (AlgebraicClosure K)
          (castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
            (AddMonoidHom.id _) P) +
        castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
          (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
          (shortWeierstrassPointMap (algebraMap K (AlgebraicClosure K)) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)) R₀ +
        shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure K)) a b (S j) = 0
  hf_pole : ∀ P ∈ SInf, ∃ d : ℕ, 0 < d ∧ ¬ p ∣ d ∧ d ≤ (if ∃ j : Fin t, η j ≠ 0 then 3 else 2) ∧
      (ιField h2L P (mapFracHom (algebraMap K (AlgebraicClosure K)) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) f_tot)).orderTop = ((-(d : ℤ) : ℤ) : WithTop ℤ)
  hf_reg : ∀ P ∉ SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K (AlgebraicClosure K))
        (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) f_tot)).orderTop ∧
      (ιField h2L P (mapFracHom (algebraMap K (AlgebraicClosure K)) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) f_tot)).coeff 0 = (∑ j : Fin t,
          (algebraMap (ZMod p) (AlgebraicClosure K) (ξ j) * affPointX (langPtK (AlgebraicClosure K)
                (castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
                  (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
                  (AddMonoidHom.id _) P) +
                castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
                  (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
                  (shortWeierstrassPointMap (algebraMap K (AlgebraicClosure K)) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)) R₀ +
                shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure K)) a b (S j)) +
           algebraMap (ZMod p) (AlgebraicClosure K) (η j) * affPointY (langPtK (AlgebraicClosure K)
                (castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
                  (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
                  (AddMonoidHom.id _) P) +
                castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
                  (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
                  (shortWeierstrassPointMap (algebraMap K (AlgebraicClosure K)) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)) R₀ +
                shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure K)) a b (S j)))) +
        algebraMap K (AlgebraicClosure K) c
  hH_ne : H ≠ 0
  hH_deg : (EllipticCoordRing.normPoly H).degree = ((t * Fintype.card (shortWeierstrass a b).toAffine.Point -
        (if ∃ j : Fin t, R₀ + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j) = 0 then 1 else 0) +
        (if QSigmaK = 0 then 0 else 1) : ℕ) : WithBot ℕ)
  hH_val : ∀ P : AffPt (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
        (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b)),
      (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K (AlgebraicClosure K)) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) H)).orderTop =
        (((if P.1 ∈ SInf then 1 else 0) +
          (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K (AlgebraicClosure K))
            (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) (-QSigmaK) then 1 else 0) : ℕ) : ℤ)
  hNP0_FE : algebraMap (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))
        (FractionRing (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))) NP0 =
      (algebraMap (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))
        (FractionRing (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))) H) ^
        (if ∃ j : Fin t, η j ≠ 0 then 3 else 2) * f_tot
  hNP0_deg : (EllipticCoordRing.normPoly NP0).degree ≤
      (((if ∃ j : Fin t, η j ≠ 0 then 3 else 2) * (t * Fintype.card (shortWeierstrass a b).toAffine.Point +
        (if QSigmaK = 0 then 0 else 1)) : ℕ) : WithBot ℕ)
  hNP0_van : QSigmaK ≠ 0 →
      (((if ∃ j : Fin t, η j ≠ 0 then 3 else 2 : ℕ) : ℤ) : WithTop ℤ) ≤ (ιRing h2K (-QSigmaK) NP0).orderTop

namespace RMPSetup

section Helpers

variable {p t : ℕ} [hp : Fact p.Prime]
  {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
  {a b : ZMod p}
  {R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point}
  {S : Fin t → (shortWeierstrass a b).toAffine.Point}
  {ξ η : Fin t → ZMod p} {c : K}

private abbrev aK (_ : RMPSetup a b R₀ S ξ η c) : K := algebraMap (ZMod p) K a
private abbrev bK (_ : RMPSetup a b R₀ S ξ η c) : K := algebraMap (ZMod p) K b
private abbrev L (_ : RMPSetup a b R₀ S ξ η c) : Type _ := AlgebraicClosure K
private noncomputable abbrev aL (_ : RMPSetup a b R₀ S ξ η c) : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a)
private noncomputable abbrev bL (_ : RMPSetup a b R₀ S ξ η c) : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b)
private noncomputable abbrev N (_ : RMPSetup a b R₀ S ξ η c) : ℕ := t * Fintype.card (shortWeierstrass a b).toAffine.Point
private abbrev mMax (_ : RMPSetup a b R₀ S ξ η c) : ℕ := if ∃ j : Fin t, η j ≠ 0 then 3 else 2
private noncomputable abbrev g (_ : RMPSetup a b R₀ S ξ η c) : ℕ := 1 + t * Fintype.card (shortWeierstrass a b).toAffine.Point *
    ((if ∃ j : Fin t, η j ≠ 0 then 3 else 2) + 1) * ((p - 1) / 2)
private noncomputable abbrev δ (U : RMPSetup a b R₀ S ξ η c) : ℕ := if U.QSigmaK = 0 then 0 else 1
private noncomputable abbrev eO (_ : RMPSetup a b R₀ S ξ η c) : ℕ :=
  if ∃ j : Fin t, R₀ + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j) = 0 then 1 else 0
private abbrev E0K (_ : RMPSetup a b R₀ S ξ η c) : Type _ := EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)
private abbrev E0L (_ : RMPSetup a b R₀ S ξ η c) : Type _ := EllipticCoordRing (AlgebraicClosure K) 1
    (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
    (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))
private abbrev FEL (_ : RMPSetup a b R₀ S ξ η c) : Type _ := FractionRing (EllipticCoordRing (AlgebraicClosure K) 1
    (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
    (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b)))
private abbrev AH (U : RMPSetup a b R₀ S ξ η c) : Type _ := Localization.Away U.H
private noncomputable abbrev αL (U : RMPSetup a b R₀ S ξ η c) : U.FEL := mapFracHom (algebraMap K U.L) U.aK U.bK U.f_tot
private noncomputable abbrev mapKL (U : RMPSetup a b R₀ S ξ η c) : U.E0K →+* U.E0L := EllipticCoordRing.mapRingHom (algebraMap K U.L) U.aK U.bK
private noncomputable def powH (U : RMPSetup a b R₀ S ξ η c) (d : ℕ) : Submonoid.powers U.H := ⟨U.H ^ d, d, rfl⟩
private noncomputable def mapE0_FEL (U : RMPSetup a b R₀ S ξ η c) : U.E0K →+* U.FEL := (algebraMap U.E0L U.FEL).comp U.mapKL

private lemma mapE0_FEL_injective (U : RMPSetup a b R₀ S ξ η c) : Function.Injective U.mapE0_FEL := (IsFractionRing.injective U.E0L U.FEL).comp
    (EllipticCoordRing.mapRingHom_injective (algebraMap K U.L) U.aK U.bK)

private lemma H_unit_FEL (U : RMPSetup a b R₀ S ξ η c) : IsUnit (U.mapE0_FEL U.H) :=
  isUnit_iff_ne_zero.mpr (fun h0 => U.hH_ne (U.mapE0_FEL_injective (h0.trans (map_zero _).symm)))

private noncomputable def embA (U : RMPSetup a b R₀ S ξ η c) : U.AH →ₐ[K] U.FEL :=
  { toRingHom := IsLocalization.Away.lift U.H U.H_unit_FEL
    commutes' := fun r => by
      rw [IsScalarTower.algebraMap_apply K U.E0K U.AH]
      change IsLocalization.Away.lift U.H U.H_unit_FEL (algebraMap U.E0K U.AH (algebraMap K U.E0K r)) = algebraMap U.L U.FEL (algebraMap K U.L r)
      rw [IsLocalization.Away.lift_eq U.H U.H_unit_FEL, IsScalarTower.algebraMap_apply U.L U.E0L U.FEL]
      change algebraMap U.E0L U.FEL (U.mapKL (algebraMap K U.E0K r)) = _; congr 1; apply EllipticCoordRing.ext
      · change (C r).map (algebraMap K U.L) = C (algebraMap K U.L r); simp
      · change (0 : K[X]).map (algebraMap K U.L) = 0; simp }

private lemma embA_algMap (U : RMPSetup a b R₀ S ξ η c) (u : U.E0K) :
    U.embA (algebraMap U.E0K U.AH u) = U.mapE0_FEL u :=
  IsLocalization.Away.lift_eq U.H U.H_unit_FEL u

private lemma embA_mk (U : RMPSetup a b R₀ S ξ η c) (w : U.E0K) (d : ℕ) :
    U.embA (Localization.mk w (U.powH d)) = U.mapE0_FEL w / (U.mapE0_FEL U.H) ^ d := by
  have hmul : (Localization.mk w (U.powH d) : U.AH) * algebraMap U.E0K U.AH (U.H ^ d) = algebraMap U.E0K U.AH w := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff]
    exact Localization.r_of_eq (by dsimp [powH]; ring)
  have h1 := congrArg U.embA hmul; rw [map_mul, U.embA_algMap, U.embA_algMap, map_pow] at h1; exact eq_div_of_mul_eq (pow_ne_zero d (isUnit_iff_ne_zero.mp U.H_unit_FEL)) h1

private lemma embA_injective (U : RMPSetup a b R₀ S ξ η c) : Function.Injective U.embA := by
  intro x y hxy; obtain ⟨⟨w₁, ⟨s₁, hs₁⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers U.H) x
  obtain ⟨⟨w₂, ⟨s₂, hs₂⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers U.H) y; change x * algebraMap U.E0K U.AH s₁ = algebraMap U.E0K U.AH w₁ at hx
  change y * algebraMap U.E0K U.AH s₂ = algebraMap U.E0K U.AH w₂ at hy
  have hmul : U.embA (algebraMap U.E0K U.AH (w₁ * s₂)) = U.embA (algebraMap U.E0K U.AH (w₂ * s₁)) := by
    rw [map_mul (algebraMap U.E0K U.AH), map_mul (algebraMap U.E0K U.AH), ← hx, ← hy, map_mul, map_mul, map_mul, map_mul, hxy]; ring
  rw [U.embA_algMap, U.embA_algMap] at hmul; have heq0 : w₁ * s₂ = w₂ * s₁ := U.mapE0_FEL_injective hmul
  have hs1_unit : IsUnit (algebraMap U.E0K U.AH s₁) := IsLocalization.map_units U.AH ⟨s₁, hs₁⟩
  have hs2_unit : IsUnit (algebraMap U.E0K U.AH s₂) := IsLocalization.map_units U.AH ⟨s₂, hs₂⟩
  have h1 : x * (algebraMap U.E0K U.AH s₁ * algebraMap U.E0K U.AH s₂) = y * (algebraMap U.E0K U.AH s₁ * algebraMap U.E0K U.AH s₂) := by
    calc x * (algebraMap U.E0K U.AH s₁ * algebraMap U.E0K U.AH s₂)
        = (x * algebraMap U.E0K U.AH s₁) * algebraMap U.E0K U.AH s₂ := by ring
      _ = algebraMap U.E0K U.AH (w₁ * s₂) := by rw [hx, map_mul]
      _ = algebraMap U.E0K U.AH (w₂ * s₁) := by rw [heq0]
      _ = (y * algebraMap U.E0K U.AH s₂) * algebraMap U.E0K U.AH s₁ := by rw [map_mul, ← hy]
      _ = y * (algebraMap U.E0K U.AH s₁ * algebraMap U.E0K U.AH s₂) := by ring
  exact (hs1_unit.mul hs2_unit).mul_right_cancel h1

private lemma nontriv_AH (U : RMPSetup a b R₀ S ξ η c) : Nontrivial U.AH :=
  ⟨⟨1, 0, fun h => by have := congrArg U.embA h; rw [map_one, map_zero] at this; exact one_ne_zero this⟩⟩

private noncomputable def fAH (U : RMPSetup a b R₀ S ξ η c) : U.AH := Localization.mk U.NP0 (U.powH U.mMax)

private lemma embA_fAH (U : RMPSetup a b R₀ S ξ η c) : U.embA U.fAH = U.αL := by
  dsimp only [fAH, αL]; rw [U.embA_mk U.NP0 U.mMax]; have h1 := congrArg (mapFracHom (algebraMap K U.L) U.aK U.bK) U.hNP0_FE
  rw [map_mul, map_pow, mapFracHom_algebraMap, mapFracHom_algebraMap] at h1; exact div_eq_of_eq_mul (pow_ne_zero U.mMax (isUnit_iff_ne_zero.mp U.H_unit_FEL))
    (by change U.mapE0_FEL U.NP0 = mapFracHom (algebraMap K U.L) U.aK U.bK U.f_tot * U.mapE0_FEL U.H ^ U.mMax; rw [mul_comm]; exact h1)

private noncomputable def polyR (U : RMPSetup a b R₀ S ξ η c) : U.AH[X] := X ^ p - X - C U.fAH

private lemma polyR_monic_deg (U : RMPSetup a b R₀ S ξ η c) :
    U.polyR.Monic ∧ U.polyR.natDegree = p := by
  have _ : Nontrivial U.AH := U.nontriv_AH; exact asPoly_monic_ring (p := p) U.fAH

private abbrev R (U : RMPSetup a b R₀ S ξ η c) : Type _ := AdjoinRoot U.polyR
private abbrev RL (U : RMPSetup a b R₀ S ξ η c) : Type _ := ASRing p U.αL

private noncomputable def pbR (U : RMPSetup a b R₀ S ξ η c) : PowerBasis U.AH U.R := AdjoinRoot.powerBasis' U.polyR_monic_deg.1

private lemma pbR_dim (U : RMPSetup a b R₀ S ξ η c) : U.pbR.dim = p := by
  dsimp only [pbR]; rw [AdjoinRoot.powerBasis'_dim, U.polyR_monic_deg.2]

private lemma pbR_gen (U : RMPSetup a b R₀ S ξ η c) : U.pbR.gen = AdjoinRoot.root U.polyR := AdjoinRoot.powerBasis'_gen U.polyR_monic_deg.1

private noncomputable def coeffR (U : RMPSetup a b R₀ S ξ η c) (x : U.R) (r : Fin p) : U.AH := U.pbR.basis.repr x (r.cast U.pbR_dim.symm)

private lemma coeffR_sum (U : RMPSetup a b R₀ S ξ η c) (x : U.R) :
    ∑ r : Fin p, AdjoinRoot.of U.polyR (U.coeffR x r) * (AdjoinRoot.root U.polyR) ^ r.1 = x := by
  have h := U.pbR.basis.sum_repr x
  conv_rhs => rw [← h]
  refine Fintype.sum_equiv (finCongr U.pbR_dim.symm) _ _ fun r => ?_
  change AdjoinRoot.of U.polyR (U.pbR.basis.repr x (r.cast U.pbR_dim.symm)) * (AdjoinRoot.root U.polyR) ^ r.1 =
    (U.pbR.basis.repr x (r.cast U.pbR_dim.symm)) • U.pbR.basis (r.cast U.pbR_dim.symm)
  rw [PowerBasis.coe_basis, U.pbR_gen, Algebra.smul_def]; rfl

private lemma coeffR_of_mul (U : RMPSetup a b R₀ S ξ η c) (u : U.AH) (k r : Fin p) :
    U.coeffR (AdjoinRoot.of U.polyR u * (AdjoinRoot.root U.polyR) ^ k.1) r = if r = k then u else 0 := by
  have heq : AdjoinRoot.of U.polyR u * (AdjoinRoot.root U.polyR) ^ k.1 = u • U.pbR.basis (k.cast U.pbR_dim.symm) := by
    rw [PowerBasis.coe_basis, U.pbR_gen, Algebra.smul_def]; rfl
  dsimp only [coeffR]; rw [heq, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : r = k
  · subst h; simp
  · have h' : k.cast U.pbR_dim.symm ≠ r.cast U.pbR_dim.symm :=
      fun e => h (Fin.ext (by simpa using congrArg Fin.val e.symm))
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

private lemma rootR_pow_p (U : RMPSetup a b R₀ S ξ η c) :
    (AdjoinRoot.root U.polyR) ^ p = AdjoinRoot.root U.polyR + AdjoinRoot.of U.polyR U.fAH := by
  have h : Polynomial.eval₂ (AdjoinRoot.of U.polyR) (AdjoinRoot.root U.polyR) (X ^ p - X - C U.fAH) = 0 := AdjoinRoot.eval₂_root U.polyR
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  linear_combination h

private lemma emb_eval2 (U : RMPSetup a b R₀ S ξ η c) :
    Polynomial.eval₂ ((AdjoinRoot.of (asPoly p U.αL)).comp U.embA.toRingHom)
      (AdjoinRoot.root (asPoly p U.αL)) U.polyR = 0 := by
  change Polynomial.eval₂ ((AdjoinRoot.of (asPoly p U.αL)).comp U.embA.toRingHom)
    (AdjoinRoot.root (asPoly p U.αL)) (X ^ p - X - C U.fAH) = 0
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, U.embA_fAH]
  rw [root_pow_p]; ring

private noncomputable def emb (U : RMPSetup a b R₀ S ξ η c) : U.R →ₐ[K] U.RL :=
  { toRingHom := AdjoinRoot.lift ((AdjoinRoot.of (asPoly p U.αL)).comp U.embA.toRingHom)
      (AdjoinRoot.root (asPoly p U.αL)) U.emb_eval2
    commutes' := fun r => by
      change AdjoinRoot.lift _ _ U.emb_eval2 (AdjoinRoot.of U.polyR (algebraMap K U.AH r)) = AdjoinRoot.of (asPoly p U.αL) (algebraMap K U.FEL r)
      rw [AdjoinRoot.lift_of, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.commutes] }

private lemma emb_of (U : RMPSetup a b R₀ S ξ η c) (u : U.AH) :
    U.emb (AdjoinRoot.of U.polyR u) = AdjoinRoot.of (asPoly p U.αL) (U.embA u) := by
  change AdjoinRoot.lift ((AdjoinRoot.of (asPoly p U.αL)).comp U.embA.toRingHom)
    (AdjoinRoot.root (asPoly p U.αL)) U.emb_eval2 (AdjoinRoot.of U.polyR u) = _
  rw [AdjoinRoot.lift_of]; rfl

private lemma emb_root (U : RMPSetup a b R₀ S ξ η c) :
    U.emb (AdjoinRoot.root U.polyR) = AdjoinRoot.root (asPoly p U.αL) := by
  change AdjoinRoot.lift ((AdjoinRoot.of (asPoly p U.αL)).comp U.embA.toRingHom)
    (AdjoinRoot.root (asPoly p U.αL)) U.emb_eval2 (AdjoinRoot.root U.polyR) = _
  exact AdjoinRoot.lift_root U.emb_eval2

private lemma emb_coeff (U : RMPSetup a b R₀ S ξ η c) (x : U.R) (r : Fin p) :
    asCoeff (p := p) U.αL (U.emb x) r = U.embA (U.coeffR x r) := by
  conv_lhs => rw [← U.coeffR_sum x]
  rw [map_sum]
  have hlin : ∀ (s : Finset (Fin p)) (f : Fin p → U.RL),
      asCoeff (p := p) U.αL (∑ k ∈ s, f k) r = ∑ k ∈ s, asCoeff (p := p) U.αL (f k) r := fun s f => by
    induction s using Finset.induction with
    | empty => simp [asCoeff_zero]
    | insert a t' hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, asCoeff_add, ih]
  rw [hlin, Finset.sum_eq_single r]
  · rw [map_mul, map_pow, U.emb_of, U.emb_root, asCoeff_of_mul_root_pow, ite_eq_left rfl]
  · intro k _ hkr; rw [map_mul, map_pow, U.emb_of, U.emb_root, asCoeff_of_mul_root_pow, ite_eq_right hkr.symm]
  · intro hnot; exact absurd (Finset.mem_univ r) hnot

private lemma emb_injective (U : RMPSetup a b R₀ S ξ η c) : Function.Injective U.emb := by
  intro x y hxy; rw [← U.coeffR_sum x, ← U.coeffR_sum y]; refine Finset.sum_congr rfl fun r _ => ?_
  have h := congrArg (fun z => asCoeff (p := p) U.αL z r) hxy
  rw [U.emb_coeff x r, U.emb_coeff y r] at h; rw [U.embA_injective h]

private noncomputable def Bcurve (U : RMPSetup a b R₀ S ξ η c) :=
  EllipticCoordRing.toBombieriCurveRing (F := K) (c_lead := 1) (a := U.aK) (b := U.bK) one_ne_zero

private noncomputable def LE_num (U : RMPSetup a b R₀ S ξ η c) (d : ℕ) : Submodule K U.E0K :=
  { carrier := { w : U.E0K | U.Bcurve.degInf w ≤ ((d * (U.N + U.δ) : ℕ) : WithBot ℕ) ∧
      (U.QSigmaK ≠ 0 → ((d : ℤ) : WithTop ℤ) ≤ (ιRing U.h2K (-U.QSigmaK) w).orderTop) }
    zero_mem' := ⟨by simp [U.Bcurve.degInf_zero], fun _ => by simp⟩
    add_mem' := fun {u v} hu hv =>
      ⟨(U.Bcurve.degInf_add_le u v).trans (max_le hu.1 hv.1), fun hQne => by rw [map_add]; exact orderTop_add_ge (hu.2 hQne) (hv.2 hQne)⟩
    smul_mem' := fun r {u} hu =>
      ⟨(U.Bcurve.degInf_smul_le r u).trans hu.1, fun hQne => by
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C]
        simpa only [zero_add] using orderTop_mul_ge (dx := 0) (dy := (d : ℤ)) (orderTop_C_ge_zero r) (hu.2 hQne)⟩ }

private noncomputable def divH (U : RMPSetup a b R₀ S ξ η c) (d : ℕ) : U.E0K →ₗ[K] U.AH :=
  { toFun := fun w => Localization.mk w (U.powH d)
    map_add' := fun u v => by
      apply U.embA_injective; rw [map_add, U.embA_mk, U.embA_mk, U.embA_mk, map_add, add_div]
    map_smul' := fun r u => by
      apply U.embA_injective; change U.embA (Localization.mk (r • u) (U.powH d)) = U.embA (r • Localization.mk u (U.powH d))
      rw [map_smul, U.embA_mk, Algebra.smul_def, Algebra.smul_def, map_mul, U.embA_mk]
      have hcr : U.mapE0_FEL (algebraMap K U.E0K r) = algebraMap K U.FEL r := by
        change algebraMap U.E0L U.FEL (U.mapKL (algebraMap K U.E0K r)) = algebraMap U.L U.FEL (algebraMap K U.L r)
        rw [IsScalarTower.algebraMap_apply U.L U.E0L U.FEL]; congr 1; apply EllipticCoordRing.ext
        · change (C r).map (algebraMap K U.L) = C (algebraMap K U.L r); simp
        · change (0 : K[X]).map (algebraMap K U.L) = 0; simp
      rw [hcr, mul_div_assoc] }

private lemma divH_injective (U : RMPSetup a b R₀ S ξ η c) (d : ℕ) : Function.Injective (U.divH d) := fun u v huv => by
  have h := congrArg U.embA huv; change U.embA (Localization.mk u (U.powH d)) = U.embA (Localization.mk v (U.powH d)) at h
  rw [U.embA_mk, U.embA_mk] at h; exact U.mapE0_FEL_injective ((div_left_inj₀ (pow_ne_zero d (isUnit_iff_ne_zero.mp U.H_unit_FEL))).mp h)

private noncomputable def LE_SInf (U : RMPSetup a b R₀ S ξ η c) (d : ℕ) : Submodule K U.AH := (U.LE_num d).map (U.divH d)

private lemma LE_finite_and_finrank (U : RMPSetup a b R₀ S ξ η c) {d : ℕ} (hd : 1 ≤ d) :
    Module.Finite K (U.LE_SInf d) ∧ Module.finrank K (U.LE_SInf d) = d * U.N := by
  have hsub_le : U.LE_num d ≤ U.Bcurve.space (d * (U.N + U.δ)) := fun w hw => hw.1
  have hfin_B : Module.Finite K (U.Bcurve.space (d * (U.N + U.δ))) := (U.Bcurve.space_finite_and_finrank _).1
  have hfin_num : Module.Finite K (U.LE_num d) := Module.Finite.of_injective (Submodule.inclusion hsub_le) (Submodule.inclusion_injective hsub_le)
  have hequiv : U.LE_num d ≃ₗ[K] U.LE_SInf d := LinearEquiv.ofBijective ((U.divH d).submoduleMap (U.LE_num d))
      ⟨fun x y h => Subtype.ext (U.divH_injective d (congrArg Subtype.val h)), fun ⟨z, hz⟩ => by rcases hz with ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩⟩
  refine ⟨Module.Finite.equiv hequiv, ?_⟩; rw [← hequiv.finrank_eq]
  by_cases hQ0 : U.QSigmaK = 0
  · have hδ0 : U.δ = 0 := ite_eq_left hQ0
    have heq_sub : U.LE_num d = U.Bcurve.space (d * (U.N + U.δ)) := by ext w; exact ⟨fun h => h.1, fun h => ⟨h, fun hc => absurd hQ0 hc⟩⟩
    rw [heq_sub, hδ0, add_zero]; exact EllipticCoordRing.ellBombieri_finrank_eq (F := K) (c_lead := 1) (a := U.aK) (b := U.bK)
      one_ne_zero (by have := U.hN_pos; nlinarith)
  · have hδ1 : U.δ = 1 := ite_eq_right hQ0; have hfin_B1 : Module.Finite K (U.Bcurve.space (d * (U.N + 1))) := by rw [← hδ1]; exact hfin_B
    have hneg_ne : -U.QSigmaK ≠ 0 := neg_ne_zero.mpr hQ0; let Q_aff : AffPt U.aK U.bK := ⟨-U.QSigmaK, hneg_ne⟩
    let jetMap : U.Bcurve.space (d * (U.N + 1)) →ₗ[K] (Fin d → K) :=
      { toFun := fun w j => (ιRing U.h2K Q_aff.1 w.1).coeff (j.1 : ℤ)
        map_add' := fun u v => by ext j; simp [map_add, HahnSeries.coeff_add]
        map_smul' := fun r u => by
          ext j; simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C,
            ← laurent_smul_eq_C_mul, HahnSeries.coeff_smul, smul_eq_mul] }
    have hsurj : Function.Surjective jetMap := jetMap_surjective U.h2K Q_aff hd U.hN_pos
    let kerMap : U.LE_num d →ₗ[K] LinearMap.ker jetMap :=
      { toFun := fun w => ⟨⟨w.1, by rw [← hδ1]; exact w.2.1⟩, by
          rw [LinearMap.mem_ker]; ext j; change (ιRing U.h2K (-U.QSigmaK) w.1).coeff (j.1 : ℤ) = 0; exact HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by have := j.2; omega)) (w.2.2 hQ0))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let hker_eq : U.LE_num d ≃ₗ[K] LinearMap.ker jetMap :=
      LinearEquiv.ofBijective kerMap
        ⟨fun x y h => Subtype.ext (congrArg (fun z : LinearMap.ker jetMap => z.1.1) h),
          fun ⟨⟨w, hw_deg⟩, hw_ker⟩ => by
            rw [LinearMap.mem_ker] at hw_ker
            have hord_d : ((d : ℤ) : WithTop ℤ) ≤ (ιRing U.h2K (-U.QSigmaK) w).orderTop := by
              have hge0 : ((0 : ℤ) : WithTop ℤ) ≤ (ιRing U.h2K (-U.QSigmaK) w).orderTop := by
                change ((0 : ℤ) : WithTop ℤ) ≤ (ιRing U.h2K Q_aff.1 w).orderTop
                rw [AffPt.pt_eq_some Q_aff]; exact (ιRing_affine_orderTop_and_coeff_zero U.h2K Q_aff.ns w).1
              refine orderTop_ge_of_coeff_zero_lt fun m hm => ?_
              by_cases hm0 : m < 0
              · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
                  (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hm0) hge0)
              · lift m to ℕ using (not_lt.mp hm0)
                exact congrFun hw_ker ⟨m, by omega⟩
            exact ⟨⟨w, ⟨by rwa [hδ1], fun _ => hord_d⟩⟩, rfl⟩⟩
    have hrr := LinearMap.finrank_range_add_finrank_ker jetMap; have hrange : LinearMap.range jetMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hfin_range : Module.finrank K (LinearMap.range jetMap) = d := by
      rw [hrange, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
    have hfin_dom : Module.finrank K (U.Bcurve.space (d * (U.N + 1))) = d * (U.N + 1) :=
      EllipticCoordRing.ellBombieri_finrank_eq (F := K) (c_lead := 1) (a := U.aK) (b := U.bK)
        one_ne_zero (by have := U.hN_pos; nlinarith)
    rw [hfin_range, hfin_dom] at hrr; rw [hker_eq.finrank_eq]; nlinarith

private lemma LE_mono (U : RMPSetup a b R₀ S ξ η c) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    U.LE_SInf d₁ ≤ U.LE_SInf d₂ := by
  intro x hx
  rcases hx with ⟨w, hw, rfl⟩
  refine ⟨w * U.H ^ (d₂ - d₁), ⟨?_, ?_⟩, ?_⟩
  · change (EllipticCoordRing.normPoly (w * U.H ^ (d₂ - d₁))).degree ≤ _; rw [EllipticCoordRing.normPoly_mul, Polynomial.degree_mul]
    have hHpow : (EllipticCoordRing.normPoly (U.H ^ (d₂ - d₁))).degree ≤ (((d₂ - d₁) * (U.N + U.δ) : ℕ) : WithBot ℕ) := by
      have hmul : ∀ m : ℕ, (EllipticCoordRing.normPoly (U.H ^ m)).degree = ((m * (U.N - U.eO + U.δ) : ℕ) : WithBot ℕ) := fun m => by
        induction m with
        | zero =>
          rw [pow_zero, zero_mul]; have h1 : (1 : U.E0K) = algebraMap K U.E0K 1 := (map_one _).symm
          rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, Polynomial.degree_C one_ne_zero]; rfl
        | succ m ih =>
          rw [pow_succ, EllipticCoordRing.normPoly_mul, Polynomial.degree_mul, ih, U.hH_deg, ← Nat.cast_add]; congr 1; dsimp only [N, eO, δ]; ring
      rw [hmul (d₂ - d₁)]; exact WithBot.coe_le_coe.mpr (Nat.mul_le_mul_left _ (by omega))
    calc (EllipticCoordRing.normPoly w).degree + (EllipticCoordRing.normPoly (U.H ^ (d₂ - d₁))).degree
        ≤ ((d₁ * (U.N + U.δ) : ℕ) : WithBot ℕ) + (((d₂ - d₁) * (U.N + U.δ) : ℕ) : WithBot ℕ) := add_le_add hw.1 hHpow
      _ = ((d₂ * (U.N + U.δ) : ℕ) : WithBot ℕ) := by rw [← Nat.cast_add]; congr 1; rw [← add_mul, Nat.add_sub_of_le hle]
  · intro hQne; rw [map_mul, map_pow]
    have hH1 : ((1 : ℤ) : WithTop ℤ) ≤ (ιRing U.h2K (-U.QSigmaK) U.H).orderTop := by
      rw [← laurentMapHom_orderTop (algebraMap K U.L), laurentMapHom_ιRing (algebraMap K U.L) U.h2K U.h2L (-U.QSigmaK) U.H]
      have hL_ne : shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK (-U.QSigmaK) ≠ 0 :=
        fun h0 => hQne (neg_eq_zero.mp (shortWeierstrassPointMap_injective _ _ _ (h0.trans (map_zero _).symm)))
      let P_neg : AffPt U.aL U.bL := ⟨shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK (-U.QSigmaK), hL_ne⟩; have hval := U.hH_val P_neg
      have hite2 : (if U.QSigmaK ≠ 0 ∧ P_neg.1 = shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK (-U.QSigmaK)
          then (1 : ℕ) else 0) = 1 := ite_eq_left ⟨hQne, rfl⟩
      rw [hite2] at hval; change ((1 : ℤ) : WithTop ℤ) ≤ (ιRing U.h2L P_neg.1 (U.mapKL U.H)).orderTop; rw [hval]; exact WithTop.coe_le_coe.mpr (by omega)
    have hHp : (((d₂ - d₁ : ℕ) : ℤ) : WithTop ℤ) ≤ ((ιRing U.h2K (-U.QSigmaK) U.H) ^ (d₂ - d₁)).orderTop := by
      have hind : ∀ m : ℕ, ((m : ℤ) : WithTop ℤ) ≤ ((ιRing U.h2K (-U.QSigmaK) U.H) ^ m).orderTop := fun m => by
        induction m with
        | zero => simp [HahnSeries.orderTop_one]
        | succ m ih => rw [pow_succ]; simpa [Nat.cast_succ] using orderTop_mul_ge ih hH1
      exact hind (d₂ - d₁)
    refine le_trans ?_ (orderTop_mul_ge (hw.2 hQne) hHp); apply WithTop.coe_le_coe.mpr; omega
  · apply U.embA_injective; change U.embA (Localization.mk (w * U.H ^ (d₂ - d₁)) (U.powH d₂)) = U.embA (Localization.mk w (U.powH d₁))
    rw [U.embA_mk, U.embA_mk, map_mul, map_pow]; have hH0 : U.mapE0_FEL U.H ≠ 0 := isUnit_iff_ne_zero.mp U.H_unit_FEL
    rw [show (U.mapE0_FEL U.H) ^ d₂ = (U.mapE0_FEL U.H) ^ d₁ * (U.mapE0_FEL U.H) ^ (d₂ - d₁) by
      rw [← pow_add, Nat.add_sub_of_le hle]]
    field_simp [pow_ne_zero d₁ hH0, pow_ne_zero (d₂ - d₁) hH0]

private lemma LE_mul (U : RMPSetup a b R₀ S ξ η c) {d₁ d₂ : ℕ} {x y : U.AH}
    (hx : x ∈ U.LE_SInf d₁) (hy : y ∈ U.LE_SInf d₂) : x * y ∈ U.LE_SInf (d₁ + d₂) := by
  rcases hx with ⟨w₁, hw₁, rfl⟩
  rcases hy with ⟨w₂, hw₂, rfl⟩
  refine ⟨w₁ * w₂, ⟨?_, ?_⟩, ?_⟩
  · change (EllipticCoordRing.normPoly (w₁ * w₂)).degree ≤ _; rw [EllipticCoordRing.normPoly_mul, Polynomial.degree_mul]
    calc (EllipticCoordRing.normPoly w₁).degree + (EllipticCoordRing.normPoly w₂).degree
        ≤ ((d₁ * (U.N + U.δ) : ℕ) : WithBot ℕ) + ((d₂ * (U.N + U.δ) : ℕ) : WithBot ℕ) := add_le_add hw₁.1 hw₂.1
      _ = (((d₁ + d₂) * (U.N + U.δ) : ℕ) : WithBot ℕ) := by rw [← Nat.cast_add]; congr 1; ring
  · intro hQne; rw [map_mul]; simpa [Nat.cast_add] using orderTop_mul_ge (hw₁.2 hQne) (hw₂.2 hQne)
  · apply U.embA_injective
    change U.embA (Localization.mk (w₁ * w₂) (U.powH (d₁ + d₂))) =
      U.embA ((Localization.mk w₁ (U.powH d₁) : U.AH) * (Localization.mk w₂ (U.powH d₂) : U.AH))
    rw [map_mul, U.embA_mk, U.embA_mk, U.embA_mk, map_mul, pow_add]; ring

private lemma one_mem_LE0 (U : RMPSetup a b R₀ S ξ η c) : (1 : U.AH) ∈ U.LE_SInf 0 := by
  refine ⟨1, ⟨?_, ?_⟩, ?_⟩
  · change (EllipticCoordRing.normPoly (1 : U.E0K)).degree ≤ ((0 * (U.N + U.δ) : ℕ) : WithBot ℕ)
    have h1 : (1 : U.E0K) = algebraMap K U.E0K 1 := (map_one _).symm; rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, Polynomial.degree_C one_ne_zero]; simp
  · intro _; simp [HahnSeries.orderTop_one]
  · apply U.embA_injective; change U.embA (Localization.mk 1 (U.powH 0)) = U.embA 1; rw [U.embA_mk, map_one, pow_zero, div_one, map_one]

private lemma fAH_mem_LE (U : RMPSetup a b R₀ S ξ η c) : U.fAH ∈ U.LE_SInf U.mMax := ⟨U.NP0, ⟨U.hNP0_deg, U.hNP0_van⟩, rfl⟩

private lemma LE_Lspan_val (U : RMPSetup a b R₀ S ξ η c) (d : ℕ) (u : U.FEL)
    (hu : u ∈ Submodule.span U.L (U.embA '' (U.LE_SInf d : Set U.AH))) :
    (∀ P ∈ U.SInf, (-(d : ℤ) : WithTop ℤ) ≤ (ιField U.h2L P u).orderTop) ∧
    (∀ P ∉ U.SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L P u).orderTop) := by
  have _ := U.hcharL
  have hKL_zmod : ∀ r : ZMod p, algebraMap K U.L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) U.L r := fun r => (IsScalarTower.algebraMap_apply (ZMod p) K U.L r).symm
  have haL_eq : U.aL = algebraMap (ZMod p) U.L a := hKL_zmod a; have hbL_eq : U.bL = algebraMap (ZMod p) U.L b := hKL_zmod b; refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, ⟨w, hw, rfl⟩, rfl⟩
    have hx_eq : U.embA (U.divH d w) = U.mapE0_FEL w / (U.mapE0_FEL U.H) ^ d := U.embA_mk w d
    have hι_eq : ∀ P, ιField U.h2L P (U.embA (U.divH d w)) = ιRing U.h2L P (U.mapKL w) / (ιRing U.h2L P (U.mapKL U.H)) ^ d := fun P => by
      rw [hx_eq, map_div₀, map_pow]; simp only [mapE0_FEL, RingHom.comp_apply, ιField_algebraMap]
    have hH_L_ne : U.mapKL U.H ≠ 0 := fun h0 => U.hH_ne (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
    have hH0_ord : (ιRing U.h2L 0 (U.mapKL U.H)).orderTop = ((-((U.N - U.eO + U.δ : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [ιRing_zero_orderTop U.h2L hH_L_ne]; have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hH_L_ne
      have hd := (EllipticCoordRing.degInf_mapRingHom (algebraMap K U.L) U.H).trans U.hH_deg; rw [Polynomial.degree_eq_natDegree hne] at hd
      have hnat : (EllipticCoordRing.normPoly (U.mapKL U.H)).natDegree = U.N - U.eO + U.δ := WithBot.coe_injective hd; rw [hnat]; rfl
    have hw0_ge : ((-((d * (U.N + U.δ) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (ιRing U.h2L 0 (U.mapKL w)).orderTop := by
      by_cases hw0 : w = 0
      · rw [hw0, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
      have hwL_ne : U.mapKL w ≠ 0 := fun h0 => hw0 (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
      rw [ιRing_zero_orderTop U.h2L hwL_ne]; have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hwL_ne
      have hd : (EllipticCoordRing.normPoly (U.mapKL w)).degree ≤ ((d * (U.N + U.δ) : ℕ) : WithBot ℕ) := by
        rw [EllipticCoordRing.degInf_mapRingHom]; exact hw.1
      rw [Polynomial.degree_eq_natDegree hne] at hd; have hle_n := WithBot.coe_le_coe.mp hd; exact WithTop.coe_le_coe.mpr (neg_le_neg (Nat.cast_le.mpr hle_n))
    have hSK_to_L : ∀ j : Fin t, castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK)
          (shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)) =
          shortWeierstrassPointMap (algebraMap (ZMod p) U.L) a b (S j) := fun j => by
      cases hSj : S j with
      | zero =>
        change castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0) = shortWeierstrassPointMap _ _ _ 0; simp only [map_zero]
      | some x₀ y₀ hns₀ =>
        have hnsL := (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) U.L) a b x₀ y₀).mpr hns₀
        change castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK)
            (WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) K x₀) (algebraMap (ZMod p) K y₀) _) =
          WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) U.L x₀) (algebraMap (ZMod p) U.L y₀) hnsL
        rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ (by rw [hKL_zmod, hKL_zmod]; exact hnsL) rfl]; simp only [hKL_zmod]
    have h0_iff : (0 : (shortWeierstrass U.aL U.bL).toAffine.Point) ∈ U.SInf ↔
        ∃ j : Fin t, R₀ + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j) = 0 := by
      rw [U.hSInf_iff 0]; have h0z : castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _)
          (0 : (shortWeierstrass U.aL U.bL).toAffine.Point) = 0 := map_zero _
      rw [h0z, map_zero, zero_add]; refine exists_congr fun j => ?_
      rw [← hSK_to_L j, ← map_add]; constructor
      · intro h0
        have hinj : Function.Injective (castWeierstrassMap haL_eq hbL_eq
            (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK)) :=
          castWeierstrassMap_injective haL_eq hbL_eq (shortWeierstrassPointMap_injective _ _ _)
        exact hinj (h0.trans (map_zero _).symm)
      · intro h0; rw [h0, map_zero]
    have hcheck : ∀ P : (shortWeierstrass U.aL U.bL).toAffine.Point,
        ((-(if P ∈ U.SInf then (d : ℤ) else 0) : ℤ) : WithTop ℤ) ≤ (ιField U.h2L P (U.embA (U.divH d w))).orderTop := fun P => by
      rw [hι_eq P]
      cases P with
      | zero =>
        change _ ≤ (ιRing U.h2L 0 (U.mapKL w) / (ιRing U.h2L 0 (U.mapKL U.H)) ^ d).orderTop; have hden := orderTop_pow_of_eq hH0_ord d
        have hdiv := orderTop_div_ge hw0_ge hden; refine le_trans ?_ hdiv; apply WithTop.coe_le_coe.mpr
        by_cases h0 : (0 : (shortWeierstrass U.aL U.bL).toAffine.Point) ∈ U.SInf
        · have heO1 : U.eO = 1 := ite_eq_left (h0_iff.mp h0); have hN1 : 1 ≤ U.N := U.hN_pos
          change (-if (0 : (shortWeierstrass U.aL U.bL).toAffine.Point) ∈ U.SInf then (d : ℤ) else 0) ≤ _; rw [ite_eq_left h0, heO1]
          have hsub : ((U.N - 1 + U.δ : ℕ) : ℤ) + 1 = ((U.N + U.δ : ℕ) : ℤ) := by omega
          have hrew : -((d * (U.N + U.δ) : ℕ) : ℤ) - (d : ℤ) * -((U.N - 1 + U.δ : ℕ) : ℤ) = -(d : ℤ) := by rw [Nat.cast_mul, ← hsub]; ring
          linarith
        · have heO0 : U.eO = 0 := ite_eq_right (mt h0_iff.mpr h0)
          change (-if (0 : (shortWeierstrass U.aL U.bL).toAffine.Point) ∈ U.SInf then (d : ℤ) else 0) ≤ _
          rw [ite_eq_right h0, heO0, Nat.sub_zero, neg_zero]; rw [Nat.cast_mul]; linarith
      | some x y hns =>
        let P_aff : AffPt U.aL U.bL := ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
        have hden := orderTop_pow_of_eq (U.hH_val P_aff) d
        have hnum : (((if U.QSigmaK ≠ 0 ∧ P_aff.1 = shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK (-U.QSigmaK) then d else 0 : ℕ) : ℤ) : WithTop ℤ) ≤
            (ιRing U.h2L P_aff.1 (U.mapKL w)).orderTop := by
          by_cases hQ : U.QSigmaK ≠ 0 ∧ P_aff.1 = shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK (-U.QSigmaK)
          · rw [ite_eq_left hQ, hQ.2]; rw [← laurentMapHom_ιRing_dec (algebraMap K U.L) U.h2K U.h2L (-U.QSigmaK) w, laurentMapHom_orderTop]
            exact hw.2 hQ.1
          · rw [ite_eq_right hQ, Nat.cast_zero]; exact (ιRing_affine_orderTop_and_coeff_zero U.h2L hns (U.mapKL w)).1
        have hdiv := orderTop_div_ge hnum hden; refine le_trans ?_ hdiv; apply WithTop.coe_le_coe.mpr
        split_ifs <;> push_cast <;> linarith
    exact ⟨fun P hP => by simpa [hP] using hcheck P, fun P hP => by simpa [hP] using hcheck P⟩
  · exact ⟨fun P _ => by simp, fun P _ => by simp⟩
  · intro x y _ _ ihx ihy
    exact ⟨fun P hP => by rw [map_add]; exact orderTop_add_ge (ihx.1 P hP) (ihy.1 P hP), fun P hP => by rw [map_add]; exact orderTop_add_ge (ihx.2 P hP) (ihy.2 P hP)⟩
  · intro r x _ ihx
    have hsmul : ∀ P (z : ℤ), (z : WithTop ℤ) ≤ (ιField U.h2L P x).orderTop → (z : WithTop ℤ) ≤ (ιField U.h2L P (r • x)).orderTop := fun P z hz => by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C]; simpa only [zero_add] using orderTop_mul_ge (dx := 0) (dy := z) (orderTop_C_ge_zero r) hz
    exact ⟨fun P hP => hsmul P _ (ihx.1 P hP), fun P hP => hsmul P _ (ihx.2 P hP)⟩

private noncomputable def LC_DInf (U : RMPSetup a b R₀ S ξ η c) (M : ℕ) : Submodule K U.R :=
  { carrier := { x : U.R | ∀ r : Fin p,
      if U.mMax * r.1 ≤ M then U.coeffR x r ∈ U.LE_SInf ((M - U.mMax * r.1) / p) else U.coeffR x r = 0 }
    zero_mem' := fun r => by
      have h0 : U.coeffR 0 r = 0 := by dsimp only [coeffR]; simp
      rw [h0]; split_ifs
      · exact Submodule.zero_mem _
      · rfl
    add_mem' := fun {x y} hx hy r => by
      have ha : U.coeffR (x + y) r = U.coeffR x r + U.coeffR y r := by dsimp only [coeffR]; rw [map_add, Finsupp.add_apply]
      have hx' := hx r; have hy' := hy r; rw [ha]; split_ifs with h
      · rw [ite_eq_left h] at hx' hy'; exact Submodule.add_mem _ hx' hy'
      · rw [ite_eq_right h] at hx' hy'; rw [hx', hy', add_zero]
    smul_mem' := fun c₀ {x} hx r => by
      have hs : U.coeffR (c₀ • x) r = c₀ • U.coeffR x r := by
        have h1 : c₀ • x = (algebraMap K U.AH c₀) • x := by rw [← algebraMap_smul U.AH c₀ x]
        dsimp only [coeffR]; rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def]
      have hx' := hx r; rw [hs]; split_ifs with h
      · rw [ite_eq_left h] at hx'; exact Submodule.smul_mem _ c₀ hx'
      · rw [ite_eq_right h] at hx'; rw [hx', smul_zero] }

private lemma LC_finite_and_finrank (U : RMPSetup a b R₀ S ξ η c) {M : ℕ}
    (hM : U.mMax * (p - 1) + p ≤ M) :
    Module.Finite K (U.LC_DInf M) ∧ Module.finrank K (U.LC_DInf M) = U.N * M + 1 - U.g := by
  have hm_le : ∀ r : Fin p, U.mMax * r.1 ≤ M := fun r => by
    have hr : r.1 ≤ p - 1 := by have := r.2; omega
    have hmr : U.mMax * r.1 ≤ U.mMax * (p - 1) := Nat.mul_le_mul_left U.mMax hr; omega
  have hdr_pos : ∀ r : Fin p, 1 ≤ (M - U.mMax * r.1) / p := fun r => by
    have hr : r.1 ≤ p - 1 := by have := r.2; omega
    have hmr : U.mMax * r.1 ≤ U.mMax * (p - 1) := Nat.mul_le_mul_left U.mMax hr; exact Nat.div_pos (by omega) hp.out.pos
  have hfin_r : ∀ r : Fin p, Module.Finite K (U.LE_SInf ((M - U.mMax * r.1) / p)) := fun r => (U.LE_finite_and_finrank (hdr_pos r)).1
  have hlin : ∀ (s : Finset (Fin p)) (f : Fin p → U.R) (r : Fin p), U.coeffR (∑ k ∈ s, f k) r = ∑ k ∈ s, U.coeffR (f k) r := fun s f r => by
    induction s using Finset.induction with
    | empty => dsimp only [coeffR]; simp
    | insert a t' hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]; change U.pbR.basis.repr (f a + ∑ k ∈ t', f k) _ = _; rw [map_add, Finsupp.add_apply]; exact congrArg (_ + ·) ih
  let toPi : U.LC_DInf M ≃ₗ[K] (∀ r : Fin p, U.LE_SInf ((M - U.mMax * r.1) / p)) :=
    { toFun := fun x r => ⟨U.coeffR x.1 r, by have := x.2 r; rwa [ite_eq_left (hm_le r)] at this⟩
      invFun := fun f => ⟨∑ r : Fin p, AdjoinRoot.of U.polyR (f r).1 * (AdjoinRoot.root U.polyR) ^ r.1, fun r => by
        rw [ite_eq_left (hm_le r), hlin, Finset.sum_eq_single r]
        · rw [U.coeffR_of_mul, ite_eq_left rfl]; exact (f r).2
        · intro k _ hkr; rw [U.coeffR_of_mul, ite_eq_right hkr.symm]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot⟩
      map_add' := fun x y => by
        ext r; change U.coeffR (x.1 + y.1) r = U.coeffR x.1 r + U.coeffR y.1 r; dsimp only [coeffR]; rw [map_add, Finsupp.add_apply]
      map_smul' := fun c₀ x => by
        ext r; change U.coeffR (c₀ • x.1) r = c₀ • U.coeffR x.1 r
        have h1 : c₀ • x.1 = (algebraMap K U.AH c₀) • x.1 := by rw [← algebraMap_smul U.AH c₀ x.1]
        dsimp only [coeffR]; rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def]
      left_inv := fun x => Subtype.ext (U.coeffR_sum x.1)
      right_inv := fun f => by
        ext r; change U.coeffR (∑ k : Fin p, AdjoinRoot.of U.polyR (f k).1 * (AdjoinRoot.root U.polyR) ^ k.1) r = (f r).1
        rw [hlin, Finset.sum_eq_single r]
        · rw [U.coeffR_of_mul, ite_eq_left rfl]
        · intro k _ hkr; rw [U.coeffR_of_mul, ite_eq_right hkr.symm]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot }
  have hfin_pi : Module.Finite K (∀ r : Fin p, U.LE_SInf ((M - U.mMax * r.1) / p)) := inferInstance; refine ⟨Module.Finite.equiv toPi.symm, ?_⟩
  rw [toPi.finrank_eq, Module.finrank_pi_fintype]
  have hterm : ∀ r : Fin p, Module.finrank K (U.LE_SInf ((M - U.mMax * r.1) / p)) = U.N * ((M - U.mMax * r.1) / p) := fun r => by
    rw [(U.LE_finite_and_finrank (hdr_pos r)).2, mul_comm]
  simp_rw [hterm]; rw [← Finset.mul_sum, artinSchreier_rr_dim_sum U.hp5 U.hmMax_ndvd hM]
  have hle_M : (U.mMax + 1) * ((p - 1) / 2) ≤ M := by
    have h1 : (p - 1) / 2 ≤ p - 1 := Nat.div_le_self _ _; have h2 : U.mMax * ((p - 1) / 2) ≤ U.mMax * (p - 1) := Nat.mul_le_mul_left U.mMax h1; rw [add_mul, one_mul]; omega
  have hmul_sub : U.N * (M - (U.mMax + 1) * ((p - 1) / 2)) = U.N * M - U.N * ((U.mMax + 1) * ((p - 1) / 2)) := Nat.mul_sub_left_distrib U.N M _
  have hg_eq : U.g = 1 + U.N * ((U.mMax + 1) * ((p - 1) / 2)) := by dsimp only [g, N, mMax]; ring
  rw [hmul_sub, hg_eq]; have hge_g : U.N * ((U.mMax + 1) * ((p - 1) / 2)) ≤ U.N * M := Nat.mul_le_mul_left U.N hle_M; omega

private lemma LC_mono_term (U : RMPSetup a b R₀ S ξ η c) (M : ℕ) (u : U.AH) (k : Fin p)
    (hk : U.mMax * k.1 ≤ M) (hu : u ∈ U.LE_SInf ((M - U.mMax * k.1) / p)) :
    AdjoinRoot.of U.polyR u * (AdjoinRoot.root U.polyR) ^ k.1 ∈ U.LC_DInf M := fun r => by
  rw [U.coeffR_of_mul]
  by_cases h1 : r = k
  · subst h1; rw [ite_eq_left rfl, ite_eq_left hk]; exact hu
  · rw [ite_eq_right h1]; split_ifs
    · exact Submodule.zero_mem _
    · rfl

private lemma LC_mul (U : RMPSetup a b R₀ S ξ η c) {M₁ M₂ : ℕ} {x y : U.R}
    (hx : x ∈ U.LC_DInf M₁) (hy : y ∈ U.LC_DInf M₂) : x * y ∈ U.LC_DInf (M₁ + M₂) := by
  rw [← U.coeffR_sum x, ← U.coeffR_sum y, Finset.sum_mul]; refine Submodule.sum_mem _ fun i _ => ?_
  rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun j _ => ?_
  have hrew : (AdjoinRoot.of U.polyR (U.coeffR x i) * (AdjoinRoot.root U.polyR) ^ i.1) * (AdjoinRoot.of U.polyR (U.coeffR y j) * (AdjoinRoot.root U.polyR) ^ j.1) =
      AdjoinRoot.of U.polyR (U.coeffR x i * U.coeffR y j) * (AdjoinRoot.root U.polyR) ^ (i.1 + j.1) := by
    rw [map_mul, pow_add]; ring
  rw [hrew]
  by_cases hi : U.mMax * i.1 ≤ M₁
  · by_cases hj : U.mMax * j.1 ≤ M₂
    · have hxi : U.coeffR x i ∈ U.LE_SInf ((M₁ - U.mMax * i.1) / p) := by have := hx i; rwa [ite_eq_left hi] at this
      have hyj : U.coeffR y j ∈ U.LE_SInf ((M₂ - U.mMax * j.1) / p) := by have := hy j; rwa [ite_eq_left hj] at this
      have hprod_le : U.coeffR x i * U.coeffR y j ∈ U.LE_SInf ((M₁ - U.mMax * i.1) / p + (M₂ - U.mMax * j.1) / p) := U.LE_mul hxi hyj
      have hdiv_add : (M₁ - U.mMax * i.1) / p + (M₂ - U.mMax * j.1) / p ≤ (M₁ + M₂ - U.mMax * (i.1 + j.1)) / p := by
        rw [Nat.le_div_iff_mul_le hp.out.pos, add_mul]; have h1 : (M₁ - U.mMax * i.1) / p * p ≤ M₁ - U.mMax * i.1 := Nat.div_mul_le_self _ _
        have h2 : (M₂ - U.mMax * j.1) / p * p ≤ M₂ - U.mMax * j.1 := Nat.div_mul_le_self _ _; rw [mul_add]; omega
      by_cases hij : i.1 + j.1 < p
      · let k : Fin p := ⟨i.1 + j.1, hij⟩
        exact U.LC_mono_term (M₁ + M₂) (U.coeffR x i * U.coeffR y j) k (by rw [mul_add]; omega) (U.LE_mono hdiv_add hprod_le)
      · have hij_ge : p ≤ i.1 + j.1 := not_lt.mp hij; have hlt_p : i.1 + j.1 - p < p := by have := i.2; have := j.2; omega
        have hred : (AdjoinRoot.root U.polyR) ^ (i.1 + j.1) = (AdjoinRoot.root U.polyR) ^ (i.1 + j.1 - p + 1) +
            AdjoinRoot.of U.polyR U.fAH * (AdjoinRoot.root U.polyR) ^ (i.1 + j.1 - p) := by
          have hpow : (AdjoinRoot.root U.polyR) ^ (i.1 + j.1) = (AdjoinRoot.root U.polyR) ^ p * (AdjoinRoot.root U.polyR) ^ (i.1 + j.1 - p) := by
            rw [← pow_add, Nat.add_sub_of_le hij_ge]
          rw [hpow, U.rootR_pow_p, add_mul, pow_succ']
        rw [hred, mul_add]; refine Submodule.add_mem _ ?_ ?_
        · have h1_lt : i.1 + j.1 - p + 1 < p := by have := i.2; have := j.2; omega
          let k1 : Fin p := ⟨i.1 + j.1 - p + 1, h1_lt⟩
          have hk1_le : U.mMax * k1.1 ≤ M₁ + M₂ := by
            dsimp only [k1]; have := hp.out.two_le; have h1 : i.1 + j.1 - p + 1 ≤ i.1 + j.1 := by omega
            have h2 : U.mMax * (i.1 + j.1 - p + 1) ≤ U.mMax * i.1 + U.mMax * j.1 := (Nat.mul_le_mul_left U.mMax h1).trans (by rw [mul_add]); omega
          have hdeg1 : (M₁ - U.mMax * i.1) / p + (M₂ - U.mMax * j.1) / p ≤ (M₁ + M₂ - U.mMax * k1.1) / p :=
            hdiv_add.trans (Nat.div_le_div_right (by
              dsimp only [k1]; have := hp.out.two_le; have h1 : i.1 + j.1 - p + 1 ≤ i.1 + j.1 := by omega
              have h2 := Nat.mul_le_mul_left U.mMax h1; omega))
          exact U.LC_mono_term (M₁ + M₂) _ k1 hk1_le (U.LE_mono hdeg1 hprod_le)
        · let k2 : Fin p := ⟨i.1 + j.1 - p, hlt_p⟩
          have hrew2 : AdjoinRoot.of U.polyR (U.coeffR x i * U.coeffR y j) * (AdjoinRoot.of U.polyR U.fAH * (AdjoinRoot.root U.polyR) ^ (i.1 + j.1 - p)) =
              AdjoinRoot.of U.polyR (U.coeffR x i * U.coeffR y j * U.fAH) * (AdjoinRoot.root U.polyR) ^ k2.1 := by
            rw [← mul_assoc, ← map_mul]
          rw [hrew2]; have hprod2 := U.LE_mul hprod_le U.fAH_mem_LE
          have hk2_le : U.mMax * k2.1 ≤ M₁ + M₂ := by
            dsimp only [k2]; have h1 : i.1 + j.1 - p ≤ i.1 + j.1 := Nat.sub_le _ _
            have h2 : U.mMax * (i.1 + j.1 - p) ≤ U.mMax * i.1 + U.mMax * j.1 := (Nat.mul_le_mul_left U.mMax h1).trans (by rw [mul_add]); omega
          have hdeg2 : ((M₁ - U.mMax * i.1) / p + (M₂ - U.mMax * j.1) / p) + U.mMax ≤ (M₁ + M₂ - U.mMax * k2.1) / p := by
            have hsub_eq : M₁ + M₂ - U.mMax * (i.1 + j.1 - p) = (M₁ + M₂ - U.mMax * (i.1 + j.1)) + U.mMax * p := by
              have hle_sum : U.mMax * (i.1 + j.1) ≤ M₁ + M₂ := by rw [mul_add]; omega
              have hdist : U.mMax * (i.1 + j.1 - p) + U.mMax * p = U.mMax * (i.1 + j.1) := by rw [← mul_add, Nat.sub_add_cancel hij_ge]
              omega
            dsimp only [k2]; rw [hsub_eq, Nat.add_mul_div_right _ _ hp.out.pos]; exact Nat.add_le_add_right hdiv_add U.mMax
          exact U.LC_mono_term (M₁ + M₂) _ k2 hk2_le (U.LE_mono hdeg2 hprod2)
    · have hy0 : U.coeffR y j = 0 := by have := hy j; rwa [ite_eq_right hj] at this
      rw [hy0, mul_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
  · have hx0 : U.coeffR x i = 0 := by have := hx i; rwa [ite_eq_right hi] at this
    rw [hx0, zero_mul, map_zero, zero_mul]; exact Submodule.zero_mem _

private lemma LC_pow (U : RMPSetup a b R₀ S ξ η c) {M : ℕ} {x : U.R} (hx : x ∈ U.LC_DInf M) (e : ℕ) :
    x ^ e ∈ U.LC_DInf (e * M) := by
  induction e with
  | zero =>
    have h1eq : (1 : U.R) = AdjoinRoot.of U.polyR 1 * (AdjoinRoot.root U.polyR) ^ (0 : Fin p).1 := by simp
    rw [pow_zero, zero_mul, h1eq]; exact U.LC_mono_term 0 1 ⟨0, hp.out.pos⟩ (by simp) (by simpa using U.one_mem_LE0)
  | succ e ih =>
    rw [pow_succ, show (e + 1) * M = e * M + M by ring]
    exact U.LC_mul ih hx

private lemma LC_Lspan_val (U : RMPSetup a b R₀ S ξ η c) (M : ℕ) (x : U.RL)
    (hx : x ∈ Submodule.span U.L (U.emb '' (U.LC_DInf M : Set U.R))) :
    ∀ r : Fin p, asCoeff (p := p) U.αL x r ∈
      if U.mMax * r.1 ≤ M then Submodule.span U.L (U.embA '' (U.LE_SInf ((M - U.mMax * r.1) / p) : Set U.AH)) else ⊥ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩ r
    rw [U.emb_coeff y r]; have hyr := hy r
    split_ifs with h
    · rw [ite_eq_left h] at hyr; exact Submodule.subset_span ⟨U.coeffR y r, hyr, rfl⟩
    · rw [ite_eq_right h] at hyr; rw [hyr, map_zero]; exact Submodule.zero_mem _
  · intro r; rw [asCoeff_zero]; split_ifs <;> exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy r; rw [asCoeff_add]; have h1 := ihx r; have h2 := ihy r
    split_ifs with h
    · rw [ite_eq_left h] at h1 h2; exact Submodule.add_mem _ h1 h2
    · rw [ite_eq_right h] at h1 h2; exact Submodule.add_mem _ h1 h2
  · intro c₀ x _ ihx r; rw [asCoeff_smul_L]; have h1 := ihx r
    split_ifs with h
    · rw [ite_eq_left h] at h1; exact Submodule.smul_mem _ c₀ h1
    · rw [ite_eq_right h] at h1; exact Submodule.smul_mem _ c₀ h1

/-- **Key Mixed-Pole Window Lemma:** Works at ANY pole `P₁ ∈ SInf` with ANY exact pole order
`d₁ ∈ {2, 3}` (`0 < d₁`, `¬ p ∣ d₁`, `d₁ ≤ mMax`), giving `-M ≤ V_{P₁}(x) ≤ (N - 1) * M`! -/
private lemma LC_window (U : RMPSetup a b R₀ S ξ η c)
    {P₁ : (shortWeierstrass U.aL U.bL).toAffine.Point} (hP₁ : P₁ ∈ U.SInf)
    {d₁ : ℕ} (hd₁_pos : 0 < d₁) (hd₁_ndvd : ¬ p ∣ d₁) (hd₁_le : d₁ ≤ U.mMax)
    (hord_P₁ : (ιField U.h2L P₁ U.αL).orderTop = ((-(d₁ : ℤ) : ℤ) : WithTop ℤ))
    (M : ℕ) (x : U.RL)
    (hx : x ∈ Submodule.span U.L (U.emb '' (U.LC_DInf M : Set U.R))) (hx0 : x ≠ 0) :
    let V := asMultiPoleVal (p := p) (ιField U.h2L P₁) hd₁_pos hd₁_ndvd hord_P₁
    ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ V.val x ∧
    V.val x ≤ ((((U.N - 1) * M : ℕ) : ℤ) : WithTop ℤ) := by
  intro V; have hcoeff_mem := U.LC_Lspan_val M x hx; constructor
  · change ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤
      Finset.univ.inf (fun r : Fin p => asTermVal (p := p) (ιField U.h2L P₁) d₁ (asCoeff (p := p) U.αL x r) r)
    refine Finset.le_inf fun r _ => ?_
    have hr := hcoeff_mem r
    by_cases hmr : U.mMax * r.1 ≤ M
    · rw [ite_eq_left hmr] at hr; have hvp := (U.LE_Lspan_val ((M - U.mMax * r.1) / p) _ hr).1 P₁ hP₁; unfold asTermVal
      cases ho : (ιField U.h2L P₁ (asCoeff (p := p) U.αL x r)).orderTop with
      | top => exact le_top
      | coe d =>
        rw [ho] at hvp; have hle_z := WithTop.coe_le_coe.mp hvp; apply WithTop.coe_le_coe.mpr
        have hdiv : p * ((M - U.mMax * r.1) / p) ≤ M - U.mMax * r.1 := Nat.mul_div_le _ _; have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
        have hdiv_z : (p : ℤ) * (((M - U.mMax * r.1) / p : ℕ) : ℤ) ≤ (M : ℤ) - (U.mMax : ℤ) * (r.1 : ℤ) := by
          have := Nat.cast_le (α := ℤ).mpr hdiv; push_cast at this; omega
        have hd_le_z : (d₁ : ℤ) * (r.1 : ℤ) ≤ (U.mMax : ℤ) * (r.1 : ℤ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd₁_le) (Nat.cast_nonneg _); nlinarith
    · rw [ite_eq_right hmr, Submodule.mem_bot] at hr; rw [hr, (asTermVal_eq_top_iff (ιField U.h2L P₁) d₁ 0 r).mpr rfl]; exact le_top
  · obtain ⟨r₀, hr₀_eq, hr₀_ne, _⟩ := asVal_unique_min (ιField U.h2L P₁) hd₁_ndvd U.αL hx0; change asVal (p := p) (ιField U.h2L P₁) d₁ U.αL x ≤ _
    rw [hr₀_eq]; have hr := hcoeff_mem r₀; have hmr : U.mMax * r₀.1 ≤ M := by by_contra hnot; rw [ite_eq_right hnot, Submodule.mem_bot] at hr; exact hr₀_ne hr
    rw [ite_eq_left hmr] at hr; have hvals := U.LE_Lspan_val ((M - U.mMax * r₀.1) / p) _ hr
    have hup := (product_formula_le_zero U.h2L U.hΔL hr₀_ne U.SInf ((M - U.mMax * r₀.1) / p : ℕ) hvals.1 hvals.2).1 P₁ hP₁; rw [U.hSInf_card] at hup
    have hne_ι : ιField U.h2L P₁ (asCoeff (p := p) U.αL x r₀) ≠ 0 := fun h0 => hr₀_ne ((ιField U.h2L P₁).injective (h0.trans (map_zero _).symm))
    have hord := laurent_orderTop_eq_order hne_ι; rw [hord] at hup; have hup_z := WithTop.coe_le_coe.mp hup; unfold asTermVal; rw [hord]
    apply WithTop.coe_le_coe.mpr; have hdiv : p * ((M - U.mMax * r₀.1) / p) ≤ M - U.mMax * r₀.1 := Nat.mul_div_le _ _
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have hdiv_z : (p : ℤ) * (((M - U.mMax * r₀.1) / p : ℕ) : ℤ) ≤ (M : ℤ) - (U.mMax : ℤ) * (r₀.1 : ℤ) := by
      have := Nat.cast_le (α := ℤ).mpr hdiv; push_cast at this; omega
    have hnm1 : (0 : ℤ) ≤ ((U.N - 1 : ℕ) : ℤ) := by positivity
    have hmr_nn : (0 : ℤ) ≤ (U.mMax : ℤ) * (r₀.1 : ℤ) := by positivity
    have hdr_nn : (0 : ℤ) ≤ (d₁ : ℤ) * (r₀.1 : ℤ) := by positivity
    have h1 : (p : ℤ) * (ιField U.h2L P₁ (asCoeff (p := p) U.αL x r₀)).order ≤
        (p : ℤ) * ((((U.N - 1) * ((M - U.mMax * r₀.1) / p) : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left hup_z hp_pos.le
    have h2 : (p : ℤ) * ((((U.N - 1) * ((M - U.mMax * r₀.1) / p) : ℕ) : ℤ)) =
        ((U.N - 1 : ℕ) : ℤ) * ((p : ℤ) * (((M - U.mMax * r₀.1) / p : ℕ) : ℤ)) := by
      push_cast; ring
    have h3 : ((U.N - 1 : ℕ) : ℤ) * ((p : ℤ) * (((M - U.mMax * r₀.1) / p : ℕ) : ℤ)) ≤
        ((U.N - 1 : ℕ) : ℤ) * ((M : ℤ) - (U.mMax : ℤ) * (r₀.1 : ℤ)) :=
      mul_le_mul_of_nonneg_left hdiv_z hnm1
    have h4 : (0 : ℤ) ≤ ((U.N - 1 : ℕ) : ℤ) * ((U.mMax : ℤ) * (r₀.1 : ℤ)) := mul_nonneg hnm1 hmr_nn; rw [Nat.cast_mul]; nlinarith

private lemma LI_L (U : RMPSetup a b R₀ S ξ η c) (M s : ℕ) (u : Fin s → U.LC_DInf M)
    (hu : LinearIndependent K u) : LinearIndependent U.L (fun i => U.emb (u i).1) := by
  rw [Fintype.linearIndependent_iff]; intro cs hcs
  by_contra hnot; push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot; obtain ⟨ℓ, hℓ⟩ := exists_linear_retract (K := K) (L := U.L) hi₀
  have hsumR : ∑ i : Fin s, ℓ (cs i) • (u i).1 = 0 := by
    have hcoeff0 : ∀ r : Fin p, U.coeffR (∑ i : Fin s, ℓ (cs i) • (u i).1) r = 0 := fun r => by
      have hlinR : ∀ (ts : Finset (Fin s)) (f : Fin s → K),
          U.coeffR (∑ i ∈ ts, f i • (u i).1) r = ∑ i ∈ ts, f i • U.coeffR (u i).1 r := fun ts f => by
        induction ts using Finset.induction with
        | empty => dsimp only [coeffR]; simp
        | insert a t' hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]; change U.pbR.basis.repr (f a • (u a).1 + ∑ i ∈ t', f i • (u i).1) _ = _
          rw [map_add, Finsupp.add_apply, ← ih]; congr 1; have h1 : f a • (u a).1 = (algebraMap K U.AH (f a)) • (u a).1 := by rw [← algebraMap_smul U.AH (f a) (u a).1]
          dsimp only [coeffR]; rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def]
      rw [hlinR]
      by_cases hmr : U.mMax * r.1 ≤ M
      · set d := (M - U.mMax * r.1) / p
        have hex_w : ∀ i : Fin s, ∃ w : U.E0K, U.divH d w = U.coeffR (u i).1 r := fun i => by
          have hi := (u i).2 r; rw [ite_eq_left hmr] at hi
          rcases hi with ⟨w, _, hw⟩; exact ⟨w, hw⟩
        choose w hw using hex_w
        have hL_r : ∑ i : Fin s, cs i • U.embA (U.coeffR (u i).1 r) = 0 := by
          have h := congrArg (fun x => asCoeff (p := p) U.αL x r) hcs
          rw [asCoeff_zero] at h
          have hlinL : ∀ (ts : Finset (Fin s)),
              asCoeff (p := p) U.αL (∑ i ∈ ts, cs i • U.emb (u i).1) r = ∑ i ∈ ts, cs i • U.embA (U.coeffR (u i).1 r) := fun ts => by
            induction ts using Finset.induction with
            | empty => simp [asCoeff_zero]
            | insert a t' hat ih =>
              rw [Finset.sum_insert hat, Finset.sum_insert hat, asCoeff_add, asCoeff_smul_L, U.emb_coeff, ih]
          rwa [hlinL] at h
        have hE0L_0 : ∑ i : Fin s, cs i • U.mapKL (w i) = 0 := by
          have hmul : ∑ i : Fin s, cs i • U.mapE0_FEL (w i) = 0 := by
            have h1 := congrArg (· * (U.mapE0_FEL U.H) ^ d) hL_r; rw [zero_mul, Finset.sum_mul] at h1; rw [← h1]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hw i]; change cs i • U.mapE0_FEL (w i) = (cs i • U.embA (Localization.mk (w i) (U.powH d))) * (U.mapE0_FEL U.H) ^ d
            rw [U.embA_mk, Algebra.smul_def, Algebra.smul_def, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero d (isUnit_iff_ne_zero.mp U.H_unit_FEL))]
          apply IsFractionRing.injective U.E0L U.FEL; rw [map_zero, map_sum, ← hmul]
          refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, Algebra.smul_def]; rfl
        have hE0K_0 : ∑ i : Fin s, ℓ (cs i) • w i = 0 := by
          apply EllipticCoordRing.ext_coeffE; intro m; rw [EllipticCoordRing.coeffE_zero]
          have hL_m := congrArg (fun x => EllipticCoordRing.coeffE x m) hE0L_0
          rw [EllipticCoordRing.coeffE_zero] at hL_m
          have hlinL : ∀ (ts : Finset (Fin s)), EllipticCoordRing.coeffE (∑ i ∈ ts, cs i • U.mapKL (w i)) m =
                ∑ i ∈ ts, cs i * EllipticCoordRing.coeffE (U.mapKL (w i)) m := fun ts => by
            induction ts using Finset.induction with
            | empty => simp [EllipticCoordRing.coeffE_zero]
            | insert a t' hat ih =>
              rw [Finset.sum_insert hat, Finset.sum_insert hat, EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, ih]
          have hlinK : ∀ (ts : Finset (Fin s)),
              EllipticCoordRing.coeffE (∑ i ∈ ts, ℓ (cs i) • w i) m = ∑ i ∈ ts, ℓ (cs i) * EllipticCoordRing.coeffE (w i) m := fun ts => by
            induction ts using Finset.induction with
            | empty => simp [EllipticCoordRing.coeffE_zero]
            | insert a t' hat ih =>
              rw [Finset.sum_insert hat, Finset.sum_insert hat, EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, ih]
          rw [hlinL] at hL_m; rw [hlinK]; have hℓ0 := congrArg ℓ hL_m; rw [map_zero, map_sum] at hℓ0; rw [← hℓ0]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EllipticCoordRing.coeffE_mapRingHom, mul_comm (cs i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
        have hdiv := congrArg (U.divH d) hE0K_0; rw [map_zero, map_sum] at hdiv; rw [← hdiv]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hw i]
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hi := (u i).2 r; rw [ite_eq_right hmr] at hi; rw [hi, smul_zero]
    rw [← U.coeffR_sum (∑ i : Fin s, ℓ (cs i) • (u i).1)]; exact Finset.sum_eq_zero fun r _ => by rw [hcoeff0 r, map_zero, zero_mul]
  have hsum_sub : ∑ i : Fin s, ℓ (cs i) • u i = 0 := by
    apply Subtype.ext; change (U.LC_DInf M).subtype (∑ i : Fin s, ℓ (cs i) • u i) = 0; rw [map_sum]; exact hsumR
  exact one_ne_zero (hℓ.symm.trans (Fintype.linearIndependent_iff.mp hu (fun i => ℓ (cs i)) hsum_sub i₀))

-- Part 4: Good points `Pts_good`, evaluation homs `evA` / `evR`, and `Pts.card ≤ Pts_good.card + 2 * p`!

private noncomputable def SK (U : RMPSetup a b R₀ S ξ η c) (j : Fin t) :
    (shortWeierstrass U.aK U.bK).toAffine.Point :=
  shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)

private noncomputable def Pts (U : RMPSetup a b R₀ S ξ η c) :
    Finset ((shortWeierstrass U.aK U.bK).toAffine.Point × K) :=
  Finset.univ.filter fun Qt => (∀ j : Fin t, langPtK K Qt.1 + R₀ + U.SK j ≠ 0) ∧ Qt.2 ^ p - Qt.2 = multiPoleEvalK K S ξ η (langPtK K Qt.1 + R₀) + c

private noncomputable def Pts_good (U : RMPSetup a b R₀ S ξ η c) :
    Finset ((shortWeierstrass U.aK U.bK).toAffine.Point × K) :=
  U.Pts.filter fun Qt => Qt.1 ≠ 0 ∧ Qt.1 ≠ -U.QSigmaK

private lemma Pts_bad_le (U : RMPSetup a b R₀ S ξ η c) : U.Pts.card ≤ U.Pts_good.card + 2 * p := by
  have hsplit : U.Pts = U.Pts_good ∪ (U.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -U.QSigmaK) := by
    ext Qt; simp only [Pts_good, Finset.mem_union, Finset.mem_filter]; tauto
  have hfib : ∀ Q₀ : (shortWeierstrass U.aK U.bK).toAffine.Point, (U.Pts.filter fun Qt => Qt.1 = Q₀).card ≤ p := fun Q₀ => by
    let rhs : K := multiPoleEvalK K S ξ η (langPtK K Q₀ + R₀) + c; have hinj : Set.InjOn (Prod.snd : (shortWeierstrass U.aK U.bK).toAffine.Point × K → K)
        ↑(U.Pts.filter fun Qt => Qt.1 = Q₀) := fun u hu v hv huv =>
      Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) huv
    have himg : (U.Pts.filter fun Qt => Qt.1 = Q₀).image Prod.snd ⊆
        Finset.univ.filter fun t' : K => t' ^ p - t' = rhs := by
      intro t' ht'
      rcases Finset.mem_image.mp ht' with ⟨⟨Q, t''⟩, hQt, rfl⟩
      have h1 := Finset.mem_filter.mp hQt; have h2 := (Finset.mem_filter.mp h1.1).2.2; rw [h1.2] at h2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    calc (U.Pts.filter fun Qt => Qt.1 = Q₀).card
        = ((U.Pts.filter fun Qt => Qt.1 = Q₀).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter fun t' : K => t' ^ p - t' = rhs).card := Finset.card_le_card himg
      _ ≤ p := by convert card_artinSchreier_fiber_le (p := p) rhs
  have hsub : (U.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -U.QSigmaK) ⊆
      (U.Pts.filter fun Qt => Qt.1 = 0) ∪ (U.Pts.filter fun Qt => Qt.1 = -U.QSigmaK) := by
    intro Qt hQt; simp only [Finset.mem_union, Finset.mem_filter] at hQt ⊢
    rcases hQt.2 with h | h <;> [left; right] <;> exact ⟨hQt.1, h⟩
  have hbad_le : (U.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -U.QSigmaK).card ≤ 2 * p :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by linarith [hfib 0, hfib (-U.QSigmaK)]))
  calc U.Pts.card = (U.Pts_good ∪ (U.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -U.QSigmaK)).card := by rw [← hsplit]
    _ ≤ U.Pts_good.card + (U.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -U.QSigmaK).card := Finset.card_union_le _ _
    _ ≤ U.Pts_good.card + 2 * p := Nat.add_le_add_left hbad_le _

private lemma map_lang_add_shift_eq (U : RMPSetup a b R₀ S ξ η c)
    (Q : (shortWeierstrass U.aK U.bK).toAffine.Point) (j : Fin t) :
    have _ := U.hcharL; have haL_eq : U.aL = algebraMap (ZMod p) U.L a := (IsScalarTower.algebraMap_apply (ZMod p) K U.L a).symm
    have hbL_eq : U.bL = algebraMap (ZMod p) U.L b := (IsScalarTower.algebraMap_apply (ZMod p) K U.L b).symm
    castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK)
        (langPtK K Q + R₀ + U.SK j) =
      langPtK U.L (castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _) (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK Q)) +
      castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK) R₀ +
      shortWeierstrassPointMap (algebraMap (ZMod p) U.L) a b (S j) := by
  dsimp only; have _ := U.hcharL
  have hKL_zmod : ∀ r : ZMod p, algebraMap K U.L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) U.L r := fun r => (IsScalarTower.algebraMap_apply (ZMod p) K U.L r).symm
  have haL_eq : U.aL = algebraMap (ZMod p) U.L a := hKL_zmod a; have hbL_eq : U.bL = algebraMap (ZMod p) U.L b := hKL_zmod b
  rw [map_add, map_add, shortWeierstrassPointMap_langPtK_dec (algebraMap K U.L) hKL_zmod Q]; congr 1; dsimp only [SK]
  cases hSj : S j with
  | zero =>
    change castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0) = shortWeierstrassPointMap _ _ _ 0; simp only [map_zero]
  | some x₀ y₀ hns₀ =>
    have hnsL := (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) U.L) a b x₀ y₀).mpr hns₀
    change castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK)
        (WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) K x₀) (algebraMap (ZMod p) K y₀) _) =
      WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) U.L x₀) (algebraMap (ZMod p) U.L y₀) hnsL
    rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ (by rw [hKL_zmod, hKL_zmod]; exact hnsL) rfl]; simp only [hKL_zmod]

private lemma notMem_SInf_of_lang_ne_zero (U : RMPSetup a b R₀ S ξ η c)
    {Q : (shortWeierstrass U.aK U.bK).toAffine.Point}
    (hLR : ∀ j : Fin t, langPtK K Q + R₀ + U.SK j ≠ 0) :
    shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK Q ∉ U.SInf := by
  have _ := U.hcharL; have haL_eq : U.aL = algebraMap (ZMod p) U.L a := (IsScalarTower.algebraMap_apply (ZMod p) K U.L a).symm
  have hbL_eq : U.bL = algebraMap (ZMod p) U.L b := (IsScalarTower.algebraMap_apply (ZMod p) K U.L b).symm; intro hmem
  rcases (U.hSInf_iff _).mp hmem with ⟨j, hj⟩
  rw [← U.map_lang_add_shift_eq Q j] at hj
  have hinj : Function.Injective (castWeierstrassMap haL_eq hbL_eq
      (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK)) :=
    castWeierstrassMap_injective haL_eq hbL_eq (shortWeierstrassPointMap_injective _ _ _)
  exact hLR j (hinj (hj.trans (map_zero _).symm))

private lemma evalA_spec (U : RMPSetup a b R₀ S ξ η c)
    (Q : (shortWeierstrass U.aK U.bK).toAffine.Point)
    (hQ0 : Q ≠ 0) (hLR : ∀ j : Fin t, langPtK K Q + R₀ + U.SK j ≠ 0) (hQneg : Q ≠ -U.QSigmaK) :
    ∃ evA : U.AH →ₐ[K] K, (∀ u : U.E0K, evA (algebraMap U.E0K U.AH u) = u.fst.eval (affPointX Q) + affPointY Q * u.snd.eval (affPointX Q)) ∧
      (∀ z : U.AH, ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK Q) (U.embA z)).orderTop ∧
        (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK Q) (U.embA z)).coeff 0 = algebraMap K U.L (evA z)) ∧
      evA U.fAH = multiPoleEvalK K S ξ η (langPtK K Q + R₀) + c := by
  have _ := U.hcharL
  have hKL_zmod : ∀ r : ZMod p, algebraMap K U.L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) U.L r := fun r => (IsScalarTower.algebraMap_apply (ZMod p) K U.L r).symm
  have haL_eq : U.aL = algebraMap (ZMod p) U.L a := hKL_zmod a; have hbL_eq : U.bL = algebraMap (ZMod p) U.L b := hKL_zmod b
  let Q_aff : AffPt U.aK U.bK := ⟨Q, hQ0⟩; have hQ_some : Q = WeierstrassCurve.Affine.Point.some Q_aff.x Q_aff.y Q_aff.ns := AffPt.pt_eq_some Q_aff
  have hQx : affPointX Q = Q_aff.x := by rw [hQ_some]; rfl
  have hQy : affPointY Q = Q_aff.y := by rw [hQ_some]; rfl
  let QL := shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK Q
  have hQL_ne0 : QL ≠ 0 := fun h => hQ0 (shortWeierstrassPointMap_injective _ _ _ (h.trans (map_zero _).symm))
  let QL_aff : AffPt U.aL U.bL := ⟨QL, hQL_ne0⟩; have hQL_notSInf : QL ∉ U.SInf := U.notMem_SInf_of_lang_ne_zero hLR
  have hH_ord0 : (ιRing U.h2L QL (U.mapKL U.H)).orderTop = ((0 : ℤ) : WithTop ℤ) := by
    have h := U.hH_val QL_aff
    have hne_neg : QL ≠ shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK (-U.QSigmaK) := fun he => hQneg (shortWeierstrassPointMap_injective _ _ _ he)
    change (ιRing U.h2L QL_aff.1 (U.mapKL U.H)).orderTop = _; rw [h, ite_eq_right hQL_notSInf, ite_eq_right (fun hc => hne_neg hc.2)]; rfl
  have hlm_Q : ∀ u : U.E0K, ιRing U.h2L QL (U.mapKL u) = laurentMapHom (algebraMap K U.L) (ιRing U.h2K Q u) :=
    fun u => (laurentMapHom_ιRing_dec (algebraMap K U.L) U.h2K U.h2L Q u).symm
  have hev_H_ne0 : U.H.fst.eval Q_aff.x + Q_aff.y * U.H.snd.eval Q_aff.x ≠ 0 := by
    intro h0
    have hc0 : (ιRing U.h2L QL (U.mapKL U.H)).coeff 0 = 0 := by
      rw [hlm_Q U.H, laurentMapHom_coeff, hQ_some, (ιRing_affine_orderTop_and_coeff_zero U.h2K Q_aff.ns U.H).2, h0, map_zero]
    have hne_ι : ιRing U.h2L QL (U.mapKL U.H) ≠ 0 := fun h => by rw [h, HahnSeries.orderTop_zero] at hH_ord0; exact WithTop.top_ne_coe hH_ord0
    have hord0 : (ιRing U.h2L QL (U.mapKL U.H)).order = 0 := WithTop.coe_injective ((laurent_orderTop_eq_order hne_ι).symm.trans hH_ord0)
    have hlc := HahnSeries.leadingCoeff_ne_zero.mpr hne_ι; rw [HahnSeries.leadingCoeff_eq, hord0] at hlc; exact hlc hc0
  let evE0 : U.E0K →ₐ[K] K := EllipticCoordRing.evalAlgHom (by
    have h := (shortWeierstrass_equation_iff U.aK U.bK Q_aff.x Q_aff.y).mp Q_aff.ns.1; simpa using h)
  have hH_unit_K : IsUnit (evE0 U.H) := isUnit_iff_ne_zero.mpr hev_H_ne0
  let evA : U.AH →ₐ[K] K :=
    { toRingHom := IsLocalization.Away.lift U.H hH_unit_K
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply K U.E0K U.AH]
        change IsLocalization.Away.lift U.H hH_unit_K (algebraMap U.E0K U.AH (algebraMap K U.E0K r)) = r
        rw [IsLocalization.Away.lift_eq U.H hH_unit_K, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes]; rfl }
  have hevA_alg : ∀ u : U.E0K, evA (algebraMap U.E0K U.AH u) = u.fst.eval (affPointX Q) + affPointY Q * u.snd.eval (affPointX Q) := fun u => by
    change IsLocalization.Away.lift U.H hH_unit_K (algebraMap U.E0K U.AH u) = _; rw [IsLocalization.Away.lift_eq U.H hH_unit_K, hQx, hQy]; rfl
  have hevA_compat : ∀ z : U.AH, ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L QL (U.embA z)).orderTop ∧
      (ιField U.h2L QL (U.embA z)).coeff 0 = algebraMap K U.L (evA z) := by
    intro z; obtain ⟨⟨w, ⟨s, d, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers U.H) z
    have hι_mul : ιField U.h2L QL (U.embA z) * (ιRing U.h2L QL (U.mapKL U.H)) ^ d = ιRing U.h2L QL (U.mapKL w) := by
      have h1 := congrArg (fun x => ιField U.h2L QL (U.embA x)) hz
      rw [map_mul, map_mul] at h1
      have hs1 : ιField U.h2L QL (U.embA (algebraMap U.E0K U.AH (U.H ^ d))) = (ιRing U.h2L QL (U.mapKL U.H)) ^ d := by
        rw [U.embA_algMap]; simp only [mapE0_FEL, RingHom.comp_apply, map_pow, ιField_algebraMap]
      have hs2 : ιField U.h2L QL (U.embA (algebraMap U.E0K U.AH w)) = ιRing U.h2L QL (U.mapKL w) := by
        rw [U.embA_algMap]; simp only [mapE0_FEL, RingHom.comp_apply, ιField_algebraMap]
      rwa [hs1, hs2] at h1
    have hw_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (ιRing U.h2L QL (U.mapKL w)).orderTop := by
      rw [hlm_Q w, laurentMapHom_orderTop, hQ_some]; exact (ιRing_affine_orderTop_and_coeff_zero U.h2K Q_aff.ns w).1
    have hden_ord : ((ιRing U.h2L QL (U.mapKL U.H)) ^ d).orderTop = ((0 : ℤ) : WithTop ℤ) := by rw [orderTop_pow_of_eq hH_ord0 d]; simp
    have hz_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L QL (U.embA z)).orderTop := by
      have hpow_ne : (ιRing U.h2L QL (U.mapKL U.H)) ^ d ≠ 0 := fun h0 => by
        rw [h0, HahnSeries.orderTop_zero] at hden_ord; exact WithTop.top_ne_coe hden_ord
      rw [eq_div_of_mul_eq hpow_ne hι_mul]; simpa using orderTop_div_ge hw_ge0 hden_ord
    have hc0_eq : (ιField U.h2L QL (U.embA z)).coeff 0 * (algebraMap K U.L (evE0 U.H)) ^ d = algebraMap K U.L (evE0 w) := by
      have hc := congrArg (fun f : LaurentSeries U.L => f.coeff 0) hι_mul
      rw [laurent_coeff_zero_mul hz_ge0 (by rw [hden_ord])] at hc
      have hpow_c0 : ∀ m : ℕ, ((ιRing U.h2L QL (U.mapKL U.H)) ^ m).coeff 0 = (algebraMap K U.L (evE0 U.H)) ^ m := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, HahnSeries.coeff_one, ite_eq_left rfl]
        | succ m ih =>
          rw [pow_succ, pow_succ, laurent_coeff_zero_mul (by rw [orderTop_pow_of_eq hH_ord0 m]; simp) (by rw [hH_ord0]), ih]
          congr 1; rw [hlm_Q U.H, laurentMapHom_coeff, hQ_some, (ιRing_affine_orderTop_and_coeff_zero U.h2K Q_aff.ns U.H).2]; rfl
      have hw_c0 : (ιRing U.h2L QL (U.mapKL w)).coeff 0 = algebraMap K U.L (evE0 w) := by
        rw [hlm_Q w, laurentMapHom_coeff, hQ_some, (ιRing_affine_orderTop_and_coeff_zero U.h2K Q_aff.ns w).2]; rfl
      rwa [hpow_c0 d, hw_c0] at hc
    have hev_mul : algebraMap K U.L (evA z) * (algebraMap K U.L (evE0 U.H)) ^ d = algebraMap K U.L (evE0 w) := by
      have h1 := congrArg (fun x => algebraMap K U.L (evA x)) hz
      rw [map_mul, map_mul] at h1
      have hs1 : evA (algebraMap U.E0K U.AH (U.H ^ d)) = (evE0 U.H) ^ d := by
        change IsLocalization.Away.lift U.H hH_unit_K (algebraMap U.E0K U.AH (U.H ^ d)) = _
        rw [IsLocalization.Away.lift_eq U.H hH_unit_K, map_pow]; rfl
      have hs2 : evA (algebraMap U.E0K U.AH w) = evE0 w := by
        change IsLocalization.Away.lift U.H hH_unit_K (algebraMap U.E0K U.AH w) = _; rw [IsLocalization.Away.lift_eq U.H hH_unit_K]; rfl
      rw [hs1, hs2, map_pow] at h1; exact h1
    exact ⟨hz_ge0, mul_right_cancel₀ (pow_ne_zero d ((map_ne_zero_iff _ (algebraMap K U.L).injective).mpr hev_H_ne0)) (hc0_eq.trans hev_mul.symm)⟩
  have hevA_fAH : evA U.fAH = multiPoleEvalK K S ξ η (langPtK K Q + R₀) + c := by
    apply (algebraMap K U.L).injective; rw [← (hevA_compat U.fAH).2, U.embA_fAH, (U.hf_reg QL hQL_notSInf).2, map_add]; congr 1; unfold multiPoleEvalK
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_mul, map_mul, hKL_zmod (ξ j), hKL_zmod (η j)]; have hmap_j := U.map_lang_add_shift_eq Q j; rw [← hmap_j]
    have hXY : ∀ P : (shortWeierstrass U.aK U.bK).toAffine.Point,
        algebraMap K U.L (affPointX P) = affPointX (castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK) P) ∧
        algebraMap K U.L (affPointY P) =
          affPointY (castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK) P) := fun P => by
      cases P with
      | zero =>
        change algebraMap K U.L 0 = affPointX (castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0)) ∧
          algebraMap K U.L 0 = affPointY (castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0))
        simp only [map_zero]; exact ⟨rfl, rfl⟩
      | some x y hns =>
        have hnsZ : (shortWeierstrass (algebraMap (ZMod p) U.L a) (algebraMap (ZMod p) U.L b)).toAffine.Nonsingular
            (algebraMap K U.L x) (algebraMap K U.L y) := by
          have h : (shortWeierstrass U.aL U.bL).toAffine.Nonsingular (algebraMap K U.L x) (algebraMap K U.L y) :=
            (shortWeierstrass_nonsingular_map_iff (algebraMap K U.L) U.aK U.bK x y).mpr hns
          rwa [haL_eq, hbL_eq] at h
        rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ rfl]; exact ⟨rfl, rfl⟩
    rw [(hXY _).1, (hXY _).2]; rfl
  exact ⟨evA, hevA_alg, hevA_compat, hevA_fAH⟩

private lemma exists_evalR_good (U : RMPSetup a b R₀ S ξ η c) :
    ∃ evR : { x // x ∈ U.Pts_good } → (U.R →ₐ[K] K),
      Function.Injective evR ∧
      (∀ q, evR q (AdjoinRoot.root U.polyR) = q.1.2) ∧
      (∀ q (z : U.AH), ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1) (U.embA z)).orderTop ∧
        (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1) (U.embA z)).coeff 0 =
          algebraMap K U.L (evR q (AdjoinRoot.of U.polyR z))) := by
  have hex : ∀ Qt : { x // x ∈ U.Pts_good },
      ∃ evR : U.R →ₐ[K] K, (∀ u : U.E0K, evR (AdjoinRoot.of U.polyR (algebraMap U.E0K U.AH u)) =
          u.fst.eval (affPointX Qt.1.1) + affPointY Qt.1.1 * u.snd.eval (affPointX Qt.1.1)) ∧
        evR (AdjoinRoot.root U.polyR) = Qt.1.2 ∧
        (∀ z : U.AH, ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK Qt.1.1) (U.embA z)).orderTop ∧
          (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK Qt.1.1) (U.embA z)).coeff 0 =
            algebraMap K U.L (evR (AdjoinRoot.of U.polyR z))) := by
    intro ⟨⟨Q, t'⟩, hQt⟩; have h1 := Finset.mem_filter.mp hQt; have h2 := (Finset.mem_filter.mp h1.1).2
    obtain ⟨evA, hevA_alg, hevA_compat, hevA_fAH⟩ := U.evalA_spec Q h1.2.1 h2.1 h1.2.2
    have hroot : Polynomial.eval₂ evA.toRingHom t' U.polyR = 0 := by
      change Polynomial.eval₂ evA.toRingHom t' (X ^ p - X - C U.fAH) = 0
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hevA_fAH]
      linear_combination h2.2
    let evR_ring : U.R →+* K := AdjoinRoot.lift evA.toRingHom t' hroot
    let evR : U.R →ₐ[K] K :=
      { toRingHom := evR_ring
        commutes' := fun r => by
          rw [IsScalarTower.algebraMap_apply K U.AH U.R]
          change AdjoinRoot.lift evA.toRingHom t' hroot (AdjoinRoot.of U.polyR (algebraMap K U.AH r)) = r
          rw [AdjoinRoot.lift_of, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]; rfl }
    refine ⟨evR, fun u => by change evR_ring _ = _; rw [AdjoinRoot.lift_of]; exact hevA_alg u,
      AdjoinRoot.lift_root hroot, fun z => by
        have hc := hevA_compat z; change _ ∧ _ = algebraMap K U.L (evR_ring (AdjoinRoot.of U.polyR z))
        rwa [AdjoinRoot.lift_of]⟩
  choose evR hevR_E0 hevR_root hevR_compat using hex
  have hevR_inj : Function.Injective evR := by
    intro q₁ q₂ heq; have hx := congrArg (fun f : U.R →ₐ[K] K => f (AdjoinRoot.of U.polyR (algebraMap U.E0K U.AH ⟨X, 0⟩))) heq
    have hy := congrArg (fun f : U.R →ₐ[K] K => f (AdjoinRoot.of U.polyR (algebraMap U.E0K U.AH ⟨0, 1⟩))) heq
    have ht := congrArg (fun f : U.R →ₐ[K] K => f (AdjoinRoot.root U.polyR)) heq
    rw [hevR_E0 q₁, hevR_E0 q₂] at hx hy; rw [hevR_root q₁, hevR_root q₂] at ht
    simp only [Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one, mul_zero, add_zero, zero_add, mul_one] at hx hy
    have hQeq : q₁.1.1 = q₂.1.1 := by
      cases h1 : q₁.1.1 with
      | zero => exact absurd h1 (Finset.mem_filter.mp q₁.2).2.1
      | some x₁ y₁ hns₁ =>
        cases h2 : q₂.1.1 with
        | zero => exact absurd h2 (Finset.mem_filter.mp q₂.2).2.1
        | some x₂ y₂ hns₂ =>
          rw [h1, h2] at hx hy; change x₁ = x₂ at hx; change y₁ = y₂ at hy; subst hx; subst hy; rfl
    exact Subtype.ext (Prod.ext hQeq ht)
  exact ⟨evR, hevR_inj, hevR_root, hevR_compat⟩

-- Part 5: Non-pole Artin–Schreier lift & Galois-Norm Bézout Zero Count (`≤ N * M`)!

private lemma nonpole_lift (U : RMPSetup a b R₀ S ξ η c)
    {M : ℕ} {W : U.R} (hWM : W ∈ U.LC_DInf M)
    (P : (shortWeierstrass U.aL U.bL).toAffine.Point) (hP : P ∉ U.SInf)
    (t₀ : U.L) (ht₀ : t₀ ^ p - t₀ = (ιField U.h2L P U.αL).coeff 0) :
    let WL := U.emb W; have _ := U.hcharL; have _ : CharP U.FEL p := charP_of_injective_algebraMap (algebraMap U.L U.FEL).injective p
    ∃ ev : U.RL →+* LaurentSeries U.L, (∀ u : U.FEL, ev (AdjoinRoot.of (asPoly p U.αL) u) = ιField U.h2L P u) ∧
      (∀ j : ZMod p, ((0 : ℤ) : WithTop ℤ) ≤ (ev (asAut (p := p) U.αL j WL)).orderTop) ∧
      (∀ j : ZMod p, (ev (asAut (p := p) U.αL j WL)).coeff 0 =
        ∑ r : Fin p, (ιField U.h2L P (asCoeff (p := p) U.αL WL r)).coeff 0 * (t₀ + (j.val : U.L)) ^ r.1) := by
  intro WL _ _; obtain ⟨Γ, hΓ_eq, hΓ_c0⟩ := exists_ofPowerSeries_of_orderTop_ge_zero (U.hf_reg P hP).1
  obtain ⟨Tps, hTps_c0, hTps_eq⟩ := exists_powerSeries_artinSchreier_root Γ t₀ (ht₀.trans hΓ_c0.symm)
  let Tl : LaurentSeries U.L := HahnSeries.ofPowerSeries ℤ U.L Tps
  have hTl_eq : Tl ^ p - Tl = ιField U.h2L P U.αL := by dsimp only [Tl]; rw [← map_pow, ← map_sub, hTps_eq, hΓ_eq]
  have hTl_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ Tl.orderTop := orderTop_ge_of_coeff_zero_lt fun m hm => ofPowerSeries_coeff_neg Tps hm
  have hTl_c0 : Tl.coeff 0 = t₀ := by
    change (HahnSeries.ofPowerSeries ℤ U.L Tps).coeff ((0 : ℕ) : ℤ) = t₀
    rw [ofPowerSeries_coeff_nat, PowerSeries.coeff_zero_eq_constantCoeff, hTps_c0]
  let ev : U.RL →+* LaurentSeries U.L := AdjoinRoot.lift (ιField U.h2L P).toRingHom Tl (by
    change Polynomial.eval₂ (ιField U.h2L P).toRingHom Tl (X ^ p - X - C U.αL) = 0
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination hTl_eq)
  have hcoeff_ge0 : ∀ r : Fin p, ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L P (asCoeff (p := p) U.αL WL r)).orderTop := fun r => by
    have hr := U.LC_Lspan_val M WL (Submodule.subset_span ⟨W, hWM, rfl⟩) r
    by_cases hmr : U.mMax * r.1 ≤ M
    · rw [ite_eq_left hmr] at hr; exact (U.LE_Lspan_val ((M - U.mMax * r.1) / p) _ hr).2 P hP
    · rw [ite_eq_right hmr, Submodule.mem_bot] at hr; rw [hr, map_zero, HahnSeries.orderTop_zero]; exact le_top
  have hev_expand : ∀ j : ZMod p, ev (asAut (p := p) U.αL j WL) =
      ∑ r : Fin p, ιField U.h2L P (asCoeff (p := p) U.αL WL r) * (Tl + HahnSeries.C (j.val : U.L)) ^ r.1 := fun j => by
    conv_lhs => rw [← asCoeff_sum (p := p) U.αL WL]
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, asAut_of, asAut_root, map_mul, map_pow, map_add, map_natCast, AdjoinRoot.lift_of, AdjoinRoot.lift_root, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← map_natCast (HahnSeries.C (Γ := ℤ)) j.val]
  have hTj_ge0_c0 : ∀ (j : ZMod p) (k : ℕ), ((0 : ℤ) : WithTop ℤ) ≤ ((Tl + HahnSeries.C (j.val : U.L)) ^ k).orderTop ∧
      ((Tl + HahnSeries.C (j.val : U.L)) ^ k).coeff 0 = (t₀ + (j.val : U.L)) ^ k := fun j k => by
    have hbase_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (Tl + HahnSeries.C (j.val : U.L)).orderTop := orderTop_add_ge hTl_ge0 (orderTop_C_ge_zero _)
    have hbase_c0 : (Tl + HahnSeries.C (j.val : U.L)).coeff 0 = t₀ + (j.val : U.L) := by
      rw [HahnSeries.coeff_add, hTl_c0, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
    induction k with
    | zero => exact ⟨by simp [HahnSeries.orderTop_one], by rw [pow_zero, pow_zero, HahnSeries.coeff_one, ite_eq_left rfl]⟩
    | succ k ih =>
      rw [pow_succ, pow_succ]; exact ⟨by simpa only [zero_add] using orderTop_mul_ge ih.1 hbase_ge0, by rw [laurent_coeff_zero_mul ih.1 hbase_ge0, ih.2, hbase_c0]⟩
  refine ⟨ev, fun u => AdjoinRoot.lift_of _, fun j => ?_, fun j => ?_⟩
  · rw [hev_expand j]
    have hsum_ge : ∀ s : Finset (Fin p), ((0 : ℤ) : WithTop ℤ) ≤
        (∑ r ∈ s, ιField U.h2L P (asCoeff (p := p) U.αL WL r) * (Tl + HahnSeries.C (j.val : U.L)) ^ r.1).orderTop := fun s => by
      induction s using Finset.induction with
      | empty => simp [HahnSeries.orderTop_zero]
      | insert a t' hat ih =>
        rw [Finset.sum_insert hat]; exact orderTop_add_ge (by simpa only [zero_add] using orderTop_mul_ge (hcoeff_ge0 a) (hTj_ge0_c0 j a.1).1) ih
    exact hsum_ge Finset.univ
  · rw [hev_expand j]
    have hsum_c0 : ∀ s : Finset (Fin p),
        (∑ r ∈ s, ιField U.h2L P (asCoeff (p := p) U.αL WL r) * (Tl + HahnSeries.C (j.val : U.L)) ^ r.1).coeff 0 =
        ∑ r ∈ s, (ιField U.h2L P (asCoeff (p := p) U.αL WL r)).coeff 0 * (t₀ + (j.val : U.L)) ^ r.1 := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a t' hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, HahnSeries.coeff_add, laurent_coeff_zero_mul (hcoeff_ge0 a) (hTj_ge0_c0 j a.1).1, (hTj_ge0_c0 j a.1).2, ih]
    exact hsum_c0 Finset.univ

private lemma asNorm_pole_val_ge_s2 {L F : Type*} [Field L] [Field F] [Algebra L F] [CharP F p]
    (ι : F →ₐ[L] LaurentSeries L) {m : ℕ} (hm_pos : 0 < m) (hm_ndvd : ¬ p ∣ m)
    {α : F} (hα : (ι α).orderTop = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    {WL : ASRing p α} (hWL0 : WL ≠ 0) {N : F}
    (hN_eq : AdjoinRoot.of (asPoly p α) N = ∏ j : ZMod p, asAut (p := p) α j WL) :
    N ≠ 0 ∧
    (∀ M : ℕ, ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ (asMultiPoleVal (p := p) ι hm_pos hm_ndvd hα).val WL →
      ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ (ι N).orderTop) := by
  let V := asMultiPoleVal (p := p) ι hm_pos hm_ndvd hα
  have hprod_val : ∀ s : Finset (ZMod p), V.val (∏ j ∈ s, asAut (p := p) α j WL) = ∑ j ∈ s, V.val (asAut (p := p) α j WL) := fun s => by
    induction s using Finset.induction with
    | empty => simp [V.val_one]
    | insert a t' hat ih => rw [Finset.prod_insert hat, Finset.sum_insert hat, V.val_mul, ih]
  have hN_val : V.val (AdjoinRoot.of (asPoly p α) N) = ∑ _j : ZMod p, V.val WL := by
    rw [hN_eq, hprod_val]; refine Finset.sum_congr rfl fun j _ => asVal_asAut ι hm_pos hm_ndvd hα j WL
  have hWL_fin : V.val WL ≠ ⊤ := fun h => hWL0 ((V.val_eq_top_iff WL).mp h)
  cases hval : V.val WL with
  | top => exact absurd hval hWL_fin
  | coe dw =>
    have hsum_dw : ∑ _j : ZMod p, ((dw : ℤ) : WithTop ℤ) = (((p : ℤ) * dw : ℤ) : WithTop ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← WithTop.coe_nsmul, nsmul_eq_mul]
    rw [hval, hsum_dw] at hN_val; have hN0 : N ≠ 0 := by intro h0; rw [h0, map_zero, V.val_zero] at hN_val; exact WithTop.top_ne_coe hN_val
    refine ⟨hN0, fun M hW_ge => ?_⟩
    have hdw : -(M : ℤ) ≤ dw := WithTop.coe_le_coe.mp hW_ge
    have hN_lhs : V.val (AdjoinRoot.of (asPoly p α) N) = asTermVal (p := p) ι m N ⟨0, hp.out.pos⟩ := by
      have h := asVal_of_mul_root_pow (p := p) ι m α N ⟨0, hp.out.pos⟩; rwa [pow_zero, mul_one] at h
    rw [hN_lhs] at hN_val; have hN_ne : ι N ≠ 0 := fun h => hN0 (ι.injective (h.trans (map_zero _).symm))
    have hN_ord := laurent_orderTop_eq_order hN_ne; rw [hN_ord]; unfold asTermVal at hN_val; rw [hN_ord] at hN_val; dsimp only at hN_val
    have heq_z : (p : ℤ) * (ι N).order - (m : ℤ) * (0 : ℤ) = (p : ℤ) * dw := WithTop.coe_injective hN_val; have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    exact WithTop.coe_le_coe.mpr (by nlinarith)

private lemma galois_norm_poles_and_reg (U : RMPSetup a b R₀ S ξ η c)
    {P₁ : (shortWeierstrass U.aL U.bL).toAffine.Point} (hP₁ : P₁ ∈ U.SInf)
    {M : ℕ} {W : U.R} (hWM : W ∈ U.LC_DInf M) (hW0 : W ≠ 0) :
    have _ := U.hcharL; have _ : CharP U.FEL p := charP_of_injective_algebraMap (algebraMap U.L U.FEL).injective p
    ∃ N : U.FEL,
      AdjoinRoot.of (asPoly p U.αL) N = ∏ j : ZMod p, asAut (p := p) U.αL j (U.emb W) ∧
      N ≠ 0 ∧
      (∀ P ∈ U.SInf, ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ (ιField U.h2L P N).orderTop) ∧
      (∀ P ∉ U.SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L P N).orderTop) := by
  have _ := U.hcharL; have _ : CharP U.FEL p := charP_of_injective_algebraMap (algebraMap U.L U.FEL).injective p; let WL := U.emb W
  have hWL0 : WL ≠ 0 := fun h0 => hW0 (U.emb_injective (h0.trans (map_zero U.emb).symm))
  obtain ⟨N, hN_eq⟩ := exists_asNorm (p := p) U.αL WL; obtain ⟨d₁, hd₁_pos, hd₁_ndvd, _, hord₁⟩ := U.hf_pole P₁ hP₁
  have hN0 : N ≠ 0 := (asNorm_pole_val_ge_s2 (ιField U.h2L P₁) hd₁_pos hd₁_ndvd hord₁ hWL0 hN_eq).1
  have hN_poles : ∀ P ∈ U.SInf, ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ (ιField U.h2L P N).orderTop := by
    intro P hP; obtain ⟨dP, hdP_pos, hdP_ndvd, hdP_le, hordP⟩ := U.hf_pole P hP; exact (asNorm_pole_val_ge_s2 (ιField U.h2L P) hdP_pos hdP_ndvd hordP hWL0 hN_eq).2 M
      (U.LC_window hP hdP_pos hdP_ndvd hdP_le hordP M WL (Submodule.subset_span ⟨W, hWM, rfl⟩) hWL0).1
  have hN_reg : ∀ P ∉ U.SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L P N).orderTop := by
    intro P hP
    have hdeg : (X ^ p - X - C ((ιField U.h2L P U.αL).coeff 0) : (U.L)[X]).degree ≠ 0 := by
      have hd := asPoly_natDegree (p := p) ((ιField U.h2L P U.αL).coeff 0)
      have hne : asPoly p ((ιField U.h2L P U.αL).coeff 0) ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; exact hp.out.ne_zero hd.symm
      change (asPoly p _).degree ≠ 0; rw [Polynomial.degree_eq_natDegree hne, hd]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root (X ^ p - X - C ((ιField U.h2L P U.αL).coeff 0)) hdeg
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ht₀
    obtain ⟨ev, hev_of, hev_ge0, _⟩ := U.nonpole_lift hWM P hP t₀ ht₀
    have hprod_eq : ιField U.h2L P N = ∏ j : ZMod p, ev (asAut (p := p) U.αL j WL) := by rw [← hev_of N, hN_eq, map_prod]
    rw [hprod_eq]
    have hprod_ge : ∀ s : Finset (ZMod p), ((0 : ℤ) : WithTop ℤ) ≤ (∏ j ∈ s, ev (asAut (p := p) U.αL j WL)).orderTop := fun s => by
      induction s using Finset.induction with
      | empty => simp [HahnSeries.orderTop_one]
      | insert a t' hat ih => rw [Finset.prod_insert hat]; simpa only [zero_add] using orderTop_mul_ge (hev_ge0 a) ih
    exact hprod_ge Finset.univ
  exact ⟨N, hN_eq, hN0, hN_poles, hN_reg⟩

private lemma galois_norm_fiber_le (U : RMPSetup a b R₀ S ξ η c)
    [CharP U.FEL p]
    (evR : { x // x ∈ U.Pts_good } → (U.R →ₐ[K] K))
    (hevR_root : ∀ q, evR q (AdjoinRoot.root U.polyR) = q.1.2)
    (hevR_compat : ∀ q (z : U.AH), ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1) (U.embA z)).orderTop ∧
      (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1) (U.embA z)).coeff 0 = algebraMap K U.L (evR q (AdjoinRoot.of U.polyR z)))
    {M : ℕ} {W : U.R} (hWM : W ∈ U.LC_DInf M)
    (N : U.FEL) (hN0 : N ≠ 0)
    (hN_eq : AdjoinRoot.of (asPoly p U.αL) N = ∏ j : ZMod p, asAut (p := p) U.αL j (U.emb W))
    (hN_reg : ∀ P ∉ U.SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L P N).orderTop)
    (QL : AffPt U.aL U.bL) (hQL_not : QL.1 ∉ U.SInf) :
    (((U.Pts_good.attach.filter fun q => evR q W = 0).filter fun q => shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1 = QL.1).card : ℤ) ≤
      (ιField U.h2L QL.1 N).order := by
  have _ := U.hcharL
  have hKL_zmod : ∀ r : ZMod p, algebraMap K U.L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) U.L r := fun r => (IsScalarTower.algebraMap_apply (ZMod p) K U.L r).symm
  let WL := U.emb W; set Z_good : Finset { x // x ∈ U.Pts_good } := U.Pts_good.attach.filter fun q => evR q W = 0
  set F_Q := Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1 = QL.1
  by_cases hF_empty : F_Q.card = 0
  · rw [hF_empty, Nat.cast_zero]; have hN_ne : ιField U.h2L QL.1 N ≠ 0 := fun h => hN0 ((ιField U.h2L QL.1).injective (h.trans (map_zero _).symm))
    have hge := hN_reg QL.1 hQL_not; rw [laurent_orderTop_eq_order hN_ne] at hge; exact WithTop.coe_le_coe.mp hge
  · obtain ⟨q₁, hq₁_F⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hF_empty)
    have hq₁_Q : shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q₁.1.1 = QL.1 := (Finset.mem_filter.mp hq₁_F).2
    have hq₁_t : (algebraMap K U.L q₁.1.2) ^ p - algebraMap K U.L q₁.1.2 = (ιField U.h2L QL.1 U.αL).coeff 0 := by
      have hcompat := (hevR_compat q₁ U.fAH).2; rw [hq₁_Q, U.embA_fAH] at hcompat; rw [hcompat, ← map_pow, ← map_sub]; congr 1
      have hev_p := congrArg (evR q₁) U.rootR_pow_p; rw [map_pow, map_add, hevR_root q₁] at hev_p; linear_combination hev_p
    obtain ⟨ev, hev_of, hev_ge0, hev_c0⟩ := U.nonpole_lift hWM QL.1 hQL_not (algebraMap K U.L q₁.1.2) hq₁_t
    have hex_j : ∀ q : { x // x ∈ F_Q }, ∃ j : ZMod p, algebraMap (ZMod p) K j = q.1.1.2 - q₁.1.2 := fun ⟨q, hq⟩ => by
      have hq_Q : q.1.1 = q₁.1.1 := shortWeierstrassPointMap_injective _ _ _ ((Finset.mem_filter.mp hq).2.trans hq₁_Q.symm)
      have hq_eq : q.1.2 ^ p - q.1.2 = q₁.1.2 ^ p - q₁.1.2 := by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2.2; have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp q₁.2).1).2.2
        rw [hq_Q] at h1; exact h1.trans h2.symm
      exact (frob_fix_iff_mem_zmod (q.1.2 - q₁.1.2)).mp (by rw [sub_pow_char]; linear_combination hq_eq)
    choose jOf hjOf using hex_j
    have hjOf_inj : Function.Injective jOf := fun u v huv => by
      have hQeq : u.1.1.1 = v.1.1.1 := shortWeierstrassPointMap_injective _ _ _ ((Finset.mem_filter.mp u.2).2.trans (Finset.mem_filter.mp v.2).2.symm)
      have hteq : u.1.1.2 = v.1.1.2 := by have h1 := hjOf u; have h2 := hjOf v; rw [huv] at h1; linear_combination h1.symm.trans h2
      exact Subtype.ext (Subtype.ext (Prod.ext hQeq hteq))
    let J : Finset (ZMod p) := F_Q.attach.image jOf; have hJ_card : J.card = F_Q.card := by rw [Finset.card_image_of_injective _ hjOf_inj, Finset.card_attach]
    have hJ_ge1 : ∀ j ∈ J, ((1 : ℤ) : WithTop ℤ) ≤ (ev (asAut (p := p) U.αL j WL)).orderTop := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨⟨q, hq⟩, _, rfl⟩
      have hc0_zero : (ev (asAut (p := p) U.αL (jOf ⟨q, hq⟩) WL)).coeff 0 = 0 := by
        rw [hev_c0]; have hq_Q := (Finset.mem_filter.mp hq).2
        have ht_eq : algebraMap K U.L q₁.1.2 + ((jOf ⟨q, hq⟩).val : U.L) = algebraMap K U.L q.1.2 := by
          have hjL : ((jOf ⟨q, hq⟩).val : U.L) = algebraMap K U.L (algebraMap (ZMod p) K (jOf ⟨q, hq⟩)) := by
            rw [hKL_zmod, ← map_natCast (algebraMap (ZMod p) U.L), ZMod.natCast_zmod_val]
          rw [hjL, hjOf ⟨q, hq⟩, map_sub]; ring
        have hW_eval : algebraMap K U.L (evR q W) =
            ∑ r : Fin p, (ιField U.h2L QL.1 (asCoeff (p := p) U.αL WL r)).coeff 0 * (algebraMap K U.L q.1.2) ^ r.1 := by
          conv_lhs => rw [← U.coeffR_sum W]
          rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, map_pow, map_mul, map_pow, hevR_root q, U.emb_coeff W r]; have hc := (hevR_compat q (U.coeffR W r)).2; rw [hq_Q] at hc; rw [hc]
        rw [ht_eq, ← hW_eval, (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2, map_zero]
      refine orderTop_ge_of_coeff_zero_lt fun m hm => ?_
      by_cases hm0 : m = 0
      · subst hm0; exact hc0_zero
      · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (hev_ge0 _))
    have hprod_eq : ιField U.h2L QL.1 N = ∏ j : ZMod p, ev (asAut (p := p) U.αL j WL) := by rw [← hev_of N, hN_eq, map_prod]
    have hN_ne : ιField U.h2L QL.1 N ≠ 0 := fun h => hN0 ((ιField U.h2L QL.1).injective (h.trans (map_zero _).symm))
    let fOrd : ZMod p → WithTop ℤ := fun j => (ev (asAut (p := p) U.αL j WL)).orderTop
    have hprod_ord : ∀ s : Finset (ZMod p), (∏ j ∈ s, ev (asAut (p := p) U.αL j WL)).orderTop = ∑ j ∈ s, fOrd j := fun s => by
      induction s using Finset.induction with
      | empty => simp [HahnSeries.orderTop_one]
      | insert a t' hat ih => rw [Finset.prod_insert hat, Finset.sum_insert hat, HahnSeries.orderTop_mul, ih]
    have hsum_ge : ((J.card : ℤ) : WithTop ℤ) ≤ ∑ j : ZMod p, fOrd j := by
      rw [← Finset.sum_sdiff (Finset.subset_univ J)]
      have hJ_sum : ∀ s : Finset (ZMod p), (∀ j ∈ s, ((1 : ℤ) : WithTop ℤ) ≤ fOrd j) → ((s.card : ℤ) : WithTop ℤ) ≤ ∑ j ∈ s, fOrd j := fun s hs => by
        induction s using Finset.induction with
        | empty => simp
        | insert a t' hat ih =>
          rw [Finset.card_insert_of_notMem hat, Finset.sum_insert hat, Nat.cast_succ, add_comm, WithTop.coe_add]
          exact add_le_add (hs a (Finset.mem_insert_self a t')) (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
      have hrest_sum : ∀ s : Finset (ZMod p), ((0 : ℤ) : WithTop ℤ) ≤ ∑ j ∈ s, fOrd j := fun s => by
        induction s using Finset.induction with
        | empty => simp
        | insert a t' hat ih =>
          rw [Finset.sum_insert hat]; have hadd := add_le_add (hev_ge0 a) ih; rwa [← WithTop.coe_add, zero_add] at hadd
      have hadd := add_le_add (hrest_sum (Finset.univ \ J)) (hJ_sum J hJ_ge1); rwa [← WithTop.coe_add, zero_add] at hadd
    rw [← hprod_ord, ← hprod_eq, laurent_orderTop_eq_order hN_ne, hJ_card] at hsum_ge; exact WithTop.coe_le_coe.mp hsum_ge

private lemma galois_norm_bezout (U : RMPSetup a b R₀ S ξ η c)
    {P₁ : (shortWeierstrass U.aL U.bL).toAffine.Point} (hP₁ : P₁ ∈ U.SInf)
    (evR : { x // x ∈ U.Pts_good } → (U.R →ₐ[K] K))
    (hevR_root : ∀ q, evR q (AdjoinRoot.root U.polyR) = q.1.2)
    (hevR_compat : ∀ q (z : U.AH), ((0 : ℤ) : WithTop ℤ) ≤ (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1) (U.embA z)).orderTop ∧
      (ιField U.h2L (shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1) (U.embA z)).coeff 0 = algebraMap K U.L (evR q (AdjoinRoot.of U.polyR z)))
    {M : ℕ} {W : U.R} (hWM : W ∈ U.LC_DInf M) (hW0 : W ≠ 0) :
    ((U.Pts_good.attach.image evR).filter fun P => P W = 0).card ≤ U.N * M := by
  have _ := U.hcharL; have _ : CharP U.FEL p := charP_of_injective_algebraMap (algebraMap U.L U.FEL).injective p
  obtain ⟨N, hN_eq, hN0, hN_poles, hN_reg⟩ := U.galois_norm_poles_and_reg hP₁ hWM hW0
  let Z_good : Finset { x // x ∈ U.Pts_good } := U.Pts_good.attach.filter fun q => evR q W = 0
  have hcard_Z : ((U.Pts_good.attach.image evR).filter fun P => P W = 0).card ≤ Z_good.card := by
    refine (Finset.card_le_card (t := Z_good.image evR) ?_).trans Finset.card_image_le; intro P hP
    rcases Finset.mem_filter.mp hP with ⟨hPS, hPW⟩
    rcases Finset.mem_image.mp hPS with ⟨q, _, rfl⟩
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hPW⟩, rfl⟩
  let Qs : Finset (AffPt U.aL U.bL) :=
    (Z_good.image fun q => q.1.1).attach.image fun Q =>
      ⟨shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK Q.1, by
        rcases Finset.mem_image.mp Q.2 with ⟨q, _, hEq⟩
        have hQ0 : Q.1 ≠ 0 := hEq ▸ (Finset.mem_filter.mp q.2).2.1
        exact fun h0 => hQ0 (shortWeierstrassPointMap_injective _ _ _ (h0.trans (map_zero _).symm))⟩
  have hQs_disj : ∀ QL ∈ Qs, QL.1 ∉ U.SInf := by
    intro QL hQL
    rcases Finset.mem_image.mp hQL with ⟨⟨Q, hQ_img⟩, _, hQL_eq⟩
    rcases Finset.mem_image.mp hQ_img with ⟨q, _, hQeq⟩
    have hLR := hQeq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2.1; rw [← congrArg Subtype.val hQL_eq]; exact U.notMem_SInf_of_lang_ne_zero hLR
  have hZ_sum : (Z_good.card : ℤ) =
      ∑ QL ∈ Qs, ((Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1 = QL.1).card : ℤ) := by
    have hbiU : Z_good = Qs.biUnion (fun QL =>
        Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1 = QL.1) := by
      ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]; constructor
      · intro hq; have hQ0 : q.1.1 ≠ 0 := (Finset.mem_filter.mp q.2).2.1
        have hQL_ne0 : shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1 ≠ 0 := fun h0 => hQ0 (shortWeierstrassPointMap_injective _ _ _ (h0.trans (map_zero _).symm))
        exact ⟨⟨_, hQL_ne0⟩, Finset.mem_image.mpr ⟨⟨q.1.1, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩, hq, rfl⟩
      · rintro ⟨_, _, hq, _⟩; exact hq
    have hdisj : (Qs : Set (AffPt U.aL U.bL)).PairwiseDisjoint
        (fun QL => Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1 = QL.1) := by
      intro QL₁ _ QL₂ _ hne
      exact Finset.disjoint_left.mpr fun q h1 h2 => hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hcard_eq : Z_good.card = ∑ QL ∈ Qs, (Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1 = QL.1).card := by
      conv_lhs => rw [hbiU]; exact Finset.card_biUnion hdisj
    exact_mod_cast hcard_eq
  have hZ_le_z : (Z_good.card : ℤ) ≤ (U.N * M : ℤ) := by
    calc (Z_good.card : ℤ)
        = ∑ QL ∈ Qs, ((Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K U.L) U.aK U.bK q.1.1 = QL.1).card : ℤ) := hZ_sum
      _ ≤ ∑ QL ∈ Qs, (ιField U.h2L QL.1 N).order := Finset.sum_le_sum fun QL hQL =>
          U.galois_norm_fiber_le evR hevR_root hevR_compat hWM N hN0 hN_eq hN_reg QL (hQs_disj QL hQL)
      _ ≤ (U.SInf.card : ℤ) * (M : ℤ) := (product_formula_le_zero U.h2L U.hΔL hN0 U.SInf (M : ℤ) hN_poles hN_reg).2 Qs hQs_disj
      _ = (U.N * M : ℤ) := by rw [U.hSInf_card]
  exact hcard_Z.trans (by exact_mod_cast hZ_le_z)

omit hp in
private lemma rPole_dim_arith {N mMax g Q : ℕ}
    (hN_pos : 1 ≤ N) (hg1 : 1 ≤ g)
    (hQ : 2 * N * (mMax * (p - 1) + p + 2 * g + 4) + 2 * (g + N) ^ 2 + 2 * N + 4 ≤ Q) :
    let m₁ : ℕ := (Q - 1) / N; let m₂ : ℕ := (Q + 2 * g) / N + 1
    mMax * (p - 1) + p ≤ m₁ ∧
    mMax * (p - 1) + p ≤ m₂ ∧
    mMax * (p - 1) + p ≤ Q * m₁ + m₂ ∧
    N * (Q * m₁ + m₂) + 1 - g < (N * m₁ + 1 - g) * (N * m₂ + 1 - g) ∧
    ((((N - 1) * m₁ : ℕ) : ℤ)) - (-(m₁ : ℤ)) < (Q : ℤ) ∧
    N * (m₁ + Q * m₂) ≤ Q ^ 2 + (2 * g + N + 1) * Q := by
  intro m₁ m₂
  have hm1_ge : mMax * (p - 1) + p ≤ m₁ := by
    dsimp only [m₁]; rw [Nat.le_div_iff_mul_le hN_pos]
    have hmul : (mMax * (p - 1) + p) * N ≤ 2 * N * (mMax * (p - 1) + p + 2 * g + 4) := by
      have h1 : mMax * (p - 1) + p ≤ 2 * (mMax * (p - 1) + p + 2 * g + 4) := by omega
      calc (mMax * (p - 1) + p) * N = N * (mMax * (p - 1) + p) := mul_comm _ _
        _ ≤ N * (2 * (mMax * (p - 1) + p + 2 * g + 4)) := Nat.mul_le_mul_left N h1
        _ = 2 * N * (mMax * (p - 1) + p + 2 * g + 4) := by ring
    omega
  have hm2_ge : mMax * (p - 1) + p ≤ m₂ := le_trans hm1_ge (by
    dsimp only [m₁, m₂]; exact le_trans (Nat.div_le_div_right (by omega)) (Nat.le_succ _))
  have hm3_ge : mMax * (p - 1) + p ≤ Q * m₁ + m₂ := le_trans hm2_ge (Nat.le_add_left _ _); have hNm1_le : N * m₁ ≤ Q - 1 := Nat.mul_div_le (Q - 1) N
  have hNm1_ge : Q ≤ N * m₁ + N := by
    have hlt := Nat.lt_div_mul_add (a := Q - 1) hN_pos; have hlt' : Q - 1 < N * m₁ + N := by dsimp only [m₁]; rw [mul_comm]; exact hlt
    omega
  have hNm2_ge : Q + 2 * g < N * m₂ := by dsimp only [m₂]; rw [mul_add, mul_one, mul_comm N]; exact Nat.lt_div_mul_add hN_pos
  have hNm2_le : N * m₂ ≤ Q + 2 * g + N := by dsimp only [m₂]; rw [mul_add, mul_one]; have := Nat.mul_div_le (Q + 2 * g) N; omega
  have hdim_arith : N * (Q * m₁ + m₂) + 1 - g < (N * m₁ + 1 - g) * (N * m₂ + 1 - g) := by
    have hQ_ge_2g : 2 * N * (2 * g + 4) + 2 * (g + N) ^ 2 ≤ Q := by
      have : 2 * N * (2 * g + 4) ≤ 2 * N * (mMax * (p - 1) + p + 2 * g + 4) := Nat.mul_le_mul_left _ (by omega); omega
    have hNm1_gt_g : g + 1 ≤ N * m₁ := by nlinarith
    have hNm2_gt_g : g + 1 ≤ N * m₂ := by omega
    set A := N * m₁ + 1 - g; set B := N * m₂ + 1 - g; have hA_ge : Q ≤ A + g + N := by dsimp only [A]; omega
    have hB_ge : Q + g + 2 ≤ B := by dsimp only [B]; omega
    have hLHS_le : N * (Q * m₁ + m₂) + 1 - g ≤ Q * (A + g) + B := by
      have h1 : N * (Q * m₁ + m₂) = Q * (N * m₁) + N * m₂ := by ring
      have h2 : N * m₁ ≤ A + g := by dsimp only [A]; omega
      have h3 : N * m₂ + 1 - g = B := rfl; have : Q * (N * m₁) ≤ Q * (A + g) := Nat.mul_le_mul_left Q h2; omega
    have hA_gt : g + N < A := by nlinarith
    have hdiff : Q * (A + g) + B < A * B := by
      have h1 : A * (Q + g + 2) ≤ A * B := Nat.mul_le_mul_left A hB_ge; have h2 : B ≤ Q + g + N + 1 := by dsimp only [B]; omega
      have h3 : (g + N + 1) * (g + 2) ≤ A * (g + 2) := Nat.mul_le_mul_right (g + 2) (by omega)
      have h4 : g * Q + (Q + g + N + 1) < A * (g + 2) := by
        have hQ_sq : (g + N) ^ 2 ≤ Q := by nlinarith
        have hAg : g * (Q - (g + N)) ≤ g * A := Nat.mul_le_mul_left g (by omega); nlinarith
      nlinarith
    exact lt_of_le_of_lt hLHS_le hdiff
  have hwidth : ((((N - 1) * m₁ : ℕ) : ℤ)) - (-(m₁ : ℤ)) < (Q : ℤ) := by
    have h1 : (N - 1) * m₁ + m₁ = N * m₁ := by
      calc (N - 1) * m₁ + m₁ = (N - 1 + 1) * m₁ := by ring
        _ = N * m₁ := by rw [Nat.sub_add_cancel hN_pos]
    have h2 : N * m₁ < Q := by omega
    have h3 : ((N - 1) * m₁ : ℕ) + m₁ < Q := by omega
    have h4 : (((N - 1) * m₁ : ℕ) : ℤ) + (m₁ : ℤ) < (Q : ℤ) := by exact_mod_cast h3
    linarith
  have hDzero_le : N * (m₁ + Q * m₂) ≤ Q ^ 2 + (2 * g + N + 1) * Q := by
    calc N * (m₁ + Q * m₂) = N * m₁ + Q * (N * m₂) := by ring
      _ ≤ Q + Q * (Q + 2 * g + N) := add_le_add (by omega) (Nat.mul_le_mul_left Q hNm2_le)
      _ = Q ^ 2 + (2 * g + N + 1) * Q := by ring
  exact ⟨hm1_ge, hm2_ge, hm3_ge, hdim_arith, hwidth, hDzero_le⟩

private lemma Pts_card_le {k : ℕ} (U : RMPSetup a b R₀ S ξ η c)
    (hcard : Fintype.card K = (p ^ k) ^ 2)
    (hQ : 2 * U.N * (U.mMax * (p - 1) + p + 2 * U.g + 4) + 2 * (U.g + U.N) ^ 2 + 2 * U.N + 4 ≤ p ^ k) :
    U.Pts.card ≤ (p ^ k) ^ 2 + (2 * U.g + U.N + 2 * p + 1) * (p ^ k) := by
  have _ := U.hcharL; have hQ_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
  obtain ⟨P₁, hP₁⟩ := Finset.card_pos.mp (by rw [U.hSInf_card]; exact U.hN_pos); obtain ⟨d₁, hd₁_pos, hd₁_ndvd, hd₁_le, hord₁⟩ := U.hf_pole P₁ hP₁
  obtain ⟨evR, hevR_inj, hevR_root, hevR_compat⟩ := U.exists_evalR_good
  have hS_good_card : (U.Pts_good.attach.image evR).card = U.Pts_good.card := by rw [Finset.card_image_of_injective _ hevR_inj, Finset.card_attach]
  have hg1 : 1 ≤ U.g := by dsimp only [RMPSetup.g]; omega
  obtain ⟨hm1_ge, hm2_ge, hm3_ge, hdim_arith, hwidth, hDzero_le⟩ :=
    rPole_dim_arith (p := p) (N := U.N) (mMax := U.mMax) (g := U.g) (Q := p ^ k) U.hN_pos hg1 hQ
  set m₁ : ℕ := (p ^ k - 1) / U.N; set m₂ : ℕ := (p ^ k + 2 * U.g) / U.N + 1; have hfin1 := U.LC_finite_and_finrank hm1_ge
  have hfin2 := U.LC_finite_and_finrank hm2_ge; have hfin3 := U.LC_finite_and_finrank hm3_ge; have _ : Module.Finite K (U.LC_DInf m₁) := hfin1.1
  have _ : Module.Finite K (U.LC_DInf m₂) := hfin2.1; have _ : Module.Finite K (U.LC_DInf (p ^ k * m₁ + m₂)) := hfin3.1
  have hdim_lt : Module.finrank K (U.LC_DInf (p ^ k * m₁ + m₂)) < Module.finrank K (U.LC_DInf m₁) * Module.finrank K (U.LC_DInf m₂) := by
    rw [hfin1.2, hfin2.2, hfin3.2]; exact hdim_arith
  have hQ2 : 2 ≤ p ^ k := le_trans (by decide : 2 ≤ 4) (le_trans (Nat.le_add_left 4 _) hQ)
  have hperfL : ∀ c₀ : U.L, ∃ r : U.L, r ^ (p ^ k) = c₀ := fun c₀ => by
    have hdeg : (Polynomial.X ^ (p ^ k) - Polynomial.C c₀ : Polynomial U.L).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < p ^ k)]; exact ne_of_gt (Nat.cast_pos.mpr (by omega))
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg; exact ⟨r, sub_eq_zero.mp (by simpa using hr)⟩
  have hB := multiPole_bombieri_point_bound (p := p) (k := k) (K := K) (L := U.L) (R := U.R) (R_L := U.RL) hcard hperfL U.emb U.emb_injective
    (asMultiPoleVal (p := p) (ιField U.h2L P₁) hd₁_pos hd₁_ndvd hord₁)
    (U.LC_DInf m₁) (U.LC_DInf m₂) (U.LC_DInf (p ^ k * m₁ + m₂)) (U.LC_DInf (m₁ + p ^ k * m₂))
    (fun x hx y hy => U.LC_mul (U.LC_pow hx (p ^ k)) hy)
    (fun x hx y hy => U.LC_mul hx (U.LC_pow hy (p ^ k)))
    hdim_lt (-(m₁ : ℤ)) (((U.N - 1) * m₁ : ℕ) : ℤ) hwidth
    (fun u hu => U.LI_L m₁ _ u hu)
    (fun x hx hx0 => U.LC_window hP₁ hd₁_pos hd₁_ndvd hd₁_le hord₁ m₁ x hx hx0)
    (U.Pts_good.attach.image evR) (U.N * (m₁ + p ^ k * m₂))
    (fun W hW hW0 => by convert U.galois_norm_bezout hP₁ evR hevR_root hevR_compat hW hW0)
  have hgood_le : U.Pts_good.card ≤ U.N * (m₁ + p ^ k * m₂) := hS_good_card ▸ hB.2; have h2p_le : 2 * p ≤ 2 * p * p ^ k := Nat.le_mul_of_pos_right (2 * p) hQ_pos
  calc U.Pts.card ≤ U.Pts_good.card + 2 * p := U.Pts_bad_le
    _ ≤ ((p ^ k) ^ 2 + (2 * U.g + U.N + 1) * p ^ k) + 2 * p * p ^ k := add_le_add (hgood_le.trans hDzero_le) h2p_le
    _ = (p ^ k) ^ 2 + (2 * U.g + U.N + 2 * p + 1) * p ^ k := by ring

end Helpers

end RMPSetup

/-- **100% Unconditional `r`-Pole Multi-Pole Bombieri–Stepanov Affine Point Upper Bound**
for `t^p - t = ∑_{j : Fin t} (ξ_j x(L(Q) + R₀ + S_j) + η_j y(L(Q) + R₀ + S_j)) + c`! -/
theorem rPole_lang_artinSchreier_affine_le
    {p k t : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = (p ^ k) ^ 2)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point) (hS_inj : Function.Injective S)
    (ξ η : Fin t → ZMod p) (hact : ∀ j : Fin t, ξ j ≠ 0 ∨ η j ≠ 0) (c : K)
    (hQ : let N := t * Fintype.card (shortWeierstrass a b).toAffine.Point
          let mMax := if ∃ j : Fin t, η j ≠ 0 then 3 else 2
          let g := 1 + N * (mMax + 1) * ((p - 1) / 2)
          2 * N * (mMax * (p - 1) + p + 2 * g + 4) + 2 * (g + N) ^ 2 + 2 * N + 4 ≤ p ^ k) :
    let N : ℕ := t * Fintype.card (shortWeierstrass a b).toAffine.Point
    let mMax : ℕ := if ∃ j : Fin t, η j ≠ 0 then 3 else 2
    let g : ℕ := 1 + N * (mMax + 1) * ((p - 1) / 2); let Q : ℕ := p ^ k
    (Finset.univ.filter fun Qt : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point × K =>
      (∀ j : Fin t, langPtK K Qt.1 + R₀ + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j) ≠ 0) ∧
      Qt.2 ^ p - Qt.2 = multiPoleEvalK K S ξ η (langPtK K Qt.1 + R₀) + c).card ≤
      Q ^ 2 + (2 * g + N + 2 * p + 1) * Q := by
  intro N mMax g Q; have hcharL : CharP (AlgebraicClosure K) p := charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have h2K : (2 : K) ≠ 0 := by intro h0; have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)); omega
  have h2L : (2 : AlgebraicClosure K) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff (AlgebraicClosure K) p 2).mp (by simpa using h0)); omega
  have haL_eq : algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a) = algebraMap (ZMod p) (AlgebraicClosure K) a :=
    (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
  have hbL_eq : algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b) = algebraMap (ZMod p) (AlgebraicClosure K) b :=
    (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
  have hΔL : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
      (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).Δ ≠ 0 := by
    have hmapΔ : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a)) (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).Δ =
        algebraMap (ZMod p) (AlgebraicClosure K) (shortWeierstrass a b).Δ := by
      simp only [shortWeierstrass_Δ, haL_eq, hbL_eq, map_neg, map_add, map_mul, map_pow, map_ofNat]
    rw [hmapΔ]; exact (map_ne_zero_iff _ (algebraMap (ZMod p) (AlgebraicClosure K)).injective).mpr hΔ
  have hN_pos : 1 ≤ N := Nat.mul_pos ht (Fintype.card_pos_iff.mpr ⟨0⟩); have hmMax_pos : 0 < mMax := by dsimp only [mMax]; split_ifs <;> omega
  have hmMax_ndvd : ¬ p ∣ mMax := by dsimp only [mMax]; split_ifs <;> (intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega)
  obtain ⟨f_tot, SInf, QSigmaK, H, NP0, hSInf_card, hSInf_iff, hf_pole, hf_reg,
    hH_ne, hH_deg, hH_val, hNP0_FE, hNP0_deg, hNP0_van⟩ :=
    exists_rPole_H_and_NP0 hp5 hΔ R₀ ht S hS_inj ξ η hact c
  obtain ⟨U⟩ : Nonempty (RMPSetup a b R₀ S ξ η c) :=
    ⟨{ hp5, ht, hΔ, h2K, h2L, hcharL, hΔL, hN_pos, hmMax_pos, hmMax_ndvd,
       f_tot, SInf, QSigmaK, H, NP0, hSInf_card, hSInf_iff, hf_pole, hf_reg,
       hH_ne, hH_deg, hH_val, hNP0_FE, hNP0_deg, hNP0_van }⟩
  exact U.Pts_card_le hcard hQ

/-! ### 2C. Twist Double-Counting, Fence 2 Discharge, & 100% Unconditional `r`-Pole Sharp Weil Theorems -/

private lemma multiPoleLangCharSum_twist_double_count
    {p m t : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p) :
    let W0 := (shortWeierstrass a b).toAffine; let WK := (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine
    let SK : Fin t → WK.Point := fun j => shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)
    ∃ (R : W0.Point → WK.Point) (cOf : ZMod p → K),
      let N : W0.Point × ZMod p → ℕ := fun x =>
        (Finset.univ.filter fun Qt : WK.Point × K => (∀ j : Fin t, langPtK K Qt.1 + R x.1 + SK j ≠ 0) ∧
          Qt.2 ^ p - Qt.2 = multiPoleEvalK K S ξ η (langPtK K Qt.1 + R x.1) + cOf x.2).card
      (∑ x : W0.Point × ZMod p, (N x : ℝ)) = (Fintype.card (W0.Point × ZMod p) : ℝ) * ((Finset.univ.filter fun P : WK.Point => ∀ j : Fin t, P + SK j ≠ 0).card : ℝ) ∧
      multiPoleLangCharSum K m a b χ S ξ η = ((Fintype.card (W0.Point × ZMod p) : ℝ) : ℂ)⁻¹ *
          ∑ x : W0.Point × ZMod p, (N x : ℂ) * (χ x.1 * (ZMod.stdAddChar x.2 : ℂ)) := by
  intro W0 WK SK; obtain ⟨_, _, R, _, _, _, hsumL⟩ := lang_exact_sequence_all_smooth_all_m hp5 hm hΔ K hcard
  obtain ⟨⟨θ, hθ⟩, hfibAS⟩ := additive_hilbert90_all_m (p := p) (m := m) hm hcard; let cOf : ZMod p → K := fun j => -(algebraMap (ZMod p) K j * θ)
  let fK : WK.Point → K := fun P => multiPoleEvalK K S ξ η P
  let N : W0.Point × ZMod p → ℕ := fun x =>
    (Finset.univ.filter fun Qt : WK.Point × K => (∀ j : Fin t, langPtK K Qt.1 + R x.1 + SK j ≠ 0) ∧ Qt.2 ^ p - Qt.2 = fK (langPtK K Qt.1 + R x.1) + cOf x.2).card
  have hN_fib : ∀ (P₀ : W0.Point) (j : ZMod p), N (P₀, j) = ∑ Q ∈ Finset.univ.filter (fun Q : WK.Point => ∀ i : Fin t, langPtK K Q + R P₀ + SK i ≠ 0),
        if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 := fun P₀ j => by
    have hfilt : (Finset.univ.filter fun Qt : WK.Point × K => (∀ i : Fin t, langPtK K Qt.1 + R P₀ + SK i ≠ 0) ∧ Qt.2 ^ p - Qt.2 = fK (langPtK K Qt.1 + R P₀) + cOf j) =
        ((Finset.univ.filter fun Q : WK.Point => ∀ i : Fin t, langPtK K Q + R P₀ + SK i ≠ 0).sigma (fun Q => Finset.univ.filter fun t' : K =>
            t' ^ p - t' = fK (langPtK K Q + R P₀) + cOf j)).map
          ⟨fun q => (q.1, q.2), fun q₁ q₂ h => by cases q₁; cases q₂; cases h; rfl⟩ := by
      ext ⟨Q, t'⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      exact ⟨fun h => ⟨⟨Q, t'⟩, ⟨h.1, h.2⟩, rfl⟩, fun ⟨⟨Q', t''⟩, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
    change (Finset.univ.filter _).card = _; rw [hfilt, Finset.card_map, Finset.card_sigma]; refine Finset.sum_congr rfl fun Q _ => ?_
    rw [hfibAS (fK (langPtK K Q + R P₀) + cOf j)]
    have htr : fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀) + cOf j) = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) - j := by
      dsimp only [cOf]; rw [← sub_eq_add_neg, fieldFrobTrace_sub hm hcard, fieldFrobTrace_zmod_mul hm hcard, hθ, mul_one]
    have hiff : fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀) + cOf j) = 0 ↔
        j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) := by rw [htr, sub_eq_zero, eq_comm]
    by_cases h : j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀))
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  have hn_pos : 0 < Fintype.card W0.Point := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_prod : Fintype.card (W0.Point × ZMod p) = Fintype.card W0.Point * p := by rw [Fintype.card_prod, ZMod.card]
  have hcard_ne0 : ((Fintype.card (W0.Point × ZMod p) : ℝ) : ℂ) ≠ 0 := by rw [hcard_prod]; exact_mod_cast (mul_ne_zero hn_pos.ne' hp.out.ne_zero)
  have hn_ne0 : ((Fintype.card W0.Point : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  refine ⟨R, cOf, ?_, ?_⟩
  · have hC : ∑ x : W0.Point × ZMod p, (N x : ℂ) =
        ((Fintype.card (W0.Point × ZMod p) : ℝ) : ℂ) * ((Finset.univ.filter fun P : WK.Point => ∀ j : Fin t, P + SK j ≠ 0).card : ℂ) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ P₀ : W0.Point,
          ∑ j : ZMod p, (N (P₀, j) : ℂ) = (p : ℂ) * ∑ Q : WK.Point, if ∀ i : Fin t, langPtK K Q + R P₀ + SK i ≠ 0 then (1 : ℂ) else 0 := fun P₀ => by
        simp_rw [hN_fib P₀, Nat.cast_sum]; rw [Finset.sum_comm]
        have h1 : ∀ Q ∈ Finset.univ.filter (fun Q : WK.Point => ∀ i : Fin t, langPtK K Q + R P₀ + SK i ≠ 0),
            ∑ j : ZMod p, ((if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 : ℕ) : ℂ) = (p : ℂ) := fun Q _ => by
          have hite : ∀ j : ZMod p,
              ((if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 : ℕ) : ℂ) =
              if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then (p : ℂ) else 0 := fun j => by split_ifs <;> simp
          simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hinner, ← Finset.mul_sum]; have hL1 := hsumL (fun P : WK.Point => if ∀ i : Fin t, P + SK i ≠ 0 then (1 : ℂ) else 0) (fun _ => 1)
      have hL1' : ∑ P₀ : W0.Point, ∑ Q : WK.Point,
            (if ∀ i : Fin t, langPtK K Q + R P₀ + SK i ≠ 0 then (1 : ℂ) else 0) =
          (Fintype.card W0.Point : ℂ) * ((Finset.univ.filter fun P : WK.Point => ∀ j : Fin t, P + SK j ≠ 0).card : ℂ) := by
        have h1 := hL1.symm; rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast ((@Fintype.card_pos_iff _ (affPointFintype _)).mpr ⟨0⟩).ne')] at h1
        simp only [one_mul, mul_one] at h1; push_cast at h1
        have h1' : (∑ P₀ : W0.Point, ∑ Q : WK.Point,
              (if ∀ i : Fin t, langPtK K Q + R P₀ + SK i ≠ 0 then (1 : ℂ) else 0)) =
            (Fintype.card W0.Point : ℂ) * ∑ P : WK.Point, (if ∀ i : Fin t, P + SK i ≠ 0 then (1 : ℂ) else 0) := by
          convert h1
        rw [h1', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hL1', hcard_prod]; push_cast; ring
    exact Complex.ofReal_injective (by push_cast; exact hC)
  · have hW : ∑ x : W0.Point × ZMod p, (N x : ℂ) * (χ x.1 * (ZMod.stdAddChar x.2 : ℂ)) =
        ((Fintype.card (W0.Point × ZMod p) : ℝ) : ℂ) * multiPoleLangCharSum K m a b χ S ξ η := by
      rw [Fintype.sum_prod_type]
      let g : WK.Point → ℂ := fun P =>
        if ∀ i : Fin t, P + SK i ≠ 0 then (ZMod.stdAddChar (fieldFrobTrace (p := p) m (fK P)) : ℂ) else 0
      have hinner : ∀ P₀ : W0.Point,
          ∑ j : ZMod p, (N (P₀, j) : ℂ) * (χ P₀ * (ZMod.stdAddChar j : ℂ)) = (p : ℂ) * (χ P₀ * ∑ Q : WK.Point, g (langPtK K Q + R P₀)) := fun P₀ => by
        have hpull : ∑ j : ZMod p, (N (P₀, j) : ℂ) * (χ P₀ * (ZMod.stdAddChar j : ℂ)) =
            χ P₀ * ∑ j : ZMod p, (N (P₀, j) : ℂ) * (ZMod.stdAddChar j : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull]
        have hsum_j : ∑ j : ZMod p, (N (P₀, j) : ℂ) * (ZMod.stdAddChar j : ℂ) = (p : ℂ) * ∑ Q : WK.Point, g (langPtK K Q + R P₀) := by
          simp_rw [hN_fib P₀, Nat.cast_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          have hterm : ∀ Q ∈ Finset.univ.filter (fun Q : WK.Point => ∀ i : Fin t, langPtK K Q + R P₀ + SK i ≠ 0),
              ∑ j : ZMod p, ((if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 : ℕ) : ℂ) * (ZMod.stdAddChar j : ℂ) =
              (p : ℂ) * (ZMod.stdAddChar (fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀))) : ℂ) := fun Q _ => by
            have hite : ∀ j : ZMod p,
                ((if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 : ℕ) : ℂ) * (ZMod.stdAddChar j : ℂ) =
                if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then
                  (p : ℂ) * (ZMod.stdAddChar j : ℂ) else 0 := fun j => by split_ifs <;> simp
            simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1; dsimp only [g]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rw [hsum_j]; ring
      simp_rw [hinner, ← Finset.mul_sum]; have hLg := hsumL g (fun P₀ => χ P₀)
      have hLg' : ∑ P₀ : W0.Point, χ P₀ * ∑ Q : WK.Point, g (langPtK K Q + R P₀) =
          (Fintype.card W0.Point : ℂ) * multiPoleLangCharSum K m a b χ S ξ η := by
        have h1 := hLg.symm; rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast ((@Fintype.card_pos_iff _ (affPointFintype _)).mpr ⟨0⟩).ne')] at h1; push_cast at h1
        have h1' : (∑ P₀ : W0.Point, χ P₀ * ∑ Q : WK.Point, g (langPtK K Q + R P₀)) =
            (Fintype.card W0.Point : ℂ) * ∑ P : WK.Point, g P * χ (tracePtBase (a := a) (b := b) K m P) := by
          convert h1
        have hsum_eq : ∑ P : WK.Point, g P * χ (tracePtBase (a := a) (b := b) K m P) = multiPoleLangCharSum K m a b χ S ξ η := by
          unfold multiPoleLangCharSum; dsimp only [g, fK, SK]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun P _ => by split_ifs <;> simp [mul_comm]
        rw [h1', hsum_eq]
      rw [hLg', hcard_prod]; push_cast; ring
    rw [hW, inv_mul_cancel_left₀ hcard_ne0]

/-- **100% Unconditional `r`-Pole Fence 2 Twist Discharge** for `bombieri_stepanov_langSheaf_master_assembly`
at `d₀ = 2`, for EVERY `p ≥ 5`, smooth `E / 𝔽_p`, `χ`, and `t ≥ 1` pairwise distinct active poles! -/
theorem multiPoleLangSumSeq_fence2_twists
    {p t : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point) (hS_inj : Function.Injective S)
    (ξ η : Fin t → ZMod p) (hact : ∀ j : Fin t, ξ j ≠ 0 ∨ η j ≠ 0) :
    let N : ℕ := t * Fintype.card (shortWeierstrass a b).toAffine.Point
    let mMax : ℕ := if ∃ j : Fin t, η j ≠ 0 then 3 else 2
    let g : ℕ := 1 + N * (mMax + 1) * ((p - 1) / 2); let C : ℝ := ((2 * g + N + 2 * p + 1 : ℕ) : ℝ)
    let k₀ : ℕ := 2 * N * (mMax * (p - 1) + p + 2 * g + 4) + 2 * (g + N) ^ 2 + 2 * N + 6
    ∀ k ≥ k₀, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
        (N_cnt : ι → ℝ) (ψ : ι → ℂ),
        (∀ x, N_cnt x ≤ (Real.sqrt (p : ℝ)) ^ (2 * (2 * k)) + C * (Real.sqrt (p : ℝ)) ^ (2 * k)) ∧
        (Fintype.card ι : ℝ) * ((Real.sqrt (p : ℝ)) ^ (2 * (2 * k)) - ((t + 3 : ℕ) : ℝ) * (Real.sqrt (p : ℝ)) ^ (2 * k)) ≤ ∑ x : ι, N_cnt x ∧
        (∀ x, ‖ψ x‖ = 1) ∧
        (∑ x : ι, ψ x) = 0 ∧
        multiPoleLangSumSeq a b χ S ξ η (2 * k) =
          ((Fintype.card ι : ℝ) : ℂ)⁻¹ * ∑ x : ι, (N_cnt x : ℂ) * ψ x := by
  intro N mMax g C k₀ k hk; have hk0_ge6 : 6 ≤ k₀ := by dsimp only [k₀]; omega
  have hk1 : 1 ≤ k := by omega
  have h2k_ne1 : 2 * k ≠ 1 := by omega
  have h2k_pos : 1 ≤ 2 * k := by omega
  have hQ_ge_k : k ≤ p ^ k := le_trans (Nat.lt_two_pow_self (n := k)).le (Nat.pow_le_pow_left (by omega : 2 ≤ p) k); have hQ_ge_k0 : k₀ ≤ p ^ k := le_trans hk hQ_ge_k
  have hQ_thresh : 2 * N * (mMax * (p - 1) + p + 2 * g + 4) + 2 * (g + N) ^ 2 + 2 * N + 4 ≤ p ^ k := by dsimp only [k₀] at hQ_ge_k0; omega
  have hQ6 : 6 ≤ p ^ k := le_trans hk0_ge6 hQ_ge_k0; let K := GaloisField p (2 * k); let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ (2 * k) := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (2 * k) (by omega)
  have hcard2 : Fintype.card K = (p ^ k) ^ 2 := by rw [hcard, ← pow_mul, mul_comm]
  have hseq : multiPoleLangSumSeq a b χ S ξ η (2 * k) = multiPoleLangCharSum K (2 * k) a b χ S ξ η := by
    unfold multiPoleLangSumSeq; rw [ite_eq_right h2k_ne1, ite_eq_left h2k_pos]
  obtain ⟨R, cOf, hsum_N, hS_eq⟩ := multiPoleLangCharSum_twist_double_count hp5 h2k_pos hcard hΔ χ S ξ η; let W0 := (shortWeierstrass a b).toAffine
  let WK := (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine
  let SK : Fin t → WK.Point := fun j => shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)
  let N_nat : W0.Point × ZMod p → ℕ := fun x =>
    (Finset.univ.filter fun Qt : WK.Point × K => (∀ j : Fin t, langPtK K Qt.1 + R x.1 + SK j ≠ 0) ∧
      Qt.2 ^ p - Qt.2 = multiPoleEvalK K S ξ η (langPtK K Qt.1 + R x.1) + cOf x.2).card
  let ψ : W0.Point × ZMod p → ℂ := fun x => χ x.1 * (ZMod.stdAddChar x.2 : ℂ)
  have hsqrt_pow : (Real.sqrt (p : ℝ)) ^ (2 * k) = ((p ^ k : ℕ) : ℝ) := by rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg p), Nat.cast_pow]
  have hsqrt_pow2 : (Real.sqrt (p : ℝ)) ^ (2 * (2 * k)) = (((p ^ k) ^ 2 : ℕ) : ℝ) := by rw [mul_comm 2 (2 * k), pow_mul, hsqrt_pow, ← Nat.cast_pow]
  have hΔK : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).Δ ≠ 0 := by
    have hmapΔ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).Δ = algebraMap (ZMod p) K (shortWeierstrass a b).Δ := by
      simp only [shortWeierstrass_Δ, map_neg, map_add, map_mul, map_pow, map_ofNat]
    rw [hmapΔ]; exact (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr hΔ
  have haff_card : ((Finset.univ : Finset WK.Point).erase 0).card = (Finset.univ.filter fun xy : K × K =>
        xy.2 ^ 2 = xy.1 ^ 3 + algebraMap (ZMod p) K a * xy.1 + algebraMap (ZMod p) K b).card := by
    have h1 : ((Finset.univ : Finset WK.Point).erase 0).card + 1 = Fintype.card WK.Point := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]; exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨0⟩)
    have h2 : Fintype.card WK.Point = Fintype.card { xy : K × K // WK.Nonsingular xy.1 xy.2 } + 1 := by
      rw [Fintype.card_congr (affPointEquivOption WK), Fintype.card_option]
    have h3 : Fintype.card { xy : K × K // WK.Nonsingular xy.1 xy.2 } =
        (Finset.univ.filter fun xy : K × K =>
          xy.2 ^ 2 = xy.1 ^ 3 + algebraMap (ZMod p) K a * xy.1 + algebraMap (ZMod p) K b).card := by
      rw [Fintype.card_subtype]; congr 1; ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (shortWeierstrass_equation_iff _ _ x y).mp h.1, fun h => (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔK).mp
          ((shortWeierstrass_equation_iff _ _ x y).mpr h)⟩
    omega
  have hgood_lo : ((Finset.univ : Finset WK.Point).erase 0).card ≤ (Finset.univ.filter fun P : WK.Point => ∀ j : Fin t, P + SK j ≠ 0).card + t := by
    let Bad : Finset WK.Point := Finset.univ.image fun j : Fin t => -SK j
    have hsub : (Finset.univ : Finset WK.Point).erase 0 ⊆
        (Finset.univ.filter fun P : WK.Point => ∀ j : Fin t, P + SK j ≠ 0) ∪ Bad := by
      intro P _
      by_cases hP : ∀ j : Fin t, P + SK j ≠ 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
      · push Not at hP; rcases hP with ⟨j, hj⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, eq_neg_of_add_eq_zero_left hj |>.symm⟩)
    have hBad : Bad.card ≤ t := Finset.card_image_le.trans (by simp); exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hBad _))
  refine ⟨W0.Point × ZMod p, inferInstance, inferInstance, ⟨(0, 0)⟩, fun x => (N_nat x : ℝ), ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; have hup := rPole_lang_artinSchreier_affine_le hp5 hcard2 hΔ (R x.1) ht S hS_inj ξ η hact (cOf x.2) hQ_thresh
    have hup_r : (N_nat x : ℝ) ≤ (((p ^ k) ^ 2 + (2 * g + N + 2 * p + 1) * p ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hup
    rw [hsqrt_pow2, hsqrt_pow]; dsimp only [C]; push_cast at hup_r ⊢; linarith
  · rw [hsum_N, hsqrt_pow2, hsqrt_pow]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hlo := EllipticCoordRing.bombieri_elliptic_affine_lower (F := K) hp5 hk1 hcard2 hQ6 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b); rw [← haff_card] at hlo
    have hgood_r : (((Finset.univ : Finset WK.Point).erase 0).card : ℝ) ≤
        ((Finset.univ.filter fun P : WK.Point => ∀ j : Fin t, P + SK j ≠ 0).card : ℝ) + (t : ℝ) := by
      exact_mod_cast hgood_lo
    have ht_le : (t : ℝ) ≤ (t : ℝ) * ((p ^ k : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p ^ k)
      nlinarith
    push_cast at hlo hgood_r ht_le ⊢; linarith
  · intro x; dsimp only [ψ]; rw [norm_mul, norm_addChar_eq_one χ x.1, norm_addChar_eq_one (ZMod.stdAddChar (N := p)) x.2, mul_one]
  · dsimp only [ψ]; rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun P₀ _ => ?_
    dsimp only; rw [← Finset.mul_sum]; have h0 : ∑ j : ZMod p, (ZMod.stdAddChar j : ℂ) = 0 := by simpa [one_ne_zero] using sum_stdAddChar_mul (N := p) (1 : ZMod p)
    rw [h0, mul_zero]
  · rw [hseq, hS_eq]; simp only [N_nat, ψ, Complex.ofReal_natCast]; rfl

/-- **Normalized `r`-Pole Sharp Weil Bound (`S 0 = 0`, all `t ≥ 1` poles active, EVERY `χ`!):**
1. `∀ m ≥ 1, ‖S_m(χ; S; ξ, η)‖ ≤ (rPoleDeg η) · p^{m/2}`, and
2. `‖∑_{P : ∀ j, P + S j ≠ 0} χ(P) ψ_p(∑_j (ξ_j x(P + S_j) + η_j y(P + S_j)))‖ ≤ (rPoleDeg η) √p`! -/
theorem elliptic_rPole_lang_expSum_sharp_weil_normalized
    {p t : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (hS_inj : Function.Injective S) (hS0 : S ⟨0, ht⟩ = 0)
    (ξ η : Fin t → ZMod p) (hact : ∀ j : Fin t, ξ j ≠ 0 ∨ η j ≠ 0) :
    (∀ m ≥ 1, ‖multiPoleLangSumSeq a b χ S ξ η m‖ ≤ (rPoleDeg η : ℝ) * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin t, P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin t,
          (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      (rPoleDeg η : ℝ) * Real.sqrt (p : ℝ) := by
  obtain ⟨R, hR_card, hL_trace⟩ := exists_multiPole_Lpoly_roots hp5 hΔ χ ht S hS_inj hS0 ξ η hact
  have htwists := multiPoleLangSumSeq_fence2_twists hp5 hΔ χ ht S hS_inj ξ η hact; let N : ℕ := t * Fintype.card (shortWeierstrass a b).toAffine.Point
  let mMax : ℕ := if ∃ j : Fin t, η j ≠ 0 then 3 else 2; let g : ℕ := 1 + N * (mMax + 1) * ((p - 1) / 2)
  let C : ℝ := ((2 * g + N + 2 * p + 1 : ℕ) : ℝ); let k₀ : ℕ := 2 * N * (mMax * (p - 1) + p + 2 * g + 4) + 2 * (g + N) ^ 2 + 2 * N + 6
  have hmaster := bombieri_stepanov_langSheaf_master_assembly (p := p) (D := rPoleDeg η) (d₀ := 2) (k₀ := k₀)
    hp.out.pos (by decide) (multiPoleLangSumSeq a b χ S ξ η) R hR_card hL_trace C ((t + 3 : ℕ) : ℝ) htwists
  refine ⟨hmaster.2.1, ?_⟩; have h1 := hmaster.2.2
  have hS1 : multiPoleLangSumSeq a b χ S ξ η 1 = ∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin t, P + S j ≠ 0),
        χ P * (ZMod.stdAddChar (∑ j : Fin t, (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ) := by
    unfold multiPoleLangSumSeq; rw [ite_eq_left rfl, multiPoleLangCharSum_one]
  rwa [hS1] at h1

/-- `[BREAKTHROUGH — FRONT A]` **100% UNCONDITIONAL `r`-POLE GENUS-1 LANG-TWISTED SHARP WEIL BOUND
(ZERO `G4`, ZERO ÉTALE COHOMOLOGY, EVERY `r ≥ 1`, EVERY `χ`, ARBITRARY PAIRWISE DISTINCT SHIFTS!):**
For EVERY prime `p ≥ 5`, smooth elliptic curve `E / 𝔽_p`, group character `χ : AddChar E(𝔽_p) ℂ`,
ANY `r ≥ 1`, ANY injective `S : Fin r → E(𝔽_p)`, and ANY `ξ η : Fin r → ZMod p` with at least one
active index (`∃ j, ξ j ≠ 0 ∨ η j ≠ 0`), letting `m_y := #{j : η j ≠ 0}` and
`m_x := #{j : η j = 0 ∧ ξ j ≠ 0}`:
1. **Exact Pole-Only Exclusion (ZERO additive error):**
   `‖∑_{P : ∀ j active, P + S_j ≠ 0} χ(P) ψ_p(∑_j (ξ_j x(P + S_j) + η_j y(P + S_j)))‖ ≤ (4 m_y + 3 m_x) √p`.
2. **All-`r` Exclusion (exact inactive-shift count):**
   `‖∑_{P : ∀ j, P + S_j ≠ 0} ...‖ ≤ (4 m_y + 3 m_x) √p + (r - (m_y + m_x))`.
3. **Uniform `4 r √p` & `x`-only `3 r √p` bounds** on the all-`r` exclusion sum. -/
theorem elliptic_rPole_lang_expSum_sharp_weil
    {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin r → (shortWeierstrass a b).toAffine.Point) (hS_inj : Function.Injective S)
    (ξ η : Fin r → ZMod p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin r,
          (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) ∧
    ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin r,
          (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin r,
          (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin r,
            (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
  intro m_y m_x; let Act : Finset (Fin r) := Finset.univ.filter fun j : Fin r => ξ j ≠ 0 ∨ η j ≠ 0
  set t := Act.card; have ht : 0 < t := Finset.card_pos.mpr (by rcases hex with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  let eA : Fin t ≃ {j : Fin r // j ∈ Act} := (Fintype.equivFinOfCardEq (by simp [t])).symm
  let S₀ : (shortWeierstrass a b).toAffine.Point := S (eA ⟨0, ht⟩).1
  let S' : Fin t → (shortWeierstrass a b).toAffine.Point := fun i => S (eA i).1 - S₀
  let ξ' : Fin t → ZMod p := fun i => ξ (eA i).1
  let η' : Fin t → ZMod p := fun i => η (eA i).1
  have hS'_inj : Function.Injective S' := fun i₁ i₂ h => eA.injective (Subtype.ext (hS_inj (sub_left_inj.mp h)))
  have hS'0 : S' ⟨0, ht⟩ = 0 := sub_self S₀; have hact' : ∀ i : Fin t, ξ' i ≠ 0 ∨ η' i ≠ 0 := fun i => (Finset.mem_filter.mp (eA i).2).2
  have hdeg_eq : rPoleDeg η' = 4 * m_y + 3 * m_x := by
    rw [rPoleDeg_eq_four_three ξ' η' hact']
    have hmy : (Finset.univ.filter fun i : Fin t => η' i ≠ 0).card = m_y := by
      refine Finset.card_bij (fun i _ => (eA i).1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact eA.injective (Subtype.ext h)
      · intro j hj; have hjA : j ∈ Act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hj).2⟩
        refine ⟨eA.symm ⟨j, hjA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [η']; rw [eA.apply_symm_apply]; exact (Finset.mem_filter.mp hj).2
        · rw [eA.apply_symm_apply]
    have hmx : (Finset.univ.filter fun i : Fin t => η' i = 0 ∧ ξ' i ≠ 0).card = m_x := by
      refine Finset.card_bij (fun i _ => (eA i).1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact eA.injective (Subtype.ext h)
      · intro j hj; have hmem := (Finset.mem_filter.mp hj).2; have hjA : j ∈ Act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hmem.2⟩
        refine ⟨eA.symm ⟨j, hjA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [ξ', η']; rw [eA.apply_symm_apply]; exact hmem
        · rw [eA.apply_symm_apply]
    rw [hmy, hmx]
  have hnorm_sum : ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → P + S j ≠ 0),
      χ P * (ZMod.stdAddChar (∑ j : Fin r, (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
    have heq : (∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → P + S j ≠ 0),
        χ P * (ZMod.stdAddChar (∑ j : Fin r, (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)) =
        χ (-S₀) * ∑ Q ∈ Finset.univ.filter (fun Q : (shortWeierstrass a b).toAffine.Point => ∀ i : Fin t, Q + S' i ≠ 0),
          χ Q * (ZMod.stdAddChar (∑ i : Fin t, (ξ' i * affPointX (Q + S' i) + η' i * affPointY (Q + S' i))) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun P _ => P + S₀) ?_ ?_ ?_ ?_
      · intro P hP; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        have hrew : P + S₀ + S' i = P + S (eA i).1 := by dsimp only [S']; abel
        rw [hrew]; exact (Finset.mem_filter.mp hP).2 (eA i).1 (hact' i)
      · intro P₁ _ P₂ _ h; exact add_right_cancel h
      · intro Q hQ; refine ⟨Q - S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, sub_add_cancel Q S₀⟩
        have hjA : j ∈ Act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have hrew : Q - S₀ + S j = Q + S' (eA.symm ⟨j, hjA⟩) := by dsimp only [S']; rw [eA.apply_symm_apply]; abel
        rw [hrew]; exact (Finset.mem_filter.mp hQ).2 (eA.symm ⟨j, hjA⟩)
      · intro P _; have hχ : χ (-S₀) * χ (P + S₀) = χ P := by rw [← AddChar.map_add_eq_mul]; congr 1; abel
        rw [← mul_assoc, hχ]; congr 2
        have hsub : ∑ j : Fin r, (ξ j * affPointX (P + S j) + η j * affPointY (P + S j)) =
            ∑ j ∈ Act, (ξ j * affPointX (P + S j) + η j * affPointY (P + S j)) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have h0 : ¬ (ξ j ≠ 0 ∨ η j ≠ 0) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          push Not at h0; rw [h0.1, h0.2, zero_mul, zero_mul, add_zero]
        rw [hsub, ← Finset.sum_attach Act]; refine Fintype.sum_equiv eA.symm _ _ fun j => ?_
        have hrew : P + S₀ + S' (eA.symm j) = P + S j.1 := by dsimp only [S']; rw [eA.apply_symm_apply]; abel
        dsimp only [ξ', η']; rw [eA.apply_symm_apply, hrew]
    rw [heq, norm_mul, norm_addChar_eq_one χ (-S₀), one_mul, ← hdeg_eq]; exact (elliptic_rPole_lang_expSum_sharp_weil_normalized hp5 hΔ χ ht S' hS'_inj hS'0 ξ' η' hact').2
  have hAct_card : Act.card = m_y + m_x := by
    have hsplit : Act = (Finset.univ.filter fun j : Fin r => η j ≠ 0) ∪
        (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0) := by
      ext j; simp only [Act, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin r => η j ≠ 0)
        (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0) :=
      Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hmyx_le : m_y + m_x ≤ r := by rw [← hAct_card]; exact (Finset.card_le_univ Act).trans (by simp)
  have hall_bound : ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, P + S j ≠ 0),
      χ P * (ZMod.stdAddChar (∑ j : Fin r, (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) := by
    let U_act := Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point =>
      ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → P + S j ≠ 0)
    let U_all := Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, P + S j ≠ 0)
    let g : (shortWeierstrass a b).toAffine.Point → ℂ := fun P =>
      χ P * (ZMod.stdAddChar (∑ j : Fin r, (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)
    have hsub : U_all ⊆ U_act := fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j _ => (Finset.mem_filter.mp hP).2 j⟩
    have hdiff_eq : ∑ P ∈ U_all, g P = (∑ P ∈ U_act, g P) - ∑ P ∈ U_act \ U_all, g P := by
      have hsp := Finset.sum_sdiff hsub (f := g); linear_combination hsp
    have hdiff_sub : U_act \ U_all ⊆ (Finset.univ \ Act).image (fun j : Fin r => -S j) := by
      intro P hP; have h1 := (Finset.mem_sdiff.mp hP).1; have h2 := (Finset.mem_sdiff.mp hP).2
      have hnot : ¬ ∀ j : Fin r, P + S j ≠ 0 := fun hall => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      push Not at hnot; rcases hnot with ⟨j, hj⟩
      have hj_inact : j ∉ Act := fun hm => (Finset.mem_filter.mp h1).2 j (Finset.mem_filter.mp hm).2 hj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_inact⟩, (eq_neg_of_add_eq_zero_left hj).symm⟩
    have hdiff_card : (U_act \ U_all).card ≤ r - (m_y + m_x) := by
      calc (U_act \ U_all).card ≤ ((Finset.univ \ Act).image (fun j : Fin r => -S j)).card := Finset.card_le_card hdiff_sub
        _ ≤ (Finset.univ \ Act).card := Finset.card_image_le
        _ = r - (m_y + m_x) := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAct_card]
    have hdiff_norm : ‖∑ P ∈ U_act \ U_all, g P‖ ≤ ((r - (m_y + m_x) : ℕ) : ℝ) := by
      calc ‖∑ P ∈ U_act \ U_all, g P‖ ≤ ∑ P ∈ U_act \ U_all, ‖g P‖ := norm_sum_le _ _
        _ = ((U_act \ U_all).card : ℝ) := by
            have h1 : ∀ P, ‖g P‖ = 1 := fun P => by
              dsimp only [g]; rw [norm_mul, norm_addChar_eq_one χ P, norm_addChar_eq_one (ZMod.stdAddChar (N := p)), mul_one]
            simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((r - (m_y + m_x) : ℕ) : ℝ) := Nat.cast_le.mpr hdiff_card
    calc ‖∑ P ∈ U_all, g P‖ = ‖(∑ P ∈ U_act, g P) - ∑ P ∈ U_act \ U_all, g P‖ := by rw [hdiff_eq]
      _ ≤ ‖∑ P ∈ U_act, g P‖ + ‖∑ P ∈ U_act \ U_all, g P‖ := norm_sub_le _ _
      _ ≤ ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) := add_le_add hnorm_sum hdiff_norm
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
  refine ⟨hnorm_sum, hall_bound, ?_, ?_⟩
  · refine hall_bound.trans ?_
    have hsub_r : ((r - (m_y + m_x) : ℕ) : ℝ) = (r : ℝ) - ((m_y : ℝ) + (m_x : ℝ)) := by rw [Nat.cast_sub hmyx_le, Nat.cast_add]
    rw [hsub_r]; push_cast; nlinarith
  · intro hη0; have hmy0 : m_y = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ => not_not.mpr (hη0 j))
    refine hall_bound.trans ?_
    have hsub_r : ((r - (m_y + m_x) : ℕ) : ℝ) = (r : ℝ) - (m_x : ℝ) := by rw [hmy0, zero_add, Nat.cast_sub (by omega : m_x ≤ r)]
    rw [hsub_r, hmy0]; push_cast; nlinarith

/-- `[BREAKTHROUGH — FRONT A]` **100% UNCONDITIONAL `r`-POLE GENUS-1 `E1` SHARP WEIL BOUND ON ANY
COFACTOR-1 PRIME-ORDER ELLIPTIC CURVE SATISFYING `p + 1 ≤ 2 n` AND `4 p < (2 n - (p + 1))²`:**
Holds for EVERY scalar twist `α ∈ ℤ/nℤ`, ANY `r ≥ 1`, ANY pairwise distinct shifts `s : Fin r → ZMod n`,
and ANY `(ξ, η)` not identically zero, in literal `Complex.exp` form! -/
theorem cofactor_one_rPole_E1_sharp_weil
    {p n r : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s)
    (α : ZMod n) (ξ η : Fin r → ZMod p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • G) + η j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • G) + η j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • G) + η j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ))‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • G) + η j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ))‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
  have : NeZero n := ⟨hn.out.ne_zero⟩; obtain ⟨e, he_val, _⟩ := shortWeierstrass_cofactor_one_addEquiv hp5 a b hΔ G hG_ne hnG hle hsq
  let χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ :=
    (ZMod.stdAddChar (N := n)).compAddMonoidHom ((AddMonoidHom.mulLeft α).comp e.symm.toAddMonoidHom)
  let S : Fin r → (shortWeierstrass a b).toAffine.Point := fun j => e (s j)
  have hS_inj : Function.Injective S := e.injective.comp hs_inj
  have hconv : ∀ (pred : Fin r → Prop), (∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, pred j → k + s j ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • G) + η j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ))) =
        ∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, pred j → P + S j ≠ 0),
          χ P * (ZMod.stdAddChar (∑ j : Fin r, (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ) := fun pred => by
    simp_rw [← stdAddChar_eq_complex_exp]; refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
    · intro k hk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj h0 => ?_⟩
      dsimp only [S] at h0; rw [← map_add] at h0; exact (Finset.mem_filter.mp hk).2 j hj (e.injective (h0.trans (map_zero e).symm))
    · intro k₁ _ k₂ _ h; exact e.injective h
    · intro P hP; refine ⟨e.symm P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj h0 => ?_⟩, e.apply_symm_apply P⟩
      apply (Finset.mem_filter.mp hP).2 j hj; dsimp only [S]; rw [← e.apply_symm_apply P, ← map_add, h0, map_zero]
    · intro k _; have hχk : χ (e k) = (ZMod.stdAddChar (α * k) : ℂ) := by simp [χ]
      rw [hχk]; congr 2; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [S]; rw [← map_add, he_val]
  have hmain := elliptic_rPole_lang_expSum_sharp_weil hp5 hΔ χ S hS_inj ξ η hex
  have hc1 := hconv (fun j => ξ j ≠ 0 ∨ η j ≠ 0)
  have hc2 := hconv (fun _ => True)
  simp only [true_imp_iff] at hc2; dsimp only; refine ⟨?_, ?_, ?_, fun hη0 => ?_⟩
  · convert hmain.1 using 2
    exact (Finset.sum_congr (by ext k; simp) fun _ _ => rfl).trans (hc1.trans (Finset.sum_congr (by ext P; simp) fun _ _ => rfl))
  · convert hmain.2.1 using 2
  · convert hmain.2.2.1 using 2
  · convert hmain.2.2.2 hη0 using 2

/-- `[BREAKTHROUGH — FRONT A]` **100% UNCONDITIONAL `r`-POLE GENUS-1 `E1` SHARP WEIL BOUND ON
LITERAL BITCOIN `secp256k1` (`|S_r| ≤ (4 m_y + 3 m_x) √p`, ZERO `G4`, ZERO HYPOTHESES!):** -/
theorem secp256k1_rPole_E1_sharp_weil {r : ℕ}
    (s : Fin r → ZMod Secp256k1.n) (hs_inj : Function.Injective s)
    (α : ZMod Secp256k1.n) (ξ η : Fin r → ZMod Secp256k1.p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod Secp256k1.n => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (Secp256k1.n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • Secp256k1.G) +
            η j * affPointY ((k + s j).val • Secp256k1.G))).val : ℂ) / (Secp256k1.p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (Secp256k1.p : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod Secp256k1.n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (Secp256k1.n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • Secp256k1.G) +
            η j * affPointY ((k + s j).val • Secp256k1.G))).val : ℂ) / (Secp256k1.p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (Secp256k1.p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod Secp256k1.n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (Secp256k1.n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • Secp256k1.G) +
            η j * affPointY ((k + s j).val • Secp256k1.G))).val : ℂ) / (Secp256k1.p : ℂ))‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (Secp256k1.p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ k ∈ Finset.univ.filter (fun k : ZMod Secp256k1.n => ∀ j : Fin r, k + s j ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (Secp256k1.n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • Secp256k1.G) +
              η j * affPointY ((k + s j).val • Secp256k1.G))).val : ℂ) / (Secp256k1.p : ℂ))‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (Secp256k1.p : ℝ)) :=
  cofactor_one_rPole_E1_sharp_weil (by norm_num [Secp256k1.p]) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n])
    s hs_inj α ξ η hex

/-- `[BREAKTHROUGH — FRONT A]` **100% UNCONDITIONAL `r`-POLE GENUS-1 `E1` SHARP WEIL BOUND ON
LITERAL `NIST P-521` (`|S_r| ≤ (4 m_y + 3 m_x) √p`, ZERO `G4`, ZERO HYPOTHESES!):**
Wired directly to Ben Carman's unconditional ECPP primality proof `P521UnconditionalECPP.p521_n_prime`
(PR #2, commit `b46194d`). -/
theorem p521_rPole_E1_sharp_weil {r : ℕ}
    (s : Fin r → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) (hs_inj : Function.Injective s)
    (α : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (ξ η : Fin r → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G) +
            η j * affPointY ((k + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G))).val : ℂ) /
          (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n => ∀ j : Fin r, k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G) +
            η j * affPointY ((k + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G))).val : ℂ) /
          (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n => ∀ j : Fin r, k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G) +
            η j * affPointY ((k + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G))).val : ℂ) /
          (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℂ))‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ k ∈ Finset.univ.filter (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n => ∀ j : Fin r, k + s j ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G) +
              η j * affPointY ((k + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G))).val : ℂ) /
            (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℂ))‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) :=
  cofactor_one_rPole_E1_sharp_weil (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p])
    (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n])
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]) s hs_inj α ξ η hex

end Section2FrontAFence2

/-! ## Section 3 (Front B): Unconditional `r`-Child BIP-32 Quantitative XOR-Bias & Correlation Bounds,
    Universal Product-Minorant Circuit Floors, and Zero-Hypothesis Concrete Flagships on
    Literal `secp256k1` & Literal `NIST P-521` -/

section Section3FrontB

open RhoFloor.Frontier.Track22 (hankelMatrix hankelMatrix_hasOpNormLe_of_fourier_le hasOpNormLe_submatrix_inj
  cubeToZMod cubeToZMod_injective sineMask halfFreq halfFreq_ne_zero sineMask_zero sineMask_eq_exp
  sineMask_sign_and_abs absSinMean absSinOsc absSinMinorant absSinMean_pos absSinOsc_zero
  absSinMinorant_bounds oddParitySign oddParitySign_dft_exact oddParitySign_fourier_L1_le
  stairConst_two_pow_sharp)
open RhoFloor.Frontier.Track27 (bijection_transport_floors SecpPubKey255 P521PubKey520)

/-! ### 3A. Multi-Child XOR-Parity Predicates & Coordinate Helpers -/

/-- Exact `r`-ary Boolean XOR parity `⊕_{j : Fin r} bits j`. -/
def finXor : ∀ {r : ℕ}, (Fin r → Bool) → Bool
  | 0, _ => false
  | _ + 1, bits => xor (bits 0) (finXor (fun i => bits i.succ))

lemma boolSign_xor_eq (a b : Bool) :
    (boolSign (xor a b) : ℝ) = (boolSign a : ℝ) * (boolSign b : ℝ) := by
  cases a <;> cases b <;> simp [boolSign]

/-- Multiplicativity of `±1` sign under `r`-ary XOR: `(-1)^{⊕_j bits j} = ∏_j (-1)^{bits j}`. -/
lemma boolSign_finXor : ∀ {r : ℕ} (bits : Fin r → Bool),
    (boolSign (finXor bits) : ℝ) = ∏ j : Fin r, (boolSign (bits j) : ℝ)
  | 0, _ => by simp [finXor, boolSign]
  | _ + 1, bits => by rw [finXor, Fin.prod_univ_succ, boolSign_xor_eq, boolSign_finXor]

/-- Multi-child `r`-shift XOR parity of coordinate `f` at scalar `k`: `⊕_{j : Fin r} LSB(f(k + s_j))`. -/
def bip32XorParity {p n r : ℕ} (s : Fin r → ZMod n) (f : ZMod n → ZMod p) (k : ZMod n) : Bool :=
  finXor fun j : Fin r => decide ((f (k + s j)).val % 2 = 1)

/-- Hankel/additive-share `r`-child BIP-32 XOR-parity predicate `(a, c) ↦ ⊕_j LSB(f(a + c + s_j))`. -/
def bip32XorMatrix {p n r : ℕ} (s : Fin r → ZMod n) (f : ZMod n → ZMod p) (a c : ZMod n) : Bool :=
  bip32XorParity s f (a + c)

/-- Bit-cube restriction of `bip32XorMatrix` to `Cube b × Cube b`. -/
def bip32XorMatrixBits {p n r b : ℕ} (s : Fin r → ZMod n) (f : ZMod n → ZMod p) (u v : Cube b) : Bool :=
  bip32XorMatrix s f (cubeToZMod n b u) (cubeToZMod n b v)

/-- Literal coordinate maps on Bitcoin `secp256k1` (`Secp256k1.G`) and `NIST P-521` (`p521_G`). -/
def secpYCoord (k : ZMod Secp256k1.n) : ZMod Secp256k1.p := affPointY (k.val • Secp256k1.G)
def secpXCoord (k : ZMod Secp256k1.n) : ZMod Secp256k1.p := affPointX (k.val • Secp256k1.G)
def p521YCoord (k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) :
    ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p :=
  affPointY (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)
def p521XCoord (k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) :
    ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p :=
  affPointX (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)

/-- Literal `r`-child BIP-32 XOR-parity predicates on `secp256k1` and `NIST P-521` (full group & bit-cubes). -/
def secpMultiChildYParity {r : ℕ} (s : Fin r → ZMod Secp256k1.n) : ZMod Secp256k1.n → ZMod Secp256k1.n → Bool :=
  bip32XorMatrix s secpYCoord
def secpMultiChildXLsb {r : ℕ} (s : Fin r → ZMod Secp256k1.n) : ZMod Secp256k1.n → ZMod Secp256k1.n → Bool :=
  bip32XorMatrix s secpXCoord
def secpMultiChildYParityBits {r : ℕ} (s : Fin r → ZMod Secp256k1.n) : Cube 255 → Cube 255 → Bool :=
  bip32XorMatrixBits s secpYCoord
def secpMultiChildXLsbBits {r : ℕ} (s : Fin r → ZMod Secp256k1.n) : Cube 255 → Cube 255 → Bool :=
  bip32XorMatrixBits s secpXCoord
def p521MultiChildYParity {r : ℕ} (s : Fin r → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) :
    ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n → Bool :=
  bip32XorMatrix s p521YCoord
def p521MultiChildXLsb {r : ℕ} (s : Fin r → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) :
    ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n → Bool :=
  bip32XorMatrix s p521XCoord
def p521MultiChildYParityBits {r : ℕ} (s : Fin r → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) :
    Cube 520 → Cube 520 → Bool := bip32XorMatrixBits s p521YCoord
def p521MultiChildXLsbBits {r : ℕ} (s : Fin r → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) :
    Cube 520 → Cube 520 → Bool := bip32XorMatrixBits s p521XCoord

/-- Literal public-key `xpub` `r`-child BIP-32 XOR parity `(P₀, t) ↦ ⊕_j parity(P₀ + (t + s_j) • G)`. -/
def secpMultiChildXpubYParity {r : ℕ} (s : Fin r → ZMod Secp256k1.n)
    (P₀ : Secp256k1.affCurve.Point) (t : ZMod Secp256k1.n) : Bool :=
  finXor fun j : Fin r => decide ((affPointY (P₀ + (t + s j).val • Secp256k1.G)).val % 2 = 1)
def secpMultiChildXpubXLsb {r : ℕ} (s : Fin r → ZMod Secp256k1.n)
    (P₀ : Secp256k1.affCurve.Point) (t : ZMod Secp256k1.n) : Bool :=
  finXor fun j : Fin r => decide ((affPointX (P₀ + (t + s j).val • Secp256k1.G)).val % 2 = 1)
def p521MultiChildXpubYParity {r : ℕ} (s : Fin r → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (P₀ : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point)
    (t : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) : Bool :=
  finXor fun j : Fin r =>
    decide ((affPointY (P₀ + (t + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)).val % 2 = 1)
def p521MultiChildXpubXLsb {r : ℕ} (s : Fin r → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (P₀ : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point)
    (t : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) : Bool :=
  finXor fun j : Fin r =>
    decide ((affPointX (P₀ + (t + s j).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)).val % 2 = 1)

/-- Literal fixed-coefficient MuSig2/FROST multi-nonce `r`-child XOR parity
`(P₁, P₂) ↦ ⊕_j parity(c₁ • P₁ + c₂ • P₂ + Q_j)`. -/
def secpMultiChildMuSig2YParity {r : ℕ} (c₁ c₂ : ZMod Secp256k1.n)
    (Q : Fin r → Secp256k1.affCurve.Point) (P₁ P₂ : Secp256k1.affCurve.Point) : Bool :=
  finXor fun j : Fin r => decide ((affPointY (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)
def secpMultiChildMuSig2XLsb {r : ℕ} (c₁ c₂ : ZMod Secp256k1.n)
    (Q : Fin r → Secp256k1.affCurve.Point) (P₁ P₂ : Secp256k1.affCurve.Point) : Bool :=
  finXor fun j : Fin r => decide ((affPointX (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)
def p521MultiChildMuSig2YParity {r : ℕ} (c₁ c₂ : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (Q : Fin r → RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point)
    (P₁ P₂ : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point) : Bool :=
  finXor fun j : Fin r => decide ((affPointY (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)
def p521MultiChildMuSig2XLsb {r : ℕ} (c₁ c₂ : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (Q : Fin r → RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point)
    (P₁ P₂ : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point) : Bool :=
  finXor fun j : Fin r => decide ((affPointX (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)

/-! ### 3B. Multi-Child Product-Sine, Oscillatory-Subset, & Unweighted `±1` Fourier Engine -/

/-- Uniform `r`-pole exponential-sum bound interface for a coordinate map `f : ZMod n → ZMod p`,
discharged 100% unconditionally by Front A (`cofactor_one_rPole_E1_sharp_weil`). -/
def HasRPoleCoordBound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (f : ZMod n → ZMod p) (C_pole : ℝ) : Prop :=
  ∀ {t : ℕ}, 0 < t → ∀ (s : Fin t → ZMod n), Function.Injective s →
    ∀ (α : ZMod n) (m : Fin t → ZMod p), (∀ j : Fin t, m j ≠ 0) → ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin t, k + s j ≠ 0),
          (ZMod.stdAddChar (∑ j : Fin t, m j * f (k + s j)) : ℂ) *
          (ZMod.stdAddChar (α * k) : ℂ)‖ ≤
        C_pole * (t : ℝ) * Real.sqrt (p : ℝ)

/-- Unconditional discharge of `HasRPoleCoordBound` for BOTH `y` (`C_pole = 4`) and `x` (`C_pole = 3`)
on EVERY cofactor-1 prime-order curve from Front A (`cofactor_one_rPole_E1_sharp_weil`). -/
theorem cofactor_one_hasRPoleCoordBound
    {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    HasRPoleCoordBound (fun k : ZMod n => affPointY (k.val • G)) 4 ∧
    HasRPoleCoordBound (fun k : ZMod n => affPointX (k.val • G)) 3 := by
  have : NeZero n := ⟨hn.out.ne_zero⟩
  constructor
  · intro t ht s hs_inj α m hm
    have hW := (cofactor_one_rPole_E1_sharp_weil hp5 a b hΔ G hG_ne hnG hle hsq s hs_inj α 0 m ⟨⟨0, ht⟩, Or.inr (hm ⟨0, ht⟩)⟩).2.2.1
    have heq : (∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin t, k + s j ≠ 0), (ZMod.stdAddChar (∑ j : Fin t, m j * affPointY ((k + s j).val • G)) : ℂ) *
          (ZMod.stdAddChar (α * k) : ℂ)) =
        ∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin t, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin t, ((0 : Fin t → ZMod p) j * affPointX ((k + s j).val • G) +
              m j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ)) := by
      simp_rw [← stdAddChar_eq_complex_exp, Pi.zero_apply, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [heq]; simpa [Nat.cast_mul] using hW
  · intro t ht s hs_inj α m hm
    have hW := (cofactor_one_rPole_E1_sharp_weil hp5 a b hΔ G hG_ne hnG hle hsq s hs_inj α m 0 ⟨⟨0, ht⟩, Or.inl (hm ⟨0, ht⟩)⟩).2.2.2 (fun _ => rfl)
    have heq : (∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin t, k + s j ≠ 0), (ZMod.stdAddChar (∑ j : Fin t, m j * affPointX ((k + s j).val • G)) : ℂ) *
          (ZMod.stdAddChar (α * k) : ℂ)) =
        ∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin t, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin t, (m j * affPointX ((k + s j).val • G) +
              (0 : Fin t → ZMod p) j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ)) := by
      simp_rw [← stdAddChar_eq_complex_exp, Pi.zero_apply, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [heq]; simpa [Nat.cast_mul] using hW

private lemma stdAddChar_sum_eq_prod {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.prod_insert hat, AddChar.map_add_eq_mul, ih]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma stdAddChar_natCast_eq_exp_s3 {q : ℕ} [NeZero q] (m : ℕ) :
    (ZMod.stdAddChar (m : ZMod q) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q); rw [stdAddChar_eq_complex_exp]
  have hdiv : (m : ℕ) = (m : ZMod q).val + q * (m / q) := by
    rw [ZMod.val_natCast]; exact (Nat.mod_add_div m q).symm
  have harg : (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) = (2 * Real.pi * Complex.I * ((m : ZMod q).val : ℂ) / (q : ℂ)) +
      ((m / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [hdiv]
    push_cast; field_simp [hq]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma cos_two_pi_eq_stdAddChar_s3 {p : ℕ} [NeZero p] (m : ℕ) (t : ZMod p) :
    ((Real.cos (2 * (m : ℝ) * (Real.pi * (t.val : ℝ) / (p : ℝ))) : ℝ) : ℂ) = (1 / 2 : ℂ) * (ZMod.stdAddChar ((m : ZMod p) * t) : ℂ) +
      (1 / 2 : ℂ) * (ZMod.stdAddChar (-(m : ZMod p) * t) : ℂ) := by
  set φ : ℝ := 2 * (m : ℝ) * (Real.pi * (t.val : ℝ) / (p : ℝ))
  have hpos : (ZMod.stdAddChar ((m : ZMod p) * t) : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) := by
    have hnat : (m : ZMod p) * t = ((m * t.val : ℕ) : ZMod p) := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hnat, stdAddChar_natCast_eq_exp_s3]; congr 1; dsimp only [φ]; push_cast; ring
  have hneg : (ZMod.stdAddChar (-(m : ZMod p) * t) : ℂ) = Complex.exp ((-(φ : ℝ) : ℂ) * Complex.I) := by
    have hneg_eq : -(m : ZMod p) * t = -((m : ZMod p) * t) := by ring
    rw [hneg_eq, AddChar.map_neg_eq_inv, hpos, ← Complex.exp_neg]; congr 1; ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]; simp only [Complex.cos_neg, Complex.sin_neg]; rw [← Complex.ofReal_cos]; ring

private lemma absSinOsc_abs_le_mean {M₀ : ℕ} (θ : ℝ) :
    |absSinOsc M₀ θ| ≤ absSinMean M₀ := by
  have hsum : (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 * (m : ℝ) ^ 2 - 1)⁻¹ = absSinMean M₀ := by
    have h0 := absSinOsc_zero M₀; unfold absSinOsc at h0; simpa only [mul_zero, Real.cos_zero, one_div] using h0
  unfold absSinOsc; rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 / Real.pi by positivity), ← hsum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)) (by positivity)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1; have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
  rw [abs_div, abs_of_pos hden, div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hden.le) (Real.abs_cos_le_one _)

/-- **Smooth Product-Sine `r`-Child Fourier Bound (`‖w_sin^∧(α)‖ ≤ C_pole · r · √p`, ALL `α`!):**
Since `sineMask p 0 = 0`, all pole shifts cancel automatically with ZERO additive bad-point error! -/
theorem multichild_sineProd_fourier_le
    {p n r : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    {f : ZMod n → ZMod p} (hf0 : f 0 = 0) {C_pole : ℝ} (_hC_nn : 0 ≤ C_pole)
    (hRP : HasRPoleCoordBound f C_pole)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s) (α : ZMod n) :
    ‖zmodFourier (fun k : ZMod n => ((∏ j : Fin r, sineMask p (f (k + s j)) : ℝ) : ℂ)) α‖ ≤
      C_pole * (r : ℝ) * Real.sqrt (p : ℝ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; have : NeZero n := ⟨hn.out.ne_zero⟩; unfold zmodFourier
  let U := Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0)
  have hfilt : ∑ k : ZMod n, ((∏ j : Fin r, sineMask p (f (k + s j)) : ℝ) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) =
      ∑ k ∈ U, (∏ j : Fin r, (sineMask p (f (k + s j)) : ℂ)) * (ZMod.stdAddChar (α * k) : ℂ) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0) Finset.univ)]
    · exact Finset.sum_congr rfl fun k _ => by rw [Complex.ofReal_prod]
    · intro k _ hk
      have hex : ∃ j : Fin r, k + s j = 0 := by
        by_contra h; push Not at h; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases hex with ⟨j, hj⟩
      have h0 : ∏ i : Fin r, sineMask p (f (k + s i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, hf0, sineMask_zero]); rw [h0, Complex.ofReal_zero, zero_mul]
  rw [hfilt]
  let cB : Bool → ℂ := fun b => if b then Complex.I / 2 else -(Complex.I / 2)
  let mB : Bool → ZMod p := fun b => if b then halfFreq p else -(halfFreq p)
  have hprod_exp' : ∀ k : ZMod n, (∏ j : Fin r, (sineMask p (f (k + s j)) : ℂ)) * (ZMod.stdAddChar (α * k) : ℂ) = ∑ σ : Fin r → Bool, (∏ j : Fin r, cB (σ j)) *
        ((ZMod.stdAddChar (∑ j : Fin r, mB (σ j) * f (k + s j)) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) := fun k => by
    have h1 : ∀ j : Fin r, (sineMask p (f (k + s j)) : ℂ) =
        ∑ b : Bool, cB b * (ZMod.stdAddChar (mB b * f (k + s j)) : ℂ) := fun j => by
      rw [Fintype.sum_bool, sineMask_eq_exp]; dsimp only [cB, mB]; simp
    simp_rw [h1, Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]; congr 2; rw [stdAddChar_sum_eq_prod]
  rw [Finset.sum_congr rfl fun k _ => hprod_exp' k, Finset.sum_comm]
  have hnorm_c : ∀ σ : Fin r → Bool, ‖∏ j : Fin r, cB (σ j)‖ = (1 / 2 : ℝ) ^ r := fun σ => by
    rw [norm_prod]
    have hc1 : ∀ j : Fin r, ‖cB (σ j)‖ = 1 / 2 := fun j => by
      cases σ j <;> simp [cB, Complex.norm_I]
    simp_rw [hc1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hterm_le : ∀ σ : Fin r → Bool, ‖∑ k ∈ U, (∏ j : Fin r, cB (σ j)) * ((ZMod.stdAddChar (∑ j : Fin r, mB (σ j) * f (k + s j)) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ))‖ ≤
      (1 / 2 : ℝ) ^ r * (C_pole * (r : ℝ) * Real.sqrt (p : ℝ)) := fun σ => by
    rw [← Finset.mul_sum, norm_mul, hnorm_c σ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact hRP hr s hs_inj α (fun j => mB (σ j)) fun j => by
      cases σ j
      · exact neg_ne_zero.mpr (halfFreq_ne_zero hp3)
      · exact halfFreq_ne_zero hp3
  calc ‖∑ σ : Fin r → Bool, _‖
      ≤ ∑ σ : Fin r → Bool, ((1 / 2 : ℝ) ^ r * (C_pole * (r : ℝ) * Real.sqrt (p : ℝ))) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => hterm_le σ)
    _ = ((2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r * (C_pole * (r : ℝ) * Real.sqrt (p : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    _ = C_pole * (r : ℝ) * Real.sqrt (p : ℝ) := by
        rw [← mul_assoc, ← mul_pow]; norm_num

/-- Fourier bound for the product of oscillatory minorant errors over any nonempty subset `J ⊆ Fin r`. -/
private lemma multichild_oscProd_fourier_le
    {p n r M₀ : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hM₀1 : 1 ≤ M₀) (hM₀p : M₀ < p)
    {f : ZMod n → ZMod p} {C_pole : ℝ} (_hC_nn : 0 ≤ C_pole)
    (hRP : HasRPoleCoordBound f C_pole)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s)
    {J : Finset (Fin r)} (hJ : J.Nonempty) (α : ZMod n) :
    ‖zmodFourier (fun k : ZMod n => ((∏ j ∈ J, (-absSinOsc M₀ (Real.pi * ((f (k + s j)).val : ℝ) / (p : ℝ))) : ℝ) : ℂ)) α‖ ≤
      (absSinMean M₀) ^ J.card * (J.card : ℝ) * (C_pole * Real.sqrt (p : ℝ) + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; have : NeZero n := ⟨hn.out.ne_zero⟩; set t := J.card; have ht : 0 < t := Finset.card_pos.mpr hJ
  let eJ : Fin t ≃ {j : Fin r // j ∈ J} := (Fintype.equivFinOfCardEq (by simp [t])).symm
  let sJ : Fin t → ZMod n := fun i => s (eJ i).1
  have hsJ_inj : Function.Injective sJ := hs_inj.comp (Subtype.val_injective.comp eJ.injective); set μ : ℝ := absSinMean M₀; have hμ_pos : 0 < μ := absSinMean_pos hM₀1
  let w : ZMod n → ℝ := fun k => ∏ j ∈ J, (-absSinOsc M₀ (Real.pi * ((f (k + s j)).val : ℝ) / (p : ℝ)))
  have hw_rew : ∀ k : ZMod n,
      (w k : ℂ) = ∏ i : Fin t, ((-absSinOsc M₀ (Real.pi * ((f (k + sJ i)).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := fun k => by
    dsimp only [w, sJ]; rw [Complex.ofReal_prod, ← Finset.prod_attach J]
    exact (Fintype.prod_equiv eJ _ _ fun _ => rfl).symm
  let U := Finset.univ.filter (fun k : ZMod n => ∀ i : Fin t, k + sJ i ≠ 0)
  unfold zmodFourier
  rw [← Finset.sum_sdiff (Finset.filter_subset (fun k : ZMod n => ∀ i : Fin t, k + sJ i ≠ 0) Finset.univ)]
  -- 1. Bad points `univ \ U`: at most `t` points, each bounded by `μ ^ t`.
  have hbad_card : (Finset.univ \ U).card ≤ t := by
    have hsub : Finset.univ \ U ⊆ Finset.univ.image (fun i : Fin t => -sJ i) := by
      intro k hk
      have hnot : ¬ ∀ i : Fin t, k + sJ i ≠ 0 := fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at hnot; rcases hnot with ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left hi).symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hbad_le : ‖∑ k ∈ Finset.univ \ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ ≤ μ ^ t * (t : ℝ) := by
    calc ‖_‖ ≤ ∑ k ∈ Finset.univ \ U, ‖(w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.univ \ U, μ ^ t := Finset.sum_le_sum fun k _ => by
          rw [norm_mul, norm_addChar_eq_one (ZMod.stdAddChar (N := n)), mul_one, Complex.norm_real, Real.norm_eq_abs]; dsimp only [w]; rw [Finset.abs_prod]
          calc ∏ j ∈ J, |-absSinOsc M₀ (Real.pi * ((f (k + s j)).val : ℝ) / (p : ℝ))|
              ≤ ∏ _j ∈ J, μ := prod_le_prod_of_nonneg J (fun _ _ => abs_nonneg _) fun j _ => by
                rw [abs_neg]; exact absSinOsc_abs_le_mean _
            _ = μ ^ t := by rw [Finset.prod_const]
      _ = ((Finset.univ \ U).card : ℝ) * μ ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (t : ℝ) * μ ^ t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbad_card) (by positivity)
      _ = μ ^ t * (t : ℝ) := mul_comm _ _
  -- 2. Good points `U`: expand each `-absSinOsc` into `2 * M₀` nonzero exponential frequencies.
  let idxType := {m : ℕ // m ∈ Finset.Icc 1 M₀} × Bool
  let cI : idxType → ℂ := fun u => -(((2 / Real.pi) * (4 * (u.1.1 : ℝ) ^ 2 - 1)⁻¹ : ℝ) : ℂ)
  let mI : idxType → ZMod p := fun u => if u.2 then (u.1.1 : ZMod p) else -(u.1.1 : ZMod p)
  have hmI_ne : ∀ u : idxType, mI u ≠ 0 := fun ⟨⟨m, hm⟩, b⟩ => by
    have hm' := Finset.mem_Icc.mp hm
    have hm_ne : (m : ZMod p) ≠ 0 := fun h0 => by
      have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0; have := Nat.le_of_dvd (by omega) hdvd; omega
    cases b <;> [exact neg_ne_zero.mpr hm_ne; exact hm_ne]
  have hsingle_exp : ∀ x : ZMod p, ((-absSinOsc M₀ (Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
      ∑ u : idxType, cI u * (ZMod.stdAddChar (mI u * x) : ℂ) := fun x => by
    rw [Fintype.sum_prod_type]
    have hsum_b : ∀ m : {m : ℕ // m ∈ Finset.Icc 1 M₀},
        ∑ b : Bool, cI (m, b) * (ZMod.stdAddChar (mI (m, b) * x) : ℂ) =
        -(((4 / Real.pi) * (Real.cos (2 * (m.1 : ℝ) * (Real.pi * (x.val : ℝ) / (p : ℝ))) /
          (4 * (m.1 : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := fun m => by
      rw [Fintype.sum_bool]; dsimp only [cI, mI]; simp only [↓reduceIte, Bool.false_eq_true]; have hc := cos_two_pi_eq_stdAddChar_s3 (p := p) m.1 x
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_ofNat]; rw [hc]; simp only [div_eq_mul_inv]; ring
    simp_rw [hsum_b, Finset.sum_neg_distrib]; unfold absSinOsc; push_cast; rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 M₀)]; rfl
  have hL1_cI : ∑ u : idxType, ‖cI u‖ = μ := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ m : {m : ℕ // m ∈ Finset.Icc 1 M₀},
        ∑ b : Bool, ‖cI (m, b)‖ = (4 / Real.pi) * (4 * (m.1 : ℝ) ^ 2 - 1)⁻¹ := fun m => by
      have hm1 : (1 : ℝ) ≤ (m.1 : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp m.2).1; have hden : 0 < 4 * (m.1 : ℝ) ^ 2 - 1 := by nlinarith
      have hc : ‖cI (m, true)‖ = (2 / Real.pi) * (4 * (m.1 : ℝ) ^ 2 - 1)⁻¹ := by
        dsimp only [cI]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [Fintype.sum_bool]; change ‖cI (m, true)‖ + ‖cI (m, true)‖ = _; rw [hc]; ring
    simp_rw [hterm, ← Finset.mul_sum]; have h0 := absSinOsc_zero M₀; unfold absSinOsc at h0
    have hsum_att : (∑ i : {m : ℕ // m ∈ Finset.Icc 1 M₀}, (4 * (i.1 : ℝ) ^ 2 - 1)⁻¹) =
        ∑ m ∈ Finset.Icc 1 M₀, (4 * (m : ℝ) ^ 2 - 1)⁻¹ :=
      Finset.sum_attach (Finset.Icc 1 M₀) (fun m => (4 * (m : ℝ) ^ 2 - 1)⁻¹)
    rw [hsum_att]; simpa only [mul_zero, Real.cos_zero, one_div] using h0
  have hgood_eq : ∑ k ∈ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) = ∑ g : Fin t → idxType, (∏ i : Fin t, cI (g i)) *
        ∑ k ∈ U, (ZMod.stdAddChar (∑ i : Fin t, mI (g i) * f (k + sJ i)) : ℂ) *
          (ZMod.stdAddChar (α * k) : ℂ) := by
    have hk_exp : ∀ k ∈ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) = ∑ g : Fin t → idxType, (∏ i : Fin t, cI (g i)) *
          ((ZMod.stdAddChar (∑ i : Fin t, mI (g i) * f (k + sJ i)) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) := fun k _ => by
      rw [hw_rew k]; simp_rw [hsingle_exp, Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]; congr 2; rw [stdAddChar_sum_eq_prod]
    rw [Finset.sum_congr rfl hk_exp, Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
  have hgood_le : ‖∑ k ∈ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ ≤
      μ ^ t * (t : ℝ) * (C_pole * Real.sqrt (p : ℝ)) := by
    rw [hgood_eq]
    have hps : (∑ g : Fin t → idxType, ∏ i : Fin t, ‖cI (g i)‖) = (∑ u : idxType, ‖cI u‖) ^ t := by
      have h := (Fintype.prod_sum (fun (_ : Fin t) (u : idxType) => ‖cI u‖)).symm
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h; exact h
    calc ‖_‖ ≤ ∑ g : Fin t → idxType, (∏ i : Fin t, ‖cI (g i)‖) * (C_pole * (t : ℝ) * Real.sqrt (p : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => by
            rw [norm_mul, norm_prod]
            exact mul_le_mul_of_nonneg_left (hRP ht sJ hsJ_inj α (fun i => mI (g i)) (fun i => hmI_ne (g i))) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ = (∑ g : Fin t → idxType, ∏ i : Fin t, ‖cI (g i)‖) * (C_pole * (t : ℝ) * Real.sqrt (p : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = (∑ u : idxType, ‖cI u‖) ^ t * (C_pole * (t : ℝ) * Real.sqrt (p : ℝ)) := by rw [hps]
      _ = μ ^ t * (t : ℝ) * (C_pole * Real.sqrt (p : ℝ)) := by rw [hL1_cI]; ring
  calc ‖(∑ k ∈ Finset.univ \ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) +
          ∑ k ∈ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖
      ≤ ‖∑ k ∈ Finset.univ \ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ +
        ‖∑ k ∈ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ := norm_add_le _ _
    _ ≤ μ ^ t * (t : ℝ) + μ ^ t * (t : ℝ) * (C_pole * Real.sqrt (p : ℝ)) := add_le_add hbad_le hgood_le
    _ = μ ^ t * (t : ℝ) * (C_pole * Real.sqrt (p : ℝ) + 1) := by ring

/-- **Unconditional Raw Unweighted `±1` `r`-Child XOR-Parity Bias & Direct Spectral Norm Bound:**
For ANY `r ≥ 1`, injective shifts `s : Fin r → ZMod n`, and `z_cnt` bounding `#{k ≠ 0 : f k = 0}`,
EVERY Fourier coefficient (including `α = 0`, giving the literal quantitative `r`-child XOR bias)
AND the direct `±1` sign-matrix spectral norm obey:
`‖S_r‖_op ≤ r * (1 + z_cnt) + C_pole * r * √p * ((2 / π) ln p + 1)^r`.
(Quantitative bound only — nontrivial while the RHS is `< n`, e.g. `r ≤ 17` for `y_parity` on
`secp256k1` and `r ≤ 32` on `NIST P-521`; exact statistical independence is impossible over a
prime-order group and at `r = n` the all-shift XOR is constant.) -/
theorem multichild_raw_xor_fourier_and_opNorm
    {p n r z_cnt : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    {f : ZMod n → ZMod p}
    (hz : (((Finset.univ : Finset (ZMod n)).erase 0).filter fun k => f k = 0).card ≤ z_cnt)
    {C_pole : ℝ} (hC_nn : 0 ≤ C_pole) (hRP : HasRPoleCoordBound f C_pole)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s) :
    let B_raw : ℝ := (r : ℝ) * (1 + (z_cnt : ℝ)) +
      C_pole * (r : ℝ) * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1) ^ r
    (∀ α : ZMod n, ‖zmodFourier (fun k : ZMod n => ((boolSign (bip32XorParity s f k) : ℝ) : ℂ)) α‖ ≤ B_raw) ∧
    HasOpNormLe (boolSignMatrix (bip32XorMatrix s f)) B_raw := by
  intro B_raw; have : NeZero p := ⟨hp.out.ne_zero⟩; have : NeZero n := ⟨hn.out.ne_zero⟩; have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)); have hB_nn : 0 ≤ B_raw := by dsimp only [B_raw]; positivity
  have hfour : ∀ α : ZMod n,
      ‖zmodFourier (fun k : ZMod n => ((boolSign (bip32XorParity s f k) : ℝ) : ℂ)) α‖ ≤ B_raw := fun α => by
    unfold zmodFourier
    let U := Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0)
    let U0 := U.filter (fun k : ZMod n => ∀ j : Fin r, f (k + s j) ≠ 0)
    let w : ZMod n → ℝ := fun k => (boolSign (bip32XorParity s f k) : ℝ)
    let w_odd : ZMod n → ℝ := fun k => ∏ j : Fin r, oddParitySign p (f (k + s j))
    have hbool_eq_odd : ∀ t : ZMod p, t ≠ 0 → (boolSign (decide (t.val % 2 = 1)) : ℝ) = oddParitySign p t := fun t ht => by
      simp only [oddParitySign, ht, ↓reduceIte]; unfold boolSign
      rcases Nat.even_or_odd t.val with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : t.val % 2 = 0 := by omega
        simp only [hmod, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]; rw [hm, ← two_mul, pow_mul]; norm_num
      · have hmod : t.val % 2 = 1 := by omega
        simp only [hmod, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]; rw [hm, pow_succ, pow_mul]; norm_num
    have hbad1_card : (Finset.univ \ U).card ≤ r := by
      have hsub : Finset.univ \ U ⊆ Finset.univ.image (fun j : Fin r => -s j) := by
        intro k hk
        have hnot : ¬ ∀ j : Fin r, k + s j ≠ 0 := fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        push Not at hnot; rcases hnot with ⟨j, hj⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left hj).symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hbad2_card : (U \ U0).card ≤ r * z_cnt := by
      let Z0 := ((Finset.univ : Finset (ZMod n)).erase 0).filter fun u => f u = 0
      have hsub : U \ U0 ⊆ Finset.univ.biUnion (fun j : Fin r => Z0.image (fun u => u - s j)) := by
        intro k hk; have hkU := (Finset.mem_sdiff.mp hk).1
        have hnot : ¬ ∀ j : Fin r, f (k + s j) ≠ 0 := fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨hkU, h⟩)
        push Not at hnot; rcases hnot with ⟨j, hj⟩
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨k + s j, ?_, by ring⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hkU).2 j, Finset.mem_univ _⟩, hj⟩
      calc (U \ U0).card ≤ (Finset.univ.biUnion (fun j : Fin r => Z0.image (fun u => u - s j))).card := Finset.card_le_card hsub
        _ ≤ ∑ j : Fin r, (Z0.image (fun u => u - s j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin r, z_cnt := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans hz
        _ = r * z_cnt := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hdiff_eq : ∑ k : ZMod n, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) = (∑ k ∈ Finset.univ \ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) +
        (∑ k ∈ U \ U0, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) +
        ∑ k ∈ U, (w_odd k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0) Finset.univ)]
      have hU_split : ∑ k ∈ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) = (∑ k ∈ U \ U0, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) +
          ∑ k ∈ U, (w_odd k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) := by
        rw [← Finset.sum_sdiff (Finset.filter_subset (fun k : ZMod n => ∀ j : Fin r, f (k + s j) ≠ 0) U)]
        congr 1
        symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun k : ZMod n => ∀ j : Fin r, f (k + s j) ≠ 0) U)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          congr 1; norm_cast; dsimp only [w, w_odd, bip32XorParity]; rw [boolSign_finXor]
          exact Finset.prod_congr rfl fun j _ => (hbool_eq_odd _ ((Finset.mem_filter.mp hk).2 j)).symm
        · intro k hkU hk0
          have hex : ∃ j : Fin r, f (k + s j) = 0 := by
            by_contra h; push Not at h; exact hk0 (Finset.mem_filter.mpr ⟨hkU, h⟩)
          rcases hex with ⟨j, hj⟩
          have hw0 : w_odd k = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [oddParitySign, hj]); rw [hw0, Complex.ofReal_zero, zero_mul]
      rw [hU_split]; ring
    have hw_norm1 : ∀ k : ZMod n, ‖(w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ = 1 := fun k => by
      rw [norm_mul, norm_addChar_eq_one (ZMod.stdAddChar (N := n)), mul_one, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [w]; cases bip32XorParity s f k <;> simp [boolSign]
    have hB1 : ‖∑ k ∈ Finset.univ \ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ ≤ (r : ℝ) := by
      calc ‖_‖ ≤ ∑ k ∈ Finset.univ \ U, ‖(w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ := norm_sum_le _ _
        _ = ((Finset.univ \ U).card : ℝ) := by simp_rw [hw_norm1]; simp
        _ ≤ (r : ℝ) := Nat.cast_le.mpr hbad1_card
    have hB2 : ‖∑ k ∈ U \ U0, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ ≤ (r : ℝ) * (z_cnt : ℝ) := by
      calc ‖_‖ ≤ ∑ k ∈ U \ U0, ‖(w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ := norm_sum_le _ _
        _ = ((U \ U0).card : ℝ) := by simp_rw [hw_norm1]; simp
        _ ≤ (r : ℝ) * (z_cnt : ℝ) := by exact_mod_cast hbad2_card
    let cF : ZMod p → ℂ := zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ))
    have hcF0 : cF 0 = 0 := by unfold cF zmodNormFourier zmodFourier; rw [oddParitySign_dft_exact hp_odd hp3 0]; simp
    let nzType := {ξ : ZMod p // ξ ≠ 0}
    have hodd_inv : ∀ x : ZMod p, (oddParitySign p x : ℂ) =
        ∑ ξ : nzType, cF ξ.1 * (ZMod.stdAddChar ((-ξ.1) * x) : ℂ) := fun x => by
      rw [zmod_fourier_inversion (fun t : ZMod p => (oddParitySign p t : ℂ)) x]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
      change cF 0 * _ + _ = _; rw [hcF0, zero_mul, zero_add]
      refine Finset.sum_bij (fun ξ hξ => (⟨ξ, Finset.ne_of_mem_erase hξ⟩ : nzType)) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ξ _ => ⟨ξ.1, Finset.mem_erase.mpr ⟨ξ.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    have hodd_sum_eq : ∑ k ∈ U, (w_odd k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) = ∑ m : Fin r → nzType, (∏ j : Fin r, cF (m j).1) *
          ∑ k ∈ U, (ZMod.stdAddChar (∑ j : Fin r, (-(m j).1) * f (k + s j)) : ℂ) *
            (ZMod.stdAddChar (α * k) : ℂ) := by
      have hk_exp : ∀ k ∈ U, (w_odd k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) = ∑ m : Fin r → nzType, (∏ j : Fin r, cF (m j).1) *
            ((ZMod.stdAddChar (∑ j : Fin r, (-(m j).1) * f (k + s j)) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) := fun k _ => by
        dsimp only [w_odd]; rw [Complex.ofReal_prod]; simp_rw [hodd_inv, Fintype.prod_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.prod_mul_distrib, mul_assoc]; congr 2; rw [stdAddChar_sum_eq_prod]
      rw [Finset.sum_congr rfl hk_exp, Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    have hL1_nz : ∑ ξ : nzType, ‖cF ξ.1‖ ≤ (2 / Real.pi) * Real.log (p : ℝ) + 1 := by
      have heq : ∑ ξ : nzType, ‖cF ξ.1‖ = ∑ ξ : ZMod p, ‖cF ξ‖ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), hcF0, norm_zero, zero_add]
        exact (Finset.sum_bij (fun ξ hξ => (⟨ξ, Finset.ne_of_mem_erase hξ⟩ : nzType)) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ξ _ => ⟨ξ.1, Finset.mem_erase.mpr ⟨ξ.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun _ _ => rfl)).symm
      rw [heq]; exact oddParitySign_fourier_L1_le hp_odd hp3
    have hB3 : ‖∑ k ∈ U, (w_odd k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ ≤
        C_pole * (r : ℝ) * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1) ^ r := by
      rw [hodd_sum_eq]
      have hps : (∑ m : Fin r → nzType, ∏ j : Fin r, ‖cF (m j).1‖) = (∑ ξ : nzType, ‖cF ξ.1‖) ^ r := by
        have h := (Fintype.prod_sum (fun (_ : Fin r) (ξ : nzType) => ‖cF ξ.1‖)).symm
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h; exact h
      calc ‖_‖ ≤ ∑ m : Fin r → nzType, (∏ j : Fin r, ‖cF (m j).1‖) * (C_pole * (r : ℝ) * Real.sqrt (p : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
              rw [norm_mul, norm_prod]
              exact mul_le_mul_of_nonneg_left (hRP hr s hs_inj α (fun j => -(m j).1) (fun j => neg_ne_zero.mpr (m j).2)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        _ = (∑ m : Fin r → nzType, ∏ j : Fin r, ‖cF (m j).1‖) * (C_pole * (r : ℝ) * Real.sqrt (p : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = (∑ ξ : nzType, ‖cF ξ.1‖) ^ r * (C_pole * (r : ℝ) * Real.sqrt (p : ℝ)) := by rw [hps]
        _ ≤ ((2 / Real.pi) * Real.log (p : ℝ) + 1) ^ r * (C_pole * (r : ℝ) * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hL1_nz r) (by positivity)
        _ = C_pole * (r : ℝ) * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1) ^ r := mul_comm _ _
    rw [hdiff_eq]
    calc ‖_‖ ≤ ‖∑ k ∈ Finset.univ \ U, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ +
              ‖∑ k ∈ U \ U0, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ +
              ‖∑ k ∈ U, (w_odd k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (r : ℝ) + (r : ℝ) * (z_cnt : ℝ) +
          C_pole * (r : ℝ) * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1) ^ r :=
          add_le_add (add_le_add hB1 hB2) hB3
      _ = B_raw := by dsimp only [B_raw]; ring
  refine ⟨hfour, ?_⟩
  have hmat : boolSignMatrix (bip32XorMatrix s f) =
      hankelMatrix (fun k : ZMod n => (boolSign (bip32XorParity s f k) : ℝ)) := by ext a c; rfl
  rw [hmat]; exact hankelMatrix_hasOpNormLe_of_fourier_le _ hB_nn hfour

/-! ### 3C. Universal `r`-Child Product-Witness & Product-Minorant Master Floors -/

private lemma sum_card_powerset_fin (r : ℕ) :
    ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset, J.card = r * 2 ^ (r - 1) := by
  have h1 : ∀ J : Finset (Fin r), J.card = ∑ j : Fin r, if j ∈ J then 1 else 0 := fun J => by simp
  simp_rw [h1]; rw [Finset.sum_comm]
  have h2 : ∀ j : Fin r,
      ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset, (if j ∈ J then 1 else 0) = 2 ^ (r - 1) := fun j => by
    rw [Finset.sum_boole, Nat.cast_id]
    have hcard : ((Finset.univ : Finset (Fin r)).powerset.filter fun J => j ∈ J).card =
        ((Finset.univ : Finset (Fin r)).erase j).powerset.card := by
      refine Finset.card_bij (fun J _ => J.erase j) ?_ ?_ ?_
      · intro J _; rw [Finset.mem_powerset]; intro x hx; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      · intro J₁ hJ₁ J₂ hJ₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hJ₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hJ₂).2, heq]
      · intro S hS
        have hjS : j ∉ S := fun hm => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hm)).1 rfl
        exact ⟨insert j S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_insert_self j S⟩, Finset.erase_insert hjS⟩
    rw [hcard, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `[BREAKTHROUGH — FRONT B]` **Universal `r`-Child BIP-32 XOR-Parity Master Floor Theorem (ALL `r ≥ 1`!):**
For ANY odd prime `p`, odd prime `n`, coordinate map `f : ZMod n → ZMod p` (`f 0 = 0`) satisfying
`HasRPoleCoordBound f C_pole`, ANY `r ≥ 1`, ANY injective public child tweaks `s : Fin r → ZMod n`,
ANY minorant truncation `1 ≤ M₀ < p`, and ANY bit-width `1 ≤ b` with `2^b ≤ n`:
setting `μ := absSinMean M₀`, `μ_r := μ ^ r`, `B_M := C_pole * r * √p`, and
`B_E := μ_r * r * 2^(r - 1) * (C_pole * √p + 1)`:
1. Full-group `signRank`: `μ_r * n ≤ signRank (boolSignMatrix F_full) * (B_M + B_E)`;
2. Full-group `UPP`: `∀ P, P.Computes F_full → Nat.clog 2 (signRank (boolSignMatrix F_full)) ≤ P.depth`;
3. `Cube b` `signRank`: `μ_r * 2^b ≤ signRank (boolSignMatrix F_cube) * (B_M + B_E)`;
4. `Cube b` `UPP`: `∀ P, P.Computes F_cube → Nat.clog 2 (signRank (boolSignMatrix F_cube)) ≤ P.depth`;
5. `Cube b` `THR_W ∘ RealLTF`: whenever `B_M + B_E < μ_r * 2^b`,
   `μ_r * 2^b - B_E ≤ C.weightSum * (stairConst (2^b) + 1) * B_M`! -/
theorem multichild_bip32_xor_master_floors
    {p n r : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime]
    (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    {f : ZMod n → ZMod p} (hf0 : f 0 = 0)
    {C_pole : ℝ} (hC_nn : 0 ≤ C_pole) (hRP : HasRPoleCoordBound f C_pole)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s)
    {M₀ b : ℕ} (hM₀1 : 1 ≤ M₀) (hM₀p : M₀ < p) (hbn : 2 ^ b ≤ n) :
    let μ_r : ℝ := (absSinMean M₀) ^ r; let B_M : ℝ := C_pole * (r : ℝ) * Real.sqrt (p : ℝ)
    let B_E : ℝ := μ_r * (r : ℝ) * ((2 : ℝ) ^ (r - 1)) * (C_pole * Real.sqrt (p : ℝ) + 1); let F_full : ZMod n → ZMod n → Bool := bip32XorMatrix s f
    let F_cube : Cube b → Cube b → Bool := bip32XorMatrixBits s f
    (μ_r * (n : ℝ) ≤ (signRank (boolSignMatrix F_full) : ℝ) * (B_M + B_E)) ∧
    (∀ P : UPPProtocol (ZMod n) (ZMod n), P.Computes F_full → Nat.clog 2 (signRank (boolSignMatrix F_full)) ≤ P.depth) ∧
    (μ_r * ((2 : ℝ) ^ b) ≤ (signRank (boolSignMatrix F_cube) : ℝ) * (B_M + B_E)) ∧
    (∀ P : UPPProtocol (Cube b) (Cube b), P.Computes F_cube → Nat.clog 2 (signRank (boolSignMatrix F_cube)) ≤ P.depth) ∧
    (B_M + B_E < μ_r * ((2 : ℝ) ^ b) →
      ∀ {s_g : ℕ} (C : ThrOfLTF s_g (Cube b) (Cube b)),
        (∀ u v, C.eval u v = F_cube u v) →
        μ_r * ((2 : ℝ) ^ b) - B_E ≤
          (C.weightSum : ℝ) * (stairConst (2 ^ b) + 1) * B_M) := by
  intro μ_r B_M B_E F_full F_cube; have : NeZero p := ⟨hp.out.ne_zero⟩; have : NeZero n := ⟨hn.out.ne_zero⟩; have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  set μ : ℝ := absSinMean M₀; have hμ_pos : 0 < μ := absSinMean_pos hM₀1; have hμr_pos : 0 < μ_r := pow_pos hμ_pos r; have hBM_nn : 0 ≤ B_M := by positivity
  have hBE_nn : 0 ≤ B_E := by positivity
  -- 1. Product-sine witness `M_full` with `HasOpNormLe M_full B_M`.
  let w_sin : ZMod n → ℝ := fun k => ∏ j : Fin r, sineMask p (f (k + s j))
  let M_full : Matrix (ZMod n) (ZMod n) ℝ := hankelMatrix w_sin
  have hM_op : HasOpNormLe M_full B_M := hankelMatrix_hasOpNormLe_of_fourier_le w_sin hBM_nn fun α => multichild_sineProd_fourier_le hp3 hr hf0 hC_nn hRP s hs_inj α
  -- 2. Product-minorant error `E_full(a, c) = ∏_j L_j - μ^r` with `HasOpNormLe E_full B_E`.
  let A_osc : ZMod n → Fin r → ℝ := fun k j => -absSinOsc M₀ (Real.pi * ((f (k + s j)).val : ℝ) / (p : ℝ))
  let w_err : ZMod n → ℝ := fun k =>
    ∑ J ∈ ((Finset.univ : Finset (Fin r)).powerset.erase ∅), μ ^ (r - J.card) * ∏ j ∈ J, A_osc k j
  let E_full : Matrix (ZMod n) (ZMod n) ℝ := hankelMatrix w_err
  have hprod_dec : ∀ k : ZMod n,
      ∏ j : Fin r, absSinMinorant M₀ (Real.pi * ((f (k + s j)).val : ℝ) / (p : ℝ)) = μ_r + w_err k := fun k => by
    have hL : ∀ j : Fin r, absSinMinorant M₀ (Real.pi * ((f (k + s j)).val : ℝ) / (p : ℝ)) = A_osc k j + μ := fun j => by
      unfold absSinMinorant; dsimp only [A_osc, μ]; ring
    simp_rw [hL, Finset.prod_add]; rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.empty_subset _))]; congr 1
    · simp [μ_r, μ]
    · refine Finset.sum_congr rfl fun J hJ => ?_
      rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hE_op : HasOpNormLe E_full B_E := by
    refine hankelMatrix_hasOpNormLe_of_fourier_le w_err hBE_nn fun α => ?_
    unfold zmodFourier
    have hswap : ∑ k : ZMod n, (w_err k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) = ∑ J ∈ ((Finset.univ : Finset (Fin r)).powerset.erase ∅), ((μ ^ (r - J.card) : ℝ) : ℂ) *
            zmodFourier (fun k : ZMod n => ((∏ j ∈ J, A_osc k j : ℝ) : ℂ)) α := by
      have hk : ∀ k : ZMod n, (w_err k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) = ∑ J ∈ ((Finset.univ : Finset (Fin r)).powerset.erase ∅),
            ((μ ^ (r - J.card) : ℝ) : ℂ) * (((∏ j ∈ J, A_osc k j : ℝ) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) := fun k => by
        dsimp only [w_err]; rw [Complex.ofReal_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun J _ => by rw [Complex.ofReal_mul, mul_assoc]
      rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_comm]
      exact Finset.sum_congr rfl fun J _ => by unfold zmodFourier; rw [← Finset.mul_sum]
    rw [hswap]
    have hsum_J : ∑ J ∈ ((Finset.univ : Finset (Fin r)).powerset.erase ∅), (J.card : ℝ) =
        (r : ℝ) * ((2 : ℝ) ^ (r - 1)) := by
      have hnat : ∑ J ∈ ((Finset.univ : Finset (Fin r)).powerset.erase ∅), J.card = r * 2 ^ (r - 1) := by
        have h := sum_card_powerset_fin r; rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.empty_subset _)), Finset.card_empty, zero_add] at h; exact h
      exact_mod_cast hnat
    calc ‖_‖ ≤ ∑ J ∈ ((Finset.univ : Finset (Fin r)).powerset.erase ∅),
            μ_r * (J.card : ℝ) * (C_pole * Real.sqrt (p : ℝ) + 1) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun J hJ => by
            have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hJ); have hJle : J.card ≤ r := (Finset.card_le_univ J).trans (by simp)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hμ_pos _)]; have hosc := multichild_oscProd_fourier_le hM₀1 hM₀p hC_nn hRP s hs_inj hJne α
            calc μ ^ (r - J.card) * ‖zmodFourier (fun k => ((∏ j ∈ J, A_osc k j : ℝ) : ℂ)) α‖
                ≤ μ ^ (r - J.card) * (μ ^ J.card * (J.card : ℝ) * (C_pole * Real.sqrt (p : ℝ) + 1)) := mul_le_mul_of_nonneg_left hosc (by positivity)
              _ = μ_r * (J.card : ℝ) * (C_pole * Real.sqrt (p : ℝ) + 1) := by
                  have hpow : μ ^ (r - J.card) * μ ^ J.card = μ_r := by
                    rw [← pow_add, Nat.sub_add_cancel hJle]
                  calc _ = (μ ^ (r - J.card) * μ ^ J.card) * (J.card : ℝ) * (C_pole * Real.sqrt (p : ℝ) + 1) := by ring
                    _ = _ := by rw [hpow])
      _ = μ_r * (∑ J ∈ ((Finset.univ : Finset (Fin r)).powerset.erase ∅), (J.card : ℝ)) *
          (C_pole * Real.sqrt (p : ℝ) + 1) := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = B_E := by rw [hsum_J]; dsimp only [B_E]; ring
  -- 3. Pointwise sign agreement and product-minorant inequality.
  have hprod_abs : ∀ k : ZMod n, w_sin k * (boolSign (bip32XorParity s f k) : ℝ) = ∏ j : Fin r, |Real.sin (Real.pi * ((f (k + s j)).val : ℝ) / (p : ℝ))| ∧
      |w_sin k| = ∏ j : Fin r, |Real.sin (Real.pi * ((f (k + s j)).val : ℝ) / (p : ℝ))| := fun k => by
    constructor
    · dsimp only [w_sin, bip32XorParity]; rw [boolSign_finXor, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => (sineMask_sign_and_abs hp_odd (f (k + s j))).2.1
    · dsimp only [w_sin]; rw [Finset.abs_prod]
      exact Finset.prod_congr rfl fun j _ => (sineMask_sign_and_abs hp_odd (f (k + s j))).2.2
  have hnn_full : ∀ a c : ZMod n, 0 ≤ M_full a c * boolSignMatrix F_full a c := fun a c => by
    change 0 ≤ w_sin (a + c) * (boolSign (bip32XorParity s f (a + c)) : ℝ)
    rw [(hprod_abs (a + c)).1]; exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hdec_full : ∀ a c : ZMod n, μ_r + E_full a c ≤ M_full a c * boolSignMatrix F_full a c := fun a c => by
    change μ_r + w_err (a + c) ≤ w_sin (a + c) * (boolSign (bip32XorParity s f (a + c)) : ℝ)
    rw [← hprod_dec (a + c), (hprod_abs (a + c)).1]
    exact prod_le_prod_of_nonneg Finset.univ (fun j _ => (absSinMinorant_bounds M₀ _).1) (fun j _ => (absSinMinorant_bounds M₀ _).2)
  -- 4. Submatrix restriction to `Cube b × Cube b` and assembly of all 5 floors.
  let ι : Cube b → ZMod n := cubeToZMod n b; have hι : Function.Injective ι := cubeToZMod_injective hbn; let M_cube : Matrix (Cube b) (Cube b) ℝ := M_full.submatrix ι ι
  let E_cube : Matrix (Cube b) (Cube b) ℝ := E_full.submatrix ι ι; have hM_cube_op : HasOpNormLe M_cube B_M := hasOpNormLe_submatrix_inj hM_op hι hι
  have hE_cube_op : HasOpNormLe E_cube B_E := hasOpNormLe_submatrix_inj hE_op hι hι
  refine ⟨?_, fun P hP => upp_ge_log_signRank P F_full hP, ?_, fun P hP => upp_ge_log_signRank P F_cube hP, ?_⟩
  · have hF := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F_full)
      hμr_pos hM_op hE_op hnn_full hdec_full
    have hcard : Real.sqrt ((Fintype.card (ZMod n) : ℝ) * (Fintype.card (ZMod n) : ℝ)) = (n : ℝ) := by
      rw [ZMod.card, Real.sqrt_mul_self (Nat.cast_nonneg n)]
    rwa [hcard] at hF
  · have hF := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F_cube)
      hμr_pos hM_cube_op hE_cube_op (fun u v => hnn_full (ι u) (ι v)) (fun u v => hdec_full (ι u) (ι v))
    have hcard : Real.sqrt ((Fintype.card (Cube b) : ℝ) * (Fintype.card (Cube b) : ℝ)) = (2 : ℝ) ^ b := by
      simp [Cube, Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)]
    rwa [hcard] at hF
  · intro hgap s_g C hC
    have hagree : ∀ u v : Cube b, 0 ≤ M_cube u v * (boolSign (C.eval u v) : ℝ) := fun u v => by
      rw [hC u v]; exact hnn_full (ι u) (ι v)
    have hcard_cube : (Fintype.card (Cube b) : ℝ) = (2 : ℝ) ^ b := by simp [Cube]
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hE_sum : |∑ u : Cube b, ∑ v : Cube b, E_cube u v| ≤ B_E * ((2 : ℝ) ^ b) := by
      have hb := bilinear_abs_le_of_hasOpNormLe hE_cube_op (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      simpa only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard_cube, mul_assoc, ← Real.sqrt_mul h2b_pos.le, Real.sqrt_mul_self h2b_pos.le] using hb
    have hM_sum : |∑ u : Cube b, ∑ v : Cube b, M_cube u v| ≤ B_M * ((2 : ℝ) ^ b) := by
      have hb := bilinear_abs_le_of_hasOpNormLe hM_cube_op (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      simpa only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard_cube, mul_assoc, ← Real.sqrt_mul h2b_pos.le, Real.sqrt_mul_self h2b_pos.le] using hb
    have hmass_low : μ_r * ((2 : ℝ) ^ b) ^ 2 - B_E * ((2 : ℝ) ^ b) ≤
        ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| := by
      have hpt : ∀ u v : Cube b, μ_r + E_cube u v ≤ |M_cube u v| := fun u v => by
        have h1 := hdec_full (ι u) (ι v)
        change μ_r + E_cube u v ≤ w_sin (ι u + ι v) * (boolSign (bip32XorParity s f (ι u + ι v)) : ℝ) at h1
        rw [(hprod_abs (ι u + ι v)).1, ← (hprod_abs (ι u + ι v)).2] at h1; exact h1
      have hsum_pt : μ_r * ((2 : ℝ) ^ b) ^ 2 + ∑ u : Cube b, ∑ v : Cube b, E_cube u v ≤
          ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| := by
        calc _ = ∑ u : Cube b, ∑ v : Cube b, (μ_r + E_cube u v) := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_cube]; ring
          _ ≤ _ := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
      linarith [(abs_le.mp hE_sum).1]
    have hbias_lt : |∑ u : Cube b, ∑ v : Cube b, M_cube u v| < ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| := by
      have h1 : (B_M + B_E) * ((2 : ℝ) ^ b) < μ_r * ((2 : ℝ) ^ b) * ((2 : ℝ) ^ b) := mul_lt_mul_of_pos_right hgap h2b_pos; nlinarith
    have htrue : ∃ u₁ v₁ : Cube b, C.eval u₁ v₁ = true := by
      by_contra hno; push Not at hno
      have hall : ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| = ∑ u : Cube b, ∑ v : Cube b, M_cube u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          have h1 := hagree u v; rw [Bool.eq_false_iff.mpr (hno u v)] at h1
          simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, mul_one] at h1; exact abs_of_nonneg h1
      linarith [le_abs_self (∑ u : Cube b, ∑ v : Cube b, M_cube u v)]
    have hfalse : ∃ u₀ v₀ : Cube b, C.eval u₀ v₀ = false := by
      by_contra hno; push Not at hno
      have hall : ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| = -(∑ u : Cube b, ∑ v : Cube b, M_cube u v) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
        cases h : C.eval u v
        · exact absurd h (hno u v)
        · have h1 := hagree u v; rw [h] at h1
          simp only [boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at h1; exact abs_of_nonpos (by linarith)
      linarith [neg_le_abs (∑ u : Cube b, ∑ v : Cube b, M_cube u v)]
    have hfl := weighted_partial_thrOfLTF_weightSum_floor C hM_cube_op hagree htrue hfalse; have hcard_nat : Fintype.card (Cube b) = 2 ^ b := by simp [Cube]
    rw [hcard_nat] at hfl
    have hsqrt : Real.sqrt (((2 ^ b : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ)) = (2 : ℝ) ^ b := by
      push_cast; exact Real.sqrt_mul_self h2b_pos.le
    rw [hsqrt] at hfl
    have hcomb : (μ_r * ((2 : ℝ) ^ b) - B_E) * ((2 : ℝ) ^ b) ≤
        ((C.weightSum : ℝ) * (stairConst (2 ^ b) + 1) * B_M) * ((2 : ℝ) ^ b) := by linarith
    exact le_of_mul_le_mul_right hcomb h2b_pos

/-- Kernel-certified exact integer Muroga weight bounds for all 10 `THR_s ∘ THR` thresholds used
across Track 32's multi-child `secp256k1` (`r = 2..32`) and `NIST P-521` (`r = 2..32`) flagships. -/
theorem murogaWeightBound_track32_certs :
    murogaWeightBound 46 ≤ 1287293844654989041850091824 ∧
    murogaWeightBound 51 ≤ 9356799679713398899156760832918 ∧
    murogaWeightBound 53 ≤ 350201187683358815420526719433273 ∧
    murogaWeightBound 55 ≤ 13582436526037272940885276004188160 ∧
    murogaWeightBound 56 ≤ 85692271772986899869965216205109984 ∧
    murogaWeightBound 93 ≤ 5125101502332451586710224678886799554867736728525232341848099556884 ∧
    murogaWeightBound 97 ≤ 22747824227178968328095462028606952209714575707799514008161794977336060 ∧
    murogaWeightBound 99 ≤ 1561944592337603374715222559259916734752948741515865549445152282714843750 ∧
    murogaWeightBound 100 ≤ 13038565397352141025586295758694615291260588543873434579444048296548379200 ∧
    murogaWeightBound 101 ≤ 109370594194188705140995436044063026149886465045542787098859279341067066647 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact murogaWeightBound_le_of_pow_lt (K := 27984648796847587866306344) (by norm_num) (by norm_num)
  · exact murogaWeightBound_le_of_pow_lt (K := 183466660386537233316799232018) (by norm_num) (by norm_num)
  · exact murogaWeightBound_le_of_pow_lt (K := 6607569578931298404160881498741) (by norm_num) (by norm_num)
  · exact murogaWeightBound_le_of_pow_lt (K := 246953391382495871652459563712512) (by norm_num) (by norm_num)
  · exact murogaWeightBound_le_of_pow_lt (K := 1530219138803337497677950289376964) (by norm_num) (by norm_num)
  · exact murogaWeightBound_le_of_pow_lt
      (K := 55108618304650017061400265364374188762018674500271315503743005988) (by norm_num) (by norm_num)
  · exact murogaWeightBound_le_of_pow_lt
      (K := 234513651826587302351499608542339713502212120698964061939812319353980) (by norm_num) (by norm_num)
  · exact murogaWeightBound_le_of_pow_lt
      (K := 15777218104420236108234571305655724593464128702180460095405578613281250) (by norm_num) (by norm_num)
  · exact murogaWeightBound_le_of_pow_lt
      (K := 130385653973521410255862957586946152912605885438734345794440482965483792) (by norm_num) (by norm_num)
  · exact murogaWeightBound_le_of_pow_lt
      (K := 1082877170239492130108865703406564615345410545005374129691676033079871947) (by norm_num) (by norm_num)

private lemma absSinMean_1000_bounds :
    (6362 / 10000 : ℝ) < absSinMean 1000 ∧ absSinMean 1000 < (6364 / 10000 : ℝ) := by
  unfold absSinMean; have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4; have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h2001 : (1 - (1 : ℝ) / (2 * (1000 : ℕ) + 1)) = 2000 / 2001 := by norm_num
  rw [h2001]; have h1 : (2 : ℝ) / 3.1416 < 2 / Real.pi := div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_lt
  have h2 : 2 / Real.pi < (2 : ℝ) / 3.1415 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
  constructor <;> nlinarith

private lemma clog_ge_succ_of_pow_lt_s3 {k m : ℕ} (h : 2 ^ k < m) : k + 1 ≤ Nat.clog 2 m := by
  by_contra hlt; push Not at hlt
  have h1 := Nat.le_pow_clog (by decide : 1 < 2) m; have h2 : 2 ^ Nat.clog 2 m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega); omega

/-- Bundled 7-floor proposition for a concrete `(sr_full, sr_cube, w_exp, s_thr)` multi-child BIP-32 target. -/
def MultiChildConcreteFloors {n b : ℕ} (sr_full sr_cube w_exp s_thr : ℕ)
    (F_full : ZMod n → ZMod n → Bool) (F_cube : Cube b → Cube b → Bool) : Prop :=
  (2 ^ sr_full < signRank (boolSignMatrix F_full)) ∧
  (∀ P : UPPProtocol (ZMod n) (ZMod n), P.Computes F_full → sr_full + 1 ≤ P.depth) ∧
  (2 ^ sr_cube < signRank (boolSignMatrix F_cube)) ∧
  (∀ P : UPPProtocol (Cube b) (Cube b), P.Computes F_cube → sr_cube + 1 ≤ P.depth) ∧
  (∀ {s : ℕ} (C : ThrOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = F_cube u v) → 2 ^ w_exp < C.weightSum) ∧
  (∀ {s : ℕ} (C : MajOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = F_cube u v) → 2 ^ w_exp < s) ∧
  (∀ {s : ℕ} (C : RealThrOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = F_cube u v) → s_thr ≤ s)

/-- Polymorphic concrete transfer from `multichild_bip32_xor_master_floors` (`M₀ = 1000`):
keeps 256/521-bit curve parameters completely abstract so every concrete instantiation reduces
to four rational `norm_num` inequalities (`hcert_f`, `hcert_c`, `hcert_w`, `hcert_be`)! -/
private theorem multichild_numeric_cert_transfer
    {p n r b h_exp sr_full sr_cube w_exp s_thr W_muroga : ℕ}
    {C_pole c_sp c_n c_st c_W : ℝ}
    [hp : Fact p.Prime] [hn : Fact n.Prime]
    (hp3 : 3 ≤ p) (h1000p : 1000 < p) (hr : 1 ≤ r) (hbn : 2 ^ b ≤ n)
    (hs_thr1 : 1 ≤ s_thr) (hw45 : 45 ≤ w_exp)
    (hC_pos : 0 < C_pole) (_hcsp_pos : 0 < c_sp) (hcn_pos : 0 < c_n) (hcst_pos : 0 < c_st) (hcW_pos : 0 < c_W)
    (hsp_lt : Real.sqrt (p : ℝ) < c_sp * (2 : ℝ) ^ h_exp)
    (hsp_big : (100000 : ℝ) ≤ c_sp * (2 : ℝ) ^ h_exp)
    (hn_gt : c_n * (2 : ℝ) ^ b < (n : ℝ))
    (hst_le : stairConst (2 ^ b) + 1 ≤ c_st)
    (hW_le_m : 2 ^ w_exp ≤ W_muroga) (hmuroga : murogaWeightBound (s_thr - 1) ≤ W_muroga)
    (hW_ub : (W_muroga : ℝ) ≤ c_W * (2 : ℝ) ^ w_exp)
    (hdf : sr_full + h_exp ≤ b) (hdc : sr_cube + h_exp ≤ b) (hdw : w_exp + h_exp ≤ b)
    (hcert_f : (C_pole * (r : ℝ) + (6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) * (C_pole + 1 / 100000)) * c_sp <
      (6362 / 10000 : ℝ) ^ r * c_n * (2 : ℝ) ^ (b - sr_full - h_exp))
    (hcert_c : (C_pole * (r : ℝ) + (6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) * (C_pole + 1 / 100000)) * c_sp <
      (6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ (b - sr_cube - h_exp))
    (hcert_w : c_W * c_st * C_pole * (r : ℝ) * c_sp + 1 / 1000 < (6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ (b - w_exp - h_exp))
    (hcert_be : (6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) * (C_pole + 1 / 100000) * c_sp ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ (45 : ℕ))
    {f : ZMod n → ZMod p} (hf0 : f 0 = 0) (hRP : HasRPoleCoordBound f C_pole)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s) :
    MultiChildConcreteFloors (n := n) (b := b) sr_full sr_cube w_exp s_thr
      (bip32XorMatrix s f) (bip32XorMatrixBits s f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := multichild_bip32_xor_master_floors (p := p) (n := n) (r := r)
    (M₀ := 1000) (b := b) hp3 hr hf0 hC_pos.le hRP s hs_inj (by decide) h1000p hbn
  set μ : ℝ := absSinMean 1000; set μ_r : ℝ := μ ^ r; set sp : ℝ := Real.sqrt (p : ℝ); set B_M : ℝ := C_pole * (r : ℝ) * sp
  set B_E : ℝ := μ_r * (r : ℝ) * ((2 : ℝ) ^ (r - 1)) * (C_pole * sp + 1)
  obtain ⟨hμ_lo, hμ_hi⟩ := absSinMean_1000_bounds
  have hμ_pos : 0 < μ := absSinMean_pos (by decide); have hμr_lo : (6362 / 10000 : ℝ) ^ r < μ_r := pow_lt_pow_left₀ hμ_lo (by norm_num) (by omega)
  have hμr_hi : μ_r < (6364 / 10000 : ℝ) ^ r := pow_lt_pow_left₀ hμ_hi hμ_pos.le (by omega); have hsp_pos : 0 < sp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega); have hB_pos : 0 < B_M + B_E := by positivity
  have hCsp1 : C_pole * sp + 1 < (C_pole + 1 / 100000) * (c_sp * (2 : ℝ) ^ h_exp) := by
    have h1' : C_pole * sp < C_pole * (c_sp * (2 : ℝ) ^ h_exp) := mul_lt_mul_of_pos_left hsp_lt hC_pos
    have h2' : (1 : ℝ) ≤ (1 / 100000 : ℝ) * (c_sp * (2 : ℝ) ^ h_exp) := by linarith only [hsp_big]
    linarith only [h1', h2']
  have hBE_ub : B_E < ((6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) * (C_pole + 1 / 100000) * c_sp) *
      (2 : ℝ) ^ h_exp := by
    have h1' : μ_r * (r : ℝ) * (2 : ℝ) ^ (r - 1) < (6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) := by
      have hp' : (0 : ℝ) < (r : ℝ) * (2 : ℝ) ^ (r - 1) := by positivity
      calc μ_r * (r : ℝ) * (2 : ℝ) ^ (r - 1) = μ_r * ((r : ℝ) * (2 : ℝ) ^ (r - 1)) := by ring
        _ < (6364 / 10000 : ℝ) ^ r * ((r : ℝ) * (2 : ℝ) ^ (r - 1)) := mul_lt_mul_of_pos_right hμr_hi hp'
        _ = _ := by ring
    have h2' := mul_lt_mul'' h1' hCsp1 (by positivity) (by positivity)
    calc B_E < _ := h2'
      _ = _ := by ring
  have hBM_ub : B_M < (C_pole * (r : ℝ) * c_sp) * (2 : ℝ) ^ h_exp := by
    have h1' := mul_lt_mul_of_pos_left hsp_lt (mul_pos hC_pos hr_pos)
    calc B_M < _ := h1'
      _ = _ := by ring
  have hsum_ub : B_M + B_E < ((C_pole * (r : ℝ) + (6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) * (C_pole + 1 / 100000)) * c_sp) *
        (2 : ℝ) ^ h_exp := by
    calc B_M + B_E < _ := add_lt_add hBM_ub hBE_ub
      _ = _ := by ring
  have hsr_full : (2 : ℝ) ^ sr_full * (B_M + B_E) < μ_r * (n : ℝ) := by
    have hpow : (2 : ℝ) ^ b = (2 : ℝ) ^ sr_full * (2 : ℝ) ^ h_exp * (2 : ℝ) ^ (b - sr_full - h_exp) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h1' : (2 : ℝ) ^ sr_full * (B_M + B_E) <
        ((6362 / 10000 : ℝ) ^ r * c_n * (2 : ℝ) ^ (b - sr_full - h_exp)) * ((2 : ℝ) ^ sr_full * (2 : ℝ) ^ h_exp) := by
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ sr_full := by positivity
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ sr_full * (2 : ℝ) ^ h_exp := by positivity
      calc _ < (2 : ℝ) ^ sr_full * (((C_pole * (r : ℝ) + (6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) *
              (C_pole + 1 / 100000)) * c_sp) * (2 : ℝ) ^ h_exp) := mul_lt_mul_of_pos_left hsum_ub hp1
        _ = ((C_pole * (r : ℝ) + (6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) * (C_pole + 1 / 100000)) * c_sp) *
              ((2 : ℝ) ^ sr_full * (2 : ℝ) ^ h_exp) := by ring
        _ < _ := mul_lt_mul_of_pos_right hcert_f hp2
    have h2' : ((6362 / 10000 : ℝ) ^ r * c_n * (2 : ℝ) ^ (b - sr_full - h_exp)) *
        ((2 : ℝ) ^ sr_full * (2 : ℝ) ^ h_exp) = (6362 / 10000 : ℝ) ^ r * (c_n * (2 : ℝ) ^ b) := by
      rw [hpow]; ring
    have h3' : (6362 / 10000 : ℝ) ^ r * (c_n * (2 : ℝ) ^ b) < μ_r * (n : ℝ) := mul_lt_mul'' hμr_lo hn_gt (by positivity) (by positivity); exact lt_trans (h2' ▸ h1') h3'
  have hsr_cube : (2 : ℝ) ^ sr_cube * (B_M + B_E) < μ_r * (2 : ℝ) ^ b := by
    have hpow : (2 : ℝ) ^ b = (2 : ℝ) ^ sr_cube * (2 : ℝ) ^ h_exp * (2 : ℝ) ^ (b - sr_cube - h_exp) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h1' : (2 : ℝ) ^ sr_cube * (B_M + B_E) <
        ((6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ (b - sr_cube - h_exp)) * ((2 : ℝ) ^ sr_cube * (2 : ℝ) ^ h_exp) := by
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ sr_cube := by positivity
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ sr_cube * (2 : ℝ) ^ h_exp := by positivity
      calc _ < (2 : ℝ) ^ sr_cube * (((C_pole * (r : ℝ) + (6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) *
              (C_pole + 1 / 100000)) * c_sp) * (2 : ℝ) ^ h_exp) := mul_lt_mul_of_pos_left hsum_ub hp1
        _ = ((C_pole * (r : ℝ) + (6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) * (C_pole + 1 / 100000)) * c_sp) *
              ((2 : ℝ) ^ sr_cube * (2 : ℝ) ^ h_exp) := by ring
        _ < _ := mul_lt_mul_of_pos_right hcert_c hp2
    have h2' : ((6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ (b - sr_cube - h_exp)) *
        ((2 : ℝ) ^ sr_cube * (2 : ℝ) ^ h_exp) = (6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ b := by
      rw [hpow]; ring
    have h3' : (6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ b < μ_r * (2 : ℝ) ^ b := mul_lt_mul_of_pos_right hμr_lo (by positivity); exact lt_trans (h2' ▸ h1') h3'
  have hst_nn : 0 ≤ stairConst (2 ^ b) := by
    unfold stairConst
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_)
    have hk' : k < 2 ^ b := Finset.mem_range.mp hk
    have hsin : 0 < Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (2 * ((2 ^ b : ℕ) : ℝ))) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have hk2 : (2 * (k : ℝ) + 1) < 2 * ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast (show 2 * k + 1 < 2 * 2 ^ b by omega)
      rw [div_lt_iff₀ (by positivity)]
      calc (2 * (k : ℝ) + 1) * Real.pi < (2 * ((2 ^ b : ℕ) : ℝ)) * Real.pi := mul_lt_mul_of_pos_right hk2 Real.pi_pos
        _ = Real.pi * (2 * ((2 ^ b : ℕ) : ℝ)) := mul_comm _ _
    exact div_nonneg zero_le_one hsin.le
  have hW_ineq : (W_muroga : ℝ) * (stairConst (2 ^ b) + 1) * B_M + B_E < μ_r * (2 : ℝ) ^ b := by
    have hpow : (2 : ℝ) ^ b = (2 : ℝ) ^ w_exp * (2 : ℝ) ^ h_exp * (2 : ℝ) ^ (b - w_exp - h_exp) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2_45 : (2 : ℝ) ^ (45 : ℕ) ≤ (2 : ℝ) ^ w_exp := pow_le_pow_right₀ (by norm_num) hw45
    have hBE_small : B_E < (1 / 1000 : ℝ) * ((2 : ℝ) ^ w_exp * (2 : ℝ) ^ h_exp) := by
      calc B_E < ((6364 / 10000 : ℝ) ^ r * (r : ℝ) * (2 : ℝ) ^ (r - 1) * (C_pole + 1 / 100000) * c_sp) *
            (2 : ℝ) ^ h_exp := hBE_ub
        _ ≤ ((1 / 1000 : ℝ) * (2 : ℝ) ^ (45 : ℕ)) * (2 : ℝ) ^ h_exp := mul_le_mul_of_nonneg_right hcert_be (by positivity)
        _ ≤ ((1 / 1000 : ℝ) * (2 : ℝ) ^ w_exp) * (2 : ℝ) ^ h_exp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2_45 (by norm_num)) (by positivity)
        _ = (1 / 1000 : ℝ) * ((2 : ℝ) ^ w_exp * (2 : ℝ) ^ h_exp) := by ring
    have hWM_le : (W_muroga : ℝ) * (stairConst (2 ^ b) + 1) * B_M ≤
        (c_W * c_st * C_pole * (r : ℝ) * c_sp) * ((2 : ℝ) ^ w_exp * (2 : ℝ) ^ h_exp) := by
      have h1' : (W_muroga : ℝ) * (stairConst (2 ^ b) + 1) ≤ (c_W * (2 : ℝ) ^ w_exp) * c_st := mul_le_mul hW_ub hst_le (by positivity) (by positivity)
      have h2' := mul_le_mul h1' hBM_ub.le (by positivity) (by positivity)
      calc _ ≤ _ := h2'
        _ = _ := by ring
    have h3' : (c_W * c_st * C_pole * (r : ℝ) * c_sp + 1 / 1000) * ((2 : ℝ) ^ w_exp * (2 : ℝ) ^ h_exp) <
        (6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ b := by
      calc _ < ((6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ (b - w_exp - h_exp)) * ((2 : ℝ) ^ w_exp * (2 : ℝ) ^ h_exp) :=
            mul_lt_mul_of_pos_right hcert_w (by positivity)
        _ = (6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ b := by rw [hpow]; ring
    have h4' : (6362 / 10000 : ℝ) ^ r * (2 : ℝ) ^ b < μ_r * (2 : ℝ) ^ b := mul_lt_mul_of_pos_right hμr_lo (by positivity); linarith only [hWM_le, hBE_small, h3', h4']
  have hsr_full_nat : 2 ^ sr_full < signRank (boolSignMatrix (bip32XorMatrix s f)) := by
    have hlt_r : ((2 ^ sr_full : ℕ) : ℝ) < (signRank (boolSignMatrix (bip32XorMatrix s f)) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hsr_full h1) hB_pos.le
    exact Nat.cast_lt.mp hlt_r
  have hsr_cube_nat : 2 ^ sr_cube < signRank (boolSignMatrix (bip32XorMatrixBits (b := b) s f)) := by
    have hlt_r : ((2 ^ sr_cube : ℕ) : ℝ) < (signRank (boolSignMatrix (bip32XorMatrixBits (b := b) s f)) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hsr_cube h3) hB_pos.le
    exact Nat.cast_lt.mp hlt_r
  have hgap : B_M + B_E < μ_r * (2 : ℝ) ^ b := by
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ sr_cube := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2); exact lt_of_le_of_lt (le_mul_of_one_le_left hB_pos.le h1pow) hsr_cube
  have hthr_m : ∀ {s_g : ℕ} (C : ThrOfLTF s_g (Cube b) (Cube b)),
      (∀ u v, C.eval u v = bip32XorMatrixBits s f u v) → W_muroga < C.weightSum := by
    intro s_g C hC_eq; have hfl := h5 hgap C hC_eq; have hBM_pos : 0 < B_M := mul_pos (mul_pos hC_pos hr_pos) hsp_pos
    have hden_pos : 0 < (stairConst (2 ^ b) + 1) * B_M := mul_pos (by linarith only [hst_nn]) hBM_pos
    have hprod : (W_muroga : ℝ) * ((stairConst (2 ^ b) + 1) * B_M) <
        (C.weightSum : ℝ) * ((stairConst (2 ^ b) + 1) * B_M) := by
      have h1' : (W_muroga : ℝ) * ((stairConst (2 ^ b) + 1) * B_M) + B_E < μ_r * (2 : ℝ) ^ b := by
        simpa only [mul_assoc] using hW_ineq
      have h2' : μ_r * (2 : ℝ) ^ b - B_E ≤ (C.weightSum : ℝ) * ((stairConst (2 ^ b) + 1) * B_M) := by
        simpa only [mul_assoc] using hfl
      linarith only [h1', h2']
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hprod hden_pos.le)
  refine ⟨hsr_full_nat, fun P hP => le_trans (clog_ge_succ_of_pow_lt_s3 hsr_full_nat) (h2 P hP), hsr_cube_nat,
    fun P hP => le_trans (clog_ge_succ_of_pow_lt_s3 hsr_cube_nat) (h4 P hP),
    fun C hC => lt_of_le_of_lt hW_le_m (hthr_m C hC),
    fun C hC => by
      have h := lt_of_le_of_lt hW_le_m (hthr_m C.toThrOfLTF fun u v => by unfold ThrOfLTF.eval MajOfLTF.toThrOfLTF; exact hC u v)
      simpa [MajOfLTF.weightSum_toThrOfLTF] using h,
    fun C hC => by
      have hlt := realThrOfLTF_gates_lower_of_weightSum_lower (W_min := W_muroga) (P := fun _ _ => True)
        (f := bip32XorMatrixBits s f) (fun T hT => hthr_m T fun u v => hT u v trivial) C (fun u v _ => hC u v)
      have hge := succ_le_of_murogaWeightBound_gt (s₀ := s_thr - 1) (B := W_muroga) hlt hmuroga
      omega⟩

/-! ### 3D. Zero-Hypothesis `r`-Child Independence, Concrete `secp256k1` & `NIST P-521` Flagships
    (`r = 2, 3, 4, 8, 16, 32`), and Public-Key `xpub` / MuSig2-FROST Multi-Nonce Transport -/

private lemma odd_order_affPointY_ne_zero
    {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (k : ZMod n) (hk : k ≠ 0) : affPointY (k.val • G) ≠ 0 := by
  obtain ⟨e, he_val, _⟩ := shortWeierstrass_cofactor_one_addEquiv hp5 a b hΔ G hG_ne hnG hle hsq
  have hP0 : k.val • G ≠ 0 := by rw [← he_val]; exact fun h0 => hk (e.injective (h0.trans (map_zero e).symm))
  cases hP : k.val • G with
  | zero => exact absurd hP hP0
  | some x y hns =>
    intro hy0; change y = 0 at hy0; subst hy0
    have hneg : WeierstrassCurve.Affine.Point.some x (0 : ZMod p) hns =
        -(WeierstrassCurve.Affine.Point.some x (0 : ZMod p) hns) := by
      change _ = WeierstrassCurve.Affine.Point.some x _ _; simp [shortWeierstrass]
    have h2P : e (k + k) = 0 := by
      rw [map_add, he_val, hP]; conv_rhs => rw [← add_neg_cancel (WeierstrassCurve.Affine.Point.some x 0 hns)]
      rw [← hneg]
    have h2k : (2 : ZMod n) * k = 0 := by
      have : k + k = 0 := e.injective (h2P.trans (map_zero e).symm)
      linear_combination this
    have h2ne : (2 : ZMod n) ≠ 0 := fun h0 => by
      have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h0; have := Nat.le_of_dvd (by decide) hdvd; omega
    exact hk ((mul_eq_zero.mp h2k).resolve_left h2ne)

private lemma affPointX_zero_card_le_two
    {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    (((Finset.univ : Finset (ZMod n)).erase 0).filter fun k => affPointX (k.val • G) = 0).card ≤ 2 := by
  obtain ⟨e, he_val, _⟩ := shortWeierstrass_cofactor_one_addEquiv hp5 a b hΔ G hG_ne hnG hle hsq
  let q : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C b; have hq_ne : q ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) b
  have hdeg : q.natDegree ≤ 2 := by
    have h := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := b); dsimp only [q]; omega
  let S0 := ((Finset.univ : Finset (ZMod n)).erase 0).filter fun k => affPointX (k.val • G) = 0
  have himg : S0.image (fun k => affPointY (k.val • G)) ⊆ q.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hk).1; have hxk : affPointX (k.val • G) = 0 := (Finset.mem_filter.mp hk).2
    have hP0 : k.val • G ≠ 0 := by rw [← he_val]; exact fun h0 => hk0 (e.injective (h0.trans (map_zero e).symm))
    cases hP : k.val • G with
    | zero => exact absurd hP hP0
    | some x y' hns =>
      rw [hP] at hxk; change x = 0 at hxk; subst hxk; have heq := (shortWeierstrass_equation_iff a b 0 y').mp hns.1
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
      dsimp only [q, affPointY]; simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      linear_combination heq
  have hinj : Set.InjOn (fun k : ZMod n => affPointY (k.val • G)) (S0 : Set (ZMod n)) := by
    intro k₁ hk₁ k₂ hk₂ hy_eq; have hk₁0 : k₁ ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hk₁).1
    have hk₂0 : k₂ ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hk₂).1; have hx₁ : affPointX (k₁.val • G) = 0 := (Finset.mem_filter.mp hk₁).2
    have hx₂ : affPointX (k₂.val • G) = 0 := (Finset.mem_filter.mp hk₂).2
    have hP₁0 : k₁.val • G ≠ 0 := by rw [← he_val]; exact fun h0 => hk₁0 (e.injective (h0.trans (map_zero e).symm))
    have hP₂0 : k₂.val • G ≠ 0 := by rw [← he_val]; exact fun h0 => hk₂0 (e.injective (h0.trans (map_zero e).symm))
    have hPeq : k₁.val • G = k₂.val • G := by
      cases h1 : k₁.val • G with
      | zero => exact absurd h1 hP₁0
      | some x₁ y₁ hns₁ =>
        cases h2 : k₂.val • G with
        | zero => exact absurd h2 hP₂0
        | some x₂ y₂ hns₂ =>
          dsimp only at hy_eq; rw [h1] at hx₁; rw [h2] at hx₂; rw [h1, h2] at hy_eq
          change x₁ = 0 at hx₁; change x₂ = 0 at hx₂; change y₁ = y₂ at hy_eq
          subst hx₁; subst hx₂; subst hy_eq; rfl
    rw [← he_val, ← he_val] at hPeq; exact e.injective hPeq
  calc S0.card = (S0.image (fun k => affPointY (k.val • G))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ q.roots.toFinset.card := Finset.card_le_card himg
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ 2 := hdeg

private lemma secp256k1_hasRPole_both :
    HasRPoleCoordBound secpYCoord 4 ∧ HasRPoleCoordBound secpXCoord 3 :=
  cofactor_one_hasRPoleCoordBound (by norm_num [Secp256k1.p]) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n])

private lemma p521_hasRPole_both :
    HasRPoleCoordBound p521YCoord 4 ∧ HasRPoleCoordBound p521XCoord 3 :=
  cofactor_one_hasRPoleCoordBound (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p])
    (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n])
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n])

private lemma secp256k1_curve_numerics :
    Real.sqrt (Secp256k1.p : ℝ) < (1 : ℝ) * (2 : ℝ) ^ 128 ∧
    (1999 / 1000 : ℝ) * (2 : ℝ) ^ 255 < (Secp256k1.n : ℝ) ∧
    stairConst (2 ^ 255) + 1 ≤ (117 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [one_mul, Real.sqrt_lt' (by positivity)]
    have hp_lt : Secp256k1.p < 2 ^ 256 := by norm_num [Secp256k1.p]
    have hcast : ((2 ^ 256 : ℕ) : ℝ) = ((2 : ℝ) ^ 128) ^ 2 := by rw [← pow_mul]; norm_cast
    exact lt_of_lt_of_eq (Nat.cast_lt.mpr hp_lt) hcast
  · have hnat : 1999 * 2 ^ 255 < 1000 * Secp256k1.n := by norm_num [Secp256k1.n]
    have hreal : (1999 : ℝ) * (2 : ℝ) ^ 255 < (1000 : ℝ) * (Secp256k1.n : ℝ) := by exact_mod_cast hnat
    linarith
  · have h1 := stairConst_two_pow_sharp (by decide : 1 ≤ 255)
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4; have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9; have h4pi : 4 / Real.pi < 4 / 3.1415 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num); have h254 : (((255 - 1 : ℕ) : ℝ)) = 254 := by norm_num
    rw [h254] at h1
    have h3 : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 254 * Real.log 2) ≤
        (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 254 * 0.6931471808) :=
      mul_le_mul h4pi.le (by linarith) (by positivity) (by positivity)
    calc stairConst (2 ^ 255) + 1
        ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 254 * Real.log 2) + Real.pi / 14 + 1 := by linarith [h1]
      _ ≤ (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 254 * 0.6931471808) + 3.1416 / 14 + 1 := by linarith [h3, hpi_lt]
      _ ≤ 117 := by norm_num

private lemma p521_curve_numerics :
    Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) < (141422 / 100000 : ℝ) * (2 : ℝ) ^ 260 ∧
    (1999 / 1000 : ℝ) * (2 : ℝ) ^ 520 < (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) ∧
    stairConst (2 ^ 520) + 1 ≤ (233 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_lt' (by positivity)]
    have hp_lt : (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) < (2 : ℝ) ^ 521 := by
      have : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p < 2 ^ 521 := by
        unfold RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p; omega
      exact_mod_cast this
    have hpow : ((141422 / 100000 : ℝ) * (2 : ℝ) ^ 260) ^ 2 = (141422 / 100000 : ℝ) ^ 2 / 2 * (2 : ℝ) ^ 521 := by
      rw [mul_pow, ← pow_mul, show (521 : ℕ) = 260 * 2 + 1 by rfl, pow_succ]; ring
    have hcoef : (1 : ℝ) < (141422 / 100000 : ℝ) ^ 2 / 2 := by norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ 521 := by positivity
    nlinarith
  · have hnat : 1999 * 2 ^ 520 < 1000 * RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n := by
      norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
    have hreal : (1999 : ℝ) * (2 : ℝ) ^ 520 < (1000 : ℝ) * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) := by
      exact_mod_cast hnat
    linarith
  · have h1 := stairConst_two_pow_sharp (by decide : 1 ≤ 520)
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4; have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9; have h4pi : 4 / Real.pi < 4 / 3.1415 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num); have h519 : (((520 - 1 : ℕ) : ℝ)) = 519 := by norm_num
    rw [h519] at h1
    have h3 : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 519 * Real.log 2) ≤
        (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 519 * 0.6931471808) :=
      mul_le_mul h4pi.le (by linarith) (by positivity) (by positivity)
    calc stairConst (2 ^ 520) + 1
        ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 519 * Real.log 2) + Real.pi / 14 + 1 := by linarith [h1]
      _ ≤ (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 519 * 0.6931471808) + 3.1416 / 14 + 1 := by linarith [h3, hpi_lt]
      _ ≤ 233 := by norm_num

/-- `[BREAKTHROUGH — FRONT B]` **100% Unconditional Quantitative Multi-Child BIP-32 XOR-Bias,
Smooth Product-Sine Correlation, & Spectral Norm Bounds on Literal `secp256k1` AND Literal `NIST P-521`
(ZERO `G4`, ZERO HYPOTHESES!):**
1. For EVERY `r ≥ 1` and injective `s`: smooth `y`-coordinate product-sine Fourier ceiling `≤ 4r √p`
   (the generic `multichild_sineProd_fourier_le` yields `≤ 3r √p` for `x` as well), plus direct
   unweighted `±1` XOR-parity `HasOpNormLe` (`≤ r + 4r √p ((2/π) ln p + 1)^r` for `y_parity` with
   `z_cnt = 0`, and `≤ 3r + 3r √p ((2/π) ln p + 1)^r` for `LSB(x)` with `z_cnt ≤ 2`).
   *(Note: these are quantitative correlation/bias bounds, not exact statistical independence, which
   cannot hold for nonconstant Boolean functions over a prime-order group; the unweighted `y`-parity
   `HasOpNormLe` ceiling becomes trivial (`≥ n`) by `r = 18` on `secp256k1` and `r = 33` on `NIST P-521`,
   and at `r = n` the all-shift XOR is constant.)*
2. Explicit pairwise (`r = 2`) smooth `y`-coordinate correlation ceilings: **`< 2^(-124)` on `secp256k1`**
   and **`< 2^(-257)` on `NIST P-521`**! -/
theorem secp256k1_and_p521_multichild_independence :
    (∀ {r : ℕ} (_ : 1 ≤ r) (s : Fin r → ZMod Secp256k1.n), Function.Injective s →
      (∀ α, ‖zmodFourier (fun k => ((∏ j : Fin r, sineMask Secp256k1.p (secpYCoord (k + s j)) : ℝ) : ℂ)) α‖ ≤ 4 * (r : ℝ) * Real.sqrt (Secp256k1.p : ℝ)) ∧
      HasOpNormLe (boolSignMatrix (secpMultiChildYParity s))
        ((r : ℝ) + 4 * (r : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1) ^ r) ∧
      HasOpNormLe (boolSignMatrix (secpMultiChildXLsb s))
        (3 * (r : ℝ) + 3 * (r : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1) ^ r)) ∧
    (∀ (s : Fin 2 → ZMod Secp256k1.n), Function.Injective s →
      |(1 / (Secp256k1.n : ℝ)) * ∑ k : ZMod Secp256k1.n,
          ∏ j : Fin 2, sineMask Secp256k1.p (secpYCoord (k + s j))| < (1 / (2 : ℝ) ^ 124)) ∧
    (∀ {r : ℕ} (_ : 1 ≤ r) (s : Fin r → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n), Function.Injective s →
      (∀ α, ‖zmodFourier (fun k => ((∏ j : Fin r, sineMask RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p (p521YCoord (k + s j)) : ℝ) : ℂ)) α‖ ≤
        4 * (r : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) ∧
      HasOpNormLe (boolSignMatrix (p521MultiChildYParity s))
        ((r : ℝ) + 4 * (r : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) *
          ((2 / Real.pi) * Real.log (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) + 1) ^ r) ∧
      HasOpNormLe (boolSignMatrix (p521MultiChildXLsb s))
        (3 * (r : ℝ) + 3 * (r : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) *
          ((2 / Real.pi) * Real.log (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) + 1) ^ r)) ∧
    (∀ (s : Fin 2 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n), Function.Injective s →
      |(1 / (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ)) *
          ∑ k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, ∏ j : Fin 2, sineMask RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p (p521YCoord (k + s j))| <
        (1 / (2 : ℝ) ^ 257)) := by
  have hs_y0 : (((Finset.univ : Finset (ZMod Secp256k1.n)).erase 0).filter fun k => secpYCoord k = 0).card ≤ 0 := by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k hk; exact odd_order_affPointY_ne_zero (by norm_num [Secp256k1.p]) (by norm_num [Secp256k1.n])
      0 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
      (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n]) k (Finset.ne_of_mem_erase hk)
  have hs_x0 : (((Finset.univ : Finset (ZMod Secp256k1.n)).erase 0).filter fun k => secpXCoord k = 0).card ≤ 2 :=
    affPointX_zero_card_le_two (by norm_num [Secp256k1.p]) 0 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G
      Secp256k1.G_ne_zero Secp256k1.n_nsmul_G (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n])
  have hp5_p521 : 5 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p := by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]
  have hp3_p521 : 3 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p := by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]
  have hn3_p521 : 3 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n := by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
  have hle_p521 : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p + 1 ≤ 2 * RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n := by
    norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
  have hsq_p521 : 4 * RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p <
      (2 * RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p + 1)) ^ 2 := by
    norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
  have hp_y0 : (((Finset.univ : Finset (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)).erase 0).filter
      fun k => p521YCoord k = 0).card ≤ 0 := by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k hk
    exact odd_order_affPointY_ne_zero hp5_p521 hn3_p521 (-3) RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
      RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
      RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G hle_p521 hsq_p521 k (Finset.ne_of_mem_erase hk)
  have hp_x0 : (((Finset.univ : Finset (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)).erase 0).filter
      fun k => p521XCoord k = 0).card ≤ 2 :=
    affPointX_zero_card_le_two hp5_p521
      (-3) RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
      RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
      RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G hle_p521 hsq_p521
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr s hs_inj
    refine ⟨fun α => multichild_sineProd_fourier_le (by norm_num [Secp256k1.p]) hr (by simp [secpYCoord, affPointY])
        (by norm_num) secp256k1_hasRPole_both.1 s hs_inj α, ?_, ?_⟩
    · simpa [secpMultiChildYParity] using (multichild_raw_xor_fourier_and_opNorm (by norm_num [Secp256k1.p]) hr
        hs_y0 (by norm_num) secp256k1_hasRPole_both.1 s hs_inj).2
    · have hx := (multichild_raw_xor_fourier_and_opNorm (by norm_num [Secp256k1.p]) hr
          hs_x0 (by norm_num) secp256k1_hasRPole_both.2 s hs_inj).2
      have hbeq : ((r : ℝ) * (1 + ((2 : ℕ) : ℝ)) + 3 * (r : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1) ^ r) =
          (3 * (r : ℝ) + 3 * (r : ℝ) * Real.sqrt (Secp256k1.p : ℝ) *
            ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1) ^ r) := by push_cast; ring
      rw [hbeq] at hx; exact hx
  · intro s hs_inj
    have h0 := multichild_sineProd_fourier_le (by norm_num [Secp256k1.p]) (by decide : 1 ≤ 2)
      (by simp [secpYCoord, affPointY]) (by norm_num) secp256k1_hasRPole_both.1 s hs_inj 0
    have hrew : ‖zmodFourier (fun k => ((∏ j : Fin 2, sineMask Secp256k1.p (secpYCoord (k + s j)) : ℝ) : ℂ)) 0‖ =
        |∑ k : ZMod Secp256k1.n, ∏ j : Fin 2, sineMask Secp256k1.p (secpYCoord (k + s j))| := by
      unfold zmodFourier; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [hrew] at h0
    obtain ⟨hsp, hn, _⟩ := secp256k1_curve_numerics
    have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := Nat.cast_pos.mpr Secp256k1.n_prime.pos
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div, inv_mul_eq_div, div_lt_div_iff₀ hn_pos (by positivity)]; have h2p : (0 : ℝ) < (2 : ℝ) ^ 124 := by positivity
    have h1 : 4 * ((2 : ℕ) : ℝ) * Real.sqrt (Secp256k1.p : ℝ) < 8 * ((1 : ℝ) * (2 : ℝ) ^ 128) := by
      rw [show (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 by norm_num]; exact mul_lt_mul_of_pos_left hsp (by norm_num)
    have h255 : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 128 * (2 : ℝ) ^ 124 * 8 := by
      rw [show (255 : ℕ) = 128 + 124 + 3 by rfl, pow_add, pow_add]; norm_num
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ 128 * (2 : ℝ) ^ 124 := by positivity
    calc |∑ k : ZMod Secp256k1.n, ∏ j : Fin 2, sineMask Secp256k1.p (secpYCoord (k + s j))| * (2 : ℝ) ^ 124
        ≤ (4 * ((2 : ℕ) : ℝ) * Real.sqrt (Secp256k1.p : ℝ)) * (2 : ℝ) ^ 124 := mul_le_mul_of_nonneg_right h0 h2p.le
      _ < (8 * ((1 : ℝ) * (2 : ℝ) ^ 128)) * (2 : ℝ) ^ 124 := mul_lt_mul_of_pos_right h1 h2p
      _ ≤ (1999 / 1000 : ℝ) * (2 : ℝ) ^ 255 := by rw [h255]; linarith only [hpos2]
      _ < 1 * (Secp256k1.n : ℝ) := by rw [one_mul]; exact hn
  · intro r hr s hs_inj
    refine ⟨fun α => multichild_sineProd_fourier_le hp3_p521 hr (by simp [p521YCoord, affPointY]) (by norm_num) p521_hasRPole_both.1 s hs_inj α, ?_, ?_⟩
    · simpa [p521MultiChildYParity] using (multichild_raw_xor_fourier_and_opNorm hp3_p521 hr
        hp_y0 (by norm_num) p521_hasRPole_both.1 s hs_inj).2
    · have hx := (multichild_raw_xor_fourier_and_opNorm hp3_p521 hr
          hp_x0 (by norm_num) p521_hasRPole_both.2 s hs_inj).2
      have hbeq : ((r : ℝ) * (1 + ((2 : ℕ) : ℝ)) + 3 * (r : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) *
            ((2 / Real.pi) * Real.log (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) + 1) ^ r) =
          (3 * (r : ℝ) + 3 * (r : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) *
            ((2 / Real.pi) * Real.log (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) + 1) ^ r) := by push_cast; ring
      rw [hbeq] at hx; exact hx
  · intro s hs_inj
    have h0 := multichild_sineProd_fourier_le hp3_p521 (by decide : 1 ≤ 2) (by simp [p521YCoord, affPointY]) (by norm_num) p521_hasRPole_both.1 s hs_inj 0
    have hrew : ‖zmodFourier (fun k => ((∏ j : Fin 2, sineMask RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p (p521YCoord (k + s j)) : ℝ) : ℂ)) 0‖ =
        |∑ k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n,
          ∏ j : Fin 2, sineMask RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p (p521YCoord (k + s j))| := by
      unfold zmodFourier; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [hrew] at h0
    obtain ⟨hsp, hn, _⟩ := p521_curve_numerics
    have hn_pos : (0 : ℝ) < (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) := Nat.cast_pos.mpr RhoFloor.P521UnconditionalECPP.p521_n_prime.pos
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div, inv_mul_eq_div, div_lt_div_iff₀ hn_pos (by positivity)]; have h2p : (0 : ℝ) < (2 : ℝ) ^ 257 := by positivity
    have h1 : 4 * ((2 : ℕ) : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) <
        8 * ((141422 / 100000 : ℝ) * (2 : ℝ) ^ 260) := by
      rw [show (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 by norm_num]; exact mul_lt_mul_of_pos_left hsp (by norm_num)
    have h520 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 260 * (2 : ℝ) ^ 257 * 8 := by
      rw [show (520 : ℕ) = 260 + 257 + 3 by rfl, pow_add, pow_add]; norm_num
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ 260 * (2 : ℝ) ^ 257 := by positivity
    calc |∑ k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n,
            ∏ j : Fin 2, sineMask RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p (p521YCoord (k + s j))| * (2 : ℝ) ^ 257
        ≤ (4 * ((2 : ℕ) : ℝ) * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) * (2 : ℝ) ^ 257 := mul_le_mul_of_nonneg_right h0 h2p.le
      _ < (8 * ((141422 / 100000 : ℝ) * (2 : ℝ) ^ 260)) * (2 : ℝ) ^ 257 := mul_lt_mul_of_pos_right h1 h2p
      _ ≤ (1999 / 1000 : ℝ) * (2 : ℝ) ^ 520 := by rw [h520]; linarith only [hpos2]
      _ < 1 * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) := by rw [one_mul]; exact hn

/-- `[BREAKTHROUGH — FRONT B]` **100% UNCONDITIONAL Multi-Child BIP-32 `y_parity` XOR-Parity Circuit &
Communication Floors on Literal Bitcoin `secp256k1` (`r = 2, 3, 4, 8, 16, 32`, ZERO `G4`, ZERO HYPOTHESES!):**
- `r = 2`: `signRank > 2^122 / 2^121`, `UPP ≥ 123 / 122`, `THR_W, MAJ > 2^115`, `THR_s ∘ THR ≥ 56`;
- `r = 3`: `signRank > 2^121 / 2^120`, `UPP ≥ 122 / 121`, `THR_W, MAJ > 2^114`, `THR_s ∘ THR ≥ 56`;
- `r = 4`: `signRank > 2^120 / 2^119`, `UPP ≥ 121 / 120`, `THR_W, MAJ > 2^113`, `THR_s ∘ THR ≥ 56`;
- `r = 8`: `signRank > 2^115 / 2^114`, `UPP ≥ 116 / 115`, `THR_W, MAJ > 2^109`, `THR_s ∘ THR ≥ 54`;
- `r = 16`: `signRank > 2^106 / 2^105`, `UPP ≥ 107 / 106`, `THR_W, MAJ > 2^103`, `THR_s ∘ THR ≥ 52`;
- `r = 32`: `signRank > 2^89 / 2^88`, `UPP ≥ 90 / 89`, `THR_W, MAJ > 2^92`, `THR_s ∘ THR ≥ 47`! -/
theorem secp256k1_multichild_bip32_yParity_floors :
    (∀ s : Fin 2 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 122 121 115 56 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 3 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 121 120 114 56 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 4 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 120 119 113 56 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 8 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 115 114 109 54 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 16 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 106 105 103 52 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 32 → ZMod Secp256k1.n, Function.Injective s →
      MultiChildConcreteFloors 89 88 92 47 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) := by
  obtain ⟨hsp, hn, hst⟩ := secp256k1_curve_numerics
  have hp3 : 3 ≤ Secp256k1.p := by norm_num [Secp256k1.p]
  have h1000 : 1000 < Secp256k1.p := by norm_num [Secp256k1.p]
  have hbn : 2 ^ 255 ≤ Secp256k1.n := by norm_num [Secp256k1.n]
  have hbig : (100000 : ℝ) ≤ (1 : ℝ) * (2 : ℝ) ^ 128 := by norm_num
  have hM := murogaWeightBound_track32_certs
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 2 ^ 115) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpYCoord, affPointY]) secp256k1_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 2 ^ 114) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpYCoord, affPointY]) secp256k1_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 13582436526037272940885276004188160) (c_W := 131 / 100)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst (by norm_num) hM.2.2.2.1 (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpYCoord, affPointY]) secp256k1_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 2 ^ 109) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpYCoord, affPointY]) secp256k1_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 2 ^ 103) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpYCoord, affPointY]) secp256k1_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 2 ^ 92) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpYCoord, affPointY]) secp256k1_hasRPole_both.1 s hs

/-- `[BREAKTHROUGH — FRONT B]` **100% UNCONDITIONAL Multi-Child BIP-32 `LSB(x)` XOR-Parity Circuit &
Communication Floors on Literal Bitcoin `secp256k1` (`r = 2, 3, 4, 8, 16, 32`, ZERO `G4`, ZERO HYPOTHESES!):**
- `r = 2`: `signRank > 2^123 / 2^122`, `UPP ≥ 124 / 123`, `THR_W, MAJ > 2^116`, **`THR_s ∘ THR ≥ 57`**! -/
theorem secp256k1_multichild_bip32_xLsb_floors :
    (∀ s : Fin 2 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 123 122 116 57 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 3 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 121 120 115 56 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 4 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 120 119 113 56 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 8 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 116 115 110 54 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 16 → ZMod Secp256k1.n, Function.Injective s → MultiChildConcreteFloors 107 106 104 52 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 32 → ZMod Secp256k1.n, Function.Injective s →
      MultiChildConcreteFloors 90 89 92 47 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) := by
  obtain ⟨hsp, hn, hst⟩ := secp256k1_curve_numerics
  have hp3 : 3 ≤ Secp256k1.p := by norm_num [Secp256k1.p]
  have h1000 : 1000 < Secp256k1.p := by norm_num [Secp256k1.p]
  have hbn : 2 ^ 255 ≤ Secp256k1.n := by norm_num [Secp256k1.n]
  have hbig : (100000 : ℝ) ≤ (1 : ℝ) * (2 : ℝ) ^ 128 := by norm_num
  have hM := murogaWeightBound_track32_certs
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 85692271772986899869965216205109984) (c_W := 104 / 100)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst (by norm_num) hM.2.2.2.2.1 (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpXCoord, affPointX]) secp256k1_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 2 ^ 115) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpXCoord, affPointX]) secp256k1_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 13582436526037272940885276004188160) (c_W := 131 / 100)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst (by norm_num) hM.2.2.2.1 (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpXCoord, affPointX]) secp256k1_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 2 ^ 110) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpXCoord, affPointX]) secp256k1_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 2 ^ 104) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpXCoord, affPointX]) secp256k1_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 128) (W_muroga := 2 ^ 92) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [secpXCoord, affPointX]) secp256k1_hasRPole_both.2 s hs

/-- `[BREAKTHROUGH — FRONT B]` **100% UNCONDITIONAL Multi-Child BIP-32 `y_parity` XOR-Parity Circuit &
Communication Floors on Literal `NIST P-521` (`r = 2, 3, 4, 8, 16, 32`, ZERO `G4`, ZERO HYPOTHESES!):**
Wired directly to Ben Carman's unconditional ECPP primality proof `P521UnconditionalECPP.p521_n_prime`
(PR #2, commit `b46194d`):
- `r = 2`: `signRank > 2^255 / 2^254`, `UPP ≥ 256 / 255`, `THR_W, MAJ > 2^247`, `THR_s ∘ THR ≥ 102`;
- `r = 3`: `signRank > 2^253 / 2^252`, `UPP ≥ 254 / 253`, `THR_W, MAJ > 2^246`, `THR_s ∘ THR ≥ 102`;
- `r = 4`: `signRank > 2^252 / 2^251`, `UPP ≥ 253 / 252`, `THR_W, MAJ > 2^245`, `THR_s ∘ THR ≥ 101`;
- `r = 8`: `signRank > 2^248 / 2^247`, `UPP ≥ 249 / 248`, `THR_W, MAJ > 2^241`, `THR_s ∘ THR ≥ 100`;
- `r = 16`: `signRank > 2^239 / 2^238`, `UPP ≥ 240 / 239`, `THR_W, MAJ > 2^235`, `THR_s ∘ THR ≥ 98`;
- `r = 32`: `signRank > 2^222 / 2^221`, `UPP ≥ 223 / 222`, `THR_W, MAJ > 2^223`, `THR_s ∘ THR ≥ 94`! -/
theorem p521_multichild_bip32_yParity_floors :
    (∀ s : Fin 2 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 255 254 247 102 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 3 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 253 252 246 102 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 4 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 252 251 245 101 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 8 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 248 247 241 100 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 16 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 239 238 235 98 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 32 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 222 221 223 94 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) := by
  obtain ⟨hsp, hn, hst⟩ := p521_curve_numerics
  have hp3 : 3 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p := by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]
  have h1000 : 1000 < RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p := by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]
  have hbn : 2 ^ 520 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n := by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
  have hbig : (100000 : ℝ) ≤ (141422 / 100000 : ℝ) * (2 : ℝ) ^ 260 := by norm_num
  have hM := murogaWeightBound_track32_certs
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 247) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.2.2.2.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521YCoord, affPointY]) p521_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 246) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.2.2.2.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521YCoord, affPointY]) p521_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 245) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521YCoord, affPointY]) p521_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 241) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521YCoord, affPointY]) p521_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 235) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521YCoord, affPointY]) p521_hasRPole_both.1 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 223) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521YCoord, affPointY]) p521_hasRPole_both.1 s hs

/-- `[BREAKTHROUGH — FRONT B]` **100% UNCONDITIONAL Multi-Child BIP-32 `LSB(x)` XOR-Parity Circuit &
Communication Floors on Literal `NIST P-521` (`r = 2, 3, 4, 8, 16, 32`, ZERO `G4`, ZERO HYPOTHESES!):** -/
theorem p521_multichild_bip32_xLsb_floors :
    (∀ s : Fin 2 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 255 254 247 102 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 3 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 254 253 246 102 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 4 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 253 252 245 101 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 8 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 248 247 241 100 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 16 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 239 238 235 98 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 32 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s →
      MultiChildConcreteFloors 222 221 223 94 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) := by
  obtain ⟨hsp, hn, hst⟩ := p521_curve_numerics
  have hp3 : 3 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p := by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]
  have h1000 : 1000 < RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p := by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]
  have hbn : 2 ^ 520 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n := by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
  have hbig : (100000 : ℝ) ≤ (141422 / 100000 : ℝ) * (2 : ℝ) ^ 260 := by norm_num
  have hM := murogaWeightBound_track32_certs
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 247) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.2.2.2.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521XCoord, affPointX]) p521_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 246) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.2.2.2.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521XCoord, affPointX]) p521_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 245) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521XCoord, affPointX]) p521_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 241) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521XCoord, affPointX]) p521_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 235) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521XCoord, affPointX]) p521_hasRPole_both.2 s hs
  · exact multichild_numeric_cert_transfer (h_exp := 260) (W_muroga := 2 ^ 223) (c_W := 1)
      hp3 h1000 (by decide) hbn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsp hbig hn hst le_rfl (hM.2.2.2.2.2.1.trans (by norm_num)) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [p521XCoord, affPointX]) p521_hasRPole_both.2 s hs

/-- **Universal Public-Key `xpub` BIP-32 & Fixed-Coefficient MuSig2/FROST Multi-Nonce `r`-Child
Bijection-Transport Theorem (via `Track27.bijection_transport_floors`):**
Transports ANY `MultiChildConcreteFloors` tuple verbatim onto BOTH:
1. Public-key `xpub` `r`-child derivation `(P₀, t) ↦ ⊕_j bit(P₀ + (t + s_j) • G)` (full group & `PubSub × Cube w`), AND
2. Fixed-coefficient MuSig2/FROST multi-nonce `r`-child XOR `(P₁, P₂) ↦ ⊕_j bit(c₁ • P₁ + c₂ • P₂ + Q_j)`
   for ALL `c₁ ≠ 0, c₂ ≠ 0` and ANY pairwise distinct nonce-tweak points `Q : Fin r → E(𝔽_p)`! -/
theorem cofactor_one_multichild_xpub_and_musig2_transport
    {p n r w sr_full sr_cube w_exp s_thr : ℕ} [Fact p.Prime] [Fact n.Prime]
    (hp5 : 5 ≤ p) (hwn : 2 ^ w ≤ n)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (coord : (shortWeierstrass a b).toAffine.Point → ZMod p)
    (hBase : ∀ s : Fin r → ZMod n, Function.Injective s →
      MultiChildConcreteFloors (b := w) sr_full sr_cube w_exp s_thr
        (bip32XorMatrix s (fun k => coord (k.val • G)))
        (bip32XorMatrixBits s (fun k => coord (k.val • G)))) :
    let PubSub := {P : (shortWeierstrass a b).toAffine.Point // ∃ u : Cube w, P = (cubeToZMod n w u).val • G}
    (∀ s : Fin r → ZMod n, Function.Injective s →
      let fXpub : (shortWeierstrass a b).toAffine.Point → ZMod n → Bool :=
        fun P₀ t => finXor fun j : Fin r => decide ((coord (P₀ + (t + s j).val • G)).val % 2 = 1)
      let fXpubSub : PubSub → Cube w → Bool := fun P₀ v => fXpub P₀.1 (cubeToZMod n w v)
      (2 ^ sr_full < signRank (boolSignMatrix fXpub)) ∧
      (∀ P : UPPProtocol (shortWeierstrass a b).toAffine.Point (ZMod n), P.Computes fXpub → sr_full + 1 ≤ P.depth) ∧
      (2 ^ sr_cube < signRank (boolSignMatrix fXpubSub)) ∧
      (∀ P : UPPProtocol PubSub (Cube w), P.Computes fXpubSub → sr_cube + 1 ≤ P.depth) ∧
      (∀ {s_g : ℕ} (C : ThrOfLTF s_g PubSub (Cube w)), (∀ P₀ v, C.eval P₀ v = fXpubSub P₀ v) → 2 ^ w_exp < C.weightSum) ∧
      (∀ {s_g : ℕ} (C : MajOfLTF s_g PubSub (Cube w)), (∀ P₀ v, C.eval P₀ v = fXpubSub P₀ v) → 2 ^ w_exp < s_g) ∧
      (∀ {s_g : ℕ} (C : RealThrOfLTF s_g PubSub (Cube w)), (∀ P₀ v, C.eval P₀ v = fXpubSub P₀ v) → s_thr ≤ s_g)) ∧
    (∀ {c₁ c₂ : ZMod n}, c₁ ≠ 0 → c₂ ≠ 0 →
      ∀ (Q : Fin r → (shortWeierstrass a b).toAffine.Point), Function.Injective Q →
      let fMu : (shortWeierstrass a b).toAffine.Point → (shortWeierstrass a b).toAffine.Point → Bool :=
        fun P₁ P₂ => finXor fun j : Fin r => decide ((coord (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)
      let MuSub (c : ZMod n) := {P : (shortWeierstrass a b).toAffine.Point //
        ∃ u : Cube w, c.val • P = (cubeToZMod n w u).val • G}
      let fMuSub : MuSub c₁ → MuSub c₂ → Bool := fun P₁ P₂ => fMu P₁.1 P₂.1
      (2 ^ sr_full < signRank (boolSignMatrix fMu)) ∧
      (∀ P : UPPProtocol (shortWeierstrass a b).toAffine.Point (shortWeierstrass a b).toAffine.Point, P.Computes fMu → sr_full + 1 ≤ P.depth) ∧
      (2 ^ sr_cube < signRank (boolSignMatrix fMuSub)) ∧
      (∀ P : UPPProtocol (MuSub c₁) (MuSub c₂), P.Computes fMuSub → sr_cube + 1 ≤ P.depth) ∧
      (∀ {s_g : ℕ} (C : ThrOfLTF s_g (MuSub c₁) (MuSub c₂)), (∀ P₁ P₂, C.eval P₁ P₂ = fMuSub P₁ P₂) → 2 ^ w_exp < C.weightSum) ∧
      (∀ {s_g : ℕ} (C : MajOfLTF s_g (MuSub c₁) (MuSub c₂)), (∀ P₁ P₂, C.eval P₁ P₂ = fMuSub P₁ P₂) → 2 ^ w_exp < s_g) ∧
      (∀ {s_g : ℕ} (C : RealThrOfLTF s_g (MuSub c₁) (MuSub c₂)), (∀ P₁ P₂, C.eval P₁ P₂ = fMuSub P₁ P₂) → s_thr ≤ s_g)) := by
  intro PubSub
  obtain ⟨e, he_val, _⟩ := shortWeierstrass_cofactor_one_addEquiv hp5 a b hΔ G hG_ne hnG hle hsq
  have hc_smul : ∀ (c : ZMod n) (P : (shortWeierstrass a b).toAffine.Point),
      c.val • P = e (c * e.symm P) := fun c P => by
    conv_lhs => rw [← e.apply_symm_apply P, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  let ι : Cube w → (shortWeierstrass a b).toAffine.Point := fun u => (cubeToZMod n w u).val • G
  have hι_inj : Function.Injective ι := fun u v h => cubeToZMod_injective hwn (e.injective (by rw [he_val, he_val]; exact h))
  let eSub : PubSub ≃ Cube w :=
    (Equiv.ofBijective (fun u : Cube w => (⟨ι u, ⟨u, rfl⟩⟩ : PubSub)) ⟨fun u v h => hι_inj (congrArg Subtype.val h), fun ⟨P, u, hu⟩ => ⟨u, Subtype.ext hu.symm⟩⟩).symm
  have heSub_val : ∀ P₀ : PubSub, P₀.1 = ι (eSub P₀) := fun P₀ => (congrArg Subtype.val (eSub.symm_apply_apply P₀)).symm
  constructor
  · intro s hs_inj fXpub fXpubSub
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hBase s hs_inj
    have hfull_eq : fXpub = fun P₀ t => bip32XorMatrix s (fun k => coord (k.val • G)) (e.symm P₀) t := by
      funext P₀ t; dsimp only [fXpub, bip32XorMatrix, bip32XorParity]; congr 1; funext j
      have hpt : P₀ + (t + s j).val • G = (e.symm P₀ + t + s j).val • G := by
        conv_lhs => rw [← e.apply_symm_apply P₀]
        rw [← he_val, ← he_val, ← map_add, add_assoc]
      rw [hpt]
    have hsub_eq : fXpubSub = fun P₀ v => bip32XorMatrixBits s (fun k => coord (k.val • G)) (eSub P₀) v := by
      funext P₀ v; dsimp only [fXpubSub, fXpub, bip32XorMatrixBits, bip32XorMatrix, bip32XorParity]; rw [heSub_val P₀]; congr 1; funext j
      have hpt : ι (eSub P₀) + (cubeToZMod n w v + s j).val • G =
          (cubeToZMod n w (eSub P₀) + cubeToZMod n w v + s j).val • G := by
        dsimp only [ι]; rw [← he_val, ← he_val, ← map_add, he_val, add_assoc]
      rw [hpt]
    have tF := bijection_transport_floors (bip32XorMatrix s (fun k => coord (k.val • G))) e.symm.toEquiv (Equiv.refl _)
    have tS := bijection_transport_floors (bip32XorMatrixBits s (fun k => coord (k.val • G))) eSub (Equiv.refl _)
    rw [hfull_eq, hsub_eq]; exact ⟨tF.1.symm ▸ h1, tF.2.1 _ h2, tS.1.symm ▸ h3, tS.2.1 _ h4, tS.2.2.1 _ h5, tS.2.2.2.1 _ h6, tS.2.2.2.2 _ h7⟩
  · intro c₁ c₂ hc₁ hc₂ Q hQ_inj fMu MuSub fMuSub
    let sQ : Fin r → ZMod n := fun j => e.symm (Q j)
    have hsQ_inj : Function.Injective sQ := e.symm.injective.comp hQ_inj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hBase sQ hsQ_inj
    let eX : (shortWeierstrass a b).toAffine.Point ≃ ZMod n := e.symm.toEquiv.trans (Equiv.mulLeft₀ c₁ hc₁)
    let eY : (shortWeierstrass a b).toAffine.Point ≃ ZMod n := e.symm.toEquiv.trans (Equiv.mulLeft₀ c₂ hc₂)
    let mkMuFwd : ∀ (c : ZMod n), c ≠ 0 → Cube w → MuSub c := fun c hc u =>
      ⟨e (c⁻¹ * cubeToZMod n w u), ⟨u, by
        rw [hc_smul, e.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, he_val]⟩⟩
    let mkMuBij : ∀ (c : ZMod n) (hc : c ≠ 0), Function.Bijective (mkMuFwd c hc) := fun c hc =>
      ⟨fun u v h => cubeToZMod_injective hwn (mul_left_cancel₀ (inv_ne_zero hc) (e.injective (congrArg Subtype.val h))),
       fun ⟨P, u, hu⟩ => ⟨u, Subtype.ext (by
        rw [hc_smul, ← he_val] at hu; have h1 := e.injective hu; have h2 : e.symm P = c⁻¹ * cubeToZMod n w u := by rw [← h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        dsimp only [mkMuFwd]; rw [← h2, e.apply_symm_apply])⟩⟩
    let mkMuEquiv : ∀ (c : ZMod n), c ≠ 0 → MuSub c ≃ Cube w := fun c hc =>
      (Equiv.ofBijective (mkMuFwd c hc) (mkMuBij c hc)).symm
    let eS₁ : MuSub c₁ ≃ Cube w := mkMuEquiv c₁ hc₁; let eS₂ : MuSub c₂ ≃ Cube w := mkMuEquiv c₂ hc₂
    have heS_val : ∀ (c : ZMod n) (hc : c ≠ 0) (P : MuSub c),
        c.val • P.1 = (cubeToZMod n w (mkMuEquiv c hc P)).val • G := fun c hc P => by
      have h1 : (mkMuFwd c hc (mkMuEquiv c hc P)).1 = P.1 :=
        congrArg Subtype.val ((Equiv.ofBijective (mkMuFwd c hc) (mkMuBij c hc)).apply_symm_apply P)
      rw [← h1]; dsimp only [mkMuFwd]; rw [hc_smul, e.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, he_val]
    have hfull_eq : fMu = fun P₁ P₂ => bip32XorMatrix sQ (fun k => coord (k.val • G)) (eX P₁) (eY P₂) := by
      funext P₁ P₂; dsimp only [fMu, bip32XorMatrix, bip32XorParity, eX, eY, sQ]; congr 1; funext j
      have hpt : c₁.val • P₁ + c₂.val • P₂ + Q j = (c₁ * e.symm P₁ + c₂ * e.symm P₂ + e.symm (Q j)).val • G := by
        rw [hc_smul c₁ P₁, hc_smul c₂ P₂, ← he_val, map_add, map_add, e.apply_symm_apply]
      rw [hpt]; rfl
    have hsub_eq : fMuSub = fun P₁ P₂ => bip32XorMatrixBits sQ (fun k => coord (k.val • G)) (eS₁ P₁) (eS₂ P₂) := by
      funext P₁ P₂; dsimp only [fMuSub, fMu, bip32XorMatrixBits, bip32XorMatrix, bip32XorParity, sQ]; congr 1; funext j
      have hpt : c₁.val • P₁.1 + c₂.val • P₂.1 + Q j =
          (cubeToZMod n w (eS₁ P₁) + cubeToZMod n w (eS₂ P₂) + e.symm (Q j)).val • G := by
        rw [heS_val c₁ hc₁ P₁, heS_val c₂ hc₂ P₂, ← he_val, ← he_val, ← he_val, map_add, map_add, e.apply_symm_apply]
      rw [hpt]
    have tF := bijection_transport_floors (bip32XorMatrix sQ (fun k => coord (k.val • G))) eX eY
    have tS := bijection_transport_floors (bip32XorMatrixBits sQ (fun k => coord (k.val • G))) eS₁ eS₂
    rw [hfull_eq, hsub_eq]; exact ⟨tF.1.symm ▸ h1, tF.2.1 _ h2, tS.1.symm ▸ h3, tS.2.1 _ h4, tS.2.2.1 _ h5, tS.2.2.2.1 _ h6, tS.2.2.2.2 _ h7⟩

/-- `[BREAKTHROUGH — FRONT B]` **Zero-Hypothesis Public-Key `xpub` BIP-32 & MuSig2/FROST 2-Child XOR-Parity
Floors on Literal `secp256k1` & Literal `NIST P-521` (ZERO `G4`, ZERO HYPOTHESES!):**
Explicitly instantiates `cofactor_one_multichild_xpub_and_musig2_transport` at `r = 2`, exporting:
- **Public-key `xpub`:** full sign-rank, full `UPP`, and restricted `RealThrOfLTF` gate count
  (`secp256k1 y_parity`: `> 2^122, ≥ 123, ≥ 56`; `secp256k1 LSB(x)`: `> 2^123, ≥ 124, ≥ 57`;
  `NIST P-521 y_parity & LSB(x)`: `> 2^255, ≥ 256, ≥ 102`), AND
- **Fixed-coefficient MuSig2/FROST multi-nonce:** full sign-rank and full `UPP` (`> 2^122/2^123`,
  `≥ 123/124` on `secp256k1`; `> 2^255`, `≥ 256` on `NIST P-521`).
*(All 7 components for every `r ∈ {2, 3, 4, 8, 16, 32}` follow identically by composing
`cofactor_one_multichild_xpub_and_musig2_transport` with the four concrete floor flagships above.)* -/
theorem secp256k1_and_p521_multichild_xpub_and_musig2_floors :
    -- 1. `secp256k1` 2-child public-key `xpub` & MuSig2/FROST `y_parity`
    ((∀ s : Fin 2 → ZMod Secp256k1.n, Function.Injective s → (2 ^ 122 < signRank (boolSignMatrix (secpMultiChildXpubYParity s))) ∧
        (∀ P : UPPProtocol Secp256k1.affCurve.Point (ZMod Secp256k1.n), P.Computes (secpMultiChildXpubYParity s) → 123 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g SecpPubKey255 (Cube 255)),
          (∀ P₀ v, C.eval P₀ v = secpMultiChildXpubYParity s P₀.1 (cubeToZMod Secp256k1.n 255 v)) → 56 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod Secp256k1.n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → Secp256k1.affCurve.Point, Function.Injective Q →
        (2 ^ 122 < signRank (boolSignMatrix (secpMultiChildMuSig2YParity c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol Secp256k1.affCurve.Point Secp256k1.affCurve.Point, P.Computes (secpMultiChildMuSig2YParity c₁ c₂ Q) → 123 ≤ P.depth))) ∧
    -- 2. `secp256k1` 2-child public-key `xpub` & MuSig2/FROST `LSB(x)` (`THR_s ∘ THR ≥ 57`!)
    ((∀ s : Fin 2 → ZMod Secp256k1.n, Function.Injective s → (2 ^ 123 < signRank (boolSignMatrix (secpMultiChildXpubXLsb s))) ∧
        (∀ P : UPPProtocol Secp256k1.affCurve.Point (ZMod Secp256k1.n), P.Computes (secpMultiChildXpubXLsb s) → 124 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g SecpPubKey255 (Cube 255)),
          (∀ P₀ v, C.eval P₀ v = secpMultiChildXpubXLsb s P₀.1 (cubeToZMod Secp256k1.n 255 v)) → 57 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod Secp256k1.n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → Secp256k1.affCurve.Point, Function.Injective Q →
        (2 ^ 123 < signRank (boolSignMatrix (secpMultiChildMuSig2XLsb c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol Secp256k1.affCurve.Point Secp256k1.affCurve.Point, P.Computes (secpMultiChildMuSig2XLsb c₁ c₂ Q) → 124 ≤ P.depth))) ∧
    -- 3. `NIST P-521` 2-child public-key `xpub` & MuSig2/FROST `y_parity` (`THR_s ∘ THR ≥ 102`!)
    ((∀ s : Fin 2 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s → (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildXpubYParity s))) ∧
        (∀ P : UPPProtocol RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n),
          P.Computes (p521MultiChildXpubYParity s) → 256 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g P521PubKey520 (Cube 520)),
          (∀ P₀ v, C.eval P₀ v = p521MultiChildXpubYParity s P₀.1 (cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)) → 102 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point, Function.Injective Q →
        (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildMuSig2YParity c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point,
          P.Computes (p521MultiChildMuSig2YParity c₁ c₂ Q) → 256 ≤ P.depth))) ∧
    -- 4. `NIST P-521` 2-child public-key `xpub` & MuSig2/FROST `LSB(x)` (`THR_s ∘ THR ≥ 102`!)
    ((∀ s : Fin 2 → ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n, Function.Injective s → (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildXpubXLsb s))) ∧
        (∀ P : UPPProtocol RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n),
          P.Computes (p521MultiChildXpubXLsb s) → 256 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g P521PubKey520 (Cube 520)),
          (∀ P₀ v, C.eval P₀ v = p521MultiChildXpubXLsb s P₀.1 (cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)) → 102 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point, Function.Injective Q →
        (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildMuSig2XLsb c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point,
          P.Computes (p521MultiChildMuSig2XLsb c₁ c₂ Q) → 256 ≤ P.depth))) := by
  have hsy := cofactor_one_multichild_xpub_and_musig2_transport (w := 255) (by norm_num [Secp256k1.p])
    (by norm_num [Secp256k1.n]) (a := (0 : ZMod Secp256k1.p)) (b := 7) Secp256k1.curve_Δ_ne_zero Secp256k1.G
    Secp256k1.G_ne_zero Secp256k1.n_nsmul_G (by norm_num [Secp256k1.p, Secp256k1.n])
    (by norm_num [Secp256k1.p, Secp256k1.n]) affPointY secp256k1_multichild_bip32_yParity_floors.1
  have hsx := cofactor_one_multichild_xpub_and_musig2_transport (w := 255) (by norm_num [Secp256k1.p])
    (by norm_num [Secp256k1.n]) (a := (0 : ZMod Secp256k1.p)) (b := 7) Secp256k1.curve_Δ_ne_zero Secp256k1.G
    Secp256k1.G_ne_zero Secp256k1.n_nsmul_G (by norm_num [Secp256k1.p, Secp256k1.n])
    (by norm_num [Secp256k1.p, Secp256k1.n]) affPointX secp256k1_multichild_bip32_xLsb_floors.1
  have hpy := cofactor_one_multichild_xpub_and_musig2_transport (w := 520)
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]) (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n])
    (a := (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    (b := (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n])
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n])
    affPointY p521_multichild_bip32_yParity_floors.1
  have hpx := cofactor_one_multichild_xpub_and_musig2_transport (w := 520)
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]) (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n])
    (a := (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    (b := (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n])
    (by norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n])
    affPointX p521_multichild_bip32_xLsb_floors.1
  refine ⟨⟨fun s hs => ⟨(hsy.1 s hs).1, (hsy.1 s hs).2.1, (hsy.1 s hs).2.2.2.2.2.2⟩, fun hc₁ hc₂ Q hQ => ⟨(hsy.2 hc₁ hc₂ Q hQ).1, (hsy.2 hc₁ hc₂ Q hQ).2.1⟩⟩,
    ⟨fun s hs => ⟨(hsx.1 s hs).1, (hsx.1 s hs).2.1, (hsx.1 s hs).2.2.2.2.2.2⟩, fun hc₁ hc₂ Q hQ => ⟨(hsx.2 hc₁ hc₂ Q hQ).1, (hsx.2 hc₁ hc₂ Q hQ).2.1⟩⟩,
    ⟨fun s hs => ⟨(hpy.1 s hs).1, (hpy.1 s hs).2.1, (hpy.1 s hs).2.2.2.2.2.2⟩, fun hc₁ hc₂ Q hQ => ⟨(hpy.2 hc₁ hc₂ Q hQ).1, (hpy.2 hc₁ hc₂ Q hQ).2.1⟩⟩,
    ⟨fun s hs => ⟨(hpx.1 s hs).1, (hpx.1 s hs).2.1, (hpx.1 s hs).2.2.2.2.2.2⟩, fun hc₁ hc₂ Q hQ => ⟨(hpx.2 hc₁ hc₂ Q hQ).1, (hpx.2 hc₁ hc₂ Q hQ).2.1⟩⟩⟩

end Section3FrontB

end RhoFloor.Frontier.Track32
