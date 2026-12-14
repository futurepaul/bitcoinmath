module

public import Mathlib
public import BeyondDegUnaryEC.TraceWeilFence1A

/-!
# Trace Weil Fence 1 (Part B): Frobenius Descent, Euler Product, Root Extraction, & Sharp Weil Assembly
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536

namespace BeyondDegUnaryEC.EllipticWeil

open scoped BigOperators Polynomial Classical nonZeroDivisors
open Finset Polynomial
open BeyondDegUnaryEC BeyondDegUnaryEC.WeilCharSumEngine

section Section4IdealFactorizationAndBijection

/-! ### 4C. Frobenius Descent, Exact Bijection `FrobInvDiv_d ≃ {(Q, f)}`, & Vanishing `c_d = 0` -/

section FrobeniusDescentAndBijection

open Polynomial

/-- Base-change ring homomorphism `EllipticCoordRing K 1 a b →+* EllipticCoordRing K' 1 (φ a) (φ b)`
induced by any field homomorphism `φ : K →+* K'`. -/
noncomputable def EllipticCoordRing.mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b : K) :
    EllipticCoordRing K 1 a b →+* EllipticCoordRing K' 1 (φ a) (φ b) where
  toFun u := ⟨u.fst.map φ, u.snd.map φ⟩
  map_one' := by
    apply EllipticCoordRing.ext
    · change (1 : K[X]).map φ = 1; simp
    · change (0 : K[X]).map φ = 0; simp
  map_mul' u v := by
    apply EllipticCoordRing.ext
    · change (u.fst * v.fst + EllipticCoordRing.H 1 a b * u.snd * v.snd).map φ =
        u.fst.map φ * v.fst.map φ + EllipticCoordRing.H 1 (φ a) (φ b) * u.snd.map φ * v.snd.map φ
      have hH : (EllipticCoordRing.H 1 a b).map φ = EllipticCoordRing.H 1 (φ a) (φ b) := by
        unfold EllipticCoordRing.H; simp
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hH]
    · change (u.fst * v.snd + u.snd * v.fst).map φ =
        u.fst.map φ * v.snd.map φ + u.snd.map φ * v.fst.map φ
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
  map_zero' := by
    apply EllipticCoordRing.ext
    · change (0 : K[X]).map φ = 0; simp
    · change (0 : K[X]).map φ = 0; simp
  map_add' u v := by
    apply EllipticCoordRing.ext
    · change (u.fst + v.fst).map φ = u.fst.map φ + v.fst.map φ; exact Polynomial.map_add φ
    · change (u.snd + v.snd).map φ = u.snd.map φ + v.snd.map φ; exact Polynomial.map_add φ

lemma EllipticCoordRing.mapRingHom_injective {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b : K) : Function.Injective (EllipticCoordRing.mapRingHom φ a b) := by
  intro u v huv
  apply EllipticCoordRing.ext
  · exact Polynomial.map_injective φ φ.injective (congrArg EllipticCoordRing.fst huv)
  · exact Polynomial.map_injective φ φ.injective (congrArg EllipticCoordRing.snd huv)

lemma EllipticCoordRing.coeffE_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (u : EllipticCoordRing K 1 a b) (n : ℕ) :
    EllipticCoordRing.coeffE (EllipticCoordRing.mapRingHom φ a b u) n =
      φ (EllipticCoordRing.coeffE u n) := by
  unfold EllipticCoordRing.coeffE
  split_ifs
  · exact (map_zero φ).symm
  · exact Polynomial.coeff_map φ _
  · exact Polynomial.coeff_map φ _

lemma EllipticCoordRing.normPoly_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (u : EllipticCoordRing K 1 a b) :
    EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom φ a b u) =
      (EllipticCoordRing.normPoly u).map φ := by
  unfold EllipticCoordRing.normPoly
  have hH : (EllipticCoordRing.H 1 a b).map φ = EllipticCoordRing.H 1 (φ a) (φ b) := by
    unfold EllipticCoordRing.H; simp
  change (u.fst.map φ) ^ 2 - EllipticCoordRing.H 1 (φ a) (φ b) * (u.snd.map φ) ^ 2 = _
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow, hH]

lemma EllipticCoordRing.degInf_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (u : EllipticCoordRing K 1 a b) :
    (EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom φ a b u)).degree =
      (EllipticCoordRing.normPoly u).degree := by
  rw [normPoly_mapRingHom, Polynomial.degree_map_eq_of_injective φ.injective]

lemma EllipticCoordRing.isMonicDeg_mapRingHom_iff {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} {u : EllipticCoordRing K 1 a b} {D : ℕ} :
    EllipticCoordRing.IsMonicDeg (EllipticCoordRing.mapRingHom φ a b u) D ↔
      EllipticCoordRing.IsMonicDeg u D := by
  unfold EllipticCoordRing.IsMonicDeg
  rw [degInf_mapRingHom, coeffE_mapRingHom]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, φ.injective (by rw [h3, map_one])⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3, map_one]⟩

lemma EllipticCoordRing.quotTrace_X_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} {f : EllipticCoordRing K 1 a b} {D : ℕ}
    (hf : EllipticCoordRing.IsMonicDeg f D) :
    EllipticCoordRing.quotTrace (EllipticCoordRing.mapRingHom φ a b f)
      (EllipticCoordRing.eBasis (φ a) (φ b) 2) =
    φ (EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2)) := by
  have hf' := (isMonicDeg_mapRingHom_iff φ).mpr hf
  rw [quotTrace_X hf', quotTrace_X hf]
  simp only [coeffE_mapRingHom, map_add, map_mul, map_neg, map_pow, map_ofNat]

lemma EllipticCoordRing.quotTrace_Y_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} {f : EllipticCoordRing K 1 a b} {D : ℕ}
    (hf : EllipticCoordRing.IsMonicDeg f D) :
    EllipticCoordRing.quotTrace (EllipticCoordRing.mapRingHom φ a b f)
      (EllipticCoordRing.eBasis (φ a) (φ b) 3) =
    φ (EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3)) := by
  have hf' := (isMonicDeg_mapRingHom_iff φ).mpr hf
  rw [quotTrace_Y hf', quotTrace_Y hf]
  split_ifs <;> simp only [coeffE_mapRingHom, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_zero]

lemma shortWeierstrass_nonsingular_iff {K : Type*} [Field K] (a b x y : K) :
    (shortWeierstrass a b).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + a * x + b ∧ (3 * x ^ 2 + a ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', shortWeierstrass_equation_iff]
  change _ ∧ (0 * y - (3 * x ^ 2 + 2 * 0 * x + a) ≠ 0 ∨ 2 * y + 0 * x + 0 ≠ 0) ↔ _
  simp only [zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]

lemma shortWeierstrass_nonsingular_map_iff {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b x y : K) :
    (shortWeierstrass (φ a) (φ b)).toAffine.Nonsingular (φ x) (φ y) ↔
      (shortWeierstrass a b).toAffine.Nonsingular x y := by
  rw [shortWeierstrass_nonsingular_iff, shortWeierstrass_nonsingular_iff]
  have heq : φ y ^ 2 = φ x ^ 3 + φ a * φ x + φ b ↔ y ^ 2 = x ^ 3 + a * x + b := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add]
    exact φ.injective.eq_iff
  have h1 : 3 * φ x ^ 2 + φ a ≠ 0 ↔ 3 * x ^ 2 + a ≠ 0 := by
    have : 3 * φ x ^ 2 + φ a = φ (3 * x ^ 2 + a) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [this]; exact _root_.map_ne_zero φ
  have h2 : 2 * φ y ≠ 0 ↔ 2 * y ≠ 0 := by
    have : 2 * φ y = φ (2 * y) := by simp only [map_mul, map_ofNat]
    rw [this]; exact _root_.map_ne_zero φ
  rw [heq, h1, h2]

lemma shortWeierstrass_slope_map {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b x₁ x₂ y₁ y₂ : K) :
    φ ((shortWeierstrass a b).toAffine.slope x₁ x₂ y₁ y₂) =
      (shortWeierstrass (φ a) (φ b)).toAffine.slope (φ x₁) (φ x₂) (φ y₁) (φ y₂) := by
  unfold WeierstrassCurve.Affine.slope
  by_cases hx : x₁ = x₂
  · rw [ite_eq_left hx, ite_eq_left (congrArg φ hx)]
    simp only [shortWeierstrass_negY]
    by_cases hy : y₁ = -y₂
    · rw [ite_eq_left hy, ite_eq_left (by rw [hy, map_neg]), map_zero]
    · have hy' : φ y₁ ≠ -φ y₂ := fun h => hy (φ.injective (by rw [h, map_neg]))
      rw [ite_eq_right hy, ite_eq_right hy']
      change φ ((3 * x₁ ^ 2 + 2 * 0 * x₁ + a - 0 * y₁) / (y₁ - -y₁)) =
        (3 * φ x₁ ^ 2 + 2 * 0 * φ x₁ + φ a - 0 * φ y₁) / (φ y₁ - -φ y₁)
      simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero]
  · have hx' : φ x₁ ≠ φ x₂ := fun h => hx (φ.injective h)
    rw [ite_eq_right hx, ite_eq_right hx', map_div₀, map_sub, map_sub]

/-- Group homomorphism `(shortWeierstrass a b).toAffine.Point →+ (shortWeierstrass (φ a) (φ b)).toAffine.Point`
induced by any field homomorphism `φ : K →+* K'`. -/
noncomputable def shortWeierstrassPointMap {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b : K) :
    (shortWeierstrass a b).toAffine.Point →+ (shortWeierstrass (φ a) (φ b)).toAffine.Point where
  toFun P := match P with
    | 0 => 0
    | WeierstrassCurve.Affine.Point.some x y h =>
        WeierstrassCurve.Affine.Point.some (φ x) (φ y) ((shortWeierstrass_nonsingular_map_iff φ a b x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (shortWeierstrass a b).toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        have hxy' : φ x₁ = φ x₂ ∧ φ y₁ = (shortWeierstrass (φ a) (φ b)).toAffine.negY (φ x₂) (φ y₂) := by
          refine ⟨congrArg φ hxy.1, ?_⟩
          rw [shortWeierstrass_negY, hxy.2, shortWeierstrass_negY, map_neg]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
      · have hxy' : ¬ (φ x₁ = φ x₂ ∧ φ y₁ = (shortWeierstrass (φ a) (φ b)).toAffine.negY (φ x₂) (φ y₂)) := by
          rintro ⟨hx, hy⟩
          apply hxy
          refine ⟨φ.injective hx, ?_⟩
          rw [shortWeierstrass_negY] at hy ⊢
          exact φ.injective (by rw [hy, map_neg])
        rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hxy']
        dsimp only
        have hax : φ ((shortWeierstrass a b).toAffine.addX x₁ x₂ ((shortWeierstrass a b).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortWeierstrass (φ a) (φ b)).toAffine.addX (φ x₁) (φ x₂)
              ((shortWeierstrass (φ a) (φ b)).toAffine.slope (φ x₁) (φ x₂) (φ y₁) (φ y₂)) := by
          rw [shortWeierstrass_addX, shortWeierstrass_addX, ← shortWeierstrass_slope_map]
          simp only [map_sub, map_pow]
        have hay : φ ((shortWeierstrass a b).toAffine.addY x₁ x₂ y₁ ((shortWeierstrass a b).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortWeierstrass (φ a) (φ b)).toAffine.addY (φ x₁) (φ x₂) (φ y₁)
              ((shortWeierstrass (φ a) (φ b)).toAffine.slope (φ x₁) (φ x₂) (φ y₁) (φ y₂)) := by
          rw [shortWeierstrass_addY, shortWeierstrass_addY, ← shortWeierstrass_slope_map]
          simp only [map_neg, map_add, map_mul, map_sub, map_pow]
        simp only [hax, hay]

lemma shortWeierstrassPointMap_injective {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b : K) : Function.Injective (shortWeierstrassPointMap φ a b) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WeierstrassCurve.Affine.Point.some.injEq] at h ⊢
    exact ⟨φ.injective h.1, φ.injective h.2⟩

/-- Functorial map on affine points induced by `φ : K →+* K'`. -/
noncomputable def AffPt.map {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) : AffPt (φ a) (φ b) :=
  ⟨shortWeierstrassPointMap φ a b P.1, fun h0 =>
    P.2 (shortWeierstrassPointMap_injective φ a b (h0.trans (map_zero _).symm))⟩

lemma AffPt.map_val {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) :
    (P.map φ).1 = shortWeierstrassPointMap φ a b P.1 := rfl

lemma AffPt.map_x {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) : (P.map φ).x = φ P.x := by
  dsimp only [AffPt.map, AffPt.x]
  rw [P.pt_eq_some]; rfl

lemma AffPt.map_y {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) : (P.map φ).y = φ P.y := by
  dsimp only [AffPt.map, AffPt.y]
  rw [P.pt_eq_some]; rfl

lemma AffPt.map_neg {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) : (P.neg).map φ = (P.map φ).neg := by
  apply Subtype.ext
  exact AddMonoidHom.map_neg (shortWeierstrassPointMap φ a b) P.1

lemma AffPt.map_injective {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b : K) : Function.Injective (AffPt.map (a := a) (b := b) φ) := by
  intro P Q h
  exact Subtype.ext (shortWeierstrassPointMap_injective φ a b (congrArg Subtype.val h))

lemma AffPt.divSum_map {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (D : Multiset (AffPt a b)) :
    AffPt.divSum (D.map (AffPt.map φ)) = shortWeierstrassPointMap φ a b (AffPt.divSum D) := by
  unfold AffPt.divSum
  rw [Multiset.map_map, map_multiset_sum, Multiset.map_map]
  rfl

/-- Coordinate-ring automorphism induced by a field automorphism `σ : K ≃+* K` fixing `a, b`. -/
noncomputable def EllipticCoordRing.autOfFixed {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) :
    EllipticCoordRing K 1 a b ≃+* EllipticCoordRing K 1 a b :=
  let fwd : EllipticCoordRing K 1 a b →+* EllipticCoordRing K 1 a b :=
    { toFun := fun u => ⟨u.fst.map σ.toRingHom, u.snd.map σ.toRingHom⟩
      map_one' := by
        apply EllipticCoordRing.ext
        · change (1 : K[X]).map σ.toRingHom = 1; simp
        · change (0 : K[X]).map σ.toRingHom = 0; simp
      map_mul' := fun u v => by
        apply EllipticCoordRing.ext
        · change (u.fst * v.fst + EllipticCoordRing.H 1 a b * u.snd * v.snd).map σ.toRingHom =
            u.fst.map σ.toRingHom * v.fst.map σ.toRingHom +
              EllipticCoordRing.H 1 a b * u.snd.map σ.toRingHom * v.snd.map σ.toRingHom
          have hH : (EllipticCoordRing.H 1 a b).map σ.toRingHom = EllipticCoordRing.H 1 a b := by
            unfold EllipticCoordRing.H; simp [hσa, hσb]
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hH]
        · change (u.fst * v.snd + u.snd * v.fst).map σ.toRingHom =
            u.fst.map σ.toRingHom * v.snd.map σ.toRingHom + u.snd.map σ.toRingHom * v.fst.map σ.toRingHom
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
      map_zero' := by
        apply EllipticCoordRing.ext
        · change (0 : K[X]).map σ.toRingHom = 0; simp
        · change (0 : K[X]).map σ.toRingHom = 0; simp
      map_add' := fun u v => by
        apply EllipticCoordRing.ext
        · exact Polynomial.map_add σ.toRingHom
        · exact Polynomial.map_add σ.toRingHom }
  let inv : EllipticCoordRing K 1 a b → EllipticCoordRing K 1 a b :=
    fun u => ⟨u.fst.map σ.symm.toRingHom, u.snd.map σ.symm.toRingHom⟩
  RingEquiv.ofBijective fwd ⟨fun u v h => by
      apply EllipticCoordRing.ext
      · exact Polynomial.map_injective σ.toRingHom σ.injective (congrArg EllipticCoordRing.fst h)
      · exact Polynomial.map_injective σ.toRingHom σ.injective (congrArg EllipticCoordRing.snd h),
    fun u => ⟨inv u, by
      have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id K := by
        ext z; exact σ.apply_symm_apply z
      apply EllipticCoordRing.ext
      · change (u.fst.map σ.symm.toRingHom).map σ.toRingHom = u.fst
        rw [Polynomial.map_map, hcomp, Polynomial.map_id]
      · change (u.snd.map σ.symm.toRingHom).map σ.toRingHom = u.snd
        rw [Polynomial.map_map, hcomp, Polynomial.map_id]⟩⟩

lemma EllipticCoordRing.coeffE_autOfFixed {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (u : EllipticCoordRing K 1 a b) (n : ℕ) :
    EllipticCoordRing.coeffE (EllipticCoordRing.autOfFixed σ hσa hσb u) n =
      σ (EllipticCoordRing.coeffE u n) := by
  unfold EllipticCoordRing.coeffE
  split_ifs
  · exact (map_zero σ).symm
  · exact Polynomial.coeff_map σ.toRingHom _
  · exact Polynomial.coeff_map σ.toRingHom _

lemma EllipticCoordRing.degInf_autOfFixed {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (u : EllipticCoordRing K 1 a b) :
    (EllipticCoordRing.normPoly (EllipticCoordRing.autOfFixed σ hσa hσb u)).degree =
      (EllipticCoordRing.normPoly u).degree := by
  have hN : EllipticCoordRing.normPoly (EllipticCoordRing.autOfFixed σ hσa hσb u) =
      (EllipticCoordRing.normPoly u).map σ.toRingHom := by
    unfold EllipticCoordRing.normPoly
    have hH : (EllipticCoordRing.H 1 a b).map σ.toRingHom = EllipticCoordRing.H 1 a b := by
      unfold EllipticCoordRing.H; simp [hσa, hσb]
    change (u.fst.map σ.toRingHom) ^ 2 - EllipticCoordRing.H 1 a b * (u.snd.map σ.toRingHom) ^ 2 = _
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow, hH]
  rw [hN, Polynomial.degree_map_eq_of_injective σ.injective]

lemma EllipticCoordRing.isMonicDeg_autOfFixed {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    {u : EllipticCoordRing K 1 a b} {D : ℕ} (hu : EllipticCoordRing.IsMonicDeg u D) :
    EllipticCoordRing.IsMonicDeg (EllipticCoordRing.autOfFixed σ hσa hσb u) D :=
  ⟨hu.1, (degInf_autOfFixed σ hσa hσb u).trans hu.2.1,
    by rw [coeffE_autOfFixed, hu.2.2, map_one]⟩

/-- Automorphism of `W.CoordinateRing` induced by a field automorphism `σ : K ≃+* K` fixing `a, b`. -/
noncomputable def wCoordAut {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) :
    (shortWeierstrass a b).toAffine.CoordinateRing ≃+*
      (shortWeierstrass a b).toAffine.CoordinateRing :=
  ((EllipticCoordRing.toCoordRing a b).symm.toRingEquiv.trans
    (EllipticCoordRing.autOfFixed σ hσa hσb)).trans
    (EllipticCoordRing.toCoordRing a b).toRingEquiv

lemma wCoordAut_toCoordRing {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (u : EllipticCoordRing K 1 a b) :
    wCoordAut σ hσa hσb (EllipticCoordRing.toCoordRing a b u) =
      EllipticCoordRing.toCoordRing a b (EllipticCoordRing.autOfFixed σ hσa hσb u) := by
  change (EllipticCoordRing.toCoordRing a b)
    (EllipticCoordRing.autOfFixed σ hσa hσb
      ((EllipticCoordRing.toCoordRing a b).symm (EllipticCoordRing.toCoordRing a b u))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- Helper: transport an elliptic-point group hom along `a₁ = a₂` and `b₁ = b₂`. -/
noncomputable def castWeierstrassHom {K : Type*} [Field K] {a₁ b₁ a₂ b₂ : K}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : (shortWeierstrass a₂ b₂).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point) :
    (shortWeierstrass a₂ b₂).toAffine.Point →+ (shortWeierstrass a₂ b₂).toAffine.Point := by
  subst ha; subst hb; exact f

lemma castWeierstrassHom_some {K : Type*} [Field K] {a₁ b₁ a₂ b₂ : K}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : (shortWeierstrass a₂ b₂).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point)
    (P : (shortWeierstrass a₂ b₂).toAffine.Point)
    (x y : K) (h₁ : (shortWeierstrass a₁ b₁).toAffine.Nonsingular x y)
    (h₂ : (shortWeierstrass a₂ b₂).toAffine.Nonsingular x y)
    (hf : f P = WeierstrassCurve.Affine.Point.some x y h₁) :
    castWeierstrassHom ha hb f P = WeierstrassCurve.Affine.Point.some x y h₂ := by
  subst ha; subst hb; exact hf

/-- Automorphism of `E(K)` and `AffPt a b` induced by a field automorphism `σ : K ≃+* K` fixing `a, b`. -/
noncomputable def pointAutOfFixed {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) :
    (shortWeierstrass a b).toAffine.Point →+ (shortWeierstrass a b).toAffine.Point :=
  castWeierstrassHom (a₁ := σ.toRingHom a) (b₁ := σ.toRingHom b) hσa hσb
    (shortWeierstrassPointMap σ.toRingHom a b)

noncomputable def affPtAut {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) :
    AffPt a b ≃ AffPt a b where
  toFun P :=
    have hns : (shortWeierstrass a b).toAffine.Nonsingular (σ P.x) (σ P.y) := by
      have h := (shortWeierstrass_nonsingular_map_iff σ.toRingHom a b P.x P.y).mpr P.ns
      rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hσa, hσb] at h
    ⟨WeierstrassCurve.Affine.Point.some (σ P.x) (σ P.y) hns,
      WeierstrassCurve.Affine.Point.some_ne_zero _⟩
  invFun P :=
    have hσa' : σ.symm a = a := σ.injective (by rw [σ.apply_symm_apply, hσa])
    have hσb' : σ.symm b = b := σ.injective (by rw [σ.apply_symm_apply, hσb])
    have hns : (shortWeierstrass a b).toAffine.Nonsingular (σ.symm P.x) (σ.symm P.y) := by
      have h := (shortWeierstrass_nonsingular_map_iff σ.symm.toRingHom a b P.x P.y).mpr P.ns
      rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hσa', hσb'] at h
    ⟨WeierstrassCurve.Affine.Point.some (σ.symm P.x) (σ.symm P.y) hns,
      WeierstrassCurve.Affine.Point.some_ne_zero _⟩
  left_inv P := by
    apply AffPt.ext_xy
    · exact σ.symm_apply_apply P.x
    · exact σ.symm_apply_apply P.y
  right_inv P := by
    apply AffPt.ext_xy
    · exact σ.apply_symm_apply P.x
    · exact σ.apply_symm_apply P.y

lemma affPtAut_x {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (P : AffPt a b) :
    (affPtAut σ hσa hσb P).x = σ P.x := rfl

lemma affPtAut_y {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (P : AffPt a b) :
    (affPtAut σ hσa hσb P).y = σ P.y := rfl

lemma affPtAut_neg {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (P : AffPt a b) :
    affPtAut σ hσa hσb P.neg = (affPtAut σ hσa hσb P).neg := by
  apply AffPt.ext_xy
  · rw [affPtAut_x, AffPt.neg_x, AffPt.neg_x, affPtAut_x]
  · rw [affPtAut_y, AffPt.neg_y, AffPt.neg_y, affPtAut_y, map_neg]

lemma pointAutOfFixed_some {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (P : AffPt a b) :
    pointAutOfFixed σ hσa hσb P.1 = (affPtAut σ hσa hσb P).1 := by
  dsimp only [pointAutOfFixed]
  refine castWeierstrassHom_some hσa hσb (shortWeierstrassPointMap σ.toRingHom a b) P.1
    (σ P.x) (σ P.y) ((shortWeierstrass_nonsingular_map_iff σ.toRingHom a b P.x P.y).mpr P.ns) _ ?_
  conv_lhs => rw [P.pt_eq_some]
  rfl

lemma pointAutOfFixed_divSum {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (D : Multiset (AffPt a b)) :
    pointAutOfFixed σ hσa hσb (AffPt.divSum D) =
      AffPt.divSum (D.map (affPtAut σ hσa hσb)) := by
  unfold AffPt.divSum
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun P _ => ?_
  exact pointAutOfFixed_some σ hσa hσb P

lemma map_ptIdeal_wCoordAut {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (P : AffPt a b) :
    Ideal.map (wCoordAut σ hσa hσb).toRingHom P.ptIdeal = (affPtAut σ hσa hσb P).ptIdeal := by
  unfold AffPt.ptIdeal WeierstrassCurve.Affine.CoordinateRing.XYIdeal
  rw [Ideal.map_span, Set.image_pair]
  have hX : (wCoordAut σ hσa hσb).toRingHom
      (WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrass a b).toAffine P.x) =
      WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrass a b).toAffine (σ P.x) := by
    change wCoordAut σ hσa hσb _ = _
    rw [← EllipticCoordRing.toCoordRing_X_sub_C, wCoordAut_toCoordRing,
      ← EllipticCoordRing.toCoordRing_X_sub_C]
    congr 1; apply EllipticCoordRing.ext
    · change (X - C P.x).map σ.toRingHom = X - C (σ P.x); simp
    · change (0 : K[X]).map σ.toRingHom = 0; simp
  have hY : (wCoordAut σ hσa hσb).toRingHom
      (WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrass a b).toAffine (C P.y)) =
      WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrass a b).toAffine (C (σ P.y)) := by
    change wCoordAut σ hσa hσb _ = _
    rw [← EllipticCoordRing.toCoordRing_Y_sub_line, wCoordAut_toCoordRing,
      ← EllipticCoordRing.toCoordRing_Y_sub_line]
    congr 1; apply EllipticCoordRing.ext
    · change (-C P.y).map σ.toRingHom = -C (σ P.y); simp
    · change (1 : K[X]).map σ.toRingHom = 1; simp
  rw [hX, hY]; rfl

lemma map_divIdeal_wCoordAut {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (D : Multiset (AffPt a b)) :
    Ideal.map (wCoordAut σ hσa hσb).toRingHom (AffPt.divIdeal D) =
      AffPt.divIdeal (D.map (affPtAut σ hσa hσb)) := by
  induction D using Multiset.induction with
  | empty =>
    rw [AffPt.divIdeal_zero, Multiset.map_zero, AffPt.divIdeal_zero, Ideal.eq_top_iff_one]
    rw [← map_one (wCoordAut σ hσa hσb).toRingHom]
    exact Ideal.mem_map_of_mem _ trivial
  | cons P T ih =>
    rw [AffPt.divIdeal_cons, Multiset.map_cons, AffPt.divIdeal_cons,
      Ideal.map_mul, map_ptIdeal_wCoordAut, ih]

lemma EllipticCoordRing.IsMonicDeg.ne_zero {K : Type*} [Field K] {a b : K}
    {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : EllipticCoordRing.IsMonicDeg f D) : f ≠ 0 := by
  intro h0
  have hd := hf.2.1
  rw [h0, normPoly_zero, degree_zero] at hd
  exact WithBot.bot_ne_coe hd

/-- Triangle inequality for `degInf` on `EllipticCoordRing K 1 a b`. -/
lemma EllipticCoordRing.degInf_add_le {K : Type*} [Field K] {a b : K}
    (u v : EllipticCoordRing K 1 a b) :
    (EllipticCoordRing.normPoly (u + v)).degree ≤
      max (EllipticCoordRing.normPoly u).degree (EllipticCoordRing.normPoly v).degree := by
  rw [normPoly_degree_eq_max one_ne_zero (u + v),
    normPoly_degree_eq_max one_ne_zero u, normPoly_degree_eq_max one_ne_zero v]
  apply max_le
  · by_cases h0 : (u + v).fst = 0
    · rw [ite_eq_left h0]; exact bot_le
    · rw [ite_eq_right h0]
      by_cases hu : u.fst = 0
      · have hv : v.fst ≠ 0 := fun hv => h0 (by change u.fst + v.fst = 0; rw [hu, hv, add_zero])
        have hEq : (u + v).fst = v.fst := by change u.fst + v.fst = v.fst; rw [hu, zero_add]
        exact le_trans (by rw [hEq, ite_eq_right hv]) (le_trans (le_max_left _ _) (le_max_right _ _))
      · by_cases hv : v.fst = 0
        · have hEq : (u + v).fst = u.fst := by change u.fst + v.fst = u.fst; rw [hv, add_zero]
          exact le_trans (by rw [hEq, ite_eq_right hu]) (le_trans (le_max_left _ _) (le_max_left _ _))
        · rcases le_max_iff.mp (Polynomial.natDegree_add_le u.fst v.fst) with h1 | h2
          · have hlt : 2 * (u + v).fst.natDegree ≤ 2 * u.fst.natDegree := by change 2 * (u.fst + v.fst).natDegree ≤ _; omega
            exact le_trans (by rw [ite_eq_right hu]; exact WithBot.coe_le_coe.mpr hlt)
              (le_trans (le_max_left _ _) (le_max_left _ _))
          · have hlt : 2 * (u + v).fst.natDegree ≤ 2 * v.fst.natDegree := by change 2 * (u.fst + v.fst).natDegree ≤ _; omega
            exact le_trans (by rw [ite_eq_right hv]; exact WithBot.coe_le_coe.mpr hlt)
              (le_trans (le_max_left _ _) (le_max_right _ _))
  · by_cases h0 : (u + v).snd = 0
    · rw [ite_eq_left h0]; exact bot_le
    · rw [ite_eq_right h0]
      by_cases hu : u.snd = 0
      · have hv : v.snd ≠ 0 := fun hv => h0 (by change u.snd + v.snd = 0; rw [hu, hv, add_zero])
        have hEq : (u + v).snd = v.snd := by change u.snd + v.snd = v.snd; rw [hu, zero_add]
        exact le_trans (by rw [hEq, ite_eq_right hv]) (le_trans (le_max_right _ _) (le_max_right _ _))
      · by_cases hv : v.snd = 0
        · have hEq : (u + v).snd = u.snd := by change u.snd + v.snd = u.snd; rw [hv, add_zero]
          exact le_trans (by rw [hEq, ite_eq_right hu]) (le_trans (le_max_right _ _) (le_max_left _ _))
        · rcases le_max_iff.mp (Polynomial.natDegree_add_le u.snd v.snd) with h1 | h2
          · have hlt : 2 * (u + v).snd.natDegree + 3 ≤ 2 * u.snd.natDegree + 3 := by change 2 * (u.snd + v.snd).natDegree + 3 ≤ _; omega
            exact le_trans (by rw [ite_eq_right hu]; exact WithBot.coe_le_coe.mpr hlt)
              (le_trans (le_max_right _ _) (le_max_left _ _))
          · have hlt : 2 * (u + v).snd.natDegree + 3 ≤ 2 * v.snd.natDegree + 3 := by change 2 * (u.snd + v.snd).natDegree + 3 ≤ _; omega
            exact le_trans (by rw [ite_eq_right hv]; exact WithBot.coe_le_coe.mpr hlt)
              (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Any two monic elements of `EllipticCoordRing K 1 a b` generating the same principal ideal are equal! -/
lemma EllipticCoordRing.eq_of_isMonicDeg_of_span_eq {K : Type*} [Field K] {a b : K}
    {f₁ f₂ : EllipticCoordRing K 1 a b} {D₁ D₂ : ℕ}
    (hf₁ : EllipticCoordRing.IsMonicDeg f₁ D₁) (hf₂ : EllipticCoordRing.IsMonicDeg f₂ D₂)
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b f₁} : Set _) =
      Ideal.span ({EllipticCoordRing.toCoordRing a b f₂} : Set _)) :
    f₁ = f₂ := by
  let _ : IsDomain (EllipticCoordRing K 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  have hspA : Ideal.span ({f₁} : Set _) = Ideal.span ({f₂} : Set _) := by
    have hback := congrArg (Ideal.map (EllipticCoordRing.toCoordRing a b).symm.toRingHom) hsp
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hback
    change Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} =
      Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} at hback
    rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hback
  have hf₁_ne : f₁ ≠ 0 := hf₁.ne_zero
  have h1 : f₁ ∈ Ideal.span ({f₂} : Set _) := by rw [← hspA]; exact Ideal.subset_span (Set.mem_singleton _)
  have h2 : f₂ ∈ Ideal.span ({f₁} : Set _) := by rw [hspA]; exact Ideal.subset_span (Set.mem_singleton _)
  rcases Ideal.mem_span_singleton.mp h1 with ⟨u, hu⟩
  rcases Ideal.mem_span_singleton.mp h2 with ⟨v, hv⟩
  have huv : u * v = 1 := mul_left_cancel₀ hf₁_ne (by rw [hv] at hu; linear_combination -hu)
  have hu_deg : (normPoly u).degree = (0 : ℕ) := by
    have hNuv : (normPoly u).degree + (normPoly v).degree = (0 : ℕ) := by
      rw [← degree_mul, ← normPoly_mul, huv]
      have h1' : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
      rw [h1', normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
    cases hu' : (normPoly u).degree with
    | bot => rw [hu', WithBot.bot_add] at hNuv; exact absurd hNuv WithBot.bot_ne_coe
    | coe nu =>
      cases hv' : (normPoly v).degree with
      | bot => rw [hv', WithBot.add_bot] at hNuv; exact absurd hNuv WithBot.bot_ne_coe
      | coe nv =>
        rw [hu', hv'] at hNuv
        have hadd : nu + nv = 0 := WithBot.coe_injective hNuv
        exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
  have hu_eq : u = algebraMap K _ (coeffE u 0) := by
    have hsum := eq_sum_coeffE_of_degInf_le (u := u) (M := 0) hu_deg.le
    have hset : (Finset.range 1).erase 1 = {0} := by decide
    rw [hset, Finset.sum_singleton, eBasis_zero, Algebra.smul_def, mul_one] at hsum
    exact hsum
  have hD_eq : D₁ = D₂ := by
    have hd := congrArg (fun x => (normPoly x).degree) hu
    rw [hf₁.2.1, normPoly_mul, degree_mul, hf₂.2.1, hu_deg] at hd
    change (D₁ : WithBot ℕ) = (D₂ : WithBot ℕ) + 0 at hd
    rw [add_zero] at hd
    exact WithBot.coe_injective hd
  subst hD_eq
  have hc1 : coeffE u 0 = 1 := by
    have hcf := congrArg (fun x => coeffE x D₁) hu
    rw [hf₁.2.2, hu_eq, mul_comm, ← Algebra.smul_def, coeffE_smul, hf₂.2.2, mul_one] at hcf
    exact hcf.symm
  rw [hu, hu_eq, hc1, map_one, mul_one]

/-- Point-sum trace equivalence for ANY monic `f` whose ideal equals `divIdeal D` (with `divSum D = 0`). -/
lemma EllipticCoordRing.quotTrace_of_divIdeal_eq_span {K : Type*} [Field K] {a b : K}
    {f : EllipticCoordRing K 1 a b} {D : Multiset (AffPt a b)}
    (hsum : AffPt.divSum D = 0)
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = AffPt.divIdeal D) :
    EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2) = (D.map AffPt.x).sum ∧
    EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3) = (D.map AffPt.y).sum := by
  obtain ⟨f', _, _, hf'_sp, hf'_tx, hf'_ty⟩ := AffPt.exists_monic_of_divSum_eq_zero D hsum
  have hspA : Ideal.span ({f} : Set _) = Ideal.span ({f'} : Set _) := by
    have hW : Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) =
        Ideal.span ({EllipticCoordRing.toCoordRing a b f'} : Set _) := hsp.trans hf'_sp.symm
    have hback := congrArg (Ideal.map (EllipticCoordRing.toCoordRing a b).symm.toRingHom) hW
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hback
    change Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} =
      Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} at hback
    rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hback
  exact ⟨(quotTrace_eq_of_span_eq hspA _).trans hf'_tx,
         (quotTrace_eq_of_span_eq hspA _).trans hf'_ty⟩

/-- Frobenius automorphism `z ↦ z ^ p` of `L = AlgebraicClosure (ZMod p)`. -/
noncomputable def frobAlgClos (p : ℕ) [hp : Fact p.Prime] :
    AlgebraicClosure (ZMod p) ≃+* AlgebraicClosure (ZMod p) := by
  let L := AlgebraicClosure (ZMod p)
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  refine RingEquiv.ofBijective (frobenius L p) ⟨(frobenius L p).injective, fun z => ?_⟩
  have hdeg : (X ^ p - C z : L[X]).degree ≠ 0 := by
    have hnat : (X ^ p - C z : L[X]).natDegree = p := by
      have hlt : (C z : L[X]).natDegree < (X ^ p : L[X]).natDegree := by
        rw [natDegree_C, natDegree_X_pow]; exact hp.out.pos
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    have hne : (X ^ p - C z : L[X]) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hnat; exact hp.out.ne_zero hnat.symm
    rw [degree_eq_natDegree hne, hnat]
    intro he; have : p = 0 := WithBot.coe_injective (he.trans WithBot.coe_zero.symm)
    exact hp.out.ne_zero this
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ p - C z : L[X]) hdeg
  refine ⟨r, ?_⟩
  rw [frobenius_def]
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hr
  exact sub_eq_zero.mp hr

lemma frobAlgClos_apply {p : ℕ} [Fact p.Prime] (z : AlgebraicClosure (ZMod p)) :
    frobAlgClos p z = z ^ p := by
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  change frobenius (AlgebraicClosure (ZMod p)) p z = z ^ p
  simp [frobenius_def]

lemma frobAlgClos_algebraMap {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    frobAlgClos p (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c := by
  rw [frobAlgClos_apply, ← map_pow, ZMod.pow_card]

/-- Elements of `AlgebraicClosure (ZMod p)` fixed by `z ↦ z^p` are precisely `range (algebraMap (ZMod p) L)`. -/
lemma frobAlgClos_fixed_iff {p : ℕ} [hp : Fact p.Prime] (z : AlgebraicClosure (ZMod p)) :
    frobAlgClos p z = z ↔ ∃ c : ZMod p, algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c = z := by
  let L := AlgebraicClosure (ZMod p)
  constructor
  · intro hfix
    let S : Finset L := Finset.univ.image (algebraMap (ZMod p) L)
    let P : L[X] := X ^ p - X
    have hP_deg : P.natDegree = p := by
      have hlt : (X : L[X]).natDegree < (X ^ p : L[X]).natDegree := by
        rw [natDegree_X, natDegree_X_pow]; exact hp.out.one_lt
      exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow p)
    have hP_ne : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hP_deg; exact hp.out.ne_zero hP_deg.symm
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) L).injective, Finset.card_univ, ZMod.card]
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
      simp only [P, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
    have hR_le : P.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg.le)
    have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (hS_card.symm ▸ hR_le)
    have hz_mem : z ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
      simp only [P, eval_sub, eval_pow, eval_X]
      rw [frobAlgClos_apply] at hfix; exact sub_eq_zero.mpr hfix
    rcases Finset.mem_image.mp hz_mem with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩; exact frobAlgClos_algebraMap c

/-- Frobenius automorphism on affine points `AffPt aL bL` over `L = AlgebraicClosure (ZMod p)`. -/
noncomputable abbrev frobAffPt {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) ≃
    AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) :=
  affPtAut (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)

/-- Frobenius automorphism on `EllipticCoordRing L 1 aL bL`. -/
noncomputable abbrev frobCoord {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    EllipticCoordRing (AlgebraicClosure (ZMod p)) 1
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) ≃+*
    EllipticCoordRing (AlgebraicClosure (ZMod p)) 1
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) :=
  EllipticCoordRing.autOfFixed (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)

/-- Frobenius automorphism on `W_L.CoordinateRing`. -/
noncomputable abbrev frobWCoord {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.CoordinateRing ≃+*
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.CoordinateRing :=
  wCoordAut (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)

/-- Frobenius group endomorphism on `E(L)`. -/
noncomputable abbrev frobPt {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Point →+
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Point :=
  pointAutOfFixed (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)

lemma frobCoord_fixed_iff {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (f : EllipticCoordRing (AlgebraicClosure (ZMod p)) 1
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    frobCoord a b f = f ↔
      ∃ f₀ : EllipticCoordRing (ZMod p) 1 a b,
        EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀ = f := by
  let L := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) L
  constructor
  · intro hfix
    have hcoeff : ∀ n : ℕ, ∃ c : ZMod p, ι c = EllipticCoordRing.coeffE f n := fun n => by
      rw [← frobAlgClos_fixed_iff,
        ← EllipticCoordRing.coeffE_autOfFixed (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b),
        hfix]
    choose c hc using hcoeff
    -- Reconstruct `f₀` directly from its `fst` and `snd` coefficients!
    have hfst_ex : ∃ P₀ : (ZMod p)[X], P₀.map ι = f.fst := by
      refine ⟨∑ k ∈ Finset.range (f.fst.natDegree + 1), C (c (2 * k)) * X ^ k, ?_⟩
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change ((∑ j ∈ Finset.range (f.fst.natDegree + 1), C (c (2 * j)) * X ^ j).map ι).coeff k = f.fst.coeff k
      rw [Polynomial.coeff_map]
      change ι ((Polynomial.lcoeff (ZMod p) k) (∑ j ∈ Finset.range (f.fst.natDegree + 1), C (c (2 * j)) * X ^ j)) = _
      rw [map_sum]
      change ι (∑ j ∈ Finset.range (f.fst.natDegree + 1), (C (c (2 * j)) * X ^ j).coeff k) = _
      by_cases hk : k < f.fst.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, hc (2 * k)]
          unfold EllipticCoordRing.coeffE
          rw [ite_eq_right (by omega : 2 * k ≠ 1), ite_eq_left (by omega : (2 * k) % 2 = 0)]
          congr 1; omega
        · intro j _ hjk
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hjk), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · rw [Finset.sum_eq_zero, map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
        intro j hj
        rw [Finset.mem_range] at hj
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : k ≠ j), mul_zero]
    have hsnd_ex : ∃ Q₀ : (ZMod p)[X], Q₀.map ι = f.snd := by
      refine ⟨∑ k ∈ Finset.range (f.snd.natDegree + 1), C (c (2 * k + 3)) * X ^ k, ?_⟩
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change ((∑ j ∈ Finset.range (f.snd.natDegree + 1), C (c (2 * j + 3)) * X ^ j).map ι).coeff k = f.snd.coeff k
      rw [Polynomial.coeff_map]
      change ι ((Polynomial.lcoeff (ZMod p) k) (∑ j ∈ Finset.range (f.snd.natDegree + 1), C (c (2 * j + 3)) * X ^ j)) = _
      rw [map_sum]
      change ι (∑ j ∈ Finset.range (f.snd.natDegree + 1), (C (c (2 * j + 3)) * X ^ j).coeff k) = _
      by_cases hk : k < f.snd.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, hc (2 * k + 3)]
          unfold EllipticCoordRing.coeffE
          rw [ite_eq_right (by omega : 2 * k + 3 ≠ 1), ite_eq_right (by omega : (2 * k + 3) % 2 ≠ 0)]
          congr 1; omega
        · intro j _ hjk
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hjk), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · rw [Finset.sum_eq_zero, map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
        intro j hj
        rw [Finset.mem_range] at hj
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : k ≠ j), mul_zero]
    rcases hfst_ex with ⟨P₀, hP₀⟩
    rcases hsnd_ex with ⟨Q₀, hQ₀⟩
    exact ⟨⟨P₀, Q₀⟩, EllipticCoordRing.ext hP₀ hQ₀⟩
  · rintro ⟨f₀, rfl⟩
    apply EllipticCoordRing.ext_coeffE; intro n
    rw [EllipticCoordRing.coeffE_autOfFixed, EllipticCoordRing.coeffE_mapRingHom, frobAlgClos_algebraMap]

/-- **Frobenius Descent for Monic Divisors:**
If `f` over `L = AlgebraicClosure (ZMod p)` is monic of degree `D` with `span {toCoordRing f} = divIdeal M`,
then `M` is Frobenius-invariant iff `f` descends to `EllipticCoordRing (ZMod p) 1 a b`! -/
lemma frob_descent_monic {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {M : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    {f : EllipticCoordRing (AlgebraicClosure (ZMod p)) 1
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    {D : ℕ} (hf : EllipticCoordRing.IsMonicDeg f D)
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing _ _ f} : Set _) = AffPt.divIdeal M) :
    M.map (frobAffPt a b) = M ↔
      ∃ f₀ : EllipticCoordRing (ZMod p) 1 a b,
        EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀ = f := by
  rw [← frobCoord_fixed_iff]
  constructor
  · intro hM
    have hsp_frob : Ideal.span ({EllipticCoordRing.toCoordRing _ _ (frobCoord a b f)} : Set _) =
        Ideal.span ({EllipticCoordRing.toCoordRing _ _ f} : Set _) := by
      have hmap := congrArg (Ideal.map (frobWCoord a b).toRingHom) hsp
      rw [Ideal.map_span, Set.image_singleton] at hmap
      change Ideal.span {frobWCoord a b (EllipticCoordRing.toCoordRing _ _ f)} = _ at hmap
      rw [wCoordAut_toCoordRing, map_divIdeal_wCoordAut, hM, ← hsp] at hmap
      exact hmap
    exact EllipticCoordRing.eq_of_isMonicDeg_of_span_eq
      (EllipticCoordRing.isMonicDeg_autOfFixed _ _ _ hf) hf hsp_frob
  · intro hfix
    apply AffPt.divIdeal_injective
    rw [← map_divIdeal_wCoordAut, ← hsp, Ideal.map_span, Set.image_singleton]
    change Ideal.span {frobWCoord a b (EllipticCoordRing.toCoordRing _ _ f)} = _
    rw [wCoordAut_toCoordRing, hfix, hsp]

/-- Monic elements of `EllipticCoordRing K 1 a b` of exact degree `D`. -/
abbrev MonicDeg {K : Type*} [Field K] (a b : K) (D : ℕ) : Type _ :=
  { f : EllipticCoordRing K 1 a b // EllipticCoordRing.IsMonicDeg f D }

/-- Monic elements of `EllipticCoordRing K 1 a b` of exact degree `D` vanishing at `Q : AffPt a b`. -/
abbrev MonicDegVanish {K : Type*} [Field K] (a b : K) (D : ℕ) (Q : AffPt a b) : Type _ :=
  { f : EllipticCoordRing K 1 a b // EllipticCoordRing.IsMonicDeg f D ∧
      f.fst.eval Q.x + Q.y * f.snd.eval Q.x = 0 }

/-- Explicit equivalence `MonicDeg a b D ≃ ((Finset.range D).erase 1 → K)` for `D ≥ 2`. -/
noncomputable def monicDegEquiv {K : Type*} [Field K] (a b : K) {D : ℕ} (hD : 2 ≤ D) :
    MonicDeg a b D ≃ (((Finset.range D).erase 1 : Finset ℕ) → K) where
  toFun f j := EllipticCoordRing.coeffE f.1 j.1
  invFun c :=
    let u : EllipticCoordRing K 1 a b :=
      EllipticCoordRing.eBasis a b D +
        ∑ j : ((Finset.range D).erase 1 : Finset ℕ), c j • EllipticCoordRing.eBasis a b j.1
    have hcoeff : ∀ n : ℕ, EllipticCoordRing.coeffE u n =
        if n = D then 1
        else if h : n ∈ (Finset.range D).erase 1 then c ⟨n, h⟩ else 0 := fun n => by
      dsimp only [u]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_eBasis, EllipticCoordRing.coeffE_sum]
      by_cases hnD : n = D
      · subst n
        rw [ite_eq_left ⟨by omega, rfl⟩, ite_eq_left rfl]
        have h0 : ∑ j : ((Finset.range D).erase 1 : Finset ℕ),
            EllipticCoordRing.coeffE (c j • EllipticCoordRing.eBasis a b j.1) D = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj : j.1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase j.2)
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), mul_zero]
        rw [h0, add_zero]
      · rw [ite_eq_right (by omega), ite_eq_right hnD, zero_add]
        by_cases hmem : n ∈ (Finset.range D).erase 1
        · rw [dite_eq_left hmem]
          rw [Finset.sum_eq_single (⟨n, hmem⟩ : ((Finset.range D).erase 1 : Finset ℕ))]
          · have hn1 : n ≠ 1 := (Finset.mem_erase.mp hmem).1
            rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
              ite_eq_left ⟨hn1, rfl⟩, mul_one]
          · intro j _ hjn
            rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
              ite_eq_right (by intro h; exact hjn (Subtype.ext h.2)), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [dite_eq_right hmem]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : j.1 ≠ n := fun h => hmem (h ▸ j.2)
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
            ite_eq_right (by omega), mul_zero]
    have hle : (EllipticCoordRing.normPoly u).degree ≤ (D : ℕ) := by
      have hsub : u = EllipticCoordRing.eBasis a b D +
          ∑ j : ((Finset.range D).erase 1 : Finset ℕ), c j • EllipticCoordRing.eBasis a b j.1 := rfl
      rw [hsub]
      refine (EllipticCoordRing.degInf_add_le _ _).trans (max_le
        (EllipticCoordRing.degInf_eBasis (by omega)).le ?_)
      have hsum_le : ∀ s : Finset ((Finset.range D).erase 1 : Finset ℕ),
          (EllipticCoordRing.normPoly (∑ j ∈ s, c j • EllipticCoordRing.eBasis a b j.1)).degree ≤ (D : ℕ) := fun s => by
        induction s using Finset.induction with
        | empty => simp [EllipticCoordRing.normPoly_zero]
        | insert x t hx ih =>
          rw [Finset.sum_insert hx]
          refine (EllipticCoordRing.degInf_add_le _ _).trans (max_le ?_ ih)
          by_cases hcx : c x = 0
          · rw [hcx, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact bot_le
          · have hx1 : x.1 ≠ 1 := (Finset.mem_erase.mp x.2).1
            have hxD : x.1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase x.2)
            rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
              EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 hcx), zero_add,
              EllipticCoordRing.degInf_eBasis hx1]
            exact WithBot.coe_le_coe.mpr hxD.le
      exact hsum_le Finset.univ
    have hdeg : (EllipticCoordRing.normPoly u).degree = (D : ℕ) := by
      apply le_antisymm hle
      by_contra hlt
      push Not at hlt
      have h0 : EllipticCoordRing.coeffE u D = 0 := EllipticCoordRing.coeffE_eq_zero_of_degInf_lt hlt
      rw [hcoeff D, ite_eq_left rfl] at h0
      exact one_ne_zero h0
    ⟨u, ⟨hD, hdeg, by rw [hcoeff D, ite_eq_left rfl]⟩⟩
  left_inv f := by
    apply Subtype.ext; apply EllipticCoordRing.ext_coeffE; intro n
    have hsum := EllipticCoordRing.eq_sum_coeffE_of_degInf_le (u := f.1) (M := D) f.2.2.1.le
    rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_eBasis, EllipticCoordRing.coeffE_sum]
    by_cases hnD : n = D
    · subst n
      rw [ite_eq_left ⟨by omega, rfl⟩, f.2.2.2]
      have h0 : ∑ j : ((Finset.range D).erase 1 : Finset ℕ),
          EllipticCoordRing.coeffE (EllipticCoordRing.coeffE f.1 j.1 • EllipticCoordRing.eBasis a b j.1) D = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : j.1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase j.2)
        rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), mul_zero]
      rw [h0, add_zero]
    · rw [ite_eq_right (by omega), zero_add]
      by_cases hmem : n ∈ (Finset.range D).erase 1
      · rw [Finset.sum_eq_single (⟨n, hmem⟩ : ((Finset.range D).erase 1 : Finset ℕ))]
        · have hn1 : n ≠ 1 := (Finset.mem_erase.mp hmem).1
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
            ite_eq_left ⟨hn1, rfl⟩, mul_one]
        · intro j _ hjn
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
            ite_eq_right (by intro h; exact hjn (Subtype.ext h.2)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero]
        · by_cases hn1 : n = 1
          · subst n; simp [EllipticCoordRing.coeffE]
          · have hgt : D < n := by
              simp only [Finset.mem_erase, Finset.mem_range, not_and_or, not_lt] at hmem
              omega
            exact (EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt f.2.2.1.le hgt).symm
        · intro j _
          have hne : j.1 ≠ n := fun h => hmem (h ▸ j.2)
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
            ite_eq_right (by omega), mul_zero]
  right_inv c := by
    funext j
    have hjD : j.1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase j.2)
    have hj1 : j.1 ≠ 1 := (Finset.mem_erase.mp j.2).1
    dsimp only
    rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_eBasis,
      ite_eq_right (by omega), zero_add, EllipticCoordRing.coeffE_sum]
    rw [Finset.sum_eq_single j]
    · rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_left ⟨hj1, rfl⟩, mul_one]
    · intro i _ hij
      rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_right (by intro h; exact hij (Subtype.ext h.2)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

noncomputable instance instFintypeMonicDeg {p : ℕ} [Fact p.Prime] (a b : ZMod p) (D : ℕ) :
    Fintype (MonicDeg a b D) := by
  by_cases hD : 2 ≤ D
  · exact Fintype.ofEquiv _ (monicDegEquiv a b hD).symm
  · refine ⟨∅, fun f => absurd f.2.1 hD⟩

noncomputable instance instFintypeMonicDegVanish {p : ℕ} [Fact p.Prime]
    (a b : ZMod p) (D : ℕ) (Q : AffPt a b) :
    Fintype (MonicDegVanish a b D Q) :=
  let emb : MonicDegVanish a b D Q ↪ MonicDeg a b D :=
    ⟨fun f => ⟨f.1, f.2.1⟩, fun _ _ h => Subtype.ext (congrArg (fun g : MonicDeg a b D => g.1) h)⟩
  Fintype.ofInjective emb emb.injective

noncomputable instance instFintypeAffPt {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Fintype (AffPt a b) :=
  Fintype.ofInjective (fun P : AffPt a b => (P.x, P.y))
    (fun _ _ h => AffPt.ext_xy (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Frobenius-invariant effective affine divisors of degree `d` on `E` over `L = AlgebraicClosure (ZMod p)`. -/
abbrev FrobInvDiv {p : ℕ} [Fact p.Prime] (a b : ZMod p) (d : ℕ) : Type _ :=
  { D : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) //
    D.card = d ∧ D.map (frobAffPt a b) = D }

lemma frob_sum_x_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {D : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hfrob : D.map (frobAffPt a b) = D) :
    frobAlgClos p (D.map AffPt.x).sum = (D.map AffPt.x).sum := by
  rw [map_multiset_sum, Multiset.map_map]
  conv_rhs => rw [← hfrob]
  rw [Multiset.map_map]; rfl

lemma frob_sum_y_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {D : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hfrob : D.map (frobAffPt a b) = D) :
    frobAlgClos p (D.map AffPt.y).sum = (D.map AffPt.y).sum := by
  rw [map_multiset_sum, Multiset.map_map]
  conv_rhs => rw [← hfrob]
  rw [Multiset.map_map]; rfl

/-- Unique `ZMod p` sum of `x`-coordinates of a Frobenius-invariant effective divisor `D`. -/
noncomputable def divCoordSumX {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) : ZMod p :=
  ((frobAlgClos_fixed_iff _).mp (frob_sum_x_fixed D.2.2)).choose

/-- Unique `ZMod p` sum of `y`-coordinates of a Frobenius-invariant effective divisor `D`. -/
noncomputable def divCoordSumY {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) : ZMod p :=
  ((frobAlgClos_fixed_iff _).mp (frob_sum_y_fixed D.2.2)).choose

lemma algebraMap_divCoordSumX {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (divCoordSumX D) = (D.1.map AffPt.x).sum :=
  ((frobAlgClos_fixed_iff _).mp (frob_sum_x_fixed D.2.2)).choose_spec

lemma algebraMap_divCoordSumY {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (divCoordSumY D) = (D.1.map AffPt.y).sum :=
  ((frobAlgClos_fixed_iff _).mp (frob_sum_y_fixed D.2.2)).choose_spec

/-- Helper: if `divIdeal D ≤ ptIdeal Q`, then `Q ∈ D`. -/
lemma mem_of_divIdeal_le_ptIdeal {K : Type*} [Field K] {a b : K}
    {D : Multiset (AffPt a b)} {Q : AffPt a b} (hle : AffPt.divIdeal D ≤ Q.ptIdeal) :
    Q ∈ D := by
  induction D using Multiset.induction with
  | empty =>
    rw [AffPt.divIdeal_zero] at hle
    exact absurd (top_le_iff.mp hle) (AffPt.ptIdeal_isMaximal Q).ne_top
  | cons P T ih =>
    rw [AffPt.divIdeal_cons] at hle
    rcases (AffPt.ptIdeal_isPrime Q).mul_le.mp hle with hP | hT
    · have hPQ : P.ptIdeal = Q.ptIdeal :=
        (AffPt.ptIdeal_isMaximal P).eq_of_le (AffPt.ptIdeal_isMaximal Q).ne_top hP
      rw [AffPt.ptIdeal_eq_iff.mp hPQ]; exact Multiset.mem_cons_self _ _
    · exact Multiset.mem_cons_of_mem (ih hT)

lemma two_ne_zero_algClos {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2 : (2 : AlgebraicClosure (ZMod p)) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) 2 :=
    (map_ofNat (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) 2).symm
  rw [h2]; exact (_root_.map_ne_zero (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).mpr h2p

lemma delta_ne_zero_algClos {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hΔ : (shortWeierstrass a b).Δ ≠ 0) :
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).Δ ≠ 0 := by
  have hmap : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).Δ =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (shortWeierstrass a b).Δ := by
    rw [shortWeierstrass_Δ, shortWeierstrass_Δ]
    simp only [map_neg, map_mul, map_add, map_pow, map_ofNat]
  rw [hmap]; exact (_root_.map_ne_zero (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).mpr hΔ

lemma exists_base_affPt_of_frob_fix {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))
    (hP : frobAffPt a b P = P) :
    ∃ Q : AffPt a b, Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) = P := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hx_fix : frobAlgClos p P.x = P.x := congrArg AffPt.x hP
  have hy_fix : frobAlgClos p P.y = P.y := congrArg AffPt.y hP
  rcases (frobAlgClos_fixed_iff P.x).mp hx_fix with ⟨x₀, hx₀⟩
  rcases (frobAlgClos_fixed_iff P.y).mp hy_fix with ⟨y₀, hy₀⟩
  have hns₀ : (shortWeierstrass a b).toAffine.Nonsingular x₀ y₀ := by
    rw [← shortWeierstrass_nonsingular_map_iff ι a b x₀ y₀, hx₀, hy₀]; exact P.ns
  refine ⟨⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns₀,
    WeierstrassCurve.Affine.Point.some_ne_zero _⟩, ?_⟩
  apply AffPt.ext_xy
  · rw [AffPt.map_x]; exact hx₀
  · rw [AffPt.map_y]; exact hy₀

lemma frobAffPt_map_base {p : ℕ} [Fact p.Prime] {a b : ZMod p} (Q : AffPt a b) :
    frobAffPt a b (Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) =
      Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) := by
  apply AffPt.ext_xy
  · rw [affPtAut_x, AffPt.map_x, frobAlgClos_algebraMap]
  · rw [affPtAut_y, AffPt.map_y, frobAlgClos_algebraMap]

/-- Forward map `FrobInvDiv a b d → MonicDeg a b d ⊕ Σ Q, MonicDegVanish a b (d + 1) Q.neg`. -/
noncomputable def divToParam {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (d : ℕ) (hd : 1 ≤ d) (D : FrobInvDiv a b d) :
    MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg :=
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  if hs : AffPt.divSum D.1 = 0 then
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      rcases Multiset.card_eq_one.mp (D.2.1.trans hd1) with ⟨P, hP⟩
      rw [hP, show ({P} : Multiset _) = P ::ₘ 0 from rfl, AffPt.divSum_cons, AffPt.divSum_zero, add_zero] at hs
      exact P.2 hs
    let hex := AffPt.exists_monic_of_divSum_eq_zero D.1 hs
    have hfL_monic : EllipticCoordRing.IsMonicDeg hex.choose d :=
      ⟨hd2, hex.choose_spec.1.trans (congrArg (Nat.cast : ℕ → WithBot ℕ) D.2.1),
        (congrArg (EllipticCoordRing.coeffE hex.choose) D.2.1.symm).trans hex.choose_spec.2.1⟩
    let hdesc := (frob_descent_monic hfL_monic hex.choose_spec.2.2.1).mp D.2.2
    Sum.inl ⟨hdesc.choose,
      (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mp (hdesc.choose_spec.symm ▸ hfL_monic)⟩
  else
    let QL : AffPt (ι a) (ι b) := ⟨AffPt.divSum D.1, hs⟩
    have hQL_fix : frobAffPt a b QL = QL := by
      apply Subtype.ext
      rw [← pointAutOfFixed_some]
      change frobPt a b (AffPt.divSum D.1) = AffPt.divSum D.1
      rw [pointAutOfFixed_divSum, D.2.2]
    let hQ_ex := exists_base_affPt_of_frob_fix QL hQL_fix
    let Q : AffPt a b := hQ_ex.choose
    let D' : Multiset (AffPt (ι a) (ι b)) := QL.neg ::ₘ D.1
    have hD'_sum : AffPt.divSum D' = 0 := by
      dsimp only [D', QL]; rw [AffPt.divSum_cons, AffPt.neg_val]; exact neg_add_cancel _
    have hD'_card : D'.card = d + 1 := by dsimp only [D']; rw [Multiset.card_cons, D.2.1]
    have hD'_frob : D'.map (frobAffPt a b) = D' := by
      dsimp only [D']; rw [Multiset.map_cons, affPtAut_neg, hQL_fix, D.2.2]
    let hex := AffPt.exists_monic_of_divSum_eq_zero D' hD'_sum
    have hfL_monic : EllipticCoordRing.IsMonicDeg hex.choose (d + 1) :=
      ⟨by omega, hex.choose_spec.1.trans (congrArg (Nat.cast : ℕ → WithBot ℕ) hD'_card),
        (congrArg (EllipticCoordRing.coeffE hex.choose) hD'_card.symm).trans hex.choose_spec.2.1⟩
    let hdesc := (frob_descent_monic hfL_monic hex.choose_spec.2.2.1).mp hD'_frob
    have hf₀_van : hdesc.choose.fst.eval Q.neg.x + Q.neg.y * hdesc.choose.snd.eval Q.neg.x = 0 := by
      have hmem : EllipticCoordRing.toCoordRing (ι a) (ι b) hex.choose ∈ QL.neg.ptIdeal :=
        Ideal.mul_le_left ((AffPt.divIdeal_cons QL.neg D.1).le
          (hex.choose_spec.2.2.1.le (Ideal.subset_span (Set.mem_singleton _))))
      have hev := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff QL.neg.ns.1 hex.choose).mp hmem
      have hQLneg : Q.neg.map ι = QL.neg := by rw [AffPt.map_neg, hQ_ex.choose_spec]
      rw [← hQLneg, AffPt.map_x, AffPt.map_y, ← hdesc.choose_spec] at hev
      change (hdesc.choose.fst.map ι).eval (ι Q.neg.x) +
        ι Q.neg.y * (hdesc.choose.snd.map ι).eval (ι Q.neg.x) = 0 at hev
      rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply, ← map_mul, ← map_add] at hev
      exact ι.injective (hev.trans (map_zero ι).symm)
    Sum.inr ⟨Q, ⟨hdesc.choose,
      (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mp (hdesc.choose_spec.symm ▸ hfL_monic),
      hf₀_van⟩⟩

lemma divToParam_inl_spec {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {d : ℕ} (hd : 1 ≤ d) (D : FrobInvDiv a b d) (hs : AffPt.divSum D.1 = 0) :
    ∃ f₀ : MonicDeg a b d,
      divToParam d hd D = Sum.inl f₀ ∧
      Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
        (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1))) =
        AffPt.divIdeal D.1 := by
  unfold divToParam
  rw [dite_eq_left hs]
  refine ⟨_, rfl, ?_⟩
  set hex := AffPt.exists_monic_of_divSum_eq_zero D.1 hs
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rcases Multiset.card_eq_one.mp (D.2.1.trans hd1) with ⟨P, hP⟩
    rw [hP, show ({P} : Multiset _) = P ::ₘ 0 from rfl, AffPt.divSum_cons, AffPt.divSum_zero, add_zero] at hs
    exact P.2 hs
  have hfL_monic : EllipticCoordRing.IsMonicDeg hex.choose d :=
    ⟨hd2, hex.choose_spec.1.trans (congrArg (Nat.cast : ℕ → WithBot ℕ) D.2.1),
      (congrArg (EllipticCoordRing.coeffE hex.choose) D.2.1.symm).trans hex.choose_spec.2.1⟩
  have hdesc := (frob_descent_monic hfL_monic hex.choose_spec.2.2.1).mp D.2.2
  change Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
    (EllipticCoordRing.mapRingHom _ a b hdesc.choose))) = _
  rw [hdesc.choose_spec]; exact hex.choose_spec.2.2.1

lemma divToParam_inr_spec {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {d : ℕ} (hd : 1 ≤ d) (D : FrobInvDiv a b d) (hs : AffPt.divSum D.1 ≠ 0) :
    ∃ (Q : AffPt a b) (f₀ : MonicDegVanish a b (d + 1) Q.neg),
      divToParam d hd D = Sum.inr ⟨Q, f₀⟩ ∧
      (Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).1 = AffPt.divSum D.1 ∧
      Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
        (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1))) =
        AffPt.divIdeal (Q.neg.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ::ₘ D.1) := by
  unfold divToParam
  rw [dite_eq_right hs]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · let QL : AffPt _ _ := ⟨AffPt.divSum D.1, hs⟩
    have hQL_fix : frobAffPt a b QL = QL := by
      apply Subtype.ext; rw [← pointAutOfFixed_some]
      change frobPt a b (AffPt.divSum D.1) = AffPt.divSum D.1
      rw [pointAutOfFixed_divSum, D.2.2]
    exact congrArg Subtype.val (exists_base_affPt_of_frob_fix QL hQL_fix).choose_spec
  · let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    let QL : AffPt (ι a) (ι b) := ⟨AffPt.divSum D.1, hs⟩
    have hQL_fix : frobAffPt a b QL = QL := by
      apply Subtype.ext; rw [← pointAutOfFixed_some]
      change frobPt a b (AffPt.divSum D.1) = AffPt.divSum D.1
      rw [pointAutOfFixed_divSum, D.2.2]
    have hQ_eq := (exists_base_affPt_of_frob_fix QL hQL_fix).choose_spec
    have hQLneg : (exists_base_affPt_of_frob_fix QL hQL_fix).choose.neg.map ι = QL.neg := by
      rw [AffPt.map_neg, hQ_eq]
    rw [hQLneg]
    let D' : Multiset (AffPt (ι a) (ι b)) := QL.neg ::ₘ D.1
    have hD'_sum : AffPt.divSum D' = 0 := by
      dsimp only [D', QL]; rw [AffPt.divSum_cons, AffPt.neg_val]; exact neg_add_cancel _
    have hD'_card : D'.card = d + 1 := by dsimp only [D']; rw [Multiset.card_cons, D.2.1]
    have hD'_frob : D'.map (frobAffPt a b) = D' := by
      dsimp only [D']; rw [Multiset.map_cons, affPtAut_neg, hQL_fix, D.2.2]
    set hex := AffPt.exists_monic_of_divSum_eq_zero D' hD'_sum
    have hfL_monic : EllipticCoordRing.IsMonicDeg hex.choose (d + 1) :=
      ⟨by omega, hex.choose_spec.1.trans (congrArg (Nat.cast : ℕ → WithBot ℕ) hD'_card),
        (congrArg (EllipticCoordRing.coeffE hex.choose) hD'_card.symm).trans hex.choose_spec.2.1⟩
    have hdesc := (frob_descent_monic hfL_monic hex.choose_spec.2.2.1).mp hD'_frob
    change Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
      (EllipticCoordRing.mapRingHom ι a b hdesc.choose))) = AffPt.divIdeal D'
    rw [hdesc.choose_spec]; exact hex.choose_spec.2.2.1

/-- Backward map `MonicDeg a b d ⊕ Σ Q, MonicDegVanish a b (d + 1) Q.neg → FrobInvDiv a b d`. -/
noncomputable def paramToDiv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ)
    (x : MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) :
    FrobInvDiv a b d :=
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  match x with
  | Sum.inl f₀ =>
    let fL := EllipticCoordRing.mapRingHom ι a b f₀.1
    have hfL_monic : EllipticCoordRing.IsMonicDeg fL d :=
      (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2
    let hex := AffPt.exists_divIdeal_eq_span (two_ne_zero_algClos hp5) (delta_ne_zero_algClos hΔ) fL hfL_monic.ne_zero
    ⟨hex.choose,
      WithBot.coe_injective (hex.choose_spec.2.1.symm.trans hfL_monic.2.1),
      (frob_descent_monic hfL_monic hex.choose_spec.1).mpr ⟨f₀.1, rfl⟩⟩
  | Sum.inr ⟨Q, f₀⟩ =>
    let fL := EllipticCoordRing.mapRingHom ι a b f₀.1
    have hfL_monic : EllipticCoordRing.IsMonicDeg fL (d + 1) :=
      (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2.1
    let hex := AffPt.exists_divIdeal_eq_span (two_ne_zero_algClos hp5) (delta_ne_zero_algClos hΔ) fL hfL_monic.ne_zero
    let D' := hex.choose
    have hD'_card : D'.card = d + 1 := WithBot.coe_injective (hex.choose_spec.2.1.symm.trans hfL_monic.2.1)
    have hD'_frob : D'.map (frobAffPt a b) = D' :=
      (frob_descent_monic hfL_monic hex.choose_spec.1).mpr ⟨f₀.1, rfl⟩
    let QLneg : AffPt (ι a) (ι b) := Q.neg.map ι
    have hmem : QLneg ∈ D' := by
      apply mem_of_divIdeal_le_ptIdeal
      rw [← hex.choose_spec.1, Ideal.span_singleton_le_iff_mem]
      unfold AffPt.ptIdeal
      rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff QLneg.ns.1]
      dsimp only [QLneg, fL]
      rw [AffPt.map_x, AffPt.map_y]
      change (f₀.1.fst.map ι).eval (ι Q.neg.x) + ι Q.neg.y * (f₀.1.snd.map ι).eval (ι Q.neg.x) = 0
      rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply, ← map_mul, ← map_add, f₀.2.2, map_zero]
    let D := D'.erase QLneg
    have hcons : QLneg ::ₘ D = D' := Multiset.cons_erase hmem
    have hD_card : D.card = d := by
      have := congrArg Multiset.card hcons
      rw [Multiset.card_cons, hD'_card] at this; omega
    have hD_frob : D.map (frobAffPt a b) = D := by
      have h1 : QLneg ::ₘ D.map (frobAffPt a b) = QLneg ::ₘ D := calc
        QLneg ::ₘ D.map (frobAffPt a b)
            = frobAffPt a b QLneg ::ₘ D.map (frobAffPt a b) := by rw [frobAffPt_map_base Q.neg]
        _ = (QLneg ::ₘ D).map (frobAffPt a b) := (Multiset.map_cons _ _ _).symm
        _ = D' := by rw [hcons, hD'_frob]
        _ = QLneg ::ₘ D := hcons.symm
      exact (Multiset.cons_inj_right QLneg).mp h1
    ⟨D, hD_card, hD_frob⟩

lemma paramToDiv_inl_spec {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ) (f₀ : MonicDeg a b d) :
    Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
      (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1))) =
      AffPt.divIdeal (paramToDiv hp5 hΔ d (Sum.inl f₀)).1 ∧
    AffPt.divSum (paramToDiv hp5 hΔ d (Sum.inl f₀)).1 = 0 := by
  unfold paramToDiv
  set fL := EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1
  have hfL_monic : EllipticCoordRing.IsMonicDeg fL d :=
    (EllipticCoordRing.isMonicDeg_mapRingHom_iff _).mpr f₀.2
  set hex := AffPt.exists_divIdeal_eq_span (two_ne_zero_algClos hp5) (delta_ne_zero_algClos hΔ) fL hfL_monic.ne_zero
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.2⟩

lemma paramToDiv_inr_spec {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ)
    (Q : AffPt a b) (f₀ : MonicDegVanish a b (d + 1) Q.neg) :
    Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
      (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1))) =
      AffPt.divIdeal (Q.neg.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ::ₘ
        (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1) ∧
    AffPt.divSum (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1 =
      (Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).1 := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  unfold paramToDiv
  set fL := EllipticCoordRing.mapRingHom ι a b f₀.1
  have hfL_monic : EllipticCoordRing.IsMonicDeg fL (d + 1) :=
    (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2.1
  set hex := AffPt.exists_divIdeal_eq_span (two_ne_zero_algClos hp5) (delta_ne_zero_algClos hΔ) fL hfL_monic.ne_zero
  set D' := hex.choose
  set QLneg : AffPt (ι a) (ι b) := Q.neg.map ι
  have hmem : QLneg ∈ D' := by
    apply mem_of_divIdeal_le_ptIdeal
    rw [← hex.choose_spec.1, Ideal.span_singleton_le_iff_mem]
    unfold AffPt.ptIdeal
    rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff QLneg.ns.1]
    dsimp only [QLneg, fL]
    rw [AffPt.map_x, AffPt.map_y]
    change (f₀.1.fst.map ι).eval (ι Q.neg.x) + ι Q.neg.y * (f₀.1.snd.map ι).eval (ι Q.neg.x) = 0
    rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply, ← map_mul, ← map_add, f₀.2.2, map_zero]
  have hcons : QLneg ::ₘ D'.erase QLneg = D' := Multiset.cons_erase hmem
  refine ⟨by change Ideal.span _ = AffPt.divIdeal (QLneg ::ₘ D'.erase QLneg); rw [hcons]; exact hex.choose_spec.1, ?_⟩
  change AffPt.divSum (D'.erase QLneg) = (Q.map ι).1
  have h0 : AffPt.divSum D' = 0 := hex.choose_spec.2.2
  rw [← hcons, AffPt.divSum_cons] at h0
  have hneg : QLneg.1 = -(Q.map ι).1 := by dsimp only [QLneg]; rw [AffPt.map_neg, AffPt.neg_val]
  rw [hneg] at h0
  exact (eq_of_neg_add_eq_zero h0).symm

/-- `[ADVANCE]` **EXACT BIJECTION `FrobInvDiv a b d ≃ MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg`:**
Every Frobenius-invariant effective affine divisor `D` of degree `d ≥ 1` on a smooth elliptic curve `E / 𝔽_p`
(`p ≥ 5`) corresponds bijectively to either:
- (`divSum D = 0`) a unique monic `f ∈ A` of `degInf f = d`, or
- (`divSum D = Q ∈ E_aff(𝔽_p)`) a unique pair `(Q, f)` with `f ∈ A` monic of `degInf f = d + 1` vanishing at `-Q`! -/
noncomputable def divEquivParam {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ) (hd : 1 ≤ d) :
    FrobInvDiv a b d ≃
      (MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) where
  toFun := divToParam d hd
  invFun := paramToDiv hp5 hΔ d
  left_inv D := by
    apply Subtype.ext
    by_cases hs : AffPt.divSum D.1 = 0
    · obtain ⟨f₀, hto, hsp1⟩ := divToParam_inl_spec hd D hs
      rw [hto]
      exact AffPt.divIdeal_injective ((paramToDiv_inl_spec hp5 hΔ d f₀).1.symm.trans hsp1)
    · obtain ⟨Q, f₀, hto, _, hsp1⟩ := divToParam_inr_spec hd D hs
      rw [hto]
      have hcons_eq : Q.neg.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ::ₘ
          (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1 =
          Q.neg.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ::ₘ D.1 :=
        AffPt.divIdeal_injective ((paramToDiv_inr_spec hp5 hΔ d Q f₀).1.symm.trans hsp1)
      exact (Multiset.cons_inj_right _).mp hcons_eq
  right_inv x := by
    let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    cases x with
    | inl f₀ =>
      obtain ⟨hsp1, hsum1⟩ := paramToDiv_inl_spec hp5 hΔ d f₀
      obtain ⟨f₁, hto, hsp2⟩ := divToParam_inl_spec hd (paramToDiv hp5 hΔ d (Sum.inl f₀)) hsum1
      rw [hto]; congr 1; apply Subtype.ext
      apply EllipticCoordRing.mapRingHom_injective ι a b
      exact EllipticCoordRing.eq_of_isMonicDeg_of_span_eq
        ((EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₁.2)
        ((EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2)
        (hsp2.trans hsp1.symm)
    | inr Qf =>
      rcases Qf with ⟨Q, f₀⟩
      obtain ⟨hsp1, hsum1⟩ := paramToDiv_inr_spec hp5 hΔ d Q f₀
      have hs : AffPt.divSum (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1 ≠ 0 := by
        rw [hsum1]; exact (Q.map ι).2
      obtain ⟨Q₁, f₁, hto, hQ1_sum, hsp2⟩ := divToParam_inr_spec hd (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)) hs
      rw [hto]; congr 1
      have hQ_eq : Q₁ = Q := AffPt.map_injective ι a b (Subtype.ext (hQ1_sum.trans hsum1))
      subst hQ_eq
      congr 1; apply Subtype.ext
      apply EllipticCoordRing.mapRingHom_injective ι a b
      exact EllipticCoordRing.eq_of_isMonicDeg_of_span_eq
        ((EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₁.2.1)
        ((EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2.1)
        (hsp2.trans hsp1.symm)

/-- Coordinate-sum formulas on the parameter side of `divEquivParam`. -/
noncomputable def paramSumX {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ} :
    (MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) → ZMod p
  | Sum.inl f₀ => EllipticCoordRing.quotTrace f₀.1 (EllipticCoordRing.eBasis a b 2)
  | Sum.inr ⟨Q, f₀⟩ => EllipticCoordRing.quotTrace f₀.1 (EllipticCoordRing.eBasis a b 2) - Q.x

noncomputable def paramSumY {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ} :
    (MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) → ZMod p
  | Sum.inl f₀ => EllipticCoordRing.quotTrace f₀.1 (EllipticCoordRing.eBasis a b 3)
  | Sum.inr ⟨Q, f₀⟩ => EllipticCoordRing.quotTrace f₀.1 (EllipticCoordRing.eBasis a b 3) + Q.y

lemma divCoordSum_eq_paramSum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    (x : MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) :
    divCoordSumX ((divEquivParam hp5 hΔ d hd).symm x) = paramSumX x ∧
    divCoordSumY ((divEquivParam hp5 hΔ d hd).symm x) = paramSumY x := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  cases x with
  | inl f₀ =>
    dsimp only [paramSumX, paramSumY, divEquivParam, Equiv.coe_fn_symm_mk]
    obtain ⟨hsp, hsum⟩ := paramToDiv_inl_spec hp5 hΔ d f₀
    have htr := EllipticCoordRing.quotTrace_of_divIdeal_eq_span hsum hsp
    constructor
    · apply ι.injective
      rw [algebraMap_divCoordSumX, ← EllipticCoordRing.quotTrace_X_mapRingHom ι f₀.2]
      exact htr.1.symm
    · apply ι.injective
      rw [algebraMap_divCoordSumY, ← EllipticCoordRing.quotTrace_Y_mapRingHom ι f₀.2]
      exact htr.2.symm
  | inr Qf =>
    rcases Qf with ⟨Q, f₀⟩
    dsimp only [paramSumX, paramSumY, divEquivParam, Equiv.coe_fn_symm_mk]
    obtain ⟨hsp, hsum⟩ := paramToDiv_inr_spec hp5 hΔ d Q f₀
    have hsum' : AffPt.divSum (Q.neg.map ι ::ₘ (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1) = 0 := by
      rw [AffPt.divSum_cons, AffPt.map_neg, AffPt.neg_val, hsum, neg_add_cancel]
    have htr := EllipticCoordRing.quotTrace_of_divIdeal_eq_span hsum' hsp
    constructor
    · apply ι.injective
      rw [algebraMap_divCoordSumX, map_sub, ← EllipticCoordRing.quotTrace_X_mapRingHom ι f₀.2.1, htr.1]
      rw [Multiset.map_cons, Multiset.sum_cons, AffPt.map_x, AffPt.neg_x]; ring
    · apply ι.injective
      rw [algebraMap_divCoordSumY, map_add, ← EllipticCoordRing.quotTrace_Y_mapRingHom ι f₀.2.1, htr.2]
      rw [Multiset.map_cons, Multiset.sum_cons, AffPt.map_y, AffPt.neg_y, map_neg]; ring

/-- `Fintype (FrobInvDiv a b d)` for all `d : ℕ` (for smooth curves over `𝔽_p`, `p ≥ 5`). -/
@[instance_reducible]
noncomputable def fintypeFrobInvDiv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ) :
    Fintype (FrobInvDiv a b d) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨{⟨0, rfl, by simp⟩}, fun D => ?_⟩
    rw [Finset.mem_singleton]; apply Subtype.ext; exact Multiset.card_eq_zero.mp D.2.1
  · exact Fintype.ofEquiv _ (divEquivParam hp5 hΔ d (by omega)).symm

/-- Effective-divisor `L`-series coefficient `c_d = ∑_{|D|=d, Frob(D)=D} ψ(∑_{P ∈ D} (ξ P.x + η P.y))`. -/
noncomputable def divCharSum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (ξ η : ZMod p) (d : ℕ) : ℂ :=
  letI : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
  ∑ D : FrobInvDiv a b d,
    (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ)

lemma divCharSum_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (ξ η : ZMod p) :
    divCharSum hp5 hΔ ξ η 0 = 1 := by
  unfold divCharSum
  let _ : Fintype (FrobInvDiv a b 0) := fintypeFrobInvDiv hp5 hΔ 0
  have huniq : ∀ D : FrobInvDiv a b 0, D = ⟨0, rfl, by simp⟩ := fun D =>
    Subtype.ext (Multiset.card_eq_zero.mp D.2.1)
  have h0x : divCoordSumX (⟨0, rfl, by simp⟩ : FrobInvDiv a b 0) = 0 := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    rw [algebraMap_divCoordSumX, map_zero]; simp
  have h0y : divCoordSumY (⟨0, rfl, by simp⟩ : FrobInvDiv a b 0) = 0 := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    rw [algebraMap_divCoordSumY, map_zero]; simp
  rw [Finset.sum_eq_single (⟨0, rfl, by simp⟩ : FrobInvDiv a b 0)]
  · rw [h0x, h0y]; simp
  · intro D _ hne; exact absurd (huniq D) hne
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma divCharSum_eq_param_sum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (ξ η : ZMod p) {d : ℕ} (hd : 1 ≤ d) :
    divCharSum hp5 hΔ ξ η d =
      (∑ f : MonicDeg a b d,
        (ZMod.stdAddChar (ξ * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) +
          η * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3)) : ℂ)) +
      ∑ Q : AffPt a b, ∑ f : MonicDegVanish a b (d + 1) Q.neg,
        (ZMod.stdAddChar (ξ * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) - Q.x) +
          η * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3) + Q.y)) : ℂ) := by
  unfold divCharSum
  let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
  rw [← Equiv.sum_comp (divEquivParam hp5 hΔ d hd).symm]
  simp_rw [(divCoordSum_eq_paramSum hp5 hΔ hd _).1, (divCoordSum_eq_paramSum hp5 hΔ hd _).2]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

/-- Reusable averaging lemma: if `shift : ZMod p → α → α` is bijective for every `t` and shifts
`val` linearly by `c * t` (`c ≠ 0`), then `∑ x : α, ψ(val x) = 0`! -/
lemma sum_stdAddChar_shift_eq_zero {p : ℕ} [hp : Fact p.Prime] {α : Type*} [Fintype α]
    (shift : ZMod p → α → α) (hbij : ∀ t : ZMod p, Function.Bijective (shift t))
    (val : α → ZMod p) (c : ZMod p) (hc : c ≠ 0)
    (hval : ∀ (t : ZMod p) (x : α), val (shift t x) = val x + c * t) :
    ∑ x : α, (ZMod.stdAddChar (val x) : ℂ) = 0 := by
  let S : ℂ := ∑ x : α, (ZMod.stdAddChar (val x) : ℂ)
  have hpS : (p : ℂ) * S = 0 := by
    have hsum_t : (p : ℂ) * S = ∑ t : ZMod p, ∑ x : α, (ZMod.stdAddChar (val (shift t x)) : ℂ) := by
      have h1 : ∀ t : ZMod p, ∑ x : α, (ZMod.stdAddChar (val (shift t x)) : ℂ) = S := fun t =>
        Fintype.sum_bijective (shift t) (hbij t) _ _ (fun _ => rfl)
      simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hsum_t, Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hsplit : ∑ t : ZMod p, (ZMod.stdAddChar (val (shift t x)) : ℂ) =
        (ZMod.stdAddChar (val x) : ℂ) * ∑ t : ZMod p, (ZMod.stdAddChar (c * t) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hval t x, AddChar.map_add_eq_mul]
    rw [hsplit]
    have h0 : ∑ t : ZMod p, (ZMod.stdAddChar (c * t) : ℂ) = 0 := by
      have hmul := sum_stdAddChar_mul (N := p) c
      rw [ite_eq_right hc] at hmul; exact hmul
    rw [h0, mul_zero]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact (mul_eq_zero.mp hpS).resolve_left hp_ne

/-- Helper: adding `v` (with `degInf v < D`) to a monic degree-`D` element preserves `IsMonicDeg · D`. -/
lemma isMonicDeg_add_lt {K : Type*} [Field K] {a b : K} {f v : EllipticCoordRing K 1 a b} {D : ℕ}
    (hf : EllipticCoordRing.IsMonicDeg f D) (hv : (EllipticCoordRing.normPoly v).degree < (D : ℕ)) :
    EllipticCoordRing.IsMonicDeg (f + v) D := by
  have hle : (EllipticCoordRing.normPoly (f + v)).degree ≤ (D : ℕ) :=
    (EllipticCoordRing.degInf_add_le f v).trans (max_le hf.2.1.le hv.le)
  have hcD : EllipticCoordRing.coeffE (f + v) D = 1 := by
    rw [EllipticCoordRing.coeffE_add, hf.2.2, EllipticCoordRing.coeffE_eq_zero_of_degInf_lt hv, add_zero]
  have hdeg : (EllipticCoordRing.normPoly (f + v)).degree = (D : ℕ) := by
    apply le_antisymm hle
    by_contra hlt; push Not at hlt
    have h0 := EllipticCoordRing.coeffE_eq_zero_of_degInf_lt hlt
    rw [hcD] at h0; exact one_ne_zero h0
  exact ⟨hf.1, hdeg, hcD⟩

/-- `[ADVANCE]` **COMPLETE FENCE 1 VANISHING FOR `η ≠ 0` (`c_d = 0` for ALL `d ≥ 5`):**
For every prime `p ≥ 5`, every smooth short Weierstrass curve `E / 𝔽_p`, every `(ξ, η)` with `η ≠ 0`,
and every `d ≥ 5`, the effective-divisor character sum `c_d` vanishes identically! -/
theorem divCharSum_eq_zero_of_eta_ne_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hη : η ≠ 0)
    {d : ℕ} (hd : 5 ≤ d) :
    divCharSum hp5 hΔ ξ η d = 0 := by
  have hneg3 : (-3 * η : ZMod p) ≠ 0 := by
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
      have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact mul_ne_zero (neg_ne_zero.mpr h3) hη
  rw [divCharSum_eq_param_sum hp5 hΔ ξ η (by omega : 1 ≤ d)]
  have h1 : ∑ f : MonicDeg a b d,
      (ZMod.stdAddChar (ξ * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) +
        η * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3)) : ℂ) = 0 := by
    let v : EllipticCoordRing (ZMod p) 1 a b := EllipticCoordRing.eBasis a b (d - 3)
    have hv_lt : ∀ t : ZMod p, (EllipticCoordRing.normPoly (t • v)).degree < (d : ℕ) := fun t => by
      by_cases ht : t = 0
      · rw [ht, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact WithBot.bot_lt_coe d
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
          EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 ht), zero_add,
          EllipticCoordRing.degInf_eBasis (by omega : d - 3 ≠ 1)]
        have hlt : d - 3 < d := by omega
        exact WithBot.coe_lt_coe.mpr hlt
    let shift : ZMod p → MonicDeg a b d → MonicDeg a b d :=
      fun t f => ⟨f.1 + t • v, isMonicDeg_add_lt f.2 (hv_lt t)⟩
    have hbij : ∀ t : ZMod p, Function.Bijective (shift t) := fun t =>
      Function.bijective_iff_has_inverse.mpr ⟨shift (-t),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_neg_cancel_right]),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero])⟩
    refine sum_stdAddChar_shift_eq_zero shift hbij _ (-3 * η) hneg3 (fun t f => ?_)
    have hcf1 : EllipticCoordRing.coeffE (shift t f).1 (d - 1) = EllipticCoordRing.coeffE f.1 (d - 1) := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_right (by omega), mul_zero, add_zero]
    have hcf2 : EllipticCoordRing.coeffE (shift t f).1 (d - 2) = EllipticCoordRing.coeffE f.1 (d - 2) := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_right (by omega), mul_zero, add_zero]
    have hcf3 : EllipticCoordRing.coeffE (shift t f).1 (d - 3) = EllipticCoordRing.coeffE f.1 (d - 3) + t := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_left ⟨by omega, rfl⟩, mul_one]
    rw [EllipticCoordRing.quotTrace_X (shift t f).2, EllipticCoordRing.quotTrace_X f.2,
      EllipticCoordRing.quotTrace_Y (shift t f).2, EllipticCoordRing.quotTrace_Y f.2]
    simp_rw [ite_eq_right (by omega : d ≠ 2), hcf1, hcf2, hcf3]
    ring
  have h2 : ∑ Q : AffPt a b, ∑ f : MonicDegVanish a b (d + 1) Q.neg,
      (ZMod.stdAddChar (ξ * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) - Q.x) +
        η * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3) + Q.y)) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun Q _ => ?_
    let e0 := EllipticCoordRing.eBasis a b (d - 2)
    let cQ : ZMod p := e0.fst.eval Q.neg.x + Q.neg.y * e0.snd.eval Q.neg.x
    let v : EllipticCoordRing (ZMod p) 1 a b := e0 - algebraMap (ZMod p) _ cQ
    have hv_van : v.fst.eval Q.neg.x + Q.neg.y * v.snd.eval Q.neg.x = 0 := by
      change (e0.fst - C cQ).eval Q.neg.x + Q.neg.y * (e0.snd - 0).eval Q.neg.x = 0
      simp only [eval_sub, eval_C, sub_zero, cQ]; ring
    have hv_lt : ∀ t : ZMod p, (EllipticCoordRing.normPoly (t • v)).degree < ((d + 1 : ℕ) : WithBot ℕ) := fun t => by
      by_cases ht : t = 0
      · rw [ht, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact WithBot.bot_lt_coe (d + 1)
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
          EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 ht), zero_add]
        have hdeg_v : (EllipticCoordRing.normPoly v).degree ≤ ((d - 2 : ℕ) : WithBot ℕ) := by
          dsimp only [v]
          rw [sub_eq_add_neg]
          refine (EllipticCoordRing.degInf_add_le _ _).trans (max_le
            (EllipticCoordRing.degInf_eBasis (by omega : d - 2 ≠ 1)).le ?_)
          rw [show -(algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ) =
            algebraMap (ZMod p) _ (-cQ) from (map_neg _ _).symm, EllipticCoordRing.normPoly_algebraMap]
          exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))
        have hlt : d - 2 < d + 1 := by omega
        exact hdeg_v.trans_lt (WithBot.coe_lt_coe.mpr hlt)
    let shift : ZMod p → MonicDegVanish a b (d + 1) Q.neg → MonicDegVanish a b (d + 1) Q.neg :=
      fun t f => ⟨f.1 + t • v, isMonicDeg_add_lt f.2.1 (hv_lt t), by
        change (f.1.fst + C t * v.fst).eval Q.neg.x + Q.neg.y * (f.1.snd + C t * v.snd).eval Q.neg.x = 0
        simp only [eval_add, eval_mul, eval_C]
        linear_combination f.2.2 + t * hv_van⟩
    have hbij : ∀ t : ZMod p, Function.Bijective (shift t) := fun t =>
      Function.bijective_iff_has_inverse.mpr ⟨shift (-t),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_neg_cancel_right]),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero])⟩
    refine sum_stdAddChar_shift_eq_zero shift hbij _ (-3 * η) hneg3 (fun t f => ?_)
    have hcf_cQ : ∀ m ≥ 2, EllipticCoordRing.coeffE (algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ) m = 0 := by
      intro m hm
      have hle : (EllipticCoordRing.normPoly (algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ)).degree ≤ (0 : ℕ) := by
        rw [EllipticCoordRing.normPoly_algebraMap]; exact degree_C_le
      exact EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt hle (by omega)
    have hcf1 : EllipticCoordRing.coeffE (shift t f).1 d = EllipticCoordRing.coeffE f.1 d := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), hcf_cQ d (by omega)]; ring
    have hcf2 : EllipticCoordRing.coeffE (shift t f).1 (d - 1) = EllipticCoordRing.coeffE f.1 (d - 1) := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), hcf_cQ (d - 1) (by omega)]; ring
    have hcf3 : EllipticCoordRing.coeffE (shift t f).1 (d - 2) = EllipticCoordRing.coeffE f.1 (d - 2) + t := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_left ⟨by omega, rfl⟩, hcf_cQ (d - 2) (by omega)]; ring
    rw [EllipticCoordRing.quotTrace_X (shift t f).2.1, EllipticCoordRing.quotTrace_X f.2.1,
      EllipticCoordRing.quotTrace_Y (shift t f).2.1, EllipticCoordRing.quotTrace_Y f.2.1]
    simp_rw [ite_eq_right (by omega : d + 1 ≠ 2),
      show d + 1 - 1 = d by omega, show d + 1 - 2 = d - 1 by omega, show d + 1 - 3 = d - 2 by omega,
      hcf1, hcf2, hcf3]
    ring
  rw [h1, h2, add_zero]

/-- `[ADVANCE]` **COMPLETE FENCE 1 VANISHING FOR `η = 0, ξ ≠ 0` (`c_d = 0` for ALL `d ≥ 4`):**
For every prime `p ≥ 5`, every smooth short Weierstrass curve `E / 𝔽_p`, every `ξ ≠ 0`,
and every `d ≥ 4`, the effective-divisor character sum `c_d` at `(ξ, 0)` vanishes identically! -/
theorem divCharSum_eq_zero_of_eta_eq_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hξ : ξ ≠ 0)
    {d : ℕ} (hd : 4 ≤ d) :
    divCharSum hp5 hΔ ξ 0 d = 0 := by
  have hneg2 : (-2 * ξ : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact mul_ne_zero (neg_ne_zero.mpr h2) hξ
  rw [divCharSum_eq_param_sum hp5 hΔ ξ 0 (by omega : 1 ≤ d)]
  have h1 : ∑ f : MonicDeg a b d,
      (ZMod.stdAddChar (ξ * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) +
        0 * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3)) : ℂ) = 0 := by
    let v : EllipticCoordRing (ZMod p) 1 a b := EllipticCoordRing.eBasis a b (d - 2)
    have hv_lt : ∀ t : ZMod p, (EllipticCoordRing.normPoly (t • v)).degree < (d : ℕ) := fun t => by
      by_cases ht : t = 0
      · rw [ht, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact WithBot.bot_lt_coe d
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
          EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 ht), zero_add,
          EllipticCoordRing.degInf_eBasis (by omega : d - 2 ≠ 1)]
        have hlt : d - 2 < d := by omega
        exact WithBot.coe_lt_coe.mpr hlt
    let shift : ZMod p → MonicDeg a b d → MonicDeg a b d :=
      fun t f => ⟨f.1 + t • v, isMonicDeg_add_lt f.2 (hv_lt t)⟩
    have hbij : ∀ t : ZMod p, Function.Bijective (shift t) := fun t =>
      Function.bijective_iff_has_inverse.mpr ⟨shift (-t),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_neg_cancel_right]),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero])⟩
    refine sum_stdAddChar_shift_eq_zero shift hbij _ (-2 * ξ) hneg2 (fun t f => ?_)
    have hcf1 : EllipticCoordRing.coeffE (shift t f).1 (d - 1) = EllipticCoordRing.coeffE f.1 (d - 1) := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_right (by omega), mul_zero, add_zero]
    have hcf2 : EllipticCoordRing.coeffE (shift t f).1 (d - 2) = EllipticCoordRing.coeffE f.1 (d - 2) + t := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_left ⟨by omega, rfl⟩, mul_one]
    rw [EllipticCoordRing.quotTrace_X (shift t f).2, EllipticCoordRing.quotTrace_X f.2, hcf1, hcf2]
    ring
  have h2 : ∑ Q : AffPt a b, ∑ f : MonicDegVanish a b (d + 1) Q.neg,
      (ZMod.stdAddChar (ξ * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) - Q.x) +
        0 * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3) + Q.y)) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun Q _ => ?_
    let e0 := EllipticCoordRing.eBasis a b (d - 1)
    let cQ : ZMod p := e0.fst.eval Q.neg.x + Q.neg.y * e0.snd.eval Q.neg.x
    let v : EllipticCoordRing (ZMod p) 1 a b := e0 - algebraMap (ZMod p) _ cQ
    have hv_van : v.fst.eval Q.neg.x + Q.neg.y * v.snd.eval Q.neg.x = 0 := by
      change (e0.fst - C cQ).eval Q.neg.x + Q.neg.y * (e0.snd - 0).eval Q.neg.x = 0
      simp only [eval_sub, eval_C, sub_zero, cQ]; ring
    have hv_lt : ∀ t : ZMod p, (EllipticCoordRing.normPoly (t • v)).degree < ((d + 1 : ℕ) : WithBot ℕ) := fun t => by
      by_cases ht : t = 0
      · rw [ht, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact WithBot.bot_lt_coe (d + 1)
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
          EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 ht), zero_add]
        have hdeg_v : (EllipticCoordRing.normPoly v).degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
          dsimp only [v]
          rw [sub_eq_add_neg]
          refine (EllipticCoordRing.degInf_add_le _ _).trans (max_le
            (EllipticCoordRing.degInf_eBasis (by omega : d - 1 ≠ 1)).le ?_)
          rw [show -(algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ) =
            algebraMap (ZMod p) _ (-cQ) from (map_neg _ _).symm, EllipticCoordRing.normPoly_algebraMap]
          exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))
        have hlt : d - 1 < d + 1 := by omega
        exact hdeg_v.trans_lt (WithBot.coe_lt_coe.mpr hlt)
    let shift : ZMod p → MonicDegVanish a b (d + 1) Q.neg → MonicDegVanish a b (d + 1) Q.neg :=
      fun t f => ⟨f.1 + t • v, isMonicDeg_add_lt f.2.1 (hv_lt t), by
        change (f.1.fst + C t * v.fst).eval Q.neg.x + Q.neg.y * (f.1.snd + C t * v.snd).eval Q.neg.x = 0
        simp only [eval_add, eval_mul, eval_C]
        linear_combination f.2.2 + t * hv_van⟩
    have hbij : ∀ t : ZMod p, Function.Bijective (shift t) := fun t =>
      Function.bijective_iff_has_inverse.mpr ⟨shift (-t),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_neg_cancel_right]),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero])⟩
    refine sum_stdAddChar_shift_eq_zero shift hbij _ (-2 * ξ) hneg2 (fun t f => ?_)
    have hcf_cQ : ∀ m ≥ 2, EllipticCoordRing.coeffE (algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ) m = 0 := by
      intro m hm
      have hle : (EllipticCoordRing.normPoly (algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ)).degree ≤ (0 : ℕ) := by
        rw [EllipticCoordRing.normPoly_algebraMap]; exact degree_C_le
      exact EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt hle (by omega)
    have hcf1 : EllipticCoordRing.coeffE (shift t f).1 d = EllipticCoordRing.coeffE f.1 d := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), hcf_cQ d (by omega)]; ring
    have hcf2 : EllipticCoordRing.coeffE (shift t f).1 (d - 1) = EllipticCoordRing.coeffE f.1 (d - 1) + t := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_left ⟨by omega, rfl⟩, hcf_cQ (d - 1) (by omega)]; ring
    rw [EllipticCoordRing.quotTrace_X (shift t f).2.1, EllipticCoordRing.quotTrace_X f.2.1]
    simp_rw [show d + 1 - 1 = d by omega, show d + 1 - 2 = d - 1 by omega, hcf1, hcf2]
    ring
  rw [h1, h2, add_zero]

end FrobeniusDescentAndBijection

end Section4IdealFactorizationAndBijection

/-! ## Section 5: Purely Algebraic Euler Product, Newton's Identities, & Complete Fence 1 Discharge -/

section Section5EulerProductAndLPolyRoots

open scoped Classical
open Polynomial

/-! ### 5A. Fixed Subfields `K_m = {z ∈ AlgebraicClosure (ZMod p) | z^(p^m) = z}` & `S_m` via Frobenius-Fixed Points -/

/-- `m`-th iterate of Frobenius `z ↦ z^(p^m)` as a ring automorphism of `AlgebraicClosure (ZMod p)`. -/
noncomputable def frobPow (p : ℕ) [Fact p.Prime] : ℕ →
    (AlgebraicClosure (ZMod p) ≃+* AlgebraicClosure (ZMod p))
  | 0 => RingEquiv.refl _
  | m + 1 => (frobPow p m).trans (frobAlgClos p)

lemma frobPow_apply {p : ℕ} [Fact p.Prime] (m : ℕ) (z : AlgebraicClosure (ZMod p)) :
    frobPow p m z = z ^ (p ^ m) := by
  induction m with
  | zero => simp [frobPow]
  | succ m ih =>
    change frobAlgClos p (frobPow p m z) = _
    rw [frobAlgClos_apply, ih, ← pow_mul, pow_succ]

lemma frobPow_algebraMap {p : ℕ} [Fact p.Prime] (m : ℕ) (c : ZMod p) :
    frobPow p m (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change frobAlgClos p (frobPow p m _) = _
    rw [ih, frobAlgClos_algebraMap]

lemma frobAffPt_iterate_x {p : ℕ} [Fact p.Prime] {a b : ZMod p} (m : ℕ)
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    ((frobAffPt a b)^[m] P).x = P.x ^ (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', affPtAut_x, frobAlgClos_apply, ih, ← pow_mul, pow_succ]

lemma frobAffPt_iterate_y {p : ℕ} [Fact p.Prime] {a b : ZMod p} (m : ℕ)
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    ((frobAffPt a b)^[m] P).y = P.y ^ (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', affPtAut_y, frobAlgClos_apply, ih, ← pow_mul, pow_succ]

/-- The fixed subfield `K_m = {z ∈ AlgebraicClosure (ZMod p) | z^(p^m) = z}` of cardinality `p^m`. -/
noncomputable def fixedSubfield (p m : ℕ) [Fact p.Prime] : Subfield (AlgebraicClosure (ZMod p)) where
  carrier := { z | frobPow p m z = z }
  mul_mem' {x y} hx hy := by change frobPow p m (x * y) = x * y; rw [map_mul, hx, hy]
  one_mem' := map_one (frobPow p m)
  add_mem' {x y} hx hy := by change frobPow p m (x + y) = x + y; rw [map_add, hx, hy]
  zero_mem' := map_zero (frobPow p m)
  neg_mem' {x} hx := by change frobPow p m (-x) = -x; rw [map_neg, hx]
  inv_mem' {x} hx := by change frobPow p m x⁻¹ = x⁻¹; rw [map_inv₀, hx]

noncomputable instance instAlgebraFixedSubfield (p m : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (fixedSubfield p m) :=
  RingHom.toAlgebra
    { toFun := fun c => ⟨algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c, frobPow_algebraMap m c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }

lemma algebraMap_fixedSubfield_val {p m : ℕ} [Fact p.Prime] (c : ZMod p) :
    (algebraMap (ZMod p) (fixedSubfield p m) c : AlgebraicClosure (ZMod p)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c := rfl

lemma fixedSubfield_fintype_and_card {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) :
    ∃ inst : Fintype (fixedSubfield p m), @Fintype.card (fixedSubfield p m) inst = p ^ m := by
  let L := AlgebraicClosure (ZMod p)
  have hchar : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  let P : L[X] := X ^ (p ^ m) - X
  have hpm_gt1 : 1 < p ^ m := by
    calc 1 < p := hp.out.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hm
  have hP_deg : P.natDegree = p ^ m := by
    have hlt : (X : L[X]).natDegree < (X ^ (p ^ m) : L[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; exact hpm_gt1
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow (p ^ m))
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hP_deg; exact (by omega : p ^ m ≠ 0) hP_deg.symm
  have hderiv : Polynomial.derivative P = -1 := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hpm0 : ((p ^ m : ℕ) : L) = 0 := by
      rw [CharP.cast_eq_zero_iff L p]
      exact dvd_pow_self p (by omega)
    rw [hpm0, map_zero, zero_mul, zero_sub]
  have hsep : Polynomial.Separable P := by
    unfold Polynomial.Separable
    refine ⟨0, -1, ?_⟩
    rw [hderiv]; ring
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hcards : P.roots.card = p ^ m := by
    rw [← hP_deg]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hmem_iff : ∀ z : L, z ∈ fixedSubfield p m ↔ z ∈ P.roots.toFinset := fun z => by
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
    change frobPow p m z = z ↔ eval z (X ^ (p ^ m) - X) = 0
    rw [frobPow_apply, eval_sub, eval_pow, eval_X, sub_eq_zero]
  let e : fixedSubfield p m ≃ { z : L // z ∈ P.roots.toFinset } :=
    { toFun := fun z => ⟨z.1, (hmem_iff z.1).mp z.2⟩
      invFun := fun z => ⟨z.1, (hmem_iff z.1).mpr z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype (fixedSubfield p m) := Fintype.ofEquiv _ e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcards]

/-- `twistedEllipticCharSum` is invariant under any `ZMod p`-algebra isomorphism `K₁ ≃ₐ[ZMod p] K₂`. -/
lemma twistedEllipticCharSum_congr {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m)
    {K₁ K₂ : Type*} [Field K₁] [Fintype K₁] [DecidableEq K₁] [Algebra (ZMod p) K₁]
    [Field K₂] [Fintype K₂] [DecidableEq K₂] [Algebra (ZMod p) K₂]
    (hcard₁ : Fintype.card K₁ = p ^ m) (hcard₂ : Fintype.card K₂ = p ^ m)
    (e : K₁ ≃ₐ[ZMod p] K₂) (a b ξ η : ZMod p) :
    twistedEllipticCharSum K₁ m a b ξ η = twistedEllipticCharSum K₂ m a b ξ η := by
  have htr : ∀ z : K₁, fieldFrobTrace (p := p) m (e z) = fieldFrobTrace (p := p) m z := fun z => by
    apply (algebraMap (ZMod p) K₂).injective
    rw [algebraMap_fieldFrobTrace hm hcard₂, ← AlgEquiv.commutes e,
      algebraMap_fieldFrobTrace hm hcard₁, map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_pow e z (p ^ i)).symm
  unfold twistedEllipticCharSum
  refine Finset.sum_bij (fun xy _ => (e xy.1, e xy.2)) ?_ ?_ ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    have hmap := congrArg e hxy
    simp only [map_pow, map_add, map_mul, AlgEquiv.commutes] at hmap
    exact hmap
  · intro xy₁ _ xy₂ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    refine ⟨(e.symm xy.1, e.symm xy.2), ?_, Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmap := congrArg e.symm hxy
    simp only [map_pow, map_add, map_mul, AlgEquiv.commutes] at hmap
    exact hmap
  · intro xy _
    congr 2
    have hlin : algebraMap (ZMod p) K₂ ξ * e xy.1 + algebraMap (ZMod p) K₂ η * e xy.2 =
        e (algebraMap (ZMod p) K₁ ξ * xy.1 + algebraMap (ZMod p) K₁ η * xy.2) := by
      simp only [map_add, map_mul, AlgEquiv.commutes]
    rw [hlin, htr]

/-- Points of `AffPt aL bL` fixed by `(frobAffPt a b)^[m]`. -/
abbrev FixPt {p : ℕ} [Fact p.Prime] (a b : ZMod p) (m : ℕ) : Type _ :=
  { P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
              (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) //
    (frobAffPt a b)^[m] P = P }

lemma fixPt_x_mem {p : ℕ} [Fact p.Prime] {a b : ZMod p} {m : ℕ} (P : FixPt a b m) :
    P.1.x ∈ fixedSubfield p m := by
  change frobPow p m P.1.x = P.1.x
  rw [frobPow_apply, ← frobAffPt_iterate_x, P.2]

lemma fixPt_y_mem {p : ℕ} [Fact p.Prime] {a b : ZMod p} {m : ℕ} (P : FixPt a b m) :
    P.1.y ∈ fixedSubfield p m := by
  change frobPow p m P.1.y = P.1.y
  rw [frobPow_apply, ← frobAffPt_iterate_y, P.2]

/-- The `m`-step Frobenius trace `∑_{i < m} (ξ x + η y)^(p^i) ∈ ZMod p` of any `P : FixPt a b m`. -/
lemma fixPt_trace_sum_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p} {m : ℕ} (hm : 1 ≤ m)
    (ξ η : ZMod p) (P : FixPt a b m) :
    let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    frobAlgClos p (∑ i ∈ Finset.range m, (ι ξ * P.1.x + ι η * P.1.y) ^ (p ^ i)) =
      ∑ i ∈ Finset.range m, (ι ξ * P.1.x + ι η * P.1.y) ^ (p ^ i) := by
  intro ι
  set z := ι ξ * P.1.x + ι η * P.1.y
  have hz_fix : z ^ (p ^ m) = z := by
    have hmem : z ∈ fixedSubfield p m :=
      (fixedSubfield p m).add_mem
        ((fixedSubfield p m).mul_mem (frobPow_algebraMap m ξ) (fixPt_x_mem P))
        ((fixedSubfield p m).mul_mem (frobPow_algebraMap m η) (fixPt_y_mem P))
    rw [← frobPow_apply]; exact hmem
  rw [map_sum]
  have hshift : ∀ i : ℕ, frobAlgClos p (z ^ (p ^ i)) = z ^ (p ^ (i + 1)) := fun i => by
    rw [frobAlgClos_apply, ← pow_mul, pow_succ]
  simp_rw [hshift]
  have h1 : ∑ i ∈ Finset.range m, z ^ (p ^ (i + 1)) =
      (∑ i ∈ Finset.range (m - 1), z ^ (p ^ (i + 1))) + z ^ (p ^ m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Finset.sum_range_succ, Nat.sub_add_cancel hm]
  have h2 : ∑ i ∈ Finset.range m, z ^ (p ^ i) =
      z ^ (p ^ 0) + ∑ i ∈ Finset.range (m - 1), z ^ (p ^ (i + 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Finset.sum_range_succ']
    ring
  rw [h1, h2, hz_fix, pow_zero, pow_one, add_comm]

noncomputable def ptOrbitTrace {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ξ η : ZMod p) {m : ℕ} (hm : 1 ≤ m) (P : FixPt a b m) : ZMod p :=
  ((frobAlgClos_fixed_iff _).mp (fixPt_trace_sum_fixed hm ξ η P)).choose

lemma algebraMap_ptOrbitTrace {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ξ η : ZMod p) {m : ℕ} (hm : 1 ≤ m) (P : FixPt a b m) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (ptOrbitTrace ξ η hm P) =
      ∑ i ∈ Finset.range m,
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ξ * P.1.x +
          algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) η * P.1.y) ^ (p ^ i) :=
  ((frobAlgClos_fixed_iff _).mp (fixPt_trace_sum_fixed hm ξ η P)).choose_spec

/-- Exact equivalence `FixPt a b m ≃ {xy ∈ K_m × K_m | y² = x³ + a x + b}` for smooth curves (`p ≥ 5`). -/
noncomputable def fixPtEquivCurve {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (m : ℕ) :
    FixPt a b m ≃
      { xy : fixedSubfield p m × fixedSubfield p m //
        xy.2 ^ 2 = xy.1 ^ 3 + algebraMap (ZMod p) (fixedSubfield p m) a * xy.1 +
          algebraMap (ZMod p) (fixedSubfield p m) b } where
  toFun P :=
    ⟨(⟨P.1.x, fixPt_x_mem P⟩, ⟨P.1.y, fixPt_y_mem P⟩), by
      apply Subtype.ext; exact P.1.eq_eq⟩
  invFun xy :=
    have heq : xy.1.2.1 ^ 2 = xy.1.1.1 ^ 3 +
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a * xy.1.1.1 +
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b := congrArg Subtype.val xy.2
    have hns : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Nonsingular xy.1.1.1 xy.1.2.1 := by
      rw [shortWeierstrass_nonsingular_iff]
      refine ⟨heq, ?_⟩
      by_cases hy0 : xy.1.2.1 = 0
      · left
        have hH0 : xy.1.1.1 ^ 3 + algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a * xy.1.1.1 +
            algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b = 0 := by
          rw [hy0] at heq; linear_combination -heq
        exact smooth_cubic_deriv_ne_zero (delta_ne_zero_algClos hΔ) hH0
      · right; exact mul_ne_zero (two_ne_zero_algClos hp5) hy0
    let P : AffPt _ _ := ⟨WeierstrassCurve.Affine.Point.some xy.1.1.1 xy.1.2.1 hns,
      WeierstrassCurve.Affine.Point.some_ne_zero _⟩
    ⟨P, by
      apply AffPt.ext_xy
      · rw [frobAffPt_iterate_x]; change xy.1.1.1 ^ (p ^ m) = xy.1.1.1
        rw [← frobPow_apply]; exact xy.1.1.2
      · rw [frobAffPt_iterate_y]; change xy.1.2.1 ^ (p ^ m) = xy.1.2.1
        rw [← frobPow_apply]; exact xy.1.2.2⟩
  left_inv P := Subtype.ext (AffPt.ext_xy rfl rfl)
  right_inv xy := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

/-- `twistedEllipticSumSeq a b ξ η m` equals the Frobenius-fixed point sum `∑_{P ∈ FixPt m} ψ(ptOrbitTrace m P)`! -/
theorem twistedEllipticSumSeq_eq_fixPt_sum {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (ξ η : ZMod p)
    {m : ℕ} (hm : 1 ≤ m) :
    let hKm := fixedSubfield_fintype_and_card (p := p) hm
    letI : Fintype (fixedSubfield p m) := hKm.choose
    letI : Fintype (FixPt a b m) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ m).symm
    twistedEllipticSumSeq a b ξ η m =
      ∑ P : FixPt a b m, (ZMod.stdAddChar (ptOrbitTrace ξ η hm P) : ℂ) := by
  intro hKm
  let _ : Fintype (fixedSubfield p m) := hKm.choose
  have hcard_Km : Fintype.card (fixedSubfield p m) = p ^ m := hKm.choose_spec
  let _ : Fintype (FixPt a b m) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ m).symm
  -- Step 1: `twistedEllipticSumSeq a b ξ η m = twistedEllipticCharSum (fixedSubfield p m) m a b ξ η`
  have hKm_eq : twistedEllipticSumSeq a b ξ η m = twistedEllipticCharSum (fixedSubfield p m) m a b ξ η := by
    unfold twistedEllipticSumSeq
    by_cases hm1 : m = 1
    · subst hm1
      rw [ite_eq_left rfl]
      let e1 : ZMod p ≃ₐ[ZMod p] fixedSubfield p 1 :=
        AlgEquiv.ofBijective (Algebra.ofId (ZMod p) (fixedSubfield p 1))
          ⟨fun x y h => (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (congrArg Subtype.val h),
           fun z => by
             have hfix : frobAlgClos p z.1 = z.1 := by
               have hz := z.2; change frobPow p 1 z.1 = z.1 at hz
               rw [frobPow_apply, pow_one, ← frobAlgClos_apply] at hz; exact hz
             rcases (frobAlgClos_fixed_iff z.1).mp hfix with ⟨c, hc⟩
             exact ⟨c, Subtype.ext hc⟩⟩
      exact twistedEllipticCharSum_congr le_rfl (by rw [ZMod.card, pow_one]) hcard_Km e1 a b ξ η
    · rw [ite_eq_right hm1, ite_eq_left hm]
      let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
      have hcard_G : Fintype.card (GaloisField p m) = p ^ m := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m (by omega)
      let eG : fixedSubfield p m ≃ₐ[ZMod p] GaloisField p m :=
        GaloisField.algEquivGaloisFieldOfFintype p m hcard_Km
      exact (twistedEllipticCharSum_congr hm hcard_Km hcard_G eG a b ξ η).symm
  -- Step 2: Reindex `twistedEllipticCharSum (fixedSubfield p m) m` along `fixPtEquivCurve`!
  rw [hKm_eq]
  unfold twistedEllipticCharSum
  rw [Finset.sum_subtype (Finset.univ.filter fun xy : fixedSubfield p m × fixedSubfield p m =>
      xy.2 ^ 2 = xy.1 ^ 3 + algebraMap (ZMod p) (fixedSubfield p m) a * xy.1 +
        algebraMap (ZMod p) (fixedSubfield p m) b)
      (p := fun xy : fixedSubfield p m × fixedSubfield p m =>
        xy.2 ^ 2 = xy.1 ^ 3 + algebraMap (ZMod p) (fixedSubfield p m) a * xy.1 +
          algebraMap (ZMod p) (fixedSubfield p m) b)
      (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  rw [← Equiv.sum_comp (fixPtEquivCurve hp5 hΔ m)]
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 2
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  rw [algebraMap_ptOrbitTrace]
  have htr_Km := algebraMap_fieldFrobTrace (p := p) (K := fixedSubfield p m) hm hcard_Km
    (algebraMap (ZMod p) (fixedSubfield p m) ξ * (fixPtEquivCurve hp5 hΔ m P).1.1 +
      algebraMap (ZMod p) (fixedSubfield p m) η * (fixPtEquivCurve hp5 hΔ m P).1.2)
  have hval := congrArg Subtype.val htr_Km
  rw [algebraMap_fixedSubfield_val] at hval
  rw [hval]
  change (fixedSubfield p m).subtype
    (∑ i ∈ Finset.range m,
      (algebraMap (ZMod p) (fixedSubfield p m) ξ * (fixPtEquivCurve hp5 hΔ m P).1.1 +
        algebraMap (ZMod p) (fixedSubfield p m) η * (fixPtEquivCurve hp5 hΔ m P).1.2) ^ (p ^ i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => rfl

/-! ### 5B. Closed Points (Frobenius Orbits), Finite Truncated Euler Product, & Newton's Identities -/

/-- Minimal Frobenius period `degPt P ≥ 1` of any algebraic point `P` with a finite orbit. -/
noncomputable def degPt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) : ℕ :=
  Nat.find hper

lemma degPt_pos {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    1 ≤ degPt hper :=
  (Nat.find_spec hper).1

lemma frobAffPt_iterate_degPt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    (frobAffPt a b)^[degPt hper] P = P :=
  (Nat.find_spec hper).2

lemma frobAffPt_iterate_eq_iff_dvd {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) (m : ℕ) :
    (frobAffPt a b)^[m] P = P ↔ degPt hper ∣ m := by
  set r := degPt hper
  have hr_pos : 1 ≤ r := degPt_pos hper
  have hr_fix : (frobAffPt a b)^[r] P = P := frobAffPt_iterate_degPt hper
  have hmul_fix : ∀ q : ℕ, (frobAffPt a b)^[r * q] P = P := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hr_fix, ih]
  constructor
  · intro hm
    set rem := m % r
    have hrem_lt : rem < r := Nat.mod_lt m (by omega)
    have hrem_fix : (frobAffPt a b)^[rem] P = P := by
      have hdiv : rem + r * (m / r) = m := by rw [add_comm]; exact Nat.div_add_mod m r
      rw [← hdiv, Function.iterate_add_apply, hmul_fix (m / r)] at hm
      exact hm
    have hrem0 : rem = 0 := by
      by_contra hne
      have hge1 : 1 ≤ rem := by omega
      exact Nat.find_min hper hrem_lt ⟨hge1, hrem_fix⟩
    exact Nat.dvd_of_mod_eq_zero hrem0
  · rintro ⟨q, rfl⟩; exact hmul_fix q

/-- Frobenius orbit `orb P = {P, F(P), ..., F^{r-1}(P)}` as a `Finset`. -/
noncomputable def frobOrbit {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :=
  (Finset.range (degPt hper)).image (fun i => (frobAffPt a b)^[i] P)

lemma mem_frobOrbit_self {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    P ∈ frobOrbit hper := by
  unfold frobOrbit
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (degPt_pos hper), rfl⟩

lemma frobOrbit_card {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    (frobOrbit hper).card = degPt hper := by
  unfold frobOrbit
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hdiff : (frobAffPt a b)^[j - i] P = P := by
      have hiter : (frobAffPt a b)^[i] ((frobAffPt a b)^[j - i] P) = (frobAffPt a b)^[i] P := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij.symm
      exact (frobAffPt a b).injective.iterate i hiter
    have hdvd : degPt hper ∣ (j - i) := (frobAffPt_iterate_eq_iff_dvd hper (j - i)).mp hdiff
    have hle : degPt hper ≤ j - i := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hdiff : (frobAffPt a b)^[i - j] P = P := by
      have hiter : (frobAffPt a b)^[j] ((frobAffPt a b)^[i - j] P) = (frobAffPt a b)^[j] P := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij
      exact (frobAffPt a b).injective.iterate j hiter
    have hdvd : degPt hper ∣ (i - j) := (frobAffPt_iterate_eq_iff_dvd hper (i - j)).mp hdiff
    have hle : degPt hper ≤ i - j := Nat.le_of_dvd (by omega) hdvd
    omega

lemma frobOrbit_closed {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P)
    {Q : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hQ : Q ∈ frobOrbit hper) :
    frobAffPt a b Q ∈ frobOrbit hper := by
  rcases Finset.mem_image.mp hQ with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi
  rw [← Function.iterate_succ_apply' (frobAffPt a b) i P]
  change (frobAffPt a b)^[i + 1] P ∈ frobOrbit hper
  by_cases hlast : i + 1 = degPt hper
  · rw [hlast, frobAffPt_iterate_degPt hper]; exact mem_frobOrbit_self hper
  · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩

lemma frobOrbit_eq_of_mem {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P Q : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                 (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hP : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P)
    (hQ : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] Q = Q)
    (hmem : Q ∈ frobOrbit hP) :
    frobOrbit hQ = frobOrbit hP := by
  rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
  have hiter_iff : ∀ k : ℕ, (frobAffPt a b)^[k] ((frobAffPt a b)^[r] P) = (frobAffPt a b)^[r] P ↔
      (frobAffPt a b)^[k] P = P := fun k => by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact (frobAffPt a b).injective.iterate r |>.eq_iff
  have hdeg_eq : degPt hQ = degPt hP := by
    apply le_antisymm
    · exact Nat.find_min' hQ ⟨degPt_pos hP, (hiter_iff _).mpr (frobAffPt_iterate_degPt hP)⟩
    · exact Nat.find_min' hP ⟨degPt_pos hQ, (hiter_iff _).mp (frobAffPt_iterate_degPt hQ)⟩
  have hsub : frobOrbit hQ ⊆ frobOrbit hP := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨j, _, rfl⟩
    have hiter_in : ∀ n : ℕ, (frobAffPt a b)^[n] P ∈ frobOrbit hP := fun n => by
      induction n with
      | zero => exact mem_frobOrbit_self hP
      | succ n ih => rw [Function.iterate_succ_apply']; exact frobOrbit_closed hP ih
    rw [← Function.iterate_add_apply]
    exact hiter_in (j + r)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [frobOrbit_card hP, frobOrbit_card hQ, hdeg_eq])

lemma frobOrbit_val_frob {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    (frobOrbit hper).val.map (frobAffPt a b) = (frobOrbit hper).val := by
  have himg : (frobOrbit hper).image (frobAffPt a b) = frobOrbit hper := by
    apply Finset.eq_of_subset_of_card_le
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨R, hR, rfl⟩
      exact frobOrbit_closed hper hR
    · rw [Finset.card_image_of_injective _ (frobAffPt a b).injective]
  have h1 : ((frobOrbit hper).image (frobAffPt a b)).val = (frobOrbit hper).val :=
    congrArg Finset.val himg
  have h2 : ((frobOrbit hper).image (frobAffPt a b)).val = (frobOrbit hper).val.map (frobAffPt a b) := by
    rw [Finset.image_val, Multiset.dedup_eq_self.mpr
      ((frobOrbit hper).nodup.map (frobAffPt a b).injective)]
  exact h2.symm.trans h1

/-- Character value `χ(𝔭) = ψ(∑_{Q ∈ 𝔭} (ξ Q.x + η Q.y))` of any Frobenius-invariant `Finset` `𝔭`. -/
lemma place_sum_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ξ η : ZMod p)
    (𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)))
    (hfrob : 𝔭.val.map (frobAffPt a b) = 𝔭.val) :
    let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    frobAlgClos p (∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y)) =
      ∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y) := by
  intro ι
  have hx : frobAlgClos p (𝔭.val.map AffPt.x).sum = (𝔭.val.map AffPt.x).sum := frob_sum_x_fixed hfrob
  have hy : frobAlgClos p (𝔭.val.map AffPt.y).sum = (𝔭.val.map AffPt.y).sum := frob_sum_y_fixed hfrob
  have hrew : ∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y) =
      ι ξ * (𝔭.val.map AffPt.x).sum + ι η * (𝔭.val.map AffPt.y).sum := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
  rw [hrew, map_add, map_mul, map_mul, frobAlgClos_algebraMap, frobAlgClos_algebraMap, hx, hy]

noncomputable def placeChar {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ξ η : ZMod p)
    (𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))) : ℂ :=
  if hf : 𝔭.val.map (frobAffPt a b) = 𝔭.val then
    (ZMod.stdAddChar (((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hf)).choose) : ℂ)
  else 1

lemma placeChar_eq_stdAddChar {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ξ η : ZMod p)
    (𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)))
    (hf : 𝔭.val.map (frobAffPt a b) = 𝔭.val) (c : ZMod p)
    (hc : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c =
      ∑ Q ∈ 𝔭, (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ξ * Q.x +
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) η * Q.y)) :
    placeChar ξ η 𝔭 = (ZMod.stdAddChar c : ℂ) := by
  unfold placeChar
  rw [dite_eq_left hf]
  congr 2
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  rw [((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hf)).choose_spec, hc]

/-- Single-place geometric power series `∑_{m ≥ 0} w^m T^{m r}` in `PowerSeries ℂ`. -/
noncomputable def geomStepSeries (r : ℕ) (w : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if r ∣ n then w ^ (n / r) else 0

/-- Formal logarithmic-derivative operator `Θ(f)_n = n * f_n` on `PowerSeries ℂ`. -/
noncomputable def eulerOp (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n : ℂ) * PowerSeries.coeff n f

lemma eulerOp_add (f g : PowerSeries ℂ) : eulerOp (f + g) = eulerOp f + eulerOp g := by
  ext n; simp [eulerOp, mul_add]

lemma eulerOp_mul (f g : PowerSeries ℂ) : eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  ext n
  simp only [eulerOp, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : (ij.1 : ℂ) + (ij.2 : ℂ) = (n : ℂ) := by
    have := HasAntidiagonal.mem_antidiagonal.mp hij; exact_mod_cast this
  rw [← hsum]; ring

lemma eulerOp_finset_prod {ι : Type*} (s : Finset ι) (F H : ι → PowerSeries ℂ)
    (hF : ∀ i ∈ s, eulerOp (F i) = H i * F i) :
    eulerOp (∏ i ∈ s, F i) = (∑ i ∈ s, H i) * (∏ i ∈ s, F i) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, zero_mul]
    ext n; simp only [eulerOp, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs with h
    · subst h; simp
    · simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, eulerOp_mul,
      hF x (Finset.mem_insert_self x t),
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
    ring

lemma eulerOp_multiset_prod (M : Multiset ℂ) (F H : ℂ → PowerSeries ℂ)
    (hF : ∀ ω ∈ M, eulerOp (F ω) = H ω * F ω) :
    eulerOp (M.map F).prod = (M.map H).sum * (M.map F).prod := by
  induction M using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, zero_mul]
    ext n; simp only [eulerOp, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs with h
    · subst h; simp
    · simp
  | cons ω T ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, eulerOp_mul,
      hF ω (Multiset.mem_cons_self ω T),
      ih (fun x hx => hF x (Multiset.mem_cons_of_mem hx))]
    ring

lemma one_sub_mul_geomStepSeries {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    (1 - PowerSeries.C w * PowerSeries.X ^ r) * geomStepSeries r w = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  have hmul : PowerSeries.coeff n (PowerSeries.C w * PowerSeries.X ^ r * geomStepSeries r w) =
      if r ≤ n then w * PowerSeries.coeff (n - r) (geomStepSeries r w) else 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, mul_comm (PowerSeries.X ^ r),
      PowerSeries.coeff_mul_X_pow']
    split_ifs <;> ring
  rw [hmul]
  simp only [geomStepSeries, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    rw [ite_eq_left rfl, ite_eq_left (dvd_zero r), ite_eq_right (by omega : ¬ r ≤ 0),
      Nat.zero_div, pow_zero, sub_zero]
  · rw [ite_eq_right hn0]
    by_cases hnr : r ≤ n
    · rw [ite_eq_left hnr]
      by_cases hdvd : r ∣ n
      · have hdvd' : r ∣ (n - r) := Nat.dvd_sub hdvd dvd_rfl
        rw [ite_eq_left hdvd, ite_eq_left hdvd']
        have hdiv : n / r = (n - r) / r + 1 := by
          rcases hdvd with ⟨q, rfl⟩
          have hq : 1 ≤ q := by nlinarith
          have hsub : r * q - r = r * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [hsub, Nat.mul_div_cancel_left q (by omega), Nat.mul_div_cancel_left (q - 1) (by omega)]
          omega
        rw [hdiv, pow_succ']; ring
      · have hdvd' : ¬ r ∣ (n - r) := fun h => hdvd (by
          rw [← Nat.sub_add_cancel hnr]; exact dvd_add h dvd_rfl)
        rw [ite_eq_right hdvd, ite_eq_right hdvd']; ring
    · rw [ite_eq_right hnr, sub_zero]
      have hndvd : ¬ r ∣ n := fun h => hnr (Nat.le_of_dvd (by omega) h)
      rw [ite_eq_right hndvd]

lemma eulerOp_geomStepSeries {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    eulerOp (geomStepSeries r w) =
      (PowerSeries.mk fun n => if n ≠ 0 ∧ r ∣ n then (r : ℂ) * w ^ (n / r) else 0) *
        geomStepSeries r w := by
  let U : PowerSeries ℂ := 1 - PowerSeries.C w * PowerSeries.X ^ r
  let G : PowerSeries ℂ := geomStepSeries r w
  have hUG : U * G = 1 := one_sub_mul_geomStepSeries hr w
  have heU : eulerOp U = -(r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r) := by
    ext n
    simp only [U, eulerOp, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, map_smul, smul_eq_mul]
    by_cases hn0 : n = 0
    · subst hn0; simp [show (0 : ℕ) ≠ r by omega]
    · rw [ite_eq_right hn0, zero_sub]
      by_cases hnr : n = r
      · subst hnr; simp
      · simp [hnr]
  have he1 : eulerOp (U * G) = 0 := by
    rw [hUG]; ext n; simp only [eulerOp, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs with h
    · subst h; simp
    · simp
  rw [eulerOp_mul, heU] at he1
  have hstep : U * eulerOp G = ((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G := by
    have hneg : (-(r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G =
        -(((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G) := by
      rw [neg_smul, neg_mul]
    rw [hneg] at he1
    exact (eq_of_neg_add_eq_zero he1).symm
  have hres : eulerOp G = (((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G) * G := by
    calc eulerOp G = (G * U) * eulerOp G := by rw [mul_comm G U, hUG, one_mul]
      _ = G * (U * eulerOp G) := mul_assoc _ _ _
      _ = G * (((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G) := by rw [hstep]
      _ = (((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G) * G := by ring
  rw [hres]
  congr 1
  ext n
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc, PowerSeries.coeff_C_mul,
    mul_comm (PowerSeries.X ^ r), PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  by_cases hnr : r ≤ n
  · rw [ite_eq_left hnr]
    simp only [G, geomStepSeries, PowerSeries.coeff_mk]
    by_cases hdvd : r ∣ n
    · have hdvd' : r ∣ (n - r) := Nat.dvd_sub hdvd dvd_rfl
      rw [ite_eq_left hdvd', ite_eq_left ⟨by omega, hdvd⟩]
      have hdiv : n / r = (n - r) / r + 1 := by
        rcases hdvd with ⟨q, rfl⟩
        have hq : 1 ≤ q := by nlinarith
        have hsub : r * q - r = r * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hsub, Nat.mul_div_cancel_left q (by omega), Nat.mul_div_cancel_left (q - 1) (by omega)]
        omega
      rw [hdiv, pow_succ']
    · have hdvd' : ¬ r ∣ (n - r) := fun h => hdvd (by rw [← Nat.sub_add_cancel hnr]; exact dvd_add h dvd_rfl)
      rw [ite_eq_right hdvd', ite_eq_right (fun h => hdvd h.2)]; ring
  · rw [ite_eq_right hnr, mul_zero, mul_zero]
    have hndvd : ¬ (n ≠ 0 ∧ r ∣ n) := fun ⟨hn0, hd⟩ => hnr (Nat.le_of_dvd (by omega) hd)
    rw [ite_eq_right hndvd]

/-- Closed points (Frobenius orbits) of degree `≤ N` on `E_aff(L)`. -/
noncomputable def placesLe {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (N : ℕ) :
    Finset (Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))) :=
  (Finset.Icc 1 N).attach.biUnion fun m =>
    have hm : 1 ≤ m.1 := (Finset.mem_Icc.mp m.2).1
    letI : Fintype (fixedSubfield p m.1) := (fixedSubfield_fintype_and_card hm).choose
    letI : Fintype (FixPt a b m.1) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ m.1).symm
    (Finset.univ : Finset (FixPt a b m.1)).image fun P =>
      frobOrbit (p := p) (a := a) (b := b) (P := P.1) ⟨m.1, hm, P.2⟩

lemma mem_placesLe_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {N : ℕ}
    {𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))} :
    𝔭 ∈ placesLe hp5 hΔ N ↔
      ∃ (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                   (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))
        (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P),
        degPt hper ≤ N ∧ 𝔭 = frobOrbit hper := by
  unfold placesLe
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image, Finset.mem_univ]
  constructor
  · rintro ⟨⟨m, hmIcc⟩, P, rfl⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hmIcc).2
    refine ⟨P.1, ⟨m, hm1, P.2⟩, ?_, rfl⟩
    exact (Nat.find_min' ⟨m, hm1, P.2⟩ ⟨hm1, P.2⟩).trans hmN
  · rintro ⟨P, hper, hle, rfl⟩
    let r := degPt hper
    have hr1 : 1 ≤ r := degPt_pos hper
    have hrIcc : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hr1, hle⟩
    refine ⟨⟨r, hrIcc⟩, ⟨P, frobAffPt_iterate_degPt hper⟩, ?_⟩
    exact frobOrbit_eq_of_mem hper ⟨r, hr1, frobAffPt_iterate_degPt hper⟩ (mem_frobOrbit_self hper)

lemma placesLe_card_pos {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {N : ℕ}
    {𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (h𝔭 : 𝔭 ∈ placesLe hp5 hΔ N) : 1 ≤ 𝔭.card := by
  rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭 with ⟨_, hper, _, rfl⟩
  rw [frobOrbit_card]; exact degPt_pos hper

lemma placesLe_val_frob {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {N : ℕ}
    {𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (h𝔭 : 𝔭 ∈ placesLe hp5 hΔ N) : 𝔭.val.map (frobAffPt a b) = 𝔭.val := by
  rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭 with ⟨_, hper, _, rfl⟩
  exact frobOrbit_val_frob hper

lemma placesLe_disjoint {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {N : ℕ}
    {𝔭₁ 𝔭₂ : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                           (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (h₁ : 𝔭₁ ∈ placesLe hp5 hΔ N) (h₂ : 𝔭₂ ∈ placesLe hp5 hΔ N) (hne : 𝔭₁ ≠ 𝔭₂) :
    Disjoint 𝔭₁ 𝔭₂ := by
  rw [Finset.disjoint_left]
  intro Q hQ₁ hQ₂
  rcases (mem_placesLe_iff hp5 hΔ).mp h₁ with ⟨_, hP₁, _, rfl⟩
  rcases (mem_placesLe_iff hp5 hΔ).mp h₂ with ⟨_, hP₂, _, rfl⟩
  have hQper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] Q = Q := by
    rcases Finset.mem_image.mp hQ₁ with ⟨r, _, rfl⟩
    refine ⟨degPt hP₁, degPt_pos hP₁, ?_⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, frobAffPt_iterate_degPt hP₁]
  exact hne ((frobOrbit_eq_of_mem hP₁ hQper hQ₁).symm.trans (frobOrbit_eq_of_mem hP₂ hQper hQ₂))

/-- Helper: power of `ZMod.stdAddChar` is additive-multiple. -/
lemma stdAddChar_pow {p : ℕ} [Fact p.Prime] (c : ZMod p) (q : ℕ) :
    ((ZMod.stdAddChar c : ℂ)) ^ q = (ZMod.stdAddChar ((q : ZMod p) * c) : ℂ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, AddChar.map_add_eq_mul]

/-- The `k`-th coefficient of the finite logarithmic-derivative sum `∑_{𝔭 ∈ placesLe N} H(𝔭)`
equals `twistedEllipticSumSeq a b ξ η k` for EVERY `1 ≤ k ≤ N`! -/
lemma sum_placesLe_logDeriv_coeff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (ξ η : ZMod p)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (∑ 𝔭 ∈ placesLe hp5 hΔ N,
      if k ≠ 0 ∧ 𝔭.card ∣ k then (𝔭.card : ℂ) * (placeChar ξ η 𝔭) ^ (k / 𝔭.card) else 0) =
    twistedEllipticSumSeq a b ξ η k := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hKm := fixedSubfield_fintype_and_card (p := p) hk1
  let _ : Fintype (fixedSubfield p k) := hKm.choose
  let _ : Fintype (FixPt a b k) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ k).symm
  rw [twistedEllipticSumSeq_eq_fixPt_sum hp5 hΔ ξ η hk1]
  have hk0 : k ≠ 0 := by omega
  let S := (placesLe hp5 hΔ N).filter (fun 𝔭 => 𝔭.card ∣ k)
  have hlhs_filt :
      (∑ 𝔭 ∈ placesLe hp5 hΔ N,
        if k ≠ 0 ∧ 𝔭.card ∣ k then (𝔭.card : ℂ) * (placeChar ξ η 𝔭) ^ (k / 𝔭.card) else 0) =
      ∑ 𝔭 ∈ S, (𝔭.card : ℂ) * (placeChar ξ η 𝔭) ^ (k / 𝔭.card) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun 𝔭 _ => ?_
    simp [hk0]
  rw [hlhs_filt]
  -- Every `Q ∈ 𝔭` (`𝔭 ∈ S`) lies in `FixPt a b k` AND its `ptOrbitTrace` matches `placeChar ^ (k / 𝔭.card)`!
  have hQ_fix : ∀ 𝔭 ∈ S, ∀ Q ∈ 𝔭, (frobAffPt a b)^[k] Q = Q := by
    intro 𝔭 h𝔭 Q hQ
    have h𝔭P := (Finset.mem_filter.mp h𝔭).1
    have hdvd := (Finset.mem_filter.mp h𝔭).2
    rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭P with ⟨P, hP, _, rfl⟩
    rw [frobOrbit_card] at hdvd
    rcases Finset.mem_image.mp hQ with ⟨r, _, rfl⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
      (frobAffPt_iterate_eq_iff_dvd hP k).mpr hdvd]
  have hQ_val : ∀ 𝔭 (h𝔭 : 𝔭 ∈ S), ∀ Q (hQ : Q ∈ 𝔭),
      (placeChar ξ η 𝔭) ^ (k / 𝔭.card) =
        (ZMod.stdAddChar (ptOrbitTrace ξ η hk1 ⟨Q, hQ_fix 𝔭 h𝔭 Q hQ⟩) : ℂ) := by
    intro 𝔭 h𝔭 Q hQ
    have h𝔭P := (Finset.mem_filter.mp h𝔭).1
    have hdvd : 𝔭.card ∣ k := (Finset.mem_filter.mp h𝔭).2
    have hQper : ∃ m : ℕ, 1 ≤ m ∧ (frobAffPt a b)^[m] Q = Q := ⟨k, hk1, hQ_fix 𝔭 h𝔭 Q hQ⟩
    have h𝔭_eq : 𝔭 = frobOrbit hQper := by
      rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭P with ⟨P, hP, _, rfl⟩
      exact (frobOrbit_eq_of_mem hP hQper hQ).symm
    have hr_eq : degPt hQper = 𝔭.card := by rw [h𝔭_eq, frobOrbit_card]
    set r := 𝔭.card
    set q := k / r
    have hk_eq : r * q = k := Nat.mul_div_cancel' hdvd
    have hfrob_𝔭 : 𝔭.val.map (frobAffPt a b) = 𝔭.val := placesLe_val_frob hp5 hΔ h𝔭P
    let c𝔭 : ZMod p := ((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hfrob_𝔭)).choose
    have hc𝔭 : ι c𝔭 = ∑ R ∈ 𝔭, (ι ξ * R.x + ι η * R.y) :=
      ((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hfrob_𝔭)).choose_spec
    rw [placeChar_eq_stdAddChar ξ η 𝔭 hfrob_𝔭 c𝔭 hc𝔭, stdAddChar_pow]
    congr 2
    apply ι.injective
    rw [algebraMap_ptOrbitTrace, map_mul, map_natCast, hc𝔭]
    let g : AffPt (ι a) (ι b) → AlgebraicClosure (ZMod p) := fun R => ι ξ * R.x + ι η * R.y
    have hg_iter : ∀ i : ℕ, (g Q) ^ (p ^ i) = g ((frobAffPt a b)^[i] Q) := fun i => by
      dsimp only [g]
      rw [← frobPow_apply, map_add, map_mul, map_mul, frobPow_algebraMap, frobPow_algebraMap,
        frobPow_apply, frobPow_apply, ← frobAffPt_iterate_x, ← frobAffPt_iterate_y]
    have hsum_orb : ∑ R ∈ 𝔭, g R = ∑ t ∈ Finset.range r, g ((frobAffPt a b)^[t] Q) := by
      conv_lhs => rw [h𝔭_eq]
      unfold frobOrbit
      rw [Finset.sum_image, hr_eq]
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hdiff : (frobAffPt a b)^[j - i] Q = Q := by
          have hiter : (frobAffPt a b)^[i] ((frobAffPt a b)^[j - i] Q) = (frobAffPt a b)^[i] Q := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij.symm
          exact (frobAffPt a b).injective.iterate i hiter
        have hdv : degPt hQper ∣ (j - i) := (frobAffPt_iterate_eq_iff_dvd hQper (j - i)).mp hdiff
        have hle : degPt hQper ≤ j - i := Nat.le_of_dvd (by omega) hdv
        omega
      · have hdiff : (frobAffPt a b)^[i - j] Q = Q := by
          have hiter : (frobAffPt a b)^[j] ((frobAffPt a b)^[i - j] Q) = (frobAffPt a b)^[j] Q := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij
          exact (frobAffPt a b).injective.iterate j hiter
        have hdv : degPt hQper ∣ (i - j) := (frobAffPt_iterate_eq_iff_dvd hQper (i - j)).mp hdiff
        have hle : degPt hQper ≤ i - j := Nat.le_of_dvd (by omega) hdv
        omega
    have hblocks : ∀ n : ℕ, ∑ i ∈ Finset.range (r * n), g ((frobAffPt a b)^[i] Q) =
        (n : AlgebraicClosure (ZMod p)) * ∑ t ∈ Finset.range r, g ((frobAffPt a b)^[t] Q) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        rw [Function.iterate_add_apply]
        have hfix_rn : (frobAffPt a b)^[r * n] Q = Q :=
          (frobAffPt_iterate_eq_iff_dvd hQper (r * n)).mpr (hr_eq ▸ dvd_mul_right r n)
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix_rn]
    change (q : AlgebraicClosure (ZMod p)) * (∑ R ∈ 𝔭, g R) =
      ∑ i ∈ Finset.range k, (g Q) ^ (p ^ i)
    simp_rw [hg_iter]
    rw [hsum_orb, ← hk_eq, hblocks q]
  -- Now rewrite `∑ 𝔭 ∈ S, 𝔭.card * ...` as a sum over `S.biUnion id`, then match `Finset.univ : Finset (FixPt a b k)`!
  let F : AffPt (ι a) (ι b) → ℂ := fun Q =>
    if h : (frobAffPt a b)^[k] Q = Q then (ZMod.stdAddChar (ptOrbitTrace ξ η hk1 ⟨Q, h⟩) : ℂ) else 0
  have h1 : ∑ 𝔭 ∈ S, (𝔭.card : ℂ) * (placeChar ξ η 𝔭) ^ (k / 𝔭.card) =
      ∑ 𝔭 ∈ S, ∑ Q ∈ 𝔭, F Q := by
    refine Finset.sum_congr rfl fun 𝔭 h𝔭 => ?_
    have hconst : ∑ Q ∈ 𝔭, F Q = ∑ _Q ∈ 𝔭, (placeChar ξ η 𝔭) ^ (k / 𝔭.card) := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      dsimp only [F]
      rw [dite_eq_left (hQ_fix 𝔭 h𝔭 Q hQ), hQ_val 𝔭 h𝔭 Q hQ]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [h1, ← Finset.sum_biUnion (fun 𝔭₁ h₁ 𝔭₂ h₂ hne =>
      placesLe_disjoint hp5 hΔ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne)]
  have hbiU : S.biUnion id = (Finset.univ : Finset (FixPt a b k)).image Subtype.val := by
    ext Q
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨𝔭, h𝔭, hQ⟩
      exact ⟨⟨Q, hQ_fix 𝔭 h𝔭 Q hQ⟩, rfl⟩
    · rintro ⟨P, rfl⟩
      have hQper : ∃ m : ℕ, 1 ≤ m ∧ (frobAffPt a b)^[m] P.1 = P.1 := ⟨k, hk1, P.2⟩
      have hdvd : degPt hQper ∣ k := (frobAffPt_iterate_eq_iff_dvd hQper k).mp P.2
      have hle : degPt hQper ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hkN
      refine ⟨frobOrbit hQper, Finset.mem_filter.mpr ⟨(mem_placesLe_iff hp5 hΔ).mpr ⟨P.1, hQper, hle, rfl⟩, ?_⟩,
        mem_frobOrbit_self hQper⟩
      rw [frobOrbit_card]; exact hdvd
  change ∑ x ∈ S.biUnion id, F x = _
  rw [hbiU, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  refine Finset.sum_congr rfl fun P _ => ?_
  dsimp only [F]; rw [dite_eq_left P.2]

/-- Helper: character value of a Frobenius-invariant divisor is multiplicative under addition of multisets! -/
lemma stdAddChar_div_add {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ξ η : ZMod p)
    {d₁ d₂ : ℕ} (D₁ : FrobInvDiv a b d₁) (D₂ : FrobInvDiv a b d₂)
    (D₁₂ : FrobInvDiv a b (d₁ + d₂)) (hadd : D₁₂.1 = D₁.1 + D₂.1) :
    (ZMod.stdAddChar (ξ * divCoordSumX D₁₂ + η * divCoordSumY D₁₂) : ℂ) =
      (ZMod.stdAddChar (ξ * divCoordSumX D₁ + η * divCoordSumY D₁) : ℂ) *
      (ZMod.stdAddChar (ξ * divCoordSumX D₂ + η * divCoordSumY D₂) : ℂ) := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hx : divCoordSumX D₁₂ = divCoordSumX D₁ + divCoordSumX D₂ := by
    apply ι.injective
    rw [algebraMap_divCoordSumX, map_add, algebraMap_divCoordSumX, algebraMap_divCoordSumX,
      hadd, Multiset.map_add, Multiset.sum_add]
  have hy : divCoordSumY D₁₂ = divCoordSumY D₁ + divCoordSumY D₂ := by
    apply ι.injective
    rw [algebraMap_divCoordSumY, map_add, algebraMap_divCoordSumY, algebraMap_divCoordSumY,
      hadd, Multiset.map_add, Multiset.sum_add]
  rw [hx, hy, show ξ * (divCoordSumX D₁ + divCoordSumX D₂) + η * (divCoordSumY D₁ + divCoordSumY D₂) =
    (ξ * divCoordSumX D₁ + η * divCoordSumY D₁) + (ξ * divCoordSumX D₂ + η * divCoordSumY D₂) by ring,
    AddChar.map_add_eq_mul]

/-- Helper: `FrobInvDiv` character value of `m • 𝔭.val` equals `(placeChar ξ η 𝔭) ^ m`! -/
lemma stdAddChar_div_nsmul_place {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ξ η : ZMod p)
    {𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hfrob : 𝔭.val.map (frobAffPt a b) = 𝔭.val) (m : ℕ)
    (D : FrobInvDiv a b (m * 𝔭.card)) (hD : D.1 = m • 𝔭.val) :
    (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ) =
      (placeChar ξ η 𝔭) ^ m := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let c𝔭 : ZMod p := ((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hfrob)).choose
  have hc𝔭 : ι c𝔭 = ∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y) :=
    ((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hfrob)).choose_spec
  rw [placeChar_eq_stdAddChar ξ η 𝔭 hfrob c𝔭 hc𝔭, stdAddChar_pow]
  congr 2
  apply ι.injective
  rw [map_add, map_mul, map_mul, algebraMap_divCoordSumX, algebraMap_divCoordSumY,
    map_mul, map_natCast, hc𝔭, hD, Multiset.map_nsmul, Multiset.map_nsmul,
    Multiset.sum_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  have hsum_eq : ∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y) =
      ι ξ * (𝔭.val.map AffPt.x).sum + ι η * (𝔭.val.map AffPt.y).sum := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
  rw [hsum_eq]; ring

/-- Helper: Frobenius-invariant multiset has constant multiplicity on any single orbit `𝔭`! -/
lemma frobInv_count_eq_on_orbit {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {M : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hM : M.map (frobAffPt a b) = M)
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P)
    {Q : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hQ : Q ∈ frobOrbit hper) :
    M.count Q = M.count P := by
  have hstep : ∀ R, M.count (frobAffPt a b R) = M.count R := fun R => by
    conv_lhs => rw [← hM]
    by_cases hR : R ∈ M
    · exact Multiset.count_map_eq_count (frobAffPt a b) M (frobAffPt a b).injective.injOn R hR
    · have hR' : frobAffPt a b R ∉ M.map (frobAffPt a b) := by
        intro hmem; rcases Multiset.mem_map.mp hmem with ⟨S, hS, hSR⟩
        exact hR ((frobAffPt a b).injective hSR ▸ hS)
      rw [Multiset.count_eq_zero.mpr hR', Multiset.count_eq_zero.mpr hR]
  have hiter : ∀ i : ℕ, M.count ((frobAffPt a b)^[i] P) = M.count P := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hstep, ih]
  rcases Finset.mem_image.mp hQ with ⟨i, _, rfl⟩
  exact hiter i

/-- Exact finite-Euler-product expansion: for ANY subset `s ⊆ placesLe N` and ANY `d : ℕ`,
the `d`-th coefficient of `∏_{𝔭 ∈ s} geomStepSeries 𝔭.card (placeChar ξ η 𝔭)` equals
the character sum over Frobenius-invariant divisors of degree `d` supported in `s`! -/
lemma coeff_prod_placesLe_subset {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (ξ η : ZMod p)
    {N : ℕ} (s : Finset (Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))))
    (hs : s ⊆ placesLe hp5 hΔ N) :
    ∀ d : ℕ,
      letI : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
      PowerSeries.coeff d (∏ 𝔭 ∈ s, geomStepSeries 𝔭.card (placeChar ξ η 𝔭)) =
        ∑ D ∈ Finset.univ.filter (fun D : FrobInvDiv a b d => ∀ P ∈ D.1, ∃ 𝔭 ∈ s, P ∈ 𝔭),
          (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ) := by
  induction s using Finset.induction with
  | empty =>
    intro d
    let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hd0 : d = 0
    · subst hd0
      rw [ite_eq_left rfl]
      have hfilt : (Finset.univ.filter fun D : FrobInvDiv a b 0 =>
          ∀ P ∈ D.1, ∃ 𝔭 ∈ (∅ : Finset (Finset (AffPt _ _))), P ∈ 𝔭) =
          Finset.univ := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro P hP; rw [Multiset.card_eq_zero.mp D.2.1] at hP; exact absurd hP (Multiset.notMem_zero P)
      rw [hfilt]; exact (divCharSum_zero hp5 hΔ ξ η).symm
    · rw [ite_eq_right hd0]
      have hemp : (Finset.univ.filter fun D : FrobInvDiv a b d =>
          ∀ P ∈ D.1, ∃ 𝔭 ∈ (∅ : Finset (Finset (AffPt _ _))), P ∈ 𝔭) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro D _ h
        rcases Multiset.exists_mem_of_ne_zero (s := D.1)
          (by intro h0; have hc := D.2.1; rw [h0, Multiset.card_zero] at hc; exact hd0 hc.symm) with ⟨P, hP⟩
        rcases h P hP with ⟨𝔭, h𝔭, _⟩
        exact Finset.notMem_empty 𝔭 h𝔭
      rw [hemp, Finset.sum_empty]
  | insert 𝔭 t h𝔭_not ih =>
    intro d
    have h𝔭_in : 𝔭 ∈ placesLe hp5 hΔ N := hs (Finset.mem_insert_self 𝔭 t)
    have ht_sub : t ⊆ placesLe hp5 hΔ N := (Finset.subset_insert 𝔭 t).trans hs
    have h𝔭_pos : 1 ≤ 𝔭.card := placesLe_card_pos hp5 hΔ h𝔭_in
    have h𝔭_frob : 𝔭.val.map (frobAffPt a b) = 𝔭.val := placesLe_val_frob hp5 hΔ h𝔭_in
    rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭_in with ⟨P₀, hP₀per, _, h𝔭_orb⟩
    have hP₀_mem : P₀ ∈ 𝔭 := h𝔭_orb ▸ mem_frobOrbit_self hP₀per
    have hdisj_t : ∀ 𝔮 ∈ t, Disjoint 𝔭 𝔮 := fun 𝔮 h𝔮 =>
      placesLe_disjoint hp5 hΔ h𝔭_in (ht_sub h𝔮) (fun he => h𝔭_not (he ▸ h𝔮))
    let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
    rw [Finset.prod_insert h𝔭_not, PowerSeries.coeff_mul]
    simp_rw [ih ht_sub]
    -- Rewrite LHS as sum over `m ≤ d / 𝔭.card` of `(placeChar 𝔭)^m * ∑ D' ∈ Supp(t, d - m * 𝔭.card), χ(D')`!
    let r := 𝔭.card
    have hlhs_m :
        ∑ ij ∈ HasAntidiagonal.antidiagonal d,
          PowerSeries.coeff ij.1 (geomStepSeries r (placeChar ξ η 𝔭)) *
            (letI : Fintype (FrobInvDiv a b ij.2) := fintypeFrobInvDiv hp5 hΔ ij.2
             ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b ij.2 => ∀ P ∈ D.1, ∃ 𝔮 ∈ t, P ∈ 𝔮),
               (ZMod.stdAddChar (ξ * divCoordSumX D' + η * divCoordSumY D') : ℂ)) =
        ∑ m ∈ (Finset.range (d + 1)).filter (fun m => m * r ≤ d),
          (letI : Fintype (FrobInvDiv a b (d - m * r)) := fintypeFrobInvDiv hp5 hΔ (d - m * r)
           ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b (d - m * r) => ∀ P ∈ D.1, ∃ 𝔮 ∈ t, P ∈ 𝔮),
             (placeChar ξ η 𝔭) ^ m * (ZMod.stdAddChar (ξ * divCoordSumX D' + η * divCoordSumY D') : ℂ)) := by
      have hfilt_anti :
          ∑ ij ∈ HasAntidiagonal.antidiagonal d,
            PowerSeries.coeff ij.1 (geomStepSeries r (placeChar ξ η 𝔭)) *
              (letI : Fintype (FrobInvDiv a b ij.2) := fintypeFrobInvDiv hp5 hΔ ij.2
               ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b ij.2 => ∀ P ∈ D.1, ∃ 𝔮 ∈ t, P ∈ 𝔮),
                 (ZMod.stdAddChar (ξ * divCoordSumX D' + η * divCoordSumY D') : ℂ)) =
          ∑ ij ∈ (HasAntidiagonal.antidiagonal d).filter (fun ij => r ∣ ij.1),
            (placeChar ξ η 𝔭) ^ (ij.1 / r) *
              (letI : Fintype (FrobInvDiv a b ij.2) := fintypeFrobInvDiv hp5 hΔ ij.2
               ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b ij.2 => ∀ P ∈ D.1, ∃ 𝔮 ∈ t, P ∈ 𝔮),
                 (ZMod.stdAddChar (ξ * divCoordSumX D' + η * divCoordSumY D') : ℂ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ij _ => ?_
        simp only [geomStepSeries, PowerSeries.coeff_mk]
        split_ifs <;> ring
      rw [hfilt_anti]
      refine Finset.sum_bij (fun ij _ => ij.1 / r) ?_ ?_ ?_ ?_
      · intro ij hij
        rcases Finset.mem_filter.mp hij with ⟨hanti, hdvd⟩
        have hsum := HasAntidiagonal.mem_antidiagonal.mp hanti
        have hmul : ij.1 / r * r = ij.1 := Nat.div_mul_cancel hdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), by omega⟩
      · intro ij₁ h₁ ij₂ h₂ heq
        rcases Finset.mem_filter.mp h₁ with ⟨ha₁, hd₁⟩
        rcases Finset.mem_filter.mp h₂ with ⟨ha₂, hd₂⟩
        have hs₁ := HasAntidiagonal.mem_antidiagonal.mp ha₁
        have hs₂ := HasAntidiagonal.mem_antidiagonal.mp ha₂
        have hfst : ij₁.1 = ij₂.1 := by
          rw [← Nat.div_mul_cancel hd₁, ← Nat.div_mul_cancel hd₂, heq]
        exact Prod.ext hfst (by omega)
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨_, hmr⟩
        refine ⟨(m * r, d - m * r), Finset.mem_filter.mpr
          ⟨HasAntidiagonal.mem_antidiagonal.mpr (by omega), dvd_mul_left r m⟩,
          Nat.mul_div_cancel m (by omega)⟩
      · rintro ⟨a₁, a₂⟩ hij
        rcases Finset.mem_filter.mp hij with ⟨hanti, hdvd⟩
        have hsum : a₁ + a₂ = d := HasAntidiagonal.mem_antidiagonal.mp hanti
        have hmul : a₁ / r * r = a₁ := Nat.div_mul_cancel hdvd
        have hj : a₂ = d - a₁ / r * r := by omega
        subst a₂
        rw [Finset.mul_sum]
    rw [hlhs_m]
    -- Now partition `Supp(insert 𝔭 t, d)` by `m := D.1.count P₀`!
    let SuppAll := Finset.univ.filter (fun D : FrobInvDiv a b d => ∀ P ∈ D.1, ∃ 𝔮 ∈ insert 𝔭 t, P ∈ 𝔮)
    have hpart :
        ∑ D ∈ SuppAll, (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ) =
        ∑ m ∈ (Finset.range (d + 1)).filter (fun m => m * r ≤ d),
          ∑ D ∈ SuppAll.filter (fun D => D.1.count P₀ = m),
            (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun D : FrobInvDiv a b d => D.1.count P₀)
        (t := (Finset.range (d + 1)).filter (fun m => m * r ≤ d))]
      intro D _
      set m := D.1.count P₀
      have hle_mr : m * r ≤ d := by
        have hsub : m • 𝔭.val ≤ D.1 := by
          rw [Multiset.le_iff_count]
          intro Q
          by_cases hQ : Q ∈ 𝔭
          · have hcnt1 : 𝔭.val.count Q = 1 := Multiset.count_eq_one_of_mem 𝔭.nodup hQ
            have hcntD : D.1.count Q = m := frobInv_count_eq_on_orbit D.2.2 hP₀per (h𝔭_orb ▸ hQ)
            rw [Multiset.count_nsmul, hcnt1, mul_one, hcntD]
          · have hcnt0 : 𝔭.val.count Q = 0 := Multiset.count_eq_zero.mpr hQ
            rw [Multiset.count_nsmul, hcnt0, mul_zero]; exact Nat.zero_le _
        have hcard := Multiset.card_le_card hsub
        rw [Multiset.card_nsmul, D.2.1] at hcard
        exact hcard
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), hle_mr⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m * r ≤ d := (Finset.mem_filter.mp hm).2
    let _ : Fintype (FrobInvDiv a b (d - m * r)) := fintypeFrobInvDiv hp5 hΔ (d - m * r)
    -- Bijection between `Supp(t, d - m * r)` and `SuppAll.filter (count P₀ = m)` via `D' ↦ m • 𝔭.val + D'`!
    refine Finset.sum_bij (fun D' _ =>
      ⟨m • 𝔭.val + D'.1,
        by rw [Multiset.card_add, Multiset.card_nsmul, D'.2.1]; change m * r + (d - m * r) = d; omega,
        by rw [Multiset.map_add, Multiset.map_nsmul, h𝔭_frob, D'.2.2]⟩) ?_ ?_ ?_ ?_
    · intro D' hD'
      have hsupp' := (Finset.mem_filter.mp hD').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P hP => ?_⟩, ?_⟩
      · rcases Multiset.mem_add.mp hP with hP1 | hP2
        · refine ⟨𝔭, Finset.mem_insert_self 𝔭 t, ?_⟩
          exact Multiset.mem_of_mem_nsmul hP1
        · rcases hsupp' P hP2 with ⟨𝔮, h𝔮t, hP𝔮⟩
          exact ⟨𝔮, Finset.mem_insert_of_mem h𝔮t, hP𝔮⟩
      · rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_eq_one_of_mem 𝔭.nodup hP₀_mem, mul_one]
        have hP₀_not : P₀ ∉ D'.1 := by
          intro hmem
          rcases hsupp' P₀ hmem with ⟨𝔮, h𝔮t, hP₀𝔮⟩
          exact Finset.disjoint_left.mp (hdisj_t 𝔮 h𝔮t) hP₀_mem hP₀𝔮
        rw [Multiset.count_eq_zero.mpr hP₀_not, add_zero]
    · intro D₁ _ D₂ _ heq
      apply Subtype.ext
      exact add_left_cancel (congrArg Subtype.val heq)
    · intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hDall, hcntm⟩
      have hsupp := (Finset.mem_filter.mp hDall).2
      let M' := D.1.filter (fun Q => Q ∉ 𝔭)
      have hdecomp : D.1 = m • 𝔭.val + M' := by
        rw [Multiset.ext]
        intro Q
        rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_filter]
        by_cases hQ : Q ∈ 𝔭
        · rw [ite_eq_right (not_not.mpr hQ), add_zero, Multiset.count_eq_one_of_mem 𝔭.nodup hQ, mul_one]
          exact (frobInv_count_eq_on_orbit D.2.2 hP₀per (h𝔭_orb ▸ hQ)).trans hcntm
        · rw [ite_eq_left hQ, Multiset.count_eq_zero.mpr hQ, mul_zero, zero_add]
      have hM'_card : M'.card = d - m * r := by
        have hc := congrArg Multiset.card hdecomp
        rw [D.2.1, Multiset.card_add, Multiset.card_nsmul] at hc
        change d = m * r + M'.card at hc; omega
      have hM'_frob : M'.map (frobAffPt a b) = M' := by
        have hmap := congrArg (Multiset.map (frobAffPt a b)) hdecomp
        rw [D.2.2, Multiset.map_add, Multiset.map_nsmul, h𝔭_frob] at hmap
        exact add_left_cancel (hmap.symm.trans hdecomp)
      refine ⟨⟨M', hM'_card, hM'_frob⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun Q hQ => ?_⟩,
        Subtype.ext hdecomp.symm⟩
      have hQD : Q ∈ D.1 := (Multiset.mem_filter.mp hQ).1
      have hQnot : Q ∉ 𝔭 := (Multiset.mem_filter.mp hQ).2
      rcases hsupp Q hQD with ⟨𝔮, h𝔮in, hQ𝔮⟩
      rcases Finset.mem_insert.mp h𝔮in with rfl | h𝔮t
      · exact absurd hQ𝔮 hQnot
      · exact ⟨𝔮, h𝔮t, hQ𝔮⟩
    · intro D' _
      let D𝔭 : FrobInvDiv a b (m * r) :=
        ⟨m • 𝔭.val, by rw [Multiset.card_nsmul]; rfl, by rw [Multiset.map_nsmul, h𝔭_frob]⟩
      let Dtot : FrobInvDiv a b (m * r + (d - m * r)) :=
        ⟨m • 𝔭.val + D'.1, by rw [Multiset.card_add, Multiset.card_nsmul, D'.2.1]; rfl,
         by rw [Multiset.map_add, Multiset.map_nsmul, h𝔭_frob, D'.2.2]⟩
      have hmul := stdAddChar_div_add ξ η D𝔭 D' Dtot rfl
      rw [stdAddChar_div_nsmul_place ξ η h𝔭_frob m D𝔭 rfl] at hmul
      rw [← hmul]
      congr 2

/-- For EVERY `d ≤ N`, the `d`-th coefficient of the finite Euler product over `placesLe N`
equals `divCharSum hp5 hΔ ξ η d`! -/
lemma coeff_prod_placesLe_eq_divCharSum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (ξ η : ZMod p)
    {N d : ℕ} (hdN : d ≤ N) :
    PowerSeries.coeff d
      (∏ 𝔭 ∈ placesLe hp5 hΔ N, geomStepSeries 𝔭.card (placeChar ξ η 𝔭)) =
    divCharSum hp5 hΔ ξ η d := by
  rw [coeff_prod_placesLe_subset hp5 hΔ ξ η (placesLe hp5 hΔ N) Subset.rfl d]
  unfold divCharSum
  let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
  congr 1
  ext D
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro P hP
  -- Pigeonhole Principle: `i ↦ (frobAffPt a b)^[i] P` maps `Fin (d + 1)` into `D.1.toFinset` (size `≤ d`),
  -- so `P` has Frobenius period `1 ≤ k ≤ d ≤ N`!
  have hiter_mem : ∀ i : ℕ, (frobAffPt a b)^[i] P ∈ D.1.toFinset := fun i => by
    rw [Multiset.mem_toFinset]
    induction i with
    | zero => exact hP
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← D.2.2]
      exact Multiset.mem_map_of_mem _ ih
  have hcard_lt : Fintype.card { Q // Q ∈ D.1.toFinset } < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    have h1 : D.1.toFinset.card ≤ D.1.card := Multiset.toFinset_card_le D.1
    rw [D.2.1] at h1; omega
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (d + 1) => (⟨(frobAffPt a b)^[k.1] P, hiter_mem k.1⟩ : { Q // Q ∈ D.1.toFinset }))
    hcard_lt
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
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (frobAffPt a b)^[m] P = P := ⟨k, hk1, hkfix⟩
  have hdeg_le : degPt hex ≤ N := (Nat.find_min' hex ⟨hk1, hkfix⟩).trans (hkd.trans hdN)
  exact ⟨frobOrbit hex, (mem_placesLe_iff hp5 hΔ).mpr ⟨P, hex, hdeg_le, rfl⟩, mem_frobOrbit_self hex⟩

/-- `[ADVANCE]` **EXACT NEWTON RECURRENCE FOR ELLIPTIC `L`-SERIES (`d * c_d = ∑_{k=1}^d S_k c_{d-k}`):**
Purely finite algebraic proof via `eulerOp` on the truncated Euler product over `placesLe d`
(ZERO infinite products, ZERO analytic `log`/`exp`, ZERO étale cohomology!). -/
theorem divCharSum_newton_rec
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (ξ η : ZMod p)
    {d : ℕ} (hd : 1 ≤ d) :
    (d : ℂ) * divCharSum hp5 hΔ ξ η d =
      ∑ k ∈ Finset.Icc 1 d,
        twistedEllipticSumSeq a b ξ η k * divCharSum hp5 hΔ ξ η (d - k) := by
  let F : PowerSeries ℂ := ∏ 𝔭 ∈ placesLe hp5 hΔ d, geomStepSeries 𝔭.card (placeChar ξ η 𝔭)
  let H : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) → PowerSeries ℂ := fun 𝔭 =>
    PowerSeries.mk fun n => if n ≠ 0 ∧ 𝔭.card ∣ n then (𝔭.card : ℂ) * (placeChar ξ η 𝔭) ^ (n / 𝔭.card) else 0
  have heul : eulerOp F = (∑ 𝔭 ∈ placesLe hp5 hΔ d, H 𝔭) * F :=
    eulerOp_finset_prod (placesLe hp5 hΔ d) _ H (fun 𝔭 h𝔭 =>
      eulerOp_geomStepSeries (placesLe_card_pos hp5 hΔ h𝔭) (placeChar ξ η 𝔭))
  have hcd := congrArg (PowerSeries.coeff d) heul
  rw [show PowerSeries.coeff d (eulerOp F) = (d : ℂ) * PowerSeries.coeff d F by simp [eulerOp],
    coeff_prod_placesLe_eq_divCharSum hp5 hΔ ξ η le_rfl, PowerSeries.coeff_mul] at hcd
  rw [hcd]
  -- Drop `(0, d)` term from `antidiagonal d` (since `coeff 0 (∑ H) = 0`) and reindex to `Icc 1 d`!
  have hH0 : PowerSeries.coeff 0 (∑ 𝔭 ∈ placesLe hp5 hΔ d, H 𝔭) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun 𝔭 _ => by simp [H]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
    have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, hH0, zero_mul] at hne; exact hne rfl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro ij₁ h₁ _ ij₂ h₂ _ heq
    have hs₁ := HasAntidiagonal.mem_antidiagonal.mp h₁
    have hs₂ := HasAntidiagonal.mem_antidiagonal.mp h₂
    exact Prod.ext heq (by omega)
  · intro k hk hne
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    refine ⟨(k, d - k), HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_, rfl⟩
    intro h0
    have hval : PowerSeries.coeff k (∑ 𝔭 ∈ placesLe hp5 hΔ d, H 𝔭) * PowerSeries.coeff (d - k) F =
        twistedEllipticSumSeq a b ξ η k * divCharSum hp5 hΔ ξ η (d - k) := by
      rw [map_sum]
      simp_rw [show ∀ 𝔭, PowerSeries.coeff k (H 𝔭) =
        if k ≠ 0 ∧ 𝔭.card ∣ k then (𝔭.card : ℂ) * (placeChar ξ η 𝔭) ^ (k / 𝔭.card) else 0 from
          fun _ => PowerSeries.coeff_mk _ _]
      rw [sum_placesLe_logDeriv_coeff hp5 hΔ ξ η hk1 hkd,
        coeff_prod_placesLe_eq_divCharSum hp5 hΔ ξ η (Nat.sub_le d k)]
    exact hne (hval.symm.trans h0)
  · intro ij hij hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
    have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, hH0, zero_mul] at hne; exact hne rfl
    have hj : ij.2 = d - ij.1 := by omega
    rw [hj, map_sum]
    simp_rw [show ∀ 𝔭, PowerSeries.coeff ij.1 (H 𝔭) =
      if ij.1 ≠ 0 ∧ 𝔭.card ∣ ij.1 then (𝔭.card : ℂ) * (placeChar ξ η 𝔭) ^ (ij.1 / 𝔭.card) else 0 from
        fun _ => PowerSeries.coeff_mk _ _]
    rw [sum_placesLe_logDeriv_coeff hp5 hΔ ξ η (by omega) (by omega),
      coeff_prod_placesLe_eq_divCharSum hp5 hΔ ξ η (Nat.sub_le d ij.1)]

/-! ### 5C. Purely Algebraic Root Extraction from Newton's Identities & Complete Fence 1 Discharge -/

/-- Reciprocal polynomial coefficient identity:
`coeff (M.card - k) (∏_{ω ∈ M} (X - C ω)) = coeff k (∏_{ω ∈ M} (1 - C ω * X))` for all `k ≤ M.card`. -/
lemma prod_X_sub_C_rev_coeff (M : Multiset ℂ) :
    ∀ k ≤ M.card,
      ((M.map fun ω => (X : ℂ[X]) - C ω).prod).coeff (M.card - k) =
        ((M.map fun ω => (1 : ℂ[X]) - C ω * X).prod).coeff k := by
  induction M using Multiset.induction with
  | empty =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | cons ω T ih =>
    intro k hk
    rw [Multiset.card_cons] at hk ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    set P := (T.map fun z => (X : ℂ[X]) - C z).prod
    set Q := (T.map fun z => (1 : ℂ[X]) - C z * X).prod
    have hP_deg : P.natDegree ≤ T.card := by
      have h0 : ∀ S : Multiset ℂ, ((S.map fun z => (X : ℂ[X]) - C z).prod).natDegree ≤ S.card := fun S => by
        induction S using Multiset.induction with
        | empty => simp
        | cons z U ihU =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          exact (natDegree_mul_le).trans (by rw [natDegree_X_sub_C]; omega)
      exact h0 T
    have hQ_deg : Q.natDegree ≤ T.card := by
      have h0 : ∀ S : Multiset ℂ, ((S.map fun z => (1 : ℂ[X]) - C z * X).prod).natDegree ≤ S.card := fun S => by
        induction S using Multiset.induction with
        | empty => simp
        | cons z U ihU =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          have h1 : ((1 : ℂ[X]) - C z * X).natDegree ≤ 1 :=
            (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le z X).trans natDegree_X_le))
          exact (natDegree_mul_le).trans (by omega)
      exact h0 T
    have hlhs : (((X : ℂ[X]) - C ω) * P).coeff (T.card + 1 - k) =
        (if k ≤ T.card then P.coeff (T.card - k) else 0) - ω * P.coeff (T.card + 1 - k) := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      congr 1
      by_cases hkT : k ≤ T.card
      · rw [ite_eq_left hkT, show T.card + 1 - k = (T.card - k) + 1 by omega, coeff_X_mul]
      · have hkeq : k = T.card + 1 := by omega
        rw [ite_eq_right hkT, hkeq, Nat.sub_self, coeff_X_mul_zero]
    have hrhs : (((1 : ℂ[X]) - C ω * X) * Q).coeff k =
        Q.coeff k - ω * (if 1 ≤ k then Q.coeff (k - 1) else 0) := by
      rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul]
      congr 2
      by_cases hk1 : 1 ≤ k
      · rw [ite_eq_left hk1]; conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [coeff_X_mul]
      · have hk0 : k = 0 := by omega
        rw [ite_eq_right hk1, hk0, coeff_X_mul_zero]
    rw [hlhs, hrhs]
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left (Nat.zero_le _), ite_eq_right (by decide : ¬ 1 ≤ 0), mul_zero, sub_zero,
        Nat.sub_zero, Nat.sub_zero, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < T.card + 1),
        mul_zero, sub_zero]
      exact ih 0 (Nat.zero_le _)
    · by_cases hkT : k ≤ T.card
      · rw [ite_eq_left hkT, ite_eq_left (by omega : 1 ≤ k),
          show T.card + 1 - k = T.card - (k - 1) by omega,
          ih k hkT, ih (k - 1) (by omega)]
      · have hkeq : k = T.card + 1 := by omega
        rw [ite_eq_right hkT, ite_eq_left (by omega : 1 ≤ k), hkeq, Nat.sub_self,
          show T.card + 1 - 1 = T.card by omega,
          coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < T.card + 1)]
        have hih := ih T.card le_rfl
        rw [Nat.sub_self] at hih
        rw [hih]

/-- `[ADVANCE]` **PURELY ALGEBRAIC ROOT EXTRACTION FROM NEWTON'S IDENTITIES:**
Given ANY sequences `S, c : ℕ → ℂ` with `c 0 = 1`, `c d = 0` for `d > D`, and Newton's identities
`d * c d = ∑_{k=1}^d S k * c (d - k)` for all `d ≥ 1`, there exists `R : Multiset ℂ` of cardinality
`R.card ≤ D` such that `S m = -(R.map (· ^ m)).sum` for EVERY `m ≥ 1`! -/
theorem exists_roots_of_newton_rec
    (S c : ℕ → ℂ) (D : ℕ)
    (hc0 : c 0 = 1)
    (hvan : ∀ d : ℕ, D < d → c d = 0)
    (hnewt : ∀ d : ℕ, 1 ≤ d → (d : ℂ) * c d = ∑ k ∈ Finset.Icc 1 d, S k * c (d - k)) :
    ∃ R : Multiset ℂ, R.card ≤ D ∧ ∀ m : ℕ, 1 ≤ m → S m = -(R.map (· ^ m)).sum := by
  let Prev : ℂ[X] := ∑ d ∈ Finset.range (D + 1), C (c d) * X ^ (D - d)
  have hPrev_coeff : ∀ j : ℕ, Prev.coeff j = if j ≤ D then c (D - j) else 0 := fun j => by
    dsimp only [Prev]
    change (Polynomial.lcoeff ℂ j) (∑ d ∈ Finset.range (D + 1), C (c d) * X ^ (D - d)) = _
    rw [map_sum]
    change ∑ d ∈ Finset.range (D + 1), (C (c d) * X ^ (D - d)).coeff j = _
    by_cases hj : j ≤ D
    · rw [ite_eq_left hj, Finset.sum_eq_single (D - j)]
      · rw [coeff_C_mul, coeff_X_pow, ite_eq_left (by omega : j = D - (D - j)), mul_one]
      · intro d hd hne
        rw [Finset.mem_range] at hd
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : j ≠ D - d), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : j ≠ D - d), mul_zero]
  have hPrev_deg : Prev.natDegree = D := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj; rw [hPrev_coeff, ite_eq_right (by omega)]
    · apply le_natDegree_of_ne_zero
      rw [hPrev_coeff, ite_eq_left le_rfl, Nat.sub_self, hc0]; exact one_ne_zero
  have hPrev_monic : Prev.Monic := by
    rw [Monic, leadingCoeff, hPrev_deg, hPrev_coeff, ite_eq_left le_rfl, Nat.sub_self, hc0]
  let R : Multiset ℂ := Prev.roots
  have hR_card : R.card = D := by
    rw [← hPrev_deg]; exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Prev)
  have hPrev_prod : Prev = (R.map fun ω => (X : ℂ[X]) - C ω).prod :=
    (IsAlgClosed.splits Prev).eq_prod_roots_of_monic hPrev_monic
  -- Show `PowerSeries.mk c = (R.map fun ω => 1 - PowerSeries.C ω * PowerSeries.X).prod`!
  let Lps : PowerSeries ℂ := PowerSeries.mk c
  have hLps_eq : Lps = (R.map fun ω => (1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X).prod := by
    let Qpoly : ℂ[X] := (R.map fun ω => (1 : ℂ[X]) - C ω * X).prod
    have hQpoly_deg : Qpoly.natDegree ≤ D := by
      have h0 : ∀ S : Multiset ℂ, ((S.map fun z => (1 : ℂ[X]) - C z * X).prod).natDegree ≤ S.card := fun S => by
        induction S using Multiset.induction with
        | empty => simp
        | cons z U ihU =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          have h1 : ((1 : ℂ[X]) - C z * X).natDegree ≤ 1 :=
            (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le z X).trans natDegree_X_le))
          exact (natDegree_mul_le).trans (by omega)
      exact (h0 R).trans hR_card.le
    have hQpoly_coeff : ∀ k : ℕ, Qpoly.coeff k = c k := fun k => by
      by_cases hk : k ≤ D
      · have hrev := prod_X_sub_C_rev_coeff R k (hR_card.symm ▸ hk)
        rw [← hPrev_prod, hR_card, hPrev_coeff, ite_eq_left (Nat.sub_le D k),
          show D - (D - k) = k by omega] at hrev
        exact hrev.symm
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : Qpoly.natDegree < k), hvan k (by omega)]
    have hcoe : (Qpoly : PowerSeries ℂ) =
        (R.map fun ω => (1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X).prod := by
      change Polynomial.coeToPowerSeries.ringHom ((R.map fun ω => (1 : ℂ[X]) - C ω * X).prod) = _
      rw [map_multiset_prod, Multiset.map_map]
      congr 1; refine Multiset.map_congr rfl fun ω _ => ?_
      simp [Polynomial.coeToPowerSeries.ringHom]
    rw [← hcoe]
    ext k
    simp only [Lps, PowerSeries.coeff_mk, Polynomial.coeff_coe, hQpoly_coeff]
  -- Apply `eulerOp` to `Lps = ∏_{ω ∈ R} (1 - C ω * X)`!
  have heul_factor : ∀ ω : ℂ,
      eulerOp ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) =
        (PowerSeries.mk fun k => if k = 0 then 0 else -(ω ^ k)) *
          ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) := fun ω => by
    have h1 : ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) * geomStepSeries 1 ω = 1 := by
      simpa using one_sub_mul_geomStepSeries (r := 1) le_rfl ω
    have he1 : eulerOp ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) =
        -(PowerSeries.C ω * PowerSeries.X) := by
      ext n
      simp only [eulerOp, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, map_neg]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · by_cases hn1 : n = 1
        · subst hn1; simp
        · simp [hn0, hn1]
    have hneg_ser : (PowerSeries.mk fun k => if k = 0 then 0 else -(ω ^ k)) =
        -(PowerSeries.C ω * PowerSeries.X) * geomStepSeries 1 ω := by
      ext n
      rw [neg_mul, map_neg, mul_assoc, PowerSeries.coeff_C_mul, mul_comm PowerSeries.X,
        show (PowerSeries.X : PowerSeries ℂ) = PowerSeries.X ^ 1 from (pow_one _).symm,
        PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [ite_eq_right hn0, ite_eq_left (by omega : 1 ≤ n)]
        simp only [geomStepSeries, PowerSeries.coeff_mk, one_dvd, ↓reduceIte, Nat.div_one]
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ']
    rw [he1, hneg_ser]
    calc -(PowerSeries.C ω * PowerSeries.X)
        = -(PowerSeries.C ω * PowerSeries.X) * 1 := (mul_one _).symm
      _ = -(PowerSeries.C ω * PowerSeries.X) *
            (((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) * geomStepSeries 1 ω) := by rw [h1]
      _ = (-(PowerSeries.C ω * PowerSeries.X) * geomStepSeries 1 ω) *
            ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) := by ring
  have heul_Lps : eulerOp Lps =
      (PowerSeries.mk fun k => if k = 0 then 0 else -(R.map (· ^ k)).sum) * Lps := by
    rw [hLps_eq, eulerOp_multiset_prod R _ _ (fun ω _ => heul_factor ω)]
    congr 1
    ext k
    rw [PowerSeries.coeff_mk]
    change (PowerSeries.coeff k) ((R.map fun ω => PowerSeries.mk fun n => if n = 0 then 0 else -(ω ^ n)).sum) = _
    rw [map_multiset_sum, Multiset.map_map]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [ite_eq_right hk0]
      have hrew : (R.map ((PowerSeries.coeff k) ∘ fun ω => PowerSeries.mk fun n => if n = 0 then 0 else -(ω ^ n))) =
          R.map (fun ω => -(ω ^ k)) := by
        refine Multiset.map_congr rfl fun ω _ => by simp [hk0]
      rw [hrew, show (R.map fun ω => -(ω ^ k)).sum = -(R.map (· ^ k)).sum by
        induction R using Multiset.induction with
        | empty => simp
        | cons z U ihU => simp [ihU]; ring]
  -- Extract the Newton recurrence for `T k := -(R.map (· ^ k)).sum`:
  let T : ℕ → ℂ := fun k => -(R.map (· ^ k)).sum
  have hnewt_T : ∀ d : ℕ, 1 ≤ d → (d : ℂ) * c d = ∑ k ∈ Finset.Icc 1 d, T k * c (d - k) := by
    intro d hd
    have hcd := congrArg (PowerSeries.coeff d) heul_Lps
    simp only [Lps, eulerOp, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hcd
    rw [hcd]
    refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
    · intro ij hij hne
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
      have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, ite_eq_left rfl, zero_mul] at hne; exact hne rfl
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro ij₁ h₁ _ ij₂ h₂ _ heq
      have hs₁ := HasAntidiagonal.mem_antidiagonal.mp h₁
      have hs₂ := HasAntidiagonal.mem_antidiagonal.mp h₂
      exact Prod.ext heq (by omega)
    · intro k hk hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      refine ⟨(k, d - k), HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_, rfl⟩
      rw [ite_eq_right (by omega : k ≠ 0)]; exact hne
    · intro ij hij hne
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
      have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, ite_eq_left rfl, zero_mul] at hne; exact hne rfl
      rw [ite_eq_right hi0, show ij.2 = d - ij.1 by omega]
  -- Deduce `S m = T m` for all `m ≥ 1` by strong induction using `c 0 = 1`!
  refine ⟨R, hR_card.le, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hdiff : ∑ k ∈ Finset.Icc 1 m, (S k - T k) * c (m - k) = 0 := by
      have heq := (hnewt m hm).symm.trans (hnewt_T m hm)
      have hsub : ∑ k ∈ Finset.Icc 1 m, S k * c (m - k) -
          ∑ k ∈ Finset.Icc 1 m, T k * c (m - k) = 0 := sub_eq_zero.mpr heq
      rw [← Finset.sum_sub_distrib] at hsub
      simpa [sub_mul] using hsub
    have hsplit : ∑ k ∈ Finset.Icc 1 m, (S k - T k) * c (m - k) = (S m - T m) * c 0 := by
      rw [Finset.sum_eq_single m]
      · rw [Nat.sub_self]
      · intro k hk hkm
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm' : k < m := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkm
        rw [ih k hkm' hk1, sub_self, zero_mul]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hnot
    rw [hsplit, hc0, mul_one] at hdiff
    exact sub_eq_zero.mp hdiff

/-- `[ADVANCE]` **COMPLETE FENCE 1 DISCHARGE FOR `η ≠ 0` (`deg L ≤ 4`):**
For EVERY prime `p ≥ 5`, EVERY smooth short Weierstrass curve `E / 𝔽_p`, and EVERY `(ξ, η)` with `η ≠ 0`,
there exists `R : Multiset ℂ` with `R.card ≤ 4` such that for ALL `m ≥ 1`,
`twistedEllipticSumSeq a b ξ η m = -(R.map (· ^ m)).sum`! -/
theorem exists_Lpoly_roots_of_eta_ne_zero
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hη : η ≠ 0) :
    ∃ R : Multiset ℂ, R.card ≤ 4 ∧
      ∀ m ≥ 1, twistedEllipticSumSeq a b ξ η m = -(R.map (· ^ m)).sum :=
  exists_roots_of_newton_rec
    (twistedEllipticSumSeq a b ξ η)
    (divCharSum hp5 hΔ ξ η) 4
    (divCharSum_zero hp5 hΔ ξ η)
    (fun d hd => divCharSum_eq_zero_of_eta_ne_zero hp5 hΔ hη (by omega))
    (fun _ hd => divCharSum_newton_rec hp5 hΔ ξ η hd)

/-- `[ADVANCE]` **COMPLETE FENCE 1 DISCHARGE FOR `η = 0, ξ ≠ 0` (`deg L ≤ 3`):**
For EVERY prime `p ≥ 5`, EVERY smooth short Weierstrass curve `E / 𝔽_p`, and EVERY `ξ ≠ 0`,
there exists `R : Multiset ℂ` with `R.card ≤ 3` such that for ALL `m ≥ 1`,
`twistedEllipticSumSeq a b ξ 0 m = -(R.map (· ^ m)).sum`! -/
theorem exists_Lpoly_roots_of_eta_eq_zero
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hξ : ξ ≠ 0) :
    ∃ R : Multiset ℂ, R.card ≤ 3 ∧
      ∀ m ≥ 1, twistedEllipticSumSeq a b ξ 0 m = -(R.map (· ^ m)).sum :=
  exists_roots_of_newton_rec
    (twistedEllipticSumSeq a b ξ 0)
    (divCharSum hp5 hΔ ξ 0) 3
    (divCharSum_zero hp5 hΔ ξ 0)
    (fun d hd => divCharSum_eq_zero_of_eta_eq_zero hp5 hΔ hξ (by omega))
    (fun _ hd => divCharSum_newton_rec hp5 hΔ ξ 0 hd)

end Section5EulerProductAndLPolyRoots

/-! ## Section 6 Helpers: Explicit Exponential Conversion and Cofactor-1 Bijection -/

section Section6Helpers

/-- Standard additive character `ZMod.stdAddChar` in explicit `Complex.exp (2 π i · / p)` form. -/
lemma stdAddChar_eq_complex_exp {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := p) (x.val : ℤ)
  simpa [ZMod.natCast_zmod_val] using h


/-- General cofactor-1 sum bijection: for ANY smooth short Weierstrass curve over `ZMod p`
(`p ≥ 5` prime) and generator `G` of prime order `n` with `p + 1 + 2 √p < 2 n`,
`Fintype.card W.Point = n` and summing over `k ∈ Icc 1 (n - 1)` (equivalently `k ∈ (ℤ/nℤ) \ {0}`)
of `k • G` equals summing over all affine points `(x, y)` of `y² = x³ + a x + b`! -/
lemma shortWeierstrass_cofactor_one_card_and_sum
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    Fintype.card (shortWeierstrass a b).toAffine.Point = n ∧
    (∀ f : ZMod p → ZMod p → ℂ,
      ∑ k ∈ Finset.Icc 1 (n - 1), f (affPointX (k • G)) (affPointY (k • G)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p =>
            xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b), f xy.1 xy.2) ∧
    (∀ f : ZMod p → ZMod p → ℂ,
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, f (affPointX (k.val • G)) (affPointY (k.val • G)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p =>
            xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b), f xy.1 xy.2) := by
  classical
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
  have hIcc_sum : ∀ f : ZMod p → ZMod p → ℂ,
      ∑ k ∈ Finset.Icc 1 (n - 1), f (affPointX (k • G)) (affPointY (k • G)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p =>
            xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b), f xy.1 xy.2 := by
    intro f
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
  refine ⟨hcard_n, hIcc_sum, fun f => ?_⟩
  rw [← hIcc_sum f]
  have : NeZero n := ⟨hn.out.ne_zero⟩
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hval_lt : k.val < n := ZMod.val_lt k
    have hval_ne : k.val ≠ 0 := fun h0 => hk0 (by rw [← ZMod.natCast_zmod_val k, h0, Nat.cast_zero])
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ _ k₂ _ heq
    exact (ZMod.val_injective n) heq
  · intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjn := (Finset.mem_Icc.mp hj).2
    have hlt : j < n := by have := hn.out.two_le; omega
    refine ⟨(j : ZMod n), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ZMod.val_natCast_of_lt hlt⟩
    intro h0
    have hdvd : n ∣ j := (ZMod.natCast_eq_zero_iff j n).mp h0
    have := Nat.le_of_dvd (by omega) hdvd; omega
  · intro _ _; rfl


end Section6Helpers

/-- Unconditional sharp Weil bound (`η ≠ 0`, all `m ≥ 1` and `m = 1`): for every prime `p ≥ 5`,
every smooth short Weierstrass elliptic curve `y² = x³ + a x + b` over `𝔽_p`, and every
`(ξ, η) ∈ 𝔽_p²` with `η ≠ 0`, `‖S_m(ξ, η)‖ ≤ 4 p^{m/2}` for all `m ≥ 1` and
`‖∑_{(x,y) ∈ E_aff(𝔽_p)} ψ_p(ξ x + η y)‖ ≤ 4 √p`. -/
theorem elliptic_expSum_sharp_weil_eta_ne_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hη : η ≠ 0) :
    (∀ m ≥ 1, ‖twistedEllipticSumSeq a b ξ η m‖ ≤ 4 * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1 + η * xy.2) : ℂ)‖ ≤ 4 * Real.sqrt (p : ℝ) := by
  obtain ⟨R, hR_card, hL_trace⟩ := exists_Lpoly_roots_of_eta_ne_zero (ξ := ξ) hp5 hΔ hη
  have htwists := twistedEllipticSumSeq_fence2_twists (ξ := ξ) hp5 hΔ (Or.inr hη)
  have hmaster := bombieri_stepanov_langSheaf_master_assembly (p := p) (D := 4) (d₀ := 2) (k₀ := 3)
    hp.out.pos (by decide) (twistedEllipticSumSeq a b ξ η) R hR_card hL_trace
    ((4 * p - 1 : ℕ) : ℝ) 3 htwists
  refine ⟨?_, ?_⟩
  · simpa using hmaster.2.1
  · have h1 := hmaster.2.2
    have hS1 : twistedEllipticSumSeq a b ξ η 1 =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
          (ZMod.stdAddChar (ξ * xy.1 + η * xy.2) : ℂ) := by
      unfold twistedEllipticSumSeq
      rw [ite_eq_left rfl, twistedEllipticCharSum_one]
    rw [hS1] at h1
    simpa using h1

/-- Unconditional sharp Weil bound (`η = 0, ξ ≠ 0`, all `m ≥ 1` and `m = 1`): for every prime
`p ≥ 5`, every smooth short Weierstrass elliptic curve `y² = x³ + a x + b` over `𝔽_p`, and every
`ξ ∈ 𝔽_p \ {0}`, `‖S_m(ξ, 0)‖ ≤ 3 p^{m/2}` for all `m ≥ 1` and
`‖∑_{(x,y) ∈ E_aff(𝔽_p)} ψ_p(ξ x)‖ ≤ 3 √p`. -/
theorem elliptic_expSum_sharp_weil_eta_eq_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hξ : ξ ≠ 0) :
    (∀ m ≥ 1, ‖twistedEllipticSumSeq a b ξ 0 m‖ ≤ 3 * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) := by
  obtain ⟨R, hR_card, hL_trace⟩ := exists_Lpoly_roots_of_eta_eq_zero hp5 hΔ hξ
  have htwists := twistedEllipticSumSeq_fence2_twists (ξ := ξ) (η := 0) hp5 hΔ (Or.inl hξ)
  have hmaster := bombieri_stepanov_langSheaf_master_assembly (p := p) (D := 3) (d₀ := 2) (k₀ := 3)
    hp.out.pos (by decide) (twistedEllipticSumSeq a b ξ 0) R hR_card hL_trace
    ((4 * p - 1 : ℕ) : ℝ) 3 htwists
  refine ⟨?_, ?_⟩
  · simpa using hmaster.2.1
  · have h1 := hmaster.2.2
    have hS1 : twistedEllipticSumSeq a b ξ 0 1 =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
          (ZMod.stdAddChar (ξ * xy.1) : ℂ) := by
      unfold twistedEllipticSumSeq
      rw [ite_eq_left rfl, twistedEllipticCharSum_one]
      refine Finset.sum_congr ?_ fun xy _ => by simp
      ext xy; simp
    rw [hS1] at h1
    simpa using h1

end BeyondDegUnaryEC.EllipticWeil
