module

public import RieszWeilMC.CurvePrimes
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.Ring

/-!
# Internal Elliptic Frobenius Trace & Lang-Twisted Sum Definitions

Internal support definitions (`affPointFintype`, `shortWeierstrassPointMap`, `frobRingHom`,
`langEllipticSumSeq`) used exclusively by `LangWeilStage1A`/`1B` and `LangWeilStage2A`/`2B`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RieszWeilMC

open scoped BigOperators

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

/-- Canonical `Fintype` instance on `W.Point` over any finite commutative ring `R`. -/
noncomputable instance affPointFintype {R : Type*} [CommRing R] [Fintype R]
    (W : WeierstrassCurve.Affine R) : Fintype W.Point :=
  open Classical in
  Fintype.ofEquiv (Option { xy : R × R // W.Nonsingular xy.1 xy.2 }) (affPointEquivOption W).symm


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

lemma shortWeierstrass_slope_map {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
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
noncomputable def shortWeierstrassPointMap {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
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

/-- Transport of a point endomorphism along curve-parameter equalities `a₁ = a₂`, `b₁ = b₂`. -/
noncomputable def castWeierstrassHom {K : Type*} [Field K] [DecidableEq K] {a₁ b₁ a₂ b₂ : K}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : (shortWeierstrass a₂ b₂).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point) :
    (shortWeierstrass a₂ b₂).toAffine.Point →+ (shortWeierstrass a₂ b₂).toAffine.Point := by
  subst ha; subst hb; exact f

/-- Frobenius ring endomorphism `x ↦ x^p` on any field `K` over `ZMod p`. -/
noncomputable def frobRingHom (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K] :
    K →+* K :=
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  frobenius K p

lemma frobRingHom_apply {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K] (x : K) :
    frobRingHom p K x = x ^ p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  change frobenius K p x = x ^ p; simp [frobenius_def]

lemma frobRingHom_algebraMap {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K]
    (c : ZMod p) :
    frobRingHom p K (algebraMap (ZMod p) K c) = algebraMap (ZMod p) K c := by
  rw [frobRingHom_apply, ← map_pow, ZMod.pow_card]

/-- Frobenius endomorphism `Frob_p(x, y) = (x^p, y^p)` on `E(K)` for any `ZMod p`-algebra field `K`. -/
noncomputable def frobPtK {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point :=
  castWeierstrassHom (frobRingHom_algebraMap K a) (frobRingHom_algebraMap K b)
    (shortWeierstrassPointMap (frobRingHom p K) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))

private lemma addMonoidHom_iterate_add_model {A : Type*} [AddCommMonoid A] (f : A →+ A) (i : ℕ)
    (x y : A) : (f^[i]) (x + y) = (f^[i]) x + (f^[i]) y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Elliptic-curve trace `Tr_m(P) = ∑_{i < m} Frob_p^i(P)` on `E(K)`. -/
noncomputable def tracePtK {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] (m : ℕ) :
    (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point where
  toFun P := ∑ i ∈ Finset.range m, ((frobPtK (a := a) (b := b) K)^[i]) P
  map_zero' := by
    have hz : ∀ i : ℕ, ((frobPtK (a := a) (b := b) K)^[i]) 0 = 0 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simp [hz]
  map_add' P Q := by simp only [addMonoidHom_iterate_add_model, Finset.sum_add_distrib]

/-- Base-field projection `Tr_{K/𝔽_p}(P) ∈ E(𝔽_p)` of `tracePtK K m P`. -/
noncomputable def tracePtBase {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] (m : ℕ)
    (P : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    (shortWeierstrass a b).toAffine.Point :=
  open Classical in
  if h : ∃ Q : (shortWeierstrass a b).toAffine.Point,
      shortWeierstrassPointMap (algebraMap (ZMod p) K) a b Q = tracePtK (a := a) (b := b) K m P
  then Classical.choose h else 0

/-- Frobenius trace `Tr_{K / 𝔽_p} : K → ZMod p` for any finite extension `K / ZMod p`
of cardinality `p^m`. -/
noncomputable def fieldFrobTrace {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (m : ℕ) (x : K) : ZMod p :=
  open Classical in
  if h : ∃ c : ZMod p, algebraMap (ZMod p) K c = ∑ i ∈ Finset.range m, x ^ (p ^ i)
  then Classical.choose h else 0

/-- Full `E1` Lang-twisted elliptic character sum over any finite extension `K / 𝔽_p`:
`S_m(χ, ξ, η) = ∑_{P ∈ E_aff(K)} χ(Tr_m(P)) * ψ_p(Tr_{K/𝔽_p}(ξ x(P) + η y(P)))`. -/
noncomputable def langEllipticCharSum {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (m : ℕ) (a b : ZMod p)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) : ℂ :=
  open Classical in
  let WK := (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine
  ∑ P ∈ (Finset.univ : Finset WK.Point).erase 0,
    χ (tracePtBase (a := a) (b := b) K m P) *
      (ZMod.stdAddChar (fieldFrobTrace (p := p) m
        (algebraMap (ZMod p) K ξ * affPointX P + algebraMap (ZMod p) K η * affPointY P)) : ℂ)

/-- Canonical extension-degree Lang-twisted sequence `S_m(χ, ξ, η)` over `ZMod p` (at `m = 1`)
and `GaloisField p m` (at `m ≥ 2`). -/
noncomputable def langEllipticSumSeq {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) (m : ℕ) : ℂ :=
  open Classical in
  if m = 1 then
    langEllipticCharSum (ZMod p) 1 a b χ ξ η
  else if 1 ≤ m then
    let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    langEllipticCharSum (GaloisField p m) m a b χ ξ η
  else 0


end RieszWeilMC
