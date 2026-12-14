module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Challenge Interface for `bitcoin-bip32-rpole-and-shared-bip340`

Defines all shared mathematical objects, instances, and complete curve-setup certificates:
1. Short Weierstrass elliptic curves, affine coordinates, Frobenius trace, elliptic Frobenius
   endomorphism and trace projection, and full `E1` Lang-twisted extension-degree elliptic
   character sums `langEllipticSumSeq`.
2. Pure-kernel Pocklington primality verifier (`powModFuel`, `factorProd`, `pocklington_prime`).
3. Exact curve and base-point specifications for Bitcoin's `secp256k1` and `NIST P-521`
   (`secp521r1`), with kernel-verified field primality (`secp256k1_p_prime`, `p521_p_prime`).
4. Boolean cubes, sign-rank, spectral operator norm, `UPP` communication protocols, depth-2
   threshold circuits (`THR_W ∘ RealLTF`, `MAJ_s ∘ RealLTF`, `evalLTF`, `THR_s ∘ THR`),
   anti-aliased `sineMask`, and concrete Taproot / BIP-32 key-tweak parity predicates on
   literal `secp256k1` and literal `NIST P-521`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace BitcoinBIP32RPole

open scoped BigOperators

/-! ## 1. Short Weierstrass curves, coordinates, Frobenius trace, and full `E1` Lang-twisted sums -/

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

/-- Canonical `Fintype` instance on `W.Point` over any finite commutative ring `R`. -/
noncomputable instance affPointFintype {R : Type*} [CommRing R] [Fintype R]
    (W : WeierstrassCurve.Affine R) : Fintype W.Point :=
  open Classical in
  Fintype.ofEquiv (Option { xy : R × R // W.Nonsingular xy.1 xy.2 }) (affPointEquivOption W).symm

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

/-! ## 2. Kernel-verified Pocklington primality verifier -/

/-- Structurally recursive binary modular exponentiation `a ^ e mod m` with explicit bit-budget
`fuel` (exact whenever `e < 2 ^ fuel`). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- `powModFuel fuel a e m = a ^ e % m` whenever `e < 2 ^ fuel`. -/
theorem powModFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with he0 hpar
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc ((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2)) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2) % m := by rw [pow_add]
        _ = a ^ e % m := by congr 2; omega
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc (((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m * (a % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2) * a) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2 + 1) % m := by rw [← pow_add, ← pow_succ]
        _ = a ^ e % m := by congr 2; omega

/-- Cast of `powModFuel fuel a e m` into `ZMod r` when `r ∣ m` and `e < 2 ^ fuel`. -/
theorem powModFuel_cast_zmod {fuel a e m r : ℕ} (he : e < 2 ^ fuel) (hrm : r ∣ m) :
    ((powModFuel fuel a e m : ℕ) : ZMod r) = ((a : ZMod r) ^ e) := by
  rw [powModFuel_eq fuel a e m he]
  have hmod : a ^ e % m % r = a ^ e % r := Nat.mod_mod_of_dvd (a ^ e) hrm
  rw [← ZMod.natCast_mod (a ^ e % m) r, hmod, ZMod.natCast_mod, Nat.cast_pow]

/-- Product of prime powers in a Pocklington certificate list. -/
def factorProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * factorProd rest

theorem factorProd_pos {qs : List (ℕ × ℕ)} (h : ∀ p ∈ qs, 0 < p.1) : 0 < factorProd qs := by
  induction qs with
  | nil => simp [factorProd]
  | cons hd tl ih =>
    simp only [factorProd]
    exact Nat.mul_pos (Nat.pow_pos (h hd (by simp))) (ih (fun p hp => h p (by simp [hp])))

theorem prime_dvd_factorProd {qs : List (ℕ × ℕ)} {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ factorProd qs)
    (hall : ∀ p ∈ qs, p.1.Prime) :
    ∃ e, (q, e) ∈ qs := by
  induction qs with
  | nil =>
    simp only [factorProd] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := hq.two_le; omega)
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    simp only [factorProd] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hp : p.Prime := hall (p, e) (by simp)
      have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst heq
      exact ⟨e, by simp⟩
    · rcases ih h2 (fun x hx => hall x (by simp [hx])) with ⟨e', he'⟩
      exact ⟨e', by simp [he']⟩

/-- Pocklington's primality theorem using structurally recursive `powModFuel`. -/
theorem pocklington_prime (fuel m a : ℕ) (qs : List (ℕ × ℕ))
    (hm : 1 < m)
    (hfuel : m - 1 < 2 ^ fuel)
    (hF_dvd : factorProd qs ∣ m - 1)
    (hF_sq : m < factorProd qs * factorProd qs)
    (hprimes : ∀ p ∈ qs, p.1.Prime)
    (hfermat : powModFuel fuel a (m - 1) m = 1)
    (hgcd : ∀ p ∈ qs,
      let v := powModFuel fuel a ((m - 1) / p.1) m
      0 < v ∧ Nat.gcd (v - 1) m = 1) :
    m.Prime := by
  by_contra hnotprime
  let r := m.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ m := Nat.minFac_dvd m
  have hr_sq : r * r ≤ m := by
    have h := Nat.minFac_sq_le_self (by omega) hnotprime
    simpa [r, sq] using h
  have : Fact r.Prime := ⟨hr_prime⟩
  let x : ZMod r := (a : ZMod r)
  have hx_pow : x ^ (m - 1) = 1 := by
    have h1 := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := m - 1) (m := m) hfuel hr_dvd
    rw [hfermat] at h1
    simpa [x] using h1.symm
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by omega : m - 1 ≠ 0)] at hx_pow
    exact zero_ne_one hx_pow
  have hord_dvd_m1 : orderOf x ∣ m - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hord_dvd_r1 : orderOf x ∣ r - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hord_pos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hord_dvd_m1 (by omega)
  have hF_pos : 0 < factorProd qs := factorProd_pos (fun p hp => (hprimes p hp).pos)
  have hF_dvd_ord : factorProd qs ∣ orderOf x := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro q
    by_cases hqF : (factorProd qs).factorization q = 0
    · simp [hqF]
    · have hq_mem : q ∈ (factorProd qs).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hqF
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd_F : q ∣ factorProd qs := Nat.dvd_of_mem_primeFactors hq_mem
      have hq_dvd_m1 : q ∣ m - 1 := dvd_trans hq_dvd_F hF_dvd
      have hle_m1 : (factorProd qs).factorization q ≤ (m - 1).factorization q :=
        (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hF_dvd q
      have hord_ge : (m - 1).factorization q ≤ (orderOf x).factorization q := by
        by_contra hlt
        push Not at hlt
        have hdvd_div : orderOf x ∣ (m - 1) / q := by
          have hdiv_ne : (m - 1) / q ≠ 0 := by
            have := Nat.le_of_dvd (by omega) hq_dvd_m1
            exact Nat.ne_of_gt (Nat.div_pos this hq_prime.pos)
          rw [← Nat.factorization_le_iff_dvd (by omega) hdiv_ne]
          intro t
          have ht_le : (orderOf x).factorization t ≤ (m - 1).factorization t :=
            (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hord_dvd_m1 t
          rw [Nat.factorization_div hq_dvd_m1]
          simp only [Finsupp.tsub_apply, hq_prime.factorization]
          by_cases htq : t = q
          · subst htq; simp; omega
          · rw [Finsupp.single_eq_of_ne htq]; simpa using ht_le
        have hx_div : x ^ ((m - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_div
        obtain ⟨e, hmem⟩ := prime_dvd_factorProd hq_prime hq_dvd_F hprimes
        obtain ⟨hv_pos, hv_gcd⟩ := hgcd (q, e) hmem
        let v := powModFuel fuel a ((m - 1) / q) m
        have hfuel_div : (m - 1) / q < 2 ^ fuel :=
          lt_of_le_of_lt (Nat.div_le_self (m - 1) q) hfuel
        have hv_zmod : ((v : ℕ) : ZMod r) = 1 := by
          have h1 := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := (m - 1) / q)
            (m := m) hfuel_div hr_dvd
          simpa [v, x, hx_div] using h1
        have hr_dvd_vsub : r ∣ v - 1 := by
          have h0 : (((v - 1 : ℕ) : ZMod r)) = 0 := by
            rw [Nat.cast_sub hv_pos, hv_zmod, Nat.cast_one, sub_self]
          exact (ZMod.natCast_eq_zero_iff (v - 1) r).mp h0
        have hr_dvd_one : r ∣ 1 := hv_gcd ▸ Nat.dvd_gcd hr_dvd_vsub hr_dvd
        exact hr_prime.not_dvd_one hr_dvd_one
      exact le_trans hle_m1 hord_ge
  have hF_dvd_r1 : factorProd qs ∣ r - 1 := dvd_trans hF_dvd_ord hord_dvd_r1
  have hr1_pos : 0 < r - 1 := by have := hr_prime.two_le; omega
  have hF_lt_r : factorProd qs < r := by
    have := Nat.le_of_dvd hr1_pos hF_dvd_r1
    omega
  have hsq : factorProd qs * factorProd qs < r * r :=
    Nat.mul_lt_mul_of_lt_of_lt hF_lt_r hF_lt_r
  omega

/-- Convenience wrapper for single-prime-factor Pocklington certificates (`q^e > √m`). -/
theorem pocklington_single (fuel m a q e : ℕ)
    (hm : 1 < m)
    (hfuel : m - 1 < 2 ^ fuel)
    (hq : q.Prime)
    (hdvd : q ^ e ∣ m - 1)
    (hsq : m < q ^ e * q ^ e)
    (hfermat : powModFuel fuel a (m - 1) m = 1)
    (hv_pos : 0 < powModFuel fuel a ((m - 1) / q) m)
    (hgcd : Nat.gcd (powModFuel fuel a ((m - 1) / q) m - 1) m = 1) :
    m.Prime := by
  apply pocklington_prime fuel m a [(q, e)] hm hfuel
  · simpa [factorProd] using hdvd
  · simpa [factorProd] using hsq
  · intro p hp; simp at hp; subst hp; exact hq
  · exact hfermat
  · intro p hp; simp at hp; subst hp; exact ⟨hv_pos, hgcd⟩

/-! ## 3. Bitcoin's `secp256k1` exact curve and base point -/

/-- The 256-bit field prime `p = 2^256 - 2^32 - 977` of `secp256k1`. -/
def secp256k1_p : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- The 256-bit prime subgroup order `n` of `secp256k1`. -/
def secp256k1_n : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- The `x`-coordinate of the `secp256k1` base point `G`. -/
def secp256k1_Gx : ℕ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

/-- The `y`-coordinate of the `secp256k1` base point `G`. -/
def secp256k1_Gy : ℕ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- Primitive cube root of unity `β ∈ 𝔽_p` for Bitcoin's `secp256k1` GLV endomorphism (`β³ = 1, β ≠ 1`). -/
def secp256k1_beta : ℕ := 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

private theorem secp256k1_prime_41201 : Nat.Prime 41201 := by
  apply pocklington_prime 16 41201 3 [(2, 4), (5, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem secp256k1_prime_96557 : Nat.Prime 96557 := by
  apply pocklington_prime 18 96557 2 [(2, 2), (101, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem secp256k1_prime_q2 : Nat.Prime 255515944373312847190720520512484175977 := by
  apply pocklington_prime 132 255515944373312847190720520512484175977 3
    [(2, 3), (7, 2), (11, 1), (1627, 1), (2657, 1), (4423, 1), (41201, 1), (96557, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact secp256k1_prime_41201
    · exact secp256k1_prime_96557
  · decide
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem secp256k1_prime_q1 :
    Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  apply pocklington_single 240
    205115282021455665897114700593932402728804164701536103180137503955397371 2
    255515944373312847190720520512484175977 1
    (by decide) (by decide) secp256k1_prime_q2
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Kernel-verified Pocklington primality of Bitcoin's `secp256k1` field modulus `p`. -/
theorem secp256k1_p_prime : Nat.Prime secp256k1_p := by
  apply pocklington_single 256 secp256k1_p 2
    205115282021455665897114700593932402728804164701536103180137503955397371 1
    (by decide) (by decide) secp256k1_prime_q1
    (by decide) (by decide) (by decide) (by decide) (by decide)

instance instFactSecp256k1PPrime : Fact secp256k1_p.Prime := ⟨secp256k1_p_prime⟩

theorem secp256k1_n_ne_zero : secp256k1_n ≠ 0 := by decide

instance instNeZeroSecp256k1N : NeZero secp256k1_n := ⟨secp256k1_n_ne_zero⟩

/-- The `secp256k1` Weierstrass curve `y² = x³ + 7` over `ZMod secp256k1_p`. -/
def secp256k1_curve : WeierstrassCurve (ZMod secp256k1_p) :=
  shortWeierstrass (0 : ZMod secp256k1_p) 7

/-- The affine chart of `secp256k1`. -/
abbrev secp256k1_affCurve : WeierstrassCurve.Affine (ZMod secp256k1_p) :=
  secp256k1_curve.toAffine

/-- The discriminant of `secp256k1` is `-21168 ≠ 0` in `ZMod secp256k1_p`. -/
theorem secp256k1_curve_Δ_ne_zero : secp256k1_curve.Δ ≠ 0 := by
  have hΔ : secp256k1_curve.Δ = -(21168 : ZMod secp256k1_p) := by
    simp [secp256k1_curve, shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [hΔ]
  intro h
  have h0 : (21168 : ZMod secp256k1_p) = 0 := neg_eq_zero.mp h
  have hdvd : secp256k1_p ∣ 21168 := (ZMod.natCast_eq_zero_iff 21168 secp256k1_p).mp h0
  have hle : secp256k1_p ≤ 21168 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 21168 < secp256k1_p := by decide
  omega

theorem secp256k1_G_equation :
    secp256k1_affCurve.Equation (secp256k1_Gx : ZMod secp256k1_p) (secp256k1_Gy : ZMod secp256k1_p) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change (secp256k1_Gy : ZMod secp256k1_p) ^ 2 + 0 * _ * _ + 0 * _ =
    (secp256k1_Gx : ZMod secp256k1_p) ^ 3 + 0 * _ ^ 2 + 0 * _ + 7
  simp only [zero_mul, add_zero]
  have h : (secp256k1_Gy ^ 2) % secp256k1_p = (secp256k1_Gx ^ 3 + 7) % secp256k1_p := by decide
  have hc : ((secp256k1_Gy ^ 2 : ℕ) : ZMod secp256k1_p) =
      ((secp256k1_Gx ^ 3 + 7 : ℕ) : ZMod secp256k1_p) := by
    rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (secp256k1_Gx ^ 3 + 7), h]
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hc

theorem secp256k1_G_nonsingular :
    secp256k1_affCurve.Nonsingular (secp256k1_Gx : ZMod secp256k1_p) (secp256k1_Gy : ZMod secp256k1_p) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero secp256k1_curve_Δ_ne_zero).mp
    secp256k1_G_equation

/-- The `secp256k1` base point `G` as a Mathlib nonsingular affine point. -/
def secp256k1_G : secp256k1_affCurve.Point :=
  .some (secp256k1_Gx : ZMod secp256k1_p) (secp256k1_Gy : ZMod secp256k1_p) secp256k1_G_nonsingular

theorem secp256k1_G_ne_zero : secp256k1_G ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero secp256k1_G_nonsingular

/-! ## 4. `NIST P-521` (`secp521r1`) exact curve and base point -/

/-- Exact `NIST P-521` (`secp521r1`) Mersenne prime field modulus `p = 2^521 - 1`. -/
def p521_p : ℕ := 2 ^ 521 - 1

/-- Exact `NIST P-521` short Weierstrass coefficient `a = -3 mod p = 2^521 - 4`. -/
def p521_a : ℕ := p521_p - 3

/-- Exact `NIST P-521` short Weierstrass coefficient `b` (FIPS 186-4 / SEC 2). -/
def p521_b : ℕ :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- Exact `NIST P-521` base-point subgroup order `n` (FIPS 186-4 / SEC 2). -/
def p521_n : ℕ :=
  0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

/-- Exact `NIST P-521` base point `G` `x`-coordinate (FIPS 186-4 / SEC 2). -/
def p521_Gx : ℕ :=
  0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66

/-- Exact `NIST P-521` base point `G` `y`-coordinate (FIPS 186-4 / SEC 2). -/
def p521_Gy : ℕ :=
  0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650

/-- Kernel-verified Lucas–Lehmer primality of `NIST P-521`'s Mersenne field prime `2^521 - 1`. -/
theorem p521_p_prime : Nat.Prime p521_p := by
  change Nat.Prime (mersenne 521)
  exact lucas_lehmer_sufficiency 521 (by norm_num) (by norm_num)

instance instFactP521PPrime : Fact p521_p.Prime := ⟨p521_p_prime⟩

theorem p521_n_ne_zero : p521_n ≠ 0 := by decide

instance instNeZeroP521N : NeZero p521_n := ⟨p521_n_ne_zero⟩

/-- The `NIST P-521` Weierstrass curve `y² = x³ - 3 x + b₅₂₁` over `ZMod (2^521 - 1)`. -/
def p521_curve : WeierstrassCurve (ZMod p521_p) :=
  shortWeierstrass (-3 : ZMod p521_p) (p521_b : ZMod p521_p)

/-- The affine chart of `NIST P-521`. -/
abbrev p521_affCurve : WeierstrassCurve.Affine (ZMod p521_p) :=
  p521_curve.toAffine

/-- Exact nonsingularity of `NIST P-521`: `Δ = -16 (4 a³ + 27 b²) ≢ 0 (mod p₅₂₁)`. -/
theorem p521_curve_Δ_ne_zero : p521_curve.Δ ≠ 0 := by
  have hΔ : p521_curve.Δ = -((16 * (4 * p521_a ^ 3 + 27 * p521_b ^ 2) : ℕ) : ZMod p521_p) := by
    have ha : (p521_a : ZMod p521_p) = (-3 : ZMod p521_p) := by
      have h1 : (p521_a + 3) % p521_p = 0 := by decide
      have h2 : ((p521_a + 3 : ℕ) : ZMod p521_p) = 0 :=
        (ZMod.natCast_eq_zero_iff (p521_a + 3) p521_p).mpr (Nat.dvd_of_mod_eq_zero h1)
      rw [Nat.cast_add, Nat.cast_ofNat] at h2
      linear_combination h2
    simp only [p521_curve, shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, Nat.cast_mul, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, ha]
    ring
  rw [hΔ]
  apply neg_ne_zero.mpr
  intro h0
  have hmod : (16 * (4 * p521_a ^ 3 + 27 * p521_b ^ 2)) % p521_p ≠ 0 := by decide
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p521_p).mp h0))

theorem p521_G_equation :
    p521_affCurve.Equation (p521_Gx : ZMod p521_p) (p521_Gy : ZMod p521_p) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change (p521_Gy : ZMod p521_p) ^ 2 + 0 * _ * _ + 0 * _ =
    (p521_Gx : ZMod p521_p) ^ 3 + 0 * _ ^ 2 + (-3 : ZMod p521_p) * _ + (p521_b : ZMod p521_p)
  have hmod : (p521_Gy ^ 2 + 3 * p521_Gx) % p521_p = (p521_Gx ^ 3 + p521_b) % p521_p := by decide
  have hcast : ((p521_Gy ^ 2 + 3 * p521_Gx : ℕ) : ZMod p521_p) =
      ((p521_Gx ^ 3 + p521_b : ℕ) : ZMod p521_p) := by
    rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (p521_Gx ^ 3 + p521_b), hmod]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hcast
  linear_combination hcast

theorem p521_G_nonsingular :
    p521_affCurve.Nonsingular (p521_Gx : ZMod p521_p) (p521_Gy : ZMod p521_p) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp
    p521_G_equation

/-- The exact `NIST P-521` base point `G` as a Mathlib nonsingular affine point. -/
def p521_G : p521_affCurve.Point :=
  .some (p521_Gx : ZMod p521_p) (p521_Gy : ZMod p521_p) p521_G_nonsingular

theorem p521_G_ne_zero : p521_G ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero p521_G_nonsingular

/-! ## 5. Boolean cubes, sign-rank, `UPP` communication, depth-2 threshold circuits, and Taproot predicates -/

/-- The `n`-dimensional Boolean cube `{false, true}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Little-endian decoding of a `w`-bit vector to a natural number. -/
def decodeNat {w : ℕ} (bits : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, if bits i then 2 ^ i.val else 0

/-- Embedding `Cube w → ZMod n` via little-endian `decodeNat`. -/
def cubeToZMod (n w : ℕ) (x : Cube w) : ZMod n := (decodeNat x : ZMod n)

/-- Map `false ↦ 1`, `true ↦ -1` in `ℤ`. -/
def boolSign (b : Bool) : ℤ :=
  if b then -1 else 1

/-- The real `±1` sign matrix associated with a Boolean function `f : X → Y → Bool`. -/
def boolSignMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => (boolSign (f x y) : ℝ)

/-- Elementary spectral operator-norm upper bound `‖M‖_{2 → 2} ≤ B` with `0 ≤ B`. -/
def HasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : Y → ℝ, ∑ x : X, (∑ y : Y, M x y * v y) ^ 2 ≤ B ^ 2 * ∑ y : Y, v y ^ 2

/-- A `d`-dimensional real sign-realizing arrangement for `M`. -/
def SignRealizes {X Y : Type*} (d : ℕ) (M : Matrix X Y ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) : Prop :=
  ∀ x y, 0 < M x y * (∑ i : Fin d, u x i * v y i)

/-- The sign-rank of a real matrix `M`: minimal dimension `d` admitting a `SignRealizes` embedding. -/
noncomputable def signRank {X Y : Type*} (M : Matrix X Y ℝ) : ℕ :=
  sInf {d : ℕ | ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ), SignRealizes d M u v}

/-- Private-coin unbounded-error communication protocol (`UPP`) between Alice (`X`) and Bob (`Y`).
At each internal node, Alice or Bob sends one bit drawn from an input-dependent Bernoulli
distribution; each leaf outputs `true` with probability `r ∈ [0, 1]`. -/
inductive UPPProtocol (X Y : Type*) where
  | leaf (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) : UPPProtocol X Y
  | alice (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
      (L R : UPPProtocol X Y) : UPPProtocol X Y
  | bob (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y ∧ q y ≤ 1)
      (L R : UPPProtocol X Y) : UPPProtocol X Y

namespace UPPProtocol

/-- Probability that the protocol outputs `true` on input pair `(x, y)`. -/
def acceptProb {X Y : Type*} : UPPProtocol X Y → X → Y → ℝ
  | .leaf r _, _, _ => r
  | .alice p _ L R, x, y => p x * L.acceptProb x y + (1 - p x) * R.acceptProb x y
  | .bob q _ L R, x, y => q y * L.acceptProb x y + (1 - q y) * R.acceptProb x y

/-- Probability that the protocol agrees with `f x y`. -/
def successProb {X Y : Type*} (P : UPPProtocol X Y) (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  if f x y then P.acceptProb x y else 1 - P.acceptProb x y

/-- Unbounded-error computation (`UPP`): strictly better than `1 / 2` on every input pair `(x, y)`
with no uniform advantage gap required. -/
def Computes {X Y : Type*} (P : UPPProtocol X Y) (f : X → Y → Bool) : Prop :=
  ∀ x y, (1 / 2 : ℝ) < P.successProb f x y

/-- Communication depth (worst-case number of transmitted bits). -/
def depth {X Y : Type*} : UPPProtocol X Y → ℕ
  | .leaf _ _ => 0
  | .alice _ _ L R | .bob _ _ L R => max L.depth R.depth + 1

/-- Number of leaves in the protocol tree. -/
def leafCount {X Y : Type*} : UPPProtocol X Y → ℕ
  | .leaf _ _ => 1
  | .alice _ _ L R | .bob _ _ L R => L.leafCount + R.leafCount

end UPPProtocol

/-- Evaluate an arbitrary-weight Boolean Linear Threshold Function (`LTF`) on `Fin n → Bool`. -/
def evalLTF {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (x : Fin n → Bool) : Bool :=
  decide (θ ≤ ∑ i : Fin n, if x i then w i else 0)

/-- An arbitrary unbounded-weight separable linear threshold gate on `X × Y`:
outputs `true` iff `θ ≤ a x + b y` for arbitrary real functions `a : X → ℝ`, `b : Y → ℝ`. -/
structure SeparableLTF (X Y : Type*) where
  a : X → ℝ
  b : Y → ℝ
  θ : ℝ

namespace SeparableLTF

noncomputable def eval {X Y : Type*} (g : SeparableLTF X Y) (x : X) (y : Y) : Bool :=
  letI := Classical.propDecidable
  decide (g.θ ≤ g.a x + g.b y)

end SeparableLTF

/-- A depth-2 `THR_W ∘ RealLTF` circuit: an integer-weighted threshold of `s` arbitrary
unbounded-weight separable `LTF` gates. -/
structure ThrOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  weights : Fin s → ℤ
  threshold : ℤ

namespace ThrOfLTF

noncomputable def eval {s : ℕ} {X Y : Type*} (C : ThrOfLTF s X Y) (x : X) (y : Y) : Bool :=
  decide (C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0)

def weightSum {s : ℕ} {X Y : Type*} (C : ThrOfLTF s X Y) : ℕ :=
  ∑ i : Fin s, (C.weights i).natAbs

end ThrOfLTF

/-- A depth-2 `MAJ_s ∘ RealLTF` circuit: unit-weight threshold (`weightSum = s`) of `s` arbitrary
unbounded-weight separable `LTF` gates. -/
structure MajOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  threshold : ℤ

namespace MajOfLTF

noncomputable def eval {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) (x : X) (y : Y) : Bool :=
  decide (C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then (1 : ℤ) else 0)

end MajOfLTF

/-- Weighted real linear sum on `Cube n`. -/
def linSum {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, if x i then w i else 0

/-- Arbitrary real-weight Linear Threshold Function (`LTF`) on `Cube n`. -/
structure RealLTF (n : ℕ) where
  w : Fin n → ℝ
  θ : ℝ

/-- Evaluate a `RealLTF n` on `Cube n`. -/
noncomputable def RealLTF.eval {n : ℕ} (g : RealLTF n) (x : Cube n) : Bool :=
  open Classical in decide (g.θ ≤ linSum g.w x)

/-- Completely unrestricted bipartite depth-2 `THR_s ∘ THR` (`RealThrOfLTF`): arbitrary unbounded
real weights on both the `s` bottom `SeparableLTF` gates and the top `RealLTF s` gate. -/
structure RealThrOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  top : RealLTF s

noncomputable def RealThrOfLTF.eval {s : ℕ} {X Y : Type*} (C : RealThrOfLTF s X Y) (x : X) (y : Y) : Bool :=
  C.top.eval (fun j => (C.gates j).eval x y)

/-- Anti-aliased sine parity mask `s_q(t) = -sin(2π ((q - 1)/2) t / q)` on `ZMod q`. -/
noncomputable def sineMask (q : ℕ) (t : ZMod q) : ℝ :=
  -Real.sin (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ))

/-- Concrete Bitcoin Taproot / BIP-32 / MuSig2 additive key-tweak BIP-340 `y_parity((a + b) • G)`
on `ZMod secp256k1_n × ZMod secp256k1_n` (with `y_parity(0) = false`). -/
def secpTaprootYParity (a b : ZMod secp256k1_n) : Bool :=
  decide ((affPointY ((a + b).val • secp256k1_G)).val % 2 = 1)

/-- Concrete Bitcoin Taproot / BIP-32 additive key-tweak abscissa parity `LSB(x((a + b) • G))`
on `ZMod secp256k1_n × ZMod secp256k1_n` (with `LSB(0) = false`). -/
def secpTaprootXLsb (a b : ZMod secp256k1_n) : Bool :=
  decide ((affPointX ((a + b).val • secp256k1_G)).val % 2 = 1)

/-- Concrete 255-bit share Taproot / BIP-32 key-tweak BIP-340 `y_parity((a + b) • G)`
on `Cube 255 × Cube 255` (510 Boolean input bits). -/
def secpTaprootYParityBits (u v : Cube 255) : Bool :=
  secpTaprootYParity (cubeToZMod secp256k1_n 255 u) (cubeToZMod secp256k1_n 255 v)

/-- Concrete 255-bit share Taproot / BIP-32 key-tweak `LSB(x((a + b) • G))`
on `Cube 255 × Cube 255` (510 Boolean input bits). -/
def secpTaprootXLsbBits (u v : Cube 255) : Bool :=
  secpTaprootXLsb (cubeToZMod secp256k1_n 255 u) (cubeToZMod secp256k1_n 255 v)

/-- Concrete literal `NIST P-521` additive key-tweak `y_parity((a + b) • p521_G)`
on `ZMod p521_n × ZMod p521_n` (with `y_parity(0) = false`). -/
def p521TaprootYParity (a b : ZMod p521_n) : Bool :=
  decide ((affPointY ((a + b).val • p521_G)).val % 2 = 1)

/-- Concrete literal `NIST P-521` additive key-tweak abscissa parity `LSB(x((a + b) • p521_G))`
on `ZMod p521_n × ZMod p521_n` (with `LSB(0) = false`). -/
def p521TaprootXLsb (a b : ZMod p521_n) : Bool :=
  decide ((affPointX ((a + b).val • p521_G)).val % 2 = 1)

/-- Concrete 520-bit share `NIST P-521` additive key-tweak `y_parity((a + b) • p521_G)`
on `Cube 520 × Cube 520` (1040 Boolean input bits). -/
def p521TaprootYParityBits (u v : Cube 520) : Bool :=
  p521TaprootYParity (cubeToZMod p521_n 520 u) (cubeToZMod p521_n 520 v)

/-- Concrete 520-bit share `NIST P-521` additive key-tweak `LSB(x((a + b) • p521_G))`
on `Cube 520 × Cube 520` (1040 Boolean input bits). -/
def p521TaprootXLsbBits (u v : Cube 520) : Bool :=
  p521TaprootXLsb (cubeToZMod p521_n 520 u) (cubeToZMod p521_n 520 v)


/-! ## 6. Track 27 Statement Definitions: Projective/Jacobian Validation, Shared BIP-340 ECDLP,
    and Public-Key BIP-32 / MuSig2 / FROST Predicates -/

/-- Unnormalized discrete Fourier transform on `ZMod p`:
`zmodFourier g ξ := ∑ x : ZMod p, g x * stdAddChar (ξ * x)`. -/
noncomputable def zmodFourier {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (ξ : ZMod p) : ℂ :=
  ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ)

/-- Binary decoding `decodeNat : Cube w → ℕ` is strictly below `2 ^ w`. -/
lemma decodeNat_lt_two_pow {w : ℕ} (x : Cube w) : decodeNat x < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
    unfold decodeNat
    rw [Fin.sum_univ_castSucc]
    have hlt : (∑ i : Fin w, if x (Fin.castSucc i) then 2 ^ (Fin.castSucc i).val else 0) < 2 ^ w :=
      ih (fun i => x (Fin.castSucc i))
    have hlast : (if x (Fin.last w) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by
      simp only [Fin.val_last]; split_ifs <;> omega
    rw [pow_succ']
    omega

/-- Multiplicative projective quotient matrix `M_proj(X, Z) = f(X * Z⁻¹)` on `(ZMod p)ˣ`. -/
def mulDivMatrix {p : ℕ} (f : (ZMod p)ˣ → ℝ) : Matrix (ZMod p)ˣ (ZMod p)ˣ ℝ :=
  Matrix.of fun X Z => f (X * Z⁻¹)

/-- Multiplicative Jacobian quotient matrix `M_jac(X, Z) = f(X * (Z ^ 2)⁻¹)` on `(ZMod p)ˣ`. -/
def mulDivSqMatrix {p : ℕ} (f : (ZMod p)ˣ → ℝ) : Matrix (ZMod p)ˣ (ZMod p)ˣ ℝ :=
  Matrix.of fun X Z => f (X * (Z ^ 2)⁻¹)

/-- Classical Boolean predicate testing whether an element of a ring is a square
(using `Classical.propDecidable` so Lean never reduces `Finset.univ` over 256-bit fields). -/
noncomputable def isSquareBool {R : Type*} [Mul R] (a : R) : Bool :=
  @decide (IsSquare a) (Classical.propDecidable _)

/-- `libsecp256k1` projective coordinate curve-membership predicate:
`(X, Z) ↦ isValidSecpX(X / Z)` on `(ZMod secp256k1_p)ˣ × (ZMod secp256k1_p)ˣ`. -/
noncomputable def secpProjectiveValid (X Z : (ZMod secp256k1_p)ˣ) : Bool :=
  isSquareBool ((((X * Z⁻¹ : (ZMod secp256k1_p)ˣ) : ZMod secp256k1_p)) ^ 3 + 7)

/-- `libsecp256k1` Jacobian coordinate curve-membership predicate:
`(X, Z) ↦ isValidSecpX(X / Z²)` on `(ZMod secp256k1_p)ˣ × (ZMod secp256k1_p)ˣ`. -/
noncomputable def secpJacobianValid (X Z : (ZMod secp256k1_p)ˣ) : Bool :=
  isSquareBool ((((X * (Z ^ 2)⁻¹ : (ZMod secp256k1_p)ˣ) : ZMod secp256k1_p)) ^ 3 + 7)

/-- Injective encoding of `b`-bit Boolean strings `Cube b` into nonzero field elements
`(ZMod p)ˣ` via `u ↦ decodeNat u + 1` whenever `2 ^ b < p`. -/
def cubeToZModUnit {p b : ℕ} [Fact p.Prime] (hbp : 2 ^ b < p) (u : Cube b) : (ZMod p)ˣ :=
  Units.mk0 ((decodeNat u + 1 : ℕ) : ZMod p) (by
    intro h0
    have hdvd : p ∣ decodeNat u + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hlt : decodeNat u < 2 ^ b := decodeNat_lt_two_pow u
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    omega)

/-- Kernel-verified bound `2 ^ 255 < secp256k1_p`. -/
lemma secp256k1_two_pow_255_lt_p : 2 ^ 255 < secp256k1_p := by
  norm_num [secp256k1_p]

/-- 510-bit Boolean restriction (`Cube 255 × Cube 255`) of projective `libsecp256k1` point validation. -/
noncomputable def secpProjectiveValidBits (u v : Cube 255) : Bool :=
  secpProjectiveValid (cubeToZModUnit secp256k1_two_pow_255_lt_p u)
    (cubeToZModUnit secp256k1_two_pow_255_lt_p v)

/-- 510-bit Boolean restriction (`Cube 255 × Cube 255`) of Jacobian `libsecp256k1` point validation. -/
noncomputable def secpJacobianValidBits (u v : Cube 255) : Bool :=
  secpJacobianValid (cubeToZModUnit secp256k1_two_pow_255_lt_p u)
    (cubeToZModUnit secp256k1_two_pow_255_lt_p v)

/-- Exact total-completion specification for 2-party additively shared BIP-340 public-key ECDLP
on `ZMod p × ZMod p`: whenever `u + v = x(k • G)` for a canonical even-`y` BIP-340 curve point
`k • G` (`k ≠ 0`), `F u v` must return `tgt k` (`lsb(k)` or upper-half `2k > n`). On non-curve
pairs where `u + v` is not a valid curve abscissa, `F u v` is completely arbitrary. -/
def ComputesSharedBIP340Bit {p n : ℕ} [Fact p.Prime]
    (a b : ZMod p) (G : (shortWeierstrass a b).toAffine.Point)
    (F : ZMod p → ZMod p → Bool) (tgt : ZMod n → Bool) : Prop :=
  ∀ (u v : ZMod p) (k : ZMod n), k ≠ 0 →
    affPointX (k.val • G) = u + v →
    (affPointY (k.val • G)).val % 2 = 0 →
    F u v = tgt k

/-- Exact `2w`-bit Boolean total-completion specification on `Cube w × Cube w` (`2 ^ w ≤ p`) for
2-party additively shared BIP-340 public-key ECDLP (`x(k • G) = u + v mod p`). -/
def ComputesSharedBIP340BitBits {p n : ℕ} [Fact p.Prime]
    (a b : ZMod p) (G : (shortWeierstrass a b).toAffine.Point)
    (w : ℕ) (F : Cube w → Cube w → Bool) (tgt : ZMod n → Bool) : Prop :=
  ∀ (u v : Cube w) (k : ZMod n), k ≠ 0 →
    affPointX (k.val • G) = cubeToZMod p w u + cubeToZMod p w v →
    (affPointY (k.val • G)).val % 2 = 0 →
    F u v = tgt k

/-- Public-key BIP-32 `xpub` derivation BIP-340 `y_parity(P₀ + t • G)` on Bitcoin `secp256k1`. -/
def secpBip32XpubYParity (P₀ : secp256k1_affCurve.Point) (t : ZMod secp256k1_n) : Bool :=
  decide ((affPointY (P₀ + t.val • secp256k1_G)).val % 2 = 1)

/-- Public-key BIP-32 `xpub` derivation `LSB(x(P₀ + t • G))` on Bitcoin `secp256k1`. -/
def secpBip32XpubXLsb (P₀ : secp256k1_affCurve.Point) (t : ZMod secp256k1_n) : Bool :=
  decide ((affPointX (P₀ + t.val • secp256k1_G)).val % 2 = 1)

/-- Fixed-coefficient MuSig2 / FROST / Schnorr-adaptor public-key aggregation
`(P₁, P₂) ↦ y_parity(c₁ • P₁ + c₂ • P₂ + Q₀)` on Bitcoin `secp256k1`. -/
def secpMuSig2YParity (c₁ c₂ : ZMod secp256k1_n) (Q₀ : secp256k1_affCurve.Point)
    (P₁ P₂ : secp256k1_affCurve.Point) : Bool :=
  decide ((affPointY (c₁.val • P₁ + c₂.val • P₂ + Q₀)).val % 2 = 1)

/-- Fixed-coefficient MuSig2 / FROST / Schnorr-adaptor public-key aggregation
`(P₁, P₂) ↦ LSB(x(c₁ • P₁ + c₂ • P₂ + Q₀))` on Bitcoin `secp256k1`. -/
def secpMuSig2XLsb (c₁ c₂ : ZMod secp256k1_n) (Q₀ : secp256k1_affCurve.Point)
    (P₁ P₂ : secp256k1_affCurve.Point) : Bool :=
  decide ((affPointX (c₁.val • P₁ + c₂.val • P₂ + Q₀)).val % 2 = 1)

/-- Public-key BIP-32 `xpub` derivation `y_parity(P₀ + t • p521_G)` on literal `NIST P-521`. -/
def p521Bip32XpubYParity (P₀ : p521_affCurve.Point) (t : ZMod p521_n) : Bool :=
  decide ((affPointY (P₀ + t.val • p521_G)).val % 2 = 1)

/-- Public-key BIP-32 `xpub` derivation `LSB(x(P₀ + t • p521_G))` on literal `NIST P-521`. -/
def p521Bip32XpubXLsb (P₀ : p521_affCurve.Point) (t : ZMod p521_n) : Bool :=
  decide ((affPointX (P₀ + t.val • p521_G)).val % 2 = 1)

/-- Fixed-coefficient MuSig2 / FROST / Schnorr-adaptor `y_parity` on literal `NIST P-521`. -/
def p521MuSig2YParity (c₁ c₂ : ZMod p521_n) (Q₀ P₁ P₂ : p521_affCurve.Point) : Bool :=
  decide ((affPointY (c₁.val • P₁ + c₂.val • P₂ + Q₀)).val % 2 = 1)

/-- Fixed-coefficient MuSig2 / FROST / Schnorr-adaptor `LSB(x)` on literal `NIST P-521`. -/
def p521MuSig2XLsb (c₁ c₂ : ZMod p521_n) (Q₀ P₁ P₂ : p521_affCurve.Point) : Bool :=
  decide ((affPointX (c₁.val • P₁ + c₂.val • P₂ + Q₀)).val % 2 = 1)

/-- Explicit 255-bit public-key subset of `secp256k1_affCurve.Point`. -/
def SecpPubKey255 : Type :=
  {P : secp256k1_affCurve.Point //
    ∃ u : Cube 255, P = (cubeToZMod secp256k1_n 255 u).val • secp256k1_G}

/-- Explicit 520-bit public-key subset of `p521_affCurve.Point`. -/
def P521PubKey520 : Type :=
  {P : p521_affCurve.Point //
    ∃ u : Cube 520, P = (cubeToZMod p521_n 520 u).val • p521_G}

/-! ## 7. Track 32 Statement Definitions: `r`-Pole Lang-Twisted Sums & Multi-Child BIP-32 Predicates -/

/-- Exact pole order at index `j`: `3` if `η j ≠ 0`, `2` if `η j = 0`. -/
def poleOrd {p t : ℕ} (η : Fin t → ZMod p) (j : Fin t) : ℕ :=
  if η j ≠ 0 then 3 else 2

/-- Upper degree bound `D₀ = ∑ j, (poleOrd η j + 1) = 4 m_y + 3 m_x` for the `r`-pole `L`-polynomial. -/
def rPoleDeg {p t : ℕ} (η : Fin t → ZMod p) : ℕ :=
  ∑ j : Fin t, (poleOrd η j + 1)

/-- Multi-pole additive evaluation over any extension field `K` of `ZMod p`:
`P ↦ ∑_j (ξ_j x(P + S_j) + η_j y(P + S_j))`. -/
noncomputable def multiPoleEvalK {p t : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (ξ η : Fin t → ZMod p)
    (P : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) : K :=
  ∑ j : Fin t,
    (algebraMap (ZMod p) K (ξ j) *
        affPointX (P + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)) +
      algebraMap (ZMod p) K (η j) *
        affPointY (P + shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)))

/-- Multi-pole Lang-twisted exponential sum over a finite extension `K / 𝔽_p` (`|K| = p^m`),
summing over all `P ∈ E(K)` avoiding the `t` poles `{-S_j}`. -/
noncomputable def multiPoleLangCharSum {p t : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] (m : ℕ)
    (a b : ZMod p) (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin t → (shortWeierstrass a b).toAffine.Point) (ξ η : Fin t → ZMod p) : ℂ :=
  let WK := (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine
  let SK : Fin t → WK.Point := fun j => shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (S j)
  open Classical in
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
    open Classical in
    multiPoleLangCharSum (GaloisField p m) m a b χ S ξ η
  else 0

/-- Exact `r`-ary Boolean XOR parity `⊕_{j : Fin r} bits j`. -/
def finXor : ∀ {r : ℕ}, (Fin r → Bool) → Bool
  | 0, _ => false
  | _ + 1, bits => xor (bits 0) (finXor (fun i => bits i.succ))

/-- Multi-child `r`-shift XOR parity of coordinate `f` at scalar `k`: `⊕_{j : Fin r} LSB(f(k + s_j))`. -/
def bip32XorParity {p n r : ℕ} (s : Fin r → ZMod n) (f : ZMod n → ZMod p) (k : ZMod n) : Bool :=
  finXor fun j : Fin r => decide ((f (k + s j)).val % 2 = 1)

/-- Hankel/additive-share `r`-child BIP-32 XOR-parity predicate `(a, c) ↦ ⊕_j LSB(f(a + c + s_j))`. -/
def bip32XorMatrix {p n r : ℕ} (s : Fin r → ZMod n) (f : ZMod n → ZMod p) (a c : ZMod n) : Bool :=
  bip32XorParity s f (a + c)

/-- Bit-cube restriction of `bip32XorMatrix` to `Cube b × Cube b`. -/
def bip32XorMatrixBits {p n r b : ℕ} (s : Fin r → ZMod n) (f : ZMod n → ZMod p) (u v : Cube b) : Bool :=
  bip32XorMatrix s f (cubeToZMod n b u) (cubeToZMod n b v)

/-- Literal `y`-coordinate projection `k ↦ y(k • secp256k1_G)` (`0` at `k = 0`). -/
def secpYCoord (k : ZMod secp256k1_n) : ZMod secp256k1_p := affPointY (k.val • secp256k1_G)

/-- Literal `x`-coordinate projection `k ↦ x(k • secp256k1_G)` (`0` at `k = 0`). -/
def secpXCoord (k : ZMod secp256k1_n) : ZMod secp256k1_p := affPointX (k.val • secp256k1_G)

/-- Literal `y`-coordinate projection `k ↦ y(k • p521_G)` (`0` at `k = 0`). -/
def p521YCoord (k : ZMod p521_n) : ZMod p521_p := affPointY (k.val • p521_G)

/-- Literal `x`-coordinate projection `k ↦ x(k • p521_G)` (`0` at `k = 0`). -/
def p521XCoord (k : ZMod p521_n) : ZMod p521_p := affPointX (k.val • p521_G)

/-- Multi-child `r`-shift `y_parity` XOR matrix on literal `secp256k1` (`ZMod secp256k1_n`). -/
def secpMultiChildYParity {r : ℕ} (s : Fin r → ZMod secp256k1_n) :
    ZMod secp256k1_n → ZMod secp256k1_n → Bool := bip32XorMatrix s secpYCoord

/-- Multi-child `r`-shift `LSB(x)` XOR matrix on literal `secp256k1` (`ZMod secp256k1_n`). -/
def secpMultiChildXLsb {r : ℕ} (s : Fin r → ZMod secp256k1_n) :
    ZMod secp256k1_n → ZMod secp256k1_n → Bool := bip32XorMatrix s secpXCoord

/-- Multi-child `r`-shift `y_parity` XOR matrix on literal `secp256k1` (`Cube 255`). -/
def secpMultiChildYParityBits {r : ℕ} (s : Fin r → ZMod secp256k1_n) :
    Cube 255 → Cube 255 → Bool := bip32XorMatrixBits s secpYCoord

/-- Multi-child `r`-shift `LSB(x)` XOR matrix on literal `secp256k1` (`Cube 255`). -/
def secpMultiChildXLsbBits {r : ℕ} (s : Fin r → ZMod secp256k1_n) :
    Cube 255 → Cube 255 → Bool := bip32XorMatrixBits s secpXCoord

/-- Multi-child `r`-shift `y_parity` XOR matrix on literal `NIST P-521` (`ZMod p521_n`). -/
def p521MultiChildYParity {r : ℕ} (s : Fin r → ZMod p521_n) :
    ZMod p521_n → ZMod p521_n → Bool := bip32XorMatrix s p521YCoord

/-- Multi-child `r`-shift `LSB(x)` XOR matrix on literal `NIST P-521` (`ZMod p521_n`). -/
def p521MultiChildXLsb {r : ℕ} (s : Fin r → ZMod p521_n) :
    ZMod p521_n → ZMod p521_n → Bool := bip32XorMatrix s p521XCoord

/-- Multi-child `r`-shift `y_parity` XOR matrix on literal `NIST P-521` (`Cube 520`). -/
def p521MultiChildYParityBits {r : ℕ} (s : Fin r → ZMod p521_n) :
    Cube 520 → Cube 520 → Bool := bip32XorMatrixBits s p521YCoord

/-- Multi-child `r`-shift `LSB(x)` XOR matrix on literal `NIST P-521` (`Cube 520`). -/
def p521MultiChildXLsbBits {r : ℕ} (s : Fin r → ZMod p521_n) :
    Cube 520 → Cube 520 → Bool := bip32XorMatrixBits s p521XCoord

/-- Public-key `xpub` multi-child `y_parity` XOR on literal `secp256k1`. -/
def secpMultiChildXpubYParity {r : ℕ} (s : Fin r → ZMod secp256k1_n)
    (P₀ : secp256k1_affCurve.Point) (t : ZMod secp256k1_n) : Bool :=
  finXor fun j : Fin r => decide ((affPointY (P₀ + (t + s j).val • secp256k1_G)).val % 2 = 1)

/-- Public-key `xpub` multi-child `LSB(x)` XOR on literal `secp256k1`. -/
def secpMultiChildXpubXLsb {r : ℕ} (s : Fin r → ZMod secp256k1_n)
    (P₀ : secp256k1_affCurve.Point) (t : ZMod secp256k1_n) : Bool :=
  finXor fun j : Fin r => decide ((affPointX (P₀ + (t + s j).val • secp256k1_G)).val % 2 = 1)

/-- Public-key `xpub` multi-child `y_parity` XOR on literal `NIST P-521`. -/
def p521MultiChildXpubYParity {r : ℕ} (s : Fin r → ZMod p521_n)
    (P₀ : p521_affCurve.Point) (t : ZMod p521_n) : Bool :=
  finXor fun j : Fin r => decide ((affPointY (P₀ + (t + s j).val • p521_G)).val % 2 = 1)

/-- Public-key `xpub` multi-child `LSB(x)` XOR on literal `NIST P-521`. -/
def p521MultiChildXpubXLsb {r : ℕ} (s : Fin r → ZMod p521_n)
    (P₀ : p521_affCurve.Point) (t : ZMod p521_n) : Bool :=
  finXor fun j : Fin r => decide ((affPointX (P₀ + (t + s j).val • p521_G)).val % 2 = 1)

/-- Public-key MuSig2 / FROST multi-nonce `r`-child `y_parity` XOR on literal `secp256k1`. -/
def secpMultiChildMuSig2YParity {r : ℕ} (c₁ c₂ : ZMod secp256k1_n)
    (Q : Fin r → secp256k1_affCurve.Point) (P₁ P₂ : secp256k1_affCurve.Point) : Bool :=
  finXor fun j : Fin r => decide ((affPointY (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)

/-- Public-key MuSig2 / FROST multi-nonce `r`-child `LSB(x)` XOR on literal `secp256k1`. -/
def secpMultiChildMuSig2XLsb {r : ℕ} (c₁ c₂ : ZMod secp256k1_n)
    (Q : Fin r → secp256k1_affCurve.Point) (P₁ P₂ : secp256k1_affCurve.Point) : Bool :=
  finXor fun j : Fin r => decide ((affPointX (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)

/-- Public-key MuSig2 / FROST multi-nonce `r`-child `y_parity` XOR on literal `NIST P-521`. -/
def p521MultiChildMuSig2YParity {r : ℕ} (c₁ c₂ : ZMod p521_n)
    (Q : Fin r → p521_affCurve.Point) (P₁ P₂ : p521_affCurve.Point) : Bool :=
  finXor fun j : Fin r => decide ((affPointY (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)

/-- Public-key MuSig2 / FROST multi-nonce `r`-child `LSB(x)` XOR on literal `NIST P-521`. -/
def p521MultiChildMuSig2XLsb {r : ℕ} (c₁ c₂ : ZMod p521_n)
    (Q : Fin r → p521_affCurve.Point) (P₁ P₂ : p521_affCurve.Point) : Bool :=
  finXor fun j : Fin r => decide ((affPointX (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)

/-- Uniform `r`-pole exponential-sum bound interface for a coordinate map `f : ZMod n → ZMod p`,
discharged unconditionally by Front A (`cofactor_one_rPole_E1_sharp_weil`). -/
def HasRPoleCoordBound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (f : ZMod n → ZMod p) (C_pole : ℝ) : Prop :=
  ∀ {t : ℕ}, 0 < t → ∀ (s : Fin t → ZMod n), Function.Injective s →
    ∀ (α : ZMod n) (m : Fin t → ZMod p), (∀ j : Fin t, m j ≠ 0) →
      ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin t, k + s j ≠ 0),
          (ZMod.stdAddChar (∑ j : Fin t, m j * f (k + s j)) : ℂ) *
          (ZMod.stdAddChar (α * k) : ℂ)‖ ≤
        C_pole * (t : ℝ) * Real.sqrt (p : ℝ)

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


/-! ## 8. Headline Theorems (31 Flagship Results: Track 27 + Track 32) -/

open scoped Classical

/-- Universal genus-0 3-Jacobi-sum bound `≤ 3√p` for all `p - 1` multiplicative characters on `y² = x³ + b` (`p ≡ 1 (mod 3)`). -/
theorem norm_mulChar_cubic_quadChar_sum_le
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hdvd3 : 3 ∣ p - 1)
    {b : ZMod p} (hb : b ≠ 0) (χ : MulChar (ZMod p) ℂ) :
    ‖∑ x : ZMod p, χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) := by
  sorry

/-- Polymorphic projective (`≤ 3√p`) and Jacobian (`≤ 3√2 √p`) spectral operator-norm bounds for `x ↦ -χ₂(x³ + b)`. -/
theorem cubic_quadChar_proj_and_jac_hasOpNormLe {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hdvd3 : 3 ∣ p - 1) {b : ZMod p} (hb : b ≠ 0) :
    let f : (ZMod p)ˣ → ℝ :=
      fun x => -(quadraticChar (ZMod p) (((x : ZMod p)) ^ 3 + b) : ℝ)
    HasOpNormLe (mulDivMatrix f) (3 * Real.sqrt (p : ℝ)) ∧
    HasOpNormLe (mulDivSqMatrix f) (3 * Real.sqrt 2 * Real.sqrt (p : ℝ)) := by
  sorry

/-- Kernel-verified cubic non-residuacity of `7` mod `secp256k1_p` (`∀ x, x³ + 7 ≠ 0`), `3 ∣ p - 1`, and primitive cube root of unity `secp256k1_beta`. -/
theorem secp256k1_seven_not_cube :
    (∀ x : ZMod secp256k1_p, x ^ 3 + 7 ≠ 0) ∧
    (3 ∣ secp256k1_p - 1) ∧
    ((secp256k1_beta : ZMod secp256k1_p) ^ 3 = 1 ∧ (secp256k1_beta : ZMod secp256k1_p) ≠ 1) := by
  sorry

/-- Literal `secp256k1` vanishing implication (`χ(β) ≠ 1 ⟹ sum = 0`) and uniform `≤ 3√p` genus-0 Jacobi bound. -/
theorem secp256k1_mulChar_jacobi_vanishing_and_bound :
    (∀ χ : MulChar (ZMod secp256k1_p) ℂ,
      χ (secp256k1_beta : ZMod secp256k1_p) ≠ 1 →
      (∑ x : ZMod secp256k1_p, χ x * (quadraticChar (ZMod secp256k1_p) (x ^ 3 + 7) : ℂ)) = 0) ∧
    (∀ χ : MulChar (ZMod secp256k1_p) ℂ,
      ‖∑ x : ZMod secp256k1_p, χ x * (quadraticChar (ZMod secp256k1_p) (x ^ 3 + 7) : ℂ)‖ ≤
        3 * Real.sqrt (secp256k1_p : ℝ)) := by
  sorry

/-- Unconditional literal `secp256k1` projective `(X : Z)` validity floors (`≤ 3√p`, `2^126`/`127`, `2^125`/`126`, `2^118`, `57 ≤ THR_s ∘ THR`). -/
theorem secp256k1_projective_valid_floors :
    (HasOpNormLe (boolSignMatrix secpProjectiveValid) (3 * Real.sqrt (secp256k1_p : ℝ))) ∧
    (2 ^ 126 < signRank (boolSignMatrix secpProjectiveValid)) ∧
    (∀ P : UPPProtocol (ZMod secp256k1_p)ˣ (ZMod secp256k1_p)ˣ,
      P.Computes secpProjectiveValid → 127 ≤ P.depth) ∧
    (2 ^ 125 < signRank (boolSignMatrix secpProjectiveValidBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpProjectiveValidBits → 126 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpProjectiveValidBits u v) → 2 ^ 118 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpProjectiveValidBits u v) → 2 ^ 118 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpProjectiveValidBits u v) →
      2 ^ 118 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpProjectiveValidBits u v) → 57 ≤ s) := by
  sorry

/-- Unconditional literal `secp256k1` Jacobian `(X : Z)` validity floors (`≤ 3√2 √p`, `2^125`/`126`, `2^124`/`125`, `2^118`, `57 ≤ THR_s ∘ THR`). -/
theorem secp256k1_jacobian_valid_floors :
    (HasOpNormLe (boolSignMatrix secpJacobianValid) (3 * Real.sqrt 2 * Real.sqrt (secp256k1_p : ℝ))) ∧
    (2 ^ 125 < signRank (boolSignMatrix secpJacobianValid)) ∧
    (∀ P : UPPProtocol (ZMod secp256k1_p)ˣ (ZMod secp256k1_p)ˣ,
      P.Computes secpJacobianValid → 126 ≤ P.depth) ∧
    (2 ^ 124 < signRank (boolSignMatrix secpJacobianValidBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpJacobianValidBits → 125 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpJacobianValidBits u v) → 2 ^ 118 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpJacobianValidBits u v) → 2 ^ 118 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpJacobianValidBits u v) →
      2 ^ 118 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpJacobianValidBits u v) → 57 ≤ s) := by
  sorry

/-- Unconditional literal `secp256k1` 2-party additively shared BIP-340 ECDLP `lsb(k)` floors across every total Boolean completion (`2^123`/`124`, `2^122`/`123`, `3·2^115`, `57 ≤ THR_s ∘ THR`). -/
theorem secp256k1_shared_bip340_lsb_floors :
    (∀ F : ZMod secp256k1_p → ZMod secp256k1_p → Bool,
      ComputesSharedBIP340Bit (0 : ZMod secp256k1_p) 7 secp256k1_G F
        (fun k : ZMod secp256k1_n => decide (k.val % 2 = 1)) →
      (2 ^ 123 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod secp256k1_p) (ZMod secp256k1_p), P.Computes F → 124 ≤ P.depth)) ∧
    (∀ F : Cube 255 → Cube 255 → Bool,
      ComputesSharedBIP340BitBits (0 : ZMod secp256k1_p) 7 secp256k1_G 255 F
        (fun k : ZMod secp256k1_n => decide (k.val % 2 = 1)) →
      (2 ^ 122 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 255) (Cube 255), P.Computes F → 123 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 255,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 57 ≤ s)) := by
  sorry

/-- Unconditional literal `secp256k1` 2-party additively shared BIP-340 ECDLP upper-half `2k > n` floors across every total Boolean completion (`2^123`/`124`, `2^122`/`123`, `3·2^115`, `57 ≤ THR_s ∘ THR`). -/
theorem secp256k1_shared_bip340_msb_floors :
    (∀ F : ZMod secp256k1_p → ZMod secp256k1_p → Bool,
      ComputesSharedBIP340Bit (0 : ZMod secp256k1_p) 7 secp256k1_G F
        (fun k : ZMod secp256k1_n => decide (secp256k1_n < 2 * k.val)) →
      (2 ^ 123 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod secp256k1_p) (ZMod secp256k1_p), P.Computes F → 124 ≤ P.depth)) ∧
    (∀ F : Cube 255 → Cube 255 → Bool,
      ComputesSharedBIP340BitBits (0 : ZMod secp256k1_p) 7 secp256k1_G 255 F
        (fun k : ZMod secp256k1_n => decide (secp256k1_n < 2 * k.val)) →
      (2 ^ 122 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 255) (Cube 255), P.Computes F → 123 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 255,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 57 ≤ s)) := by
  sorry

/-- Unconditional literal `NIST P-521` 2-party additively shared BIP-340 ECDLP `lsb(k)` floors across every total Boolean completion (`2^255`/`256`, `2^254`/`255`, `2^248`, `102 ≤ THR_s ∘ THR`). -/
theorem p521_shared_bip340_lsb_floors :
    (∀ F : ZMod p521_p →
        ZMod p521_p → Bool,
      ComputesSharedBIP340Bit (-3 : ZMod p521_p)
        (p521_b : ZMod p521_p)
        p521_G F
        (fun k : ZMod p521_n => decide (k.val % 2 = 1)) →
      (2 ^ 255 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod p521_p)
          (ZMod p521_p), P.Computes F → 256 ≤ P.depth)) ∧
    (∀ F : Cube 520 → Cube 520 → Bool,
      ComputesSharedBIP340BitBits (-3 : ZMod p521_p)
        (p521_b : ZMod p521_p)
        p521_G 520 F
        (fun k : ZMod p521_n => decide (k.val % 2 = 1)) →
      (2 ^ 254 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 520) (Cube 520), P.Computes F → 255 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (520 + 520) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 520,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        2 ^ 248 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 102 ≤ s)) := by
  sorry

/-- Unconditional literal `NIST P-521` 2-party additively shared BIP-340 ECDLP upper-half `2k > n` floors across every total Boolean completion (`2^255`/`256`, `2^254`/`255`, `2^248`, `102 ≤ THR_s ∘ THR`). -/
theorem p521_shared_bip340_msb_floors :
    (∀ F : ZMod p521_p →
        ZMod p521_p → Bool,
      ComputesSharedBIP340Bit (-3 : ZMod p521_p)
        (p521_b : ZMod p521_p)
        p521_G F
        (fun k : ZMod p521_n =>
          decide (p521_n < 2 * k.val)) →
      (2 ^ 255 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod p521_p)
          (ZMod p521_p), P.Computes F → 256 ≤ P.depth)) ∧
    (∀ F : Cube 520 → Cube 520 → Bool,
      ComputesSharedBIP340BitBits (-3 : ZMod p521_p)
        (p521_b : ZMod p521_p)
        p521_G 520 F
        (fun k : ZMod p521_n =>
          decide (p521_n < 2 * k.val)) →
      (2 ^ 254 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 520) (Cube 520), P.Computes F → 255 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (520 + 520) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 520,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        2 ^ 248 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 102 ≤ s)) := by
  sorry

/-- Exact invariance of `HasOpNormLe` under arbitrary input bijections `eX : X' ≃ X`, `eY : Y' ≃ Y`. -/
theorem bijection_transport_opNorm
    {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (F : X → Y → Bool) (eX : X' ≃ X) (eY : Y' ≃ Y) (B : ℝ) :
    HasOpNormLe (boolSignMatrix F) B ↔ HasOpNormLe (boolSignMatrix (fun x' y' => F (eX x') (eY y'))) B := by
  sorry

/-- Exact invariance of `signRank`, `UPPProtocol.depth`, `ThrOfLTF.weightSum`, `MajOfLTF`, and `RealThrOfLTF` under arbitrary bijections. -/
theorem bijection_transport_floors
    {X Y X' Y' : Type*}
    (F : X → Y → Bool) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    let F' : X' → Y' → Bool := fun x' y' => F (eX x') (eY y')
    (signRank (boolSignMatrix F') = signRank (boolSignMatrix F)) ∧
    (∀ d : ℕ, (∀ P : UPPProtocol X Y, P.Computes F → d ≤ P.depth) →
      ∀ P' : UPPProtocol X' Y', P'.Computes F' → d ≤ P'.depth) ∧
    (∀ W : ℕ, (∀ {s : ℕ} (C : ThrOfLTF s X Y), (∀ x y, C.eval x y = F x y) → W < C.weightSum) →
      ∀ {s : ℕ} (C' : ThrOfLTF s X' Y'), (∀ x' y', C'.eval x' y' = F' x' y') → W < C'.weightSum) ∧
    (∀ W : ℕ, (∀ {s : ℕ} (C : MajOfLTF s X Y), (∀ x y, C.eval x y = F x y) → W < s) →
      ∀ {s : ℕ} (C' : MajOfLTF s X' Y'), (∀ x' y', C'.eval x' y' = F' x' y') → W < s) ∧
    (∀ s₀ : ℕ, (∀ {s : ℕ} (C : RealThrOfLTF s X Y), (∀ x y, C.eval x y = F x y) → s₀ ≤ s) →
      ∀ {s : ℕ} (C' : RealThrOfLTF s X' Y'), (∀ x' y', C'.eval x' y' = F' x' y') → s₀ ≤ s) := by
  sorry

/-- Unconditional literal `secp256k1` public-key BIP-32 `xpub` derivation floors (`y_parity` & `LSB(x)`). -/
theorem secp256k1_bip32_xpub_unconditional_floors :
    -- BIP-340 `y_parity(P₀ + t • G)`
    ((2 ^ 124 < signRank (boolSignMatrix secpBip32XpubYParity)) ∧
     (∀ P : UPPProtocol secp256k1_affCurve.Point (ZMod secp256k1_n),
       P.Computes secpBip32XpubYParity → 125 ≤ P.depth) ∧
     (2 ^ 123 < signRank (boolSignMatrix
       (fun (P₀ : SecpPubKey255) (v : Cube 255) =>
         secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)))) ∧
     (∀ P : UPPProtocol SecpPubKey255 (Cube 255),
       P.Computes (fun P₀ v => secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       124 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       57 ≤ s)) ∧
    -- `LSB(x(P₀ + t • G))`
    ((2 ^ 125 < signRank (boolSignMatrix secpBip32XpubXLsb)) ∧
     (∀ P : UPPProtocol secp256k1_affCurve.Point (ZMod secp256k1_n),
       P.Computes secpBip32XpubXLsb → 126 ≤ P.depth) ∧
     (2 ^ 124 < signRank (boolSignMatrix
       (fun (P₀ : SecpPubKey255) (v : Cube 255) =>
         secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)))) ∧
     (∀ P : UPPProtocol SecpPubKey255 (Cube 255),
       P.Computes (fun P₀ v => secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       125 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       57 ≤ s)) := by
  sorry

/-- Unconditional literal `secp256k1` fixed-coefficient MuSig2 / FROST / adaptor public-key aggregation floors (`∀ c₁ ≠ 0, c₂ ≠ 0, Q₀`). -/
theorem secp256k1_musig2_frost_adaptor_floors
    {c₁ c₂ : ZMod secp256k1_n} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (Q₀ : secp256k1_affCurve.Point) :
    let S₁ := {P₁ : secp256k1_affCurve.Point //
      ∃ u : Cube 255, c₁.val • P₁ + Q₀ = (cubeToZMod secp256k1_n 255 u).val • secp256k1_G}
    let S₂ := {P₂ : secp256k1_affCurve.Point //
      ∃ v : Cube 255, c₂.val • P₂ = (cubeToZMod secp256k1_n 255 v).val • secp256k1_G}
    -- BIP-340 `y_parity(c₁ • P₁ + c₂ • P₂ + Q₀)`
    ((2 ^ 124 < signRank (boolSignMatrix (secpMuSig2YParity c₁ c₂ Q₀))) ∧
     (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point,
       P.Computes (secpMuSig2YParity c₁ c₂ Q₀) → 125 ≤ P.depth) ∧
     (2 ^ 123 < signRank (boolSignMatrix (fun (P₁ : S₁) (P₂ : S₂) => secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1))) ∧
     (∀ P : UPPProtocol S₁ S₂,
       P.Computes (fun P₁ P₂ => secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 124 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 57 ≤ s)) ∧
    -- `LSB(x(c₁ • P₁ + c₂ • P₂ + Q₀))`
    ((2 ^ 125 < signRank (boolSignMatrix (secpMuSig2XLsb c₁ c₂ Q₀))) ∧
     (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point,
       P.Computes (secpMuSig2XLsb c₁ c₂ Q₀) → 126 ≤ P.depth) ∧
     (2 ^ 124 < signRank (boolSignMatrix (fun (P₁ : S₁) (P₂ : S₂) => secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1))) ∧
     (∀ P : UPPProtocol S₁ S₂,
       P.Computes (fun P₁ P₂ => secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 125 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 57 ≤ s)) := by
  sorry

/-- Unconditional literal `secp256k1` Schnorr adaptor / Lightning PTLC `R' = R + T` full-domain floors. -/
theorem secp256k1_schnorr_adaptor_floors :
    let fY : secp256k1_affCurve.Point → secp256k1_affCurve.Point → Bool :=
      fun R T => decide ((affPointY (R + T)).val % 2 = 1)
    let fX : secp256k1_affCurve.Point → secp256k1_affCurve.Point → Bool :=
      fun R T => decide ((affPointX (R + T)).val % 2 = 1)
    (2 ^ 124 < signRank (boolSignMatrix fY)) ∧
    (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point, P.Computes fY → 125 ≤ P.depth) ∧
    (2 ^ 125 < signRank (boolSignMatrix fX)) ∧
    (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point, P.Computes fX → 126 ≤ P.depth) := by
  sorry

/-- Unconditional literal `NIST P-521` public-key BIP-32 `xpub` (full + restricted `102`/`103` gates) and fixed-coefficient MuSig2/FROST/adaptor (full-domain `2^257`/`258`) floors. -/
theorem p521_bip32_xpub_and_musig2_unconditional_floors :
    -- 1. Public-Key BIP-32 `xpub` `y_parity`
    ((2 ^ 257 < signRank (boolSignMatrix p521Bip32XpubYParity)) ∧
     (∀ P : UPPProtocol p521_affCurve.Point
         (ZMod p521_n),
       P.Computes p521Bip32XpubYParity → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix
       (fun (P₀ : P521PubKey520) (v : Cube 520) =>
         p521Bip32XpubYParity P₀.1
           (cubeToZMod p521_n 520 v)))) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubYParity P₀.1
           (cubeToZMod p521_n 520 v)) →
       2 ^ 248 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubYParity P₀.1
           (cubeToZMod p521_n 520 v)) →
       102 ≤ s)) ∧
    -- 2. Public-Key BIP-32 `xpub` `LSB(x)`
    ((2 ^ 257 < signRank (boolSignMatrix p521Bip32XpubXLsb)) ∧
     (∀ P : UPPProtocol p521_affCurve.Point
         (ZMod p521_n),
       P.Computes p521Bip32XpubXLsb → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix
       (fun (P₀ : P521PubKey520) (v : Cube 520) =>
         p521Bip32XpubXLsb P₀.1
           (cubeToZMod p521_n 520 v)))) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubXLsb P₀.1
           (cubeToZMod p521_n 520 v)) →
       9 * 2 ^ 246 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubXLsb P₀.1
           (cubeToZMod p521_n 520 v)) →
       103 ≤ s)) ∧
    -- 3. Fixed-Coefficient MuSig2 / FROST / Adaptor Public-Key Aggregation (ALL `c₁ ≠ 0, c₂ ≠ 0, Q₀`)
    (∀ (c₁ c₂ : ZMod p521_n), c₁ ≠ 0 → c₂ ≠ 0 →
      ∀ (Q₀ : p521_affCurve.Point),
        (2 ^ 257 < signRank (boolSignMatrix (p521MuSig2YParity c₁ c₂ Q₀))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point
            p521_affCurve.Point,
          P.Computes (p521MuSig2YParity c₁ c₂ Q₀) → 258 ≤ P.depth) ∧
        (2 ^ 257 < signRank (boolSignMatrix (p521MuSig2XLsb c₁ c₂ Q₀))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point
            p521_affCurve.Point,
          P.Computes (p521MuSig2XLsb c₁ c₂ Q₀) → 258 ≤ P.depth)) := by
  sorry

/-- Unconditional all-`m ≥ 1` `r`-pole genus-1 Lang-twisted sharp Weil bound `‖S_m‖ ≤ (4 m_y + 3 m_x) p^{m/2}` on every smooth short Weierstrass curve (`p ≥ 5`). -/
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
  sorry

/-- Unconditional general smooth-curve `r`-pole sharp Weil bounds: `≤ (4 m_y + 3 m_x) √p` (active-pole), `≤ (4 m_y + 3 m_x) √p + (r - m_y - m_x)`, `≤ 4r √p`, and `≤ 3r √p` (`x`-only). -/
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
  sorry

/-- Unconditional cofactor-1 prime-order curve `r`-pole `E1` sharp Weil bounds under explicit Hasse margins. -/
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
  sorry

/-- Zero-hypothesis `r`-pole `E1` sharp Weil bounds on Bitcoin's literal `secp256k1`. -/
theorem secp256k1_rPole_E1_sharp_weil {r : ℕ}
    (s : Fin r → ZMod secp256k1_n) (hs_inj : Function.Injective s)
    (α : ZMod secp256k1_n) (ξ η : Fin r → ZMod secp256k1_p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod secp256k1_n => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (secp256k1_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • secp256k1_G) +
            η j * affPointY ((k + s j).val • secp256k1_G))).val : ℂ) / (secp256k1_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (secp256k1_p : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod secp256k1_n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (secp256k1_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • secp256k1_G) +
            η j * affPointY ((k + s j).val • secp256k1_G))).val : ℂ) / (secp256k1_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (secp256k1_p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod secp256k1_n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (secp256k1_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • secp256k1_G) +
            η j * affPointY ((k + s j).val • secp256k1_G))).val : ℂ) / (secp256k1_p : ℂ))‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (secp256k1_p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ k ∈ Finset.univ.filter (fun k : ZMod secp256k1_n => ∀ j : Fin r, k + s j ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (secp256k1_n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • secp256k1_G) +
              η j * affPointY ((k + s j).val • secp256k1_G))).val : ℂ) / (secp256k1_p : ℂ))‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (secp256k1_p : ℝ)) := by
  sorry

/-- Zero-hypothesis `r`-pole `E1` sharp Weil bounds on literal `NIST P-521` (wired to Ben Carman's ECPP proof of `Nat.Prime p521_n`). -/
theorem p521_rPole_E1_sharp_weil {r : ℕ}
    (s : Fin r → ZMod p521_n) (hs_inj : Function.Injective s)
    (α : ZMod p521_n)
    (ξ η : Fin r → ZMod p521_p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod p521_n => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • p521_G) +
            η j * affPointY ((k + s j).val • p521_G))).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod p521_n => ∀ j : Fin r, k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • p521_G) +
            η j * affPointY ((k + s j).val • p521_G))).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod p521_n => ∀ j : Fin r, k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • p521_G) +
            η j * affPointY ((k + s j).val • p521_G))).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ k ∈ Finset.univ.filter (fun k : ZMod p521_n => ∀ j : Fin r, k + s j ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • p521_G) +
              η j * affPointY ((k + s j).val • p521_G))).val : ℂ) /
            (p521_p : ℂ))‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ)) := by
  sorry

/-- Unconditional discharge of `HasRPoleCoordBound` for both `y` (`C_pole = 4`) and `x` (`C_pole = 3`) on every cofactor-1 prime-order curve. -/
theorem cofactor_one_hasRPoleCoordBound
    {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    HasRPoleCoordBound (fun k : ZMod n => affPointY (k.val • G)) 4 ∧
    HasRPoleCoordBound (fun k : ZMod n => affPointX (k.val • G)) 3 := by
  sorry

/-- Universal `r`-child product-sine spectrum bound `‖zmodFourier (∏_j sineMask_p(f(k + s_j))) α‖ ≤ C_pole · r · √p` for all `α`. -/
theorem multichild_sineProd_fourier_le
    {p n r : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    {f : ZMod n → ZMod p} (hf0 : f 0 = 0) {C_pole : ℝ} (_hC_nn : 0 ≤ C_pole)
    (hRP : HasRPoleCoordBound f C_pole)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s) (α : ZMod n) :
    ‖zmodFourier (fun k : ZMod n => ((∏ j : Fin r, sineMask p (f (k + s j)) : ℝ) : ℂ)) α‖ ≤
      C_pole * (r : ℝ) * Real.sqrt (p : ℝ) := by
  sorry

/-- Direct unweighted `±1` `r`-child XOR-parity Fourier and `HasOpNormLe` ceiling `≤ r(1 + z_cnt) + C_pole · r · √p · ((2/π) ln p + 1)^r`. -/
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
  sorry

/-- Literal `secp256k1` & `NIST P-521` all-`r` smooth `y`-product-sine & raw `±1` `HasOpNormLe` bounds plus explicit pairwise (`r = 2`) smooth `y`-correlation `< 2^{-124}` (`secp256k1`) and `< 2^{-257}` (`NIST P-521`). -/
theorem secp256k1_and_p521_multichild_independence :
    (∀ {r : ℕ} (_ : 1 ≤ r) (s : Fin r → ZMod secp256k1_n), Function.Injective s →
      (∀ α, ‖zmodFourier (fun k => ((∏ j : Fin r, sineMask secp256k1_p (secpYCoord (k + s j)) : ℝ) : ℂ)) α‖ ≤ 4 * (r : ℝ) * Real.sqrt (secp256k1_p : ℝ)) ∧
      HasOpNormLe (boolSignMatrix (secpMultiChildYParity s))
        ((r : ℝ) + 4 * (r : ℝ) * Real.sqrt (secp256k1_p : ℝ) * ((2 / Real.pi) * Real.log (secp256k1_p : ℝ) + 1) ^ r) ∧
      HasOpNormLe (boolSignMatrix (secpMultiChildXLsb s))
        (3 * (r : ℝ) + 3 * (r : ℝ) * Real.sqrt (secp256k1_p : ℝ) * ((2 / Real.pi) * Real.log (secp256k1_p : ℝ) + 1) ^ r)) ∧
    (∀ (s : Fin 2 → ZMod secp256k1_n), Function.Injective s →
      |(1 / (secp256k1_n : ℝ)) * ∑ k : ZMod secp256k1_n,
          ∏ j : Fin 2, sineMask secp256k1_p (secpYCoord (k + s j))| < (1 / (2 : ℝ) ^ 124)) ∧
    (∀ {r : ℕ} (_ : 1 ≤ r) (s : Fin r → ZMod p521_n), Function.Injective s →
      (∀ α, ‖zmodFourier (fun k => ((∏ j : Fin r, sineMask p521_p (p521YCoord (k + s j)) : ℝ) : ℂ)) α‖ ≤
        4 * (r : ℝ) * Real.sqrt (p521_p : ℝ)) ∧
      HasOpNormLe (boolSignMatrix (p521MultiChildYParity s))
        ((r : ℝ) + 4 * (r : ℝ) * Real.sqrt (p521_p : ℝ) *
          ((2 / Real.pi) * Real.log (p521_p : ℝ) + 1) ^ r) ∧
      HasOpNormLe (boolSignMatrix (p521MultiChildXLsb s))
        (3 * (r : ℝ) + 3 * (r : ℝ) * Real.sqrt (p521_p : ℝ) *
          ((2 / Real.pi) * Real.log (p521_p : ℝ) + 1) ^ r)) ∧
    (∀ (s : Fin 2 → ZMod p521_n), Function.Injective s →
      |(1 / (p521_n : ℝ)) *
          ∑ k : ZMod p521_n, ∏ j : Fin 2, sineMask p521_p (p521YCoord (k + s j))| <
        (1 / (2 : ℝ) ^ 257)) := by
  sorry

/-- All 6 zero-hypothesis concrete `secp256k1` `y_parity` multi-child BIP-32 floor tuples (`r ∈ {2, 3, 4, 8, 16, 32}`). -/
theorem secp256k1_multichild_bip32_yParity_floors :
    (∀ s : Fin 2 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 122 121 115 56 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 3 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 121 120 114 56 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 4 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 120 119 113 56 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 8 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 115 114 109 54 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 16 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 106 105 103 52 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 32 → ZMod secp256k1_n, Function.Injective s →
      MultiChildConcreteFloors 89 88 92 47 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) := by
  sorry

/-- All 6 zero-hypothesis concrete `secp256k1` `LSB(x)` multi-child BIP-32 floor tuples (`r ∈ {2, 3, 4, 8, 16, 32}`). -/
theorem secp256k1_multichild_bip32_xLsb_floors :
    (∀ s : Fin 2 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 123 122 116 57 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 3 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 121 120 115 56 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 4 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 120 119 113 56 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 8 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 116 115 110 54 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 16 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 107 106 104 52 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 32 → ZMod secp256k1_n, Function.Injective s →
      MultiChildConcreteFloors 90 89 92 47 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) := by
  sorry

/-- All 6 zero-hypothesis concrete `NIST P-521` `y_parity` multi-child BIP-32 floor tuples (`r ∈ {2, 3, 4, 8, 16, 32}`). -/
theorem p521_multichild_bip32_yParity_floors :
    (∀ s : Fin 2 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 255 254 247 102 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 3 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 253 252 246 102 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 4 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 252 251 245 101 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 8 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 248 247 241 100 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 16 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 239 238 235 98 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 32 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 222 221 223 94 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) := by
  sorry

/-- All 6 zero-hypothesis concrete `NIST P-521` `LSB(x)` multi-child BIP-32 floor tuples (`r ∈ {2, 3, 4, 8, 16, 32}`). -/
theorem p521_multichild_bip32_xLsb_floors :
    (∀ s : Fin 2 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 255 254 247 102 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 3 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 254 253 246 102 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 4 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 253 252 245 101 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 8 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 248 247 241 100 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 16 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 239 238 235 98 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 32 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 222 221 223 94 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) := by
  sorry

/-- Generic 7-component public-key `xpub` BIP-32 and fixed-coefficient MuSig2/FROST multi-nonce bijection transport for arbitrary `r`. -/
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
  sorry

/-- Named literal `r = 2` zero-hypothesis public-key `xpub` and MuSig2/FROST multi-nonce floors on `secp256k1` and `NIST P-521`. -/
theorem secp256k1_and_p521_multichild_xpub_and_musig2_floors :
    -- 1. `secp256k1` 2-child public-key `xpub` & MuSig2/FROST `y_parity`
    ((∀ s : Fin 2 → ZMod secp256k1_n, Function.Injective s → (2 ^ 122 < signRank (boolSignMatrix (secpMultiChildXpubYParity s))) ∧
        (∀ P : UPPProtocol secp256k1_affCurve.Point (ZMod secp256k1_n), P.Computes (secpMultiChildXpubYParity s) → 123 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g SecpPubKey255 (Cube 255)),
          (∀ P₀ v, C.eval P₀ v = secpMultiChildXpubYParity s P₀.1 (cubeToZMod secp256k1_n 255 v)) → 56 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod secp256k1_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → secp256k1_affCurve.Point, Function.Injective Q →
        (2 ^ 122 < signRank (boolSignMatrix (secpMultiChildMuSig2YParity c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point, P.Computes (secpMultiChildMuSig2YParity c₁ c₂ Q) → 123 ≤ P.depth))) ∧
    -- 2. `secp256k1` 2-child public-key `xpub` & MuSig2/FROST `LSB(x)` (`THR_s ∘ THR ≥ 57`!)
    ((∀ s : Fin 2 → ZMod secp256k1_n, Function.Injective s → (2 ^ 123 < signRank (boolSignMatrix (secpMultiChildXpubXLsb s))) ∧
        (∀ P : UPPProtocol secp256k1_affCurve.Point (ZMod secp256k1_n), P.Computes (secpMultiChildXpubXLsb s) → 124 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g SecpPubKey255 (Cube 255)),
          (∀ P₀ v, C.eval P₀ v = secpMultiChildXpubXLsb s P₀.1 (cubeToZMod secp256k1_n 255 v)) → 57 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod secp256k1_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → secp256k1_affCurve.Point, Function.Injective Q →
        (2 ^ 123 < signRank (boolSignMatrix (secpMultiChildMuSig2XLsb c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point, P.Computes (secpMultiChildMuSig2XLsb c₁ c₂ Q) → 124 ≤ P.depth))) ∧
    -- 3. `NIST P-521` 2-child public-key `xpub` & MuSig2/FROST `y_parity` (`THR_s ∘ THR ≥ 102`!)
    ((∀ s : Fin 2 → ZMod p521_n, Function.Injective s → (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildXpubYParity s))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point (ZMod p521_n),
          P.Computes (p521MultiChildXpubYParity s) → 256 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g P521PubKey520 (Cube 520)),
          (∀ P₀ v, C.eval P₀ v = p521MultiChildXpubYParity s P₀.1 (cubeToZMod p521_n 520 v)) → 102 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod p521_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → p521_affCurve.Point, Function.Injective Q →
        (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildMuSig2YParity c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point p521_affCurve.Point,
          P.Computes (p521MultiChildMuSig2YParity c₁ c₂ Q) → 256 ≤ P.depth))) ∧
    -- 4. `NIST P-521` 2-child public-key `xpub` & MuSig2/FROST `LSB(x)` (`THR_s ∘ THR ≥ 102`!)
    ((∀ s : Fin 2 → ZMod p521_n, Function.Injective s → (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildXpubXLsb s))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point (ZMod p521_n),
          P.Computes (p521MultiChildXpubXLsb s) → 256 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g P521PubKey520 (Cube 520)),
          (∀ P₀ v, C.eval P₀ v = p521MultiChildXpubXLsb s P₀.1 (cubeToZMod p521_n 520 v)) → 102 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod p521_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → p521_affCurve.Point, Function.Injective Q →
        (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildMuSig2XLsb c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point p521_affCurve.Point,
          P.Computes (p521MultiChildMuSig2XLsb c₁ c₂ Q) → 256 ≤ P.depth))) := by
  sorry

end BitcoinBIP32RPole
