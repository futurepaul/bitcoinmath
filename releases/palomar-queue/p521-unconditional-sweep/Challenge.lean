module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Challenge Interface for `p521-unconditional-sweep`

Standalone pure-Mathlib4 statement interface for all 20 headline theorems on literal `NIST P-521`
(`secp521r1`, `y² = x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`):
- All 89 shared public definitions, inductive types, and structure projections match `Solution.lean`
  identically and contain zero placeholders.
- All 13 curve/field model setup theorems and instances (`p521_p_prime`, base-point nonsingularity,
  etc.) are completely proved with zero placeholders.
- Only the 20 exported headline theorems carry placeholder stubs.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace P521Sweep

open scoped BigOperators Polynomial

/-! ## 1. Short Weierstrass Curves & Affine Coordinates -/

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

/-! ## 2. Exact `NIST P-521` (`secp521r1`) Curve and Base Point -/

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

/-- Primality of `NIST P-521`'s Mersenne field modulus `2^521 - 1`. -/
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

/-- Nonsingularity of `NIST P-521`: `Δ ≠ 0` modulo `p₅₂₁`. -/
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

/-! ## 3. Boolean Cubes, Bit-Splits, Sign-Rank, & `UPP` Communication Protocols -/

/-- The `n`-dimensional Boolean cube `{false, true}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Little-endian `w`-bit encoding of a natural number. -/
def encodeNat (w : ℕ) (x : ℕ) : Fin w → Bool :=
  fun i => x.testBit i.val

/-- Little-endian decoding of a `w`-bit vector to a natural number. -/
def decodeNat {w : ℕ} (bits : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, if bits i then 2 ^ i.val else 0

/-- Encode a bit-split `(u : Fin (2^a), v : Fin (2^b), hi)` into `Cube n`. -/
def splitLowBits (a b n : ℕ) (hi : ℕ) (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) : Cube n :=
  encodeNat n (u.val + 2 ^ a * v.val + 2 ^ (a + b) * hi)

/-- Map `false ↦ 1`, `true ↦ -1` in `ℤ`. -/
def boolSign (b : Bool) : ℤ :=
  if b then -1 else 1

/-- The real `±1` sign matrix associated with a Boolean function `f : X → Y → Bool`. -/
def boolSignMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => (boolSign (f x y) : ℝ)

/-- A `d`-dimensional real sign-realizing arrangement for `M`. -/
def SignRealizes {X Y : Type*} (d : ℕ) (M : Matrix X Y ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) : Prop :=
  ∀ x y, 0 < M x y * (∑ i : Fin d, u x i * v y i)

/-- The sign-rank of a real matrix `M`: minimal dimension `d` supporting a `SignRealizes` embedding. -/
noncomputable def signRank {X Y : Type*} (M : Matrix X Y ℝ) : ℕ :=
  sInf {d : ℕ | ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ), SignRealizes d M u v}

/-- Private-coin unbounded-error communication protocol (`UPP`) between Alice (`X`) and Bob (`Y`). -/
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

/-- Unbounded-error computation (`UPP`): strictly better than `1 / 2` on every input pair `(x, y)`. -/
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

/-! ## 4. Depth-2 Threshold Circuits, Muroga Bound, & Layered-DAG `TC⁰` Circuits -/

/-- Evaluate an integer-weight Boolean Linear Threshold Function (`LTF`) on `Fin n → Bool`. -/
def evalLTF {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (x : Fin n → Bool) : Bool :=
  decide (θ ≤ ∑ i : Fin n, if x i then w i else 0)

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

/-- Unrestricted depth-2 threshold circuit (`THR_s ∘ THR`, arbitrary real weights on both layers). -/
structure Depth2ThrCircuit (n s : ℕ) where
  bottom : Fin s → RealLTF n
  top : RealLTF s

/-- Evaluate a `Depth2ThrCircuit n s` on `x : Cube n`. -/
noncomputable def Depth2ThrCircuit.eval {n s : ℕ} (C : Depth2ThrCircuit n s) (x : Cube n) : Bool :=
  C.top.eval (fun m => (C.bottom m).eval x)

/-- Unit-top-weight depth-2 threshold / majority circuit (`MAJ_s ∘ RealLTF`, `TH_t^s ∘ RealLTF`). -/
structure Depth2MajCircuit (n s : ℕ) where
  bottom : Fin s → RealLTF n
  threshold : ℤ

/-- Evaluate a `Depth2MajCircuit n s` on `x : Cube n`. -/
noncomputable def Depth2MajCircuit.eval {n s : ℕ} (C : Depth2MajCircuit n s) (x : Cube n) : Bool :=
  open Classical in
  decide (C.threshold ≤ ∑ m : Fin s, if (C.bottom m).eval x then (1 : ℤ) else 0)

/-- Evaluate an exact `TH_t^s ∘ RealLTF` threshold gate on `x : Cube n`. -/
noncomputable def evalThSRealLTF {n s : ℕ} (t : ℕ) (g : Fin s → RealLTF n) (x : Cube n) : Bool :=
  open Classical in
  decide (t ≤ (Finset.univ.filter fun m : Fin s => (g m).eval x = true).card)

/-- Evaluate a balanced `MAJ_s ∘ RealLTF` gate (`t = s / 2 + 1`) on `x : Cube n`. -/
noncomputable def evalMajSRealLTF {n s : ℕ} (g : Fin s → RealLTF n) (x : Cube n) : Bool :=
  evalThSRealLTF (s / 2 + 1) g x

/-- Per-coordinate integer-weight bound on `s` Boolean inputs: `⌊√((s + 1)^(s + 1)) / 2^s⌋`. -/
def murogaCoordBound (s : ℕ) : ℕ :=
  Nat.sqrt ((s + 1) ^ (s + 1)) / 2 ^ s

/-- `ℓ₁` weight-sum ceiling for any real-weight `RealLTF s` on `{0, 1}^s`. -/
def murogaWeightBound (s : ℕ) : ℕ :=
  s * murogaCoordBound s

/-- Weighted integer sum of previous-layer Boolean wire values. -/
def weightedSum {prevWires : ℕ} (ws : List (Fin prevWires × ℤ))
    (prev : Fin prevWires → Bool) : ℤ :=
  (ws.map fun p => if prev p.1 then p.2 else 0).sum

/-- A single layer of `numGates` integer-weighted linear threshold gates over `prevWires` wires. -/
structure TC0Layer (prevWires numGates : ℕ) where
  inputs : Fin numGates → List (Fin prevWires × ℤ)
  threshold : Fin numGates → ℤ

/-- Evaluate one `TC0Layer` given previous-layer wire values. -/
def TC0Layer.eval {prevWires numGates : ℕ} (L : TC0Layer prevWires numGates)
    (prev : Fin prevWires → Bool) (g : Fin numGates) : Bool :=
  decide (L.threshold g ≤ weightedSum (L.inputs g) prev)

/-- Layered-DAG `TC⁰` circuit of depth `d` and output width `w` on `n` Boolean inputs. -/
inductive TC0DAG (n : ℕ) : ℕ → ℕ → Type where
  | base : TC0DAG n 0 (2 * n + 2)
  | layer {d w m : ℕ} (prev : TC0DAG n d w) (L : TC0Layer w m) : TC0DAG n (d + 1) m

/-- Complete depth-`d` `TC⁰` circuit on `n` bits (single output wire). -/
abbrev TC0Circuit (n d : ℕ) := TC0DAG n d 1

/-- Total number of threshold gates in a `TC0DAG` (counting layers `1..d`). -/
def TC0DAG.size {n d w : ℕ} : TC0DAG n d w → ℕ
  | .base => 0
  | .layer (m := m) prev _ => prev.size + m

/-- Evaluate wire `i` of a `TC0DAG` on input `x : Fin n → Bool`. -/
def TC0DAG.evalWire {n : ℕ} (x : Fin n → Bool) : ∀ {d w : ℕ}, TC0DAG n d w → Fin w → Bool
  | 0, _, .base, i =>
      if h1 : i.val < n then x ⟨i.val, h1⟩
      else if h2 : i.val < 2 * n then !(x ⟨i.val - n, by omega⟩)
      else if i.val = 2 * n then false
      else true
  | _ + 1, _, .layer prev L, g => L.eval (prev.evalWire x) g

/-- Evaluate a complete `TC0Circuit n d` on input `x : Fin n → Bool`. -/
def TC0Circuit.eval {n d : ℕ} (C : TC0Circuit n d) (x : Fin n → Bool) : Bool :=
  C.evalWire x 0

/-! ## 5. Discrete Indicator Fourier Sum -/

/-- Unnormalized discrete additive Fourier transform of the indicator of `I ⊆ ZMod N`. -/
noncomputable def indicatorFourierSum {N : ℕ} [NeZero N] (I : Finset (ZMod N)) (ξ : ZMod N) : ℂ :=
  ∑ x ∈ I, ZMod.stdAddChar (ξ * x)

/-! ## 6. Short-Weierstrass Coordinates, Generator-Averaged `lsb(k)`, & `isValidP521X` -/

/-- Short Weierstrass elliptic curve `y² = x³ + a·x + b` over `𝔽_p = ZMod p`. -/
def swCurve (p : ℕ) (a b : ZMod p) : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, a, b⟩

/-- Affine chart of `swCurve p a b`. -/
abbrev swAffCurve (p : ℕ) (a b : ZMod p) : WeierstrassCurve.Affine (ZMod p) :=
  (swCurve p a b).toAffine

/-- Affine `x`-coordinate of `k • G` on `swAffCurve p a b` (`0` at infinity). -/
abbrev swPtX {p : ℕ} [Fact p.Prime] {a b : ZMod p} (G : (swAffCurve p a b).Point) (k : ℕ) : ZMod p :=
  affPointX (k • G)

/-- Affine `y`-coordinate of `k • G` on `swAffCurve p a b` (`0` at infinity). -/
abbrev swPtY {p : ℕ} [Fact p.Prime] {a b : ZMod p} (G : (swAffCurve p a b).Point) (k : ℕ) : ZMod p :=
  affPointY (k • G)

/-- Literal `NIST P-521` generator viewed on `swAffCurve p521_p (-3) p521_b`. -/
abbrev p521_G_sw : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point :=
  p521_G

/-- Predicate characterizing valid even-`y` bit-split coordinates `(u, v)`. -/
def swValidPred {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (a_bits b_bits hi : ℕ)
    (q : Fin (2 ^ a_bits) × Fin (2 ^ b_bits)) : Prop :=
  q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi < p ∧
  ∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧
    swPtX G k = ((q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi : ℕ) : ZMod p)

open Classical in
/-- Valid even-`y` bit-split coordinate set `V ⊆ Fin (2^a_bits) × Fin (2^b_bits)`. -/
noncomputable def swValidSet {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (a_bits b_bits hi : ℕ) :
    Finset (Fin (2 ^ a_bits) × Fin (2 ^ b_bits)) :=
  Finset.univ.filter (swValidPred (n := n) G a_bits b_bits hi)

open Classical in
/-- Unique even-`y` discrete logarithm `k ∈ ZMod n` of an `x`-coordinate (`0` if invalid). -/
noncomputable def swEvenYDlog {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (xNat : ℕ) : ZMod n :=
  if h : xNat < p ∧ ∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧
      swPtX G k = (xNat : ZMod p)
  then ((Classical.choose h.2 : ℕ) : ZMod n)
  else 0

/-- Target Boolean function `lsb_{G_α}(xNat)` at rotated generator `G_α = α⁻¹ • G`. -/
noncomputable def swLsbAtGen {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (α : ZMod n) (xNat : ℕ) : Bool :=
  decide ((α * swEvenYDlog (n := n) G xNat).val % 2 = 1)

/-- Valid affine `x`-coordinate predicate for literal `NIST P-521` on `ℕ`. -/
noncomputable def isValidP521XNat (x : ℕ) : Bool :=
  @decide (x < p521_p ∧ ∃ y : ZMod p521_p,
    y ^ 2 = (x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p))
    (Classical.propDecidable _)

/-- 521-bit Boolean predicate for single-key `NIST P-521` `x`-coordinate membership on `Cube 521`. -/
noncomputable def isValidP521XBool (xb : Cube 521) : Bool :=
  isValidP521XNat (decodeNat xb)

/-- Sign matrix of `isValidP521XBool` across the low-bits split `(Fin (2^a), Fin (2^bSplit))`. -/
noncomputable def p521SplitSignMatrix (a bSplit : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ bSplit)) ℝ :=
  boolSignMatrix (fun u v => isValidP521XBool (splitLowBits a bSplit 521 0 u v))

/-! ## 7. Exact `x`-Only Routed Rational-Bank & Shared-Polynomial-Wire Möbius ECDLP Models -/

/-- The right-hand cubic `g(X) = X³ + a·X + b ∈ 𝔽_p[X]`. -/
noncomputable def swCubic {p : ℕ} (a b : ZMod p) : (ZMod p)[X] :=
  Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b

/-- Even part `A(X)` in the reduction `P(X, Y) ≡ A(X) + Y·B(X) (mod Y² - (X³ + aX + b))`. -/
noncomputable def swReduceA {p : ℕ} (a b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 0 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (swCubic a b) ^ (m 1 / 2)
    else 0

/-- Odd part `B(X)` in the reduction `P(X, Y) ≡ A(X) + Y·B(X) (mod Y² - (X³ + aX + b))`. -/
noncomputable def swReduceB {p : ℕ} (a b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 1 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (swCubic a b) ^ (m 1 / 2)
    else 0

/-- An `x`-only (sign-invariant) router: `route (x, y) = route (x, -y)` for every `(x, y)`. -/
def IsXOnlyRouter {p B : ℕ} (route : ZMod p × ZMod p → Fin B) : Prop :=
  ∀ x y : ZMod p, route (x, y) = route (x, -y)

/-- Independent-branch routed rational bank selecting among `B` bivariate rational branches. -/
structure RoutedRatBank (p B : ℕ) where
  route : ZMod p × ZMod p → Fin B
  num : Fin B → MvPolynomial (Fin 2) (ZMod p)
  den : Fin B → MvPolynomial (Fin 2) (ZMod p)

/-- Maximum bivariate total degree bound `D` across all branch numerators and denominators. -/
def RoutedRatBank.BranchDegreeLe {p B : ℕ} (bank : RoutedRatBank p B) (D : ℕ) : Prop :=
  ∀ j : Fin B, (bank.num j).totalDegree ≤ D ∧ (bank.den j).totalDegree ≤ D

/-- Exact ECDLP correctness of a `RoutedRatBank` on all nonzero multiples `k • G` (`1 ≤ k < n`). -/
def RoutedRatBank.SolvesExactECDLP {p B : ℕ} [Fact p.Prime] {a b : ZMod p}
    (bank : RoutedRatBank p B) (G : (swAffCurve p a b).Point) (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < n →
    let j := bank.route (swPtX G k, swPtY G k)
    MvPolynomial.eval ![swPtX G k, swPtY G k] (bank.den j) ≠ 0 ∧
    MvPolynomial.eval ![swPtX G k, swPtY G k] (bank.num j) =
      (k : ZMod p) * MvPolynomial.eval ![swPtX G k, swPtY G k] (bank.den j)

/-- A bucket `j : Fin B` is used if at least one nonzero curve point `k • G` routes to `j`. -/
def RoutedRatBank.IsUsedBucket {p B : ℕ} [Fact p.Prime] {a b : ZMod p}
    (bank : RoutedRatBank p B) (G : (swAffCurve p a b).Point) (n : ℕ) (j : Fin B) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ bank.route (swPtX G k, swPtY G k) = j

/-- Exact univariate negation-trace numerator polynomial on `y² = x³ + a·x + b`. -/
noncomputable def tracePoly {p : ℕ} (a b : ZMod p) (n : ℕ)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) : (ZMod p)[X] :=
  let PA := swReduceA a b P
  let PB := swReduceB a b P
  let QA := swReduceA a b Q
  let QB := swReduceB a b Q
  QA * (2 * PA - Polynomial.C (n : ZMod p) * QA) -
    swCubic a b * QB * (2 * PB - Polynomial.C (n : ZMod p) * QB)

/-- A single-shared-polynomial-wire routed Möbius circuit. -/
structure SharedPolyWireCircuit (p B : ℕ) where
  route : ZMod p × ZMod p → Fin B
  wire : MvPolynomial (Fin 2) (ZMod p)
  coeffA : Fin B → ZMod p
  coeffB : Fin B → ZMod p
  coeffC : Fin B → ZMod p
  coeffD : Fin B → ZMod p

/-- Realize a `SharedPolyWireCircuit` as a `RoutedRatBank`. -/
noncomputable def SharedPolyWireCircuit.toRatBank {p B : ℕ}
    (C : SharedPolyWireCircuit p B) : RoutedRatBank p B where
  route := C.route
  num := fun j => MvPolynomial.C (C.coeffC j) + MvPolynomial.C (C.coeffA j) * C.wire
  den := fun j => MvPolynomial.C (C.coeffD j) + MvPolynomial.C (C.coeffB j) * C.wire

/-- Affine combiner predicate: `b_j = 0` and `d_j = 1` for every bucket `j`. -/
def SharedPolyWireCircuit.IsAffine {p B : ℕ} (C : SharedPolyWireCircuit p B) : Prop :=
  ∀ j : Fin B, C.coeffB j = 0 ∧ C.coeffD j = 1

/-! ## 8. Headline Challenge Theorems (`20` Statements) -/

/-- Non-vanishing of the `NIST P-521` right-hand cubic `x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`. -/
theorem p521_cubic_ne_zero (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := by
  sorry

open Classical in
/-- Two separate `≥ (p521_n - 1) / 2` generator-population lower bounds for `swLsbAtGen` on
literal `NIST P-521`: (1) `Depth2MajCircuit 521 s` (`280000000000000 < s ∧ 2 ^ 48 < s`) and
`Depth2ThrCircuit 521 s` (`29 ≤ s`) on `swValidSet 262 259`, and (2) total-extension
`2 ^ 34 ≤ signRank (boolSignMatrix F)` on `swValidSet 343 177`. -/
theorem p521_generator_avg_maj_thr_and_signRank_unconditional :
    ((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
      (∀ {s : ℕ} (C : Depth2MajCircuit 521 s),
        (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
          C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
            swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
        280000000000000 < s ∧ 2 ^ 48 < s) ∧
      (∀ {s : ℕ} (C : Depth2ThrCircuit 521 s),
        (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
          C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
            swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
        29 ≤ s)).card) ∧
    ((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
      ∀ (F : Fin (2 ^ 343) → Fin (2 ^ 177) → Bool),
        (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 343 177 0,
          F q.1 q.2 = swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 343 * q.2.val)) →
        2 ^ 34 ≤ signRank (boolSignMatrix F)).card) := by
  sorry

open Classical in
/-- Generator-averaged depth-2 `TC0Circuit 521 2` gate-count floor (`30 ≤ C.size`) for at least
`(p521_n - 1) / 2` nonzero generators on `swValidSet 262 259`. -/
theorem p521_generator_avg_tc0_depth2_ge_30_unconditional :
    (p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
      ∀ (C : TC0Circuit 521 2),
        (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
          C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
            swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
        30 ≤ C.size).card := by
  sorry

/-- Truncated nonzero-frequency `L¹` indicator Fourier bound for `{0, ..., H - 1} ⊆ ZMod p` at
cutoff `1 ≤ K ≤ p / 2`. -/
theorem sum_norm_indicatorFourierSum_fin_truncated_le {p H K : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hHp : H ≤ p) (hK1 : 1 ≤ K) (hKp : K ≤ p / 2) :
    ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        ‖indicatorFourierSum ((Finset.range H).image (Nat.cast : ℕ → ZMod p)) ξ‖ ≤
      2 * (K : ℝ) * (H : ℝ) +
        (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        (p : ℝ) * (Real.pi / 7) := by
  sorry

/-- Truncated quadratic-character sum bound for a monic non-square polynomial `f : (ZMod p)[X]`
over any shifted interval `s₀ + {0, ..., H - 1} ⊆ ZMod p` at cutoff `1 ≤ K ≤ p / 2`. -/
theorem abs_sum_fin_shift_quadraticChar_eval_truncated_le {p H K : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    (s₀ : ZMod p) (hHp : H ≤ p) (hK1 : 1 ≤ K) (hKp : K ≤ p / 2) :
    |∑ u : Fin H, (quadraticChar (ZMod p) (f.eval ((u.val : ZMod p) + s₀)) : ℝ)| ≤
      ((H : ℝ) / (p : ℝ)) * ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p +
      ((2 * (K : ℝ) * (H : ℝ) / (p : ℝ) +
        (2 / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        Real.pi / 7) * (f.natDegree : ℝ)) * Real.sqrt p := by
  sorry

/-- Numerical upper bound on `murogaWeightBound 32`. -/
theorem murogaWeightBound_32_le_86600T : murogaWeightBound 32 ≤ 86600000000000000 := by
  sorry

/-- Single-key `NIST P-521` `isValidP521XBool` sign-rank (`> 3.94 × 10^{18}`, `> 2 ^ 61`) and
`UPP` communication depth (`62 ≤ P.depth`) lower bounds on the `(396, 124)` bit-split. -/
theorem p521_unconditional_singleKey_exp_floors_396_124 :
    3940000000000000000 < signRank (p521SplitSignMatrix 396 124) ∧
    2 ^ 61 < signRank (p521SplitSignMatrix 396 124) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 124)),
      P.Computes (fun u v => isValidP521XBool (splitLowBits 396 124 521 0 u v)) → 62 ≤ P.depth) := by
  sorry

/-- Single-key `NIST P-521` `isValidP521XBool` sign-rank (`> 4.95 × 10^{18}`, `> 2 ^ 62`),
`UPP` depth (`63 ≤ P.depth`), `THR_W ∘ RealLTF` weight-sum (`> 86.6 × 10^{15}`, `> 2 ^ 56`), and
`Depth2MajCircuit 521 s` (`> 86.6 × 10^{15}`, `> 2 ^ 56`) lower bounds on `(396, 125)` / `x < p521_p`. -/
theorem p521_unconditional_singleKey_exp_floors_396_125 :
    (4950000000000000000 < signRank (p521SplitSignMatrix 396 125) ∧
      2 ^ 62 < signRank (p521SplitSignMatrix 396 125)) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 125)),
      P.Computes (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v)) → 63 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 521) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < p521_p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 521 x)) =
        isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < ∑ j : Fin s, (wTop j).natAbs ∧
      2 ^ 56 < ∑ j : Fin s, (wTop j).natAbs ∧
      2 ^ 55 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) := by
  sorry

/-- Standalone `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` lower bounds
(`86600000000000000 < s`, `2 ^ 56 < s`) for `isValidP521XBool` on `x < p521_p`. -/
theorem p521_isValidP521X_unbounded_majOfLTF_gt_2pow56 :
    (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) ∧
    (∀ (s t : ℕ) (g : Fin s → RealLTF 521),
      (∀ x < p521_p, evalThSRealLTF t g (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 521),
      (∀ x < p521_p, evalMajSRealLTF g (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s) := by
  sorry

/-- Unrestricted depth-2 threshold circuit (`33 ≤ s` for `Depth2ThrCircuit 521 s`) and depth-2
`TC⁰` (`34 ≤ C.size` for `TC0Circuit 521 2`) lower bounds for `isValidP521XBool` on `x < p521_p`. -/
theorem p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33 :
    (∀ (s : ℕ) (C : Depth2ThrCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      33 ≤ s) ∧
    (∀ (C : TC0Circuit 521 2),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      34 ≤ C.size) := by
  sorry

/-- Exact integer router cutoff inequalities for `p521_n - 1` at `B = 2^320` and `B = 2^256`. -/
theorem p521_n_sub_one_gt_router_cutoffs :
    (6 * 2 ^ 320 * 2 ^ 198 < p521_n - 1 ∧ 3 * 2 ^ 320 * 2 ^ 199 < p521_n - 1) ∧
    (6 * 2 ^ 256 * 2 ^ 262 < p521_n - 1 ∧ 3 * 2 ^ 256 * 2 ^ 263 < p521_n - 1) := by
  sorry

/-- Universal `B`-bucket `x`-only non-`n`-antisymmetric rational-bank degree lower bound
`p521_n - 1 ≤ 6 * B * D` on literal `NIST P-521`. -/
theorem p521_xonly_non_antisym_rat_bank_floor {B D : ℕ}
    {bank : RoutedRatBank p521_p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin B,
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    p521_n - 1 ≤ 6 * B * D := by
  sorry

/-- Universal `B`-bucket `x`-only non-`n`-antisymmetric polynomial-bank degree lower bound
`p521_n - 1 ≤ 3 * B * D` on literal `NIST P-521`. -/
theorem p521_xonly_non_antisym_poly_bank_floor {B D : ℕ}
    {bank : RoutedRatBank p521_p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin B, bank.den j = 1)
    (hno_antisym : ∀ j : Fin B,
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    p521_n - 1 ≤ 3 * B * D := by
  sorry

/-- Universal `B`-bucket `x`-only single-shared-polynomial-wire Möbius degree lower bound
`p521_n - 1 ≤ 6 * B * C.wire.totalDegree` (`deg A ≥ 1`) on literal `NIST P-521`. -/
theorem p521_xonly_shared_poly_wire_mobius_floor {B : ℕ}
    {C : SharedPolyWireCircuit p521_p B}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    p521_n - 1 ≤ 6 * B * C.wire.totalDegree := by
  sorry

/-- Universal `B`-bucket `x`-only single-shared-polynomial-wire affine degree lower bounds
`p521_n - 1 ≤ 2 * B * deg A` and `p521_n - 1 ≤ 3 * B * C.wire.totalDegree` on literal `NIST P-521`. -/
theorem p521_xonly_shared_poly_wire_affine_floor {B : ℕ}
    {C : SharedPolyWireCircuit p521_p B}
    (haff : C.IsAffine)
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    p521_n - 1 ≤ 2 * B * (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree ∧
    p521_n - 1 ≤ 3 * B * C.wire.totalDegree := by
  sorry

/-- Concrete `B = 2^320` rational-bank degree (`2^198 < D`) and depth (`D ≤ 2^depth → 199 ≤ depth`)
lower bounds on literal `NIST P-521`. -/
theorem p521_xonly_mobius_floor_2pow320 {D : ℕ}
    {bank : RoutedRatBank p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin (2 ^ 320),
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 198 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 199 ≤ depth := by
  sorry

/-- Concrete `B = 2^320` polynomial-bank degree (`2^199 < D`) and depth
(`D ≤ 2^depth → 200 ≤ depth`) lower bounds on literal `NIST P-521`. -/
theorem p521_xonly_poly_floor_2pow320 {D : ℕ}
    {bank : RoutedRatBank p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin (2 ^ 320), bank.den j = 1)
    (hno_antisym : ∀ j : Fin (2 ^ 320),
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 199 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 200 ≤ depth := by
  sorry

/-- Concrete `B = 2^320` shared-polynomial-wire Möbius (`2^198 < D_w`, `D_w ≤ 2^depth → 199 ≤ depth`)
and affine (`2^199 < D_w`, `D_w ≤ 2^depth → 200 ≤ depth`) lower bounds on literal `NIST P-521`. -/
theorem p521_shared_poly_wire_floors_2pow320
    {C : SharedPolyWireCircuit p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    (2 ^ 198 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 199 ≤ depth) ∧
    (C.IsAffine →
      2 ^ 199 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 200 ≤ depth) := by
  sorry

/-- Concrete `B = 2^256` rational-bank (`2^262 < D`, `D ≤ 2^depth → 263 ≤ depth`) and
shared-polynomial-wire Möbius (`2^262 < D_w`) / affine (`2^263 < D_w`) lower bounds on `NIST P-521`. -/
theorem p521_xonly_router_floors_2pow256 :
    (∀ {D : ℕ} {bank : RoutedRatBank p521_p (2 ^ 256)},
      IsXOnlyRouter bank.route →
      bank.SolvesExactECDLP
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
      bank.BranchDegreeLe D →
      (∀ j : Fin (2 ^ 256),
        bank.IsUsedBucket
          (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
          p521_n j →
        tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) →
      2 ^ 262 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 263 ≤ depth) ∧
    (∀ {C : SharedPolyWireCircuit p521_p (2 ^ 256)},
      IsXOnlyRouter C.route →
      C.toRatBank.SolvesExactECDLP
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
      1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree →
      (2 ^ 262 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 263 ≤ depth) ∧
      (C.IsAffine →
        2 ^ 263 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 264 ≤ depth)) := by
  sorry

open Classical in
/-- Unified master bundle combining the generator-averaged `lsb(k)` floors, single-key
`isValidP521XBool` circuit/communication floors, and `B = 2^320` `x`-only rational-bank
(with non-`n`-antisymmetric used branches) and shared-polynomial-wire router floors on literal
`NIST P-521`. -/
theorem track26_p521_unconditional_sweep_master :
    (((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
        (∀ {s : ℕ} (C : Depth2MajCircuit 521 s),
          (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
            C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
              swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
          280000000000000 < s ∧ 2 ^ 48 < s) ∧
        (∀ {s : ℕ} (C : Depth2ThrCircuit 521 s),
          (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
            C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
              swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
          29 ≤ s)).card) ∧
      ((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
        ∀ (F : Fin (2 ^ 343) → Fin (2 ^ 177) → Bool),
          (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 343 177 0,
            F q.1 q.2 = swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 343 * q.2.val)) →
          2 ^ 34 ≤ signRank (boolSignMatrix F)).card)) ∧
    (2 ^ 61 < signRank (p521SplitSignMatrix 396 124) ∧
      2 ^ 62 < signRank (p521SplitSignMatrix 396 125) ∧
      (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 125)),
        P.Computes (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v)) → 63 ≤ P.depth) ∧
      (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
        (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
        86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) ∧
      (∀ (s : ℕ) (C : Depth2ThrCircuit 521 s),
        (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) → 33 ≤ s) ∧
      (∀ (C : TC0Circuit 521 2),
        (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) → 34 ≤ C.size)) ∧
    ((∀ {D : ℕ} {bank : RoutedRatBank p521_p (2 ^ 320)},
        IsXOnlyRouter bank.route →
        bank.SolvesExactECDLP
          (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
        bank.BranchDegreeLe D →
        (∀ j : Fin (2 ^ 320),
          bank.IsUsedBucket
            (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
            p521_n j →
          tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) →
        2 ^ 198 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 199 ≤ depth) ∧
      (∀ {C : SharedPolyWireCircuit p521_p (2 ^ 320)},
        IsXOnlyRouter C.route →
        C.toRatBank.SolvesExactECDLP
          (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
        1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree →
        (2 ^ 198 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 199 ≤ depth) ∧
        (C.IsAffine →
          2 ^ 199 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 200 ≤ depth))) := by
  sorry

end P521Sweep
