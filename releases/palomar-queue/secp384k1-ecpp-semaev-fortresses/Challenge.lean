module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Challenge Interface for `Secp384k1Fortress`

Standalone pure-Mathlib4 statement interface matching `Secp384k1Fortress.Model` verbatim.
All shared definitions, structures, instances, and quotient-ring laws are proved with zero
placeholders; only the 49 headline theorems at the end of this file are left open.
Build `Solution` for the complete kernel-checked proofs and `Audit` to verify declaration
and foundation parity.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace Secp384k1Fortress

open scoped BigOperators Classical

/-! ## 1. Short Weierstrass Elliptic Curves, Coordinates, and Cofactor-1 / Weil Predicates -/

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

/-! ## 2. Exact `j = 0` Curve Specifications (`secp256k1` and Five `secp384k1` Candidates) -/

/-- Algebraic specification of a `j = 0` Weierstrass curve `y² = x³ + b` over `𝔽_p`
with claimed group order `n`, signed Frobenius trace `t = p + 1 - n`, and CM norm witness `s`
satisfying `4p = t² + 3s²`. -/
structure J0CurveParams where
  p : ℕ
  b : ℕ
  n : ℕ
  t : ℤ
  s : ℤ
  deriving DecidableEq, Repr

namespace J0CurveParams

/-- The Mathlib short Weierstrass curve `y² = x³ + b` over `ZMod c.p`. -/
def curve (c : J0CurveParams) : WeierstrassCurve (ZMod c.p) :=
  ⟨0, 0, 0, 0, (c.b : ZMod c.p)⟩

/-- Signed order of twist `E₀` (the curve itself): `p + 1 - t`. -/
def twistE0 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 - c.t

/-- Signed order of the quadratic twist `E₃`: `p + 1 + t`. -/
def twistE3 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 + c.t

/-- Signed order of sextic twist `E₁`: `p + 1 - (t + 3s) / 2`. -/
def twistE1 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 - (c.t + 3 * c.s) / 2

/-- Signed order of sextic twist `E₅`: `p + 1 - (t - 3s) / 2`. -/
def twistE5 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 - (c.t - 3 * c.s) / 2

/-- Signed order of cubic twist `E₂`: `p + 1 + (t + 3s) / 2`. -/
def twistE2 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 + (c.t + 3 * c.s) / 2

/-- Signed order of cubic twist `E₄`: `p + 1 + (t - 3s) / 2`. -/
def twistE4 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 + (c.t - 3 * c.s) / 2

/-- Natural-number quadratic twist order `E₃ = 2(p + 1) - n`. -/
def quadTwistOrder (c : J0CurveParams) : ℕ := 2 * (c.p + 1) - c.n

/-- Natural-number sextic twist `E₁` order `twistE1.toNat`. -/
def sexticTwistE1Nat (c : J0CurveParams) : ℕ := c.twistE1.toNat

end J0CurveParams

/-- Core algebraic validity predicate for a `J0CurveParams` record. -/
def AlgebraicCoreValid (c : J0CurveParams) : Prop :=
  c.p % 12 = 7 ∧
  c.b % c.p ≠ 0 ∧
  c.n ≠ c.p ∧
  c.t = (c.p : ℤ) + 1 - (c.n : ℤ) ∧
  4 * (c.p : ℤ) = c.t ^ 2 + 3 * c.s ^ 2 ∧
  c.p + 1 + 2 * Nat.sqrt c.p < 2 * c.n

/-- Canonical minimal GLV parameters `(β, λ)` for a `j = 0` curve. -/
structure GLVParams where
  beta : ℕ
  lam : ℕ
  deriving DecidableEq, Repr

/-- Verification predicate for GLV cube roots of unity `β ∈ 𝔽_p` and `λ ∈ 𝔽_n`. -/
def GLVCubeRootValid (c : J0CurveParams) (g : GLVParams) : Prop :=
  (g.beta ^ 3 % c.p = 1 ∧ g.beta % c.p ≠ 1 ∧ (g.beta ^ 2 + g.beta + 1) % c.p = 0) ∧
  (g.lam ^ 3 % c.n = 1 ∧ g.lam % c.n ≠ 1 ∧ (g.lam ^ 2 + g.lam + 1) % c.n = 0) ∧
  ((g.beta : ZMod c.p) ^ 3 = 1 ∧ (g.beta : ZMod c.p) ≠ 1 ∧
    (g.beta : ZMod c.p) ^ 2 + (g.beta : ZMod c.p) + 1 = 0) ∧
  ((g.lam : ZMod c.n) ^ 3 = 1 ∧ (g.lam : ZMod c.n) ≠ 1 ∧
    (g.lam : ZMod c.n) ^ 2 + (g.lam : ZMod c.n) + 1 = 0)

/-- Bitcoin's 256-bit `secp256k1` (`p = 2^256 - 2^32 - 977`, `b = 7`). -/
def secp256k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
  b := 7
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
  t := 0x14551231950b75fc4402da1722fc9baef
  s := 0xe4437ed6010e88286f547fa90abfe4c3

/-- `callebtc/secp384k1` (`p = 2^384 - 25454517`, `b = 10`). -/
def callebtc384k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE7B984B
  b := 10
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE86E734718D057D608E6711619496B4993B7DDDC71B3D1467
  t := 0x17918cb8e72fa829f7198ee9e6b694b66c4822238e33e83e5
  s := 0xc7f39dec4ac71177d943d2b00d532c63d045304ad6b77699

/-- `Roasbeef/secp384k1 (Main)` (`p = 2^384 - 225114369`, `b = 7`). -/
def roasbeefMain384k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF29506FF
  b := 7
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE267AD6B9071C17330362EA374CBD1D5136432C91592E0C71
  t := 0x1d9852946f8e3e8ccfc9d15c8b342e2aec9bcd36e9966fa8f
  s := 0x706e83756048d046513ee92df4188392689ec0fea9efbffd

/-- `Roasbeef Smallest-c` (`p = 2^384 - 464289`, `b = 7`). -/
def roasbeefSmallC384k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF8EA5F
  b := 7
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFB9507B9C95E5C43BDCA695014908513BAC3F5F316D7B5103
  t := 0x46af84636a1a3bc423596afeb6f7aec453c0a0ce927d995d
  s := 0x124c5cf02b7a68b4e856df0c36785a7e11b5cf14f925b20d7

/-- `Roasbeef Twist-Optimal b=11` (`p = 2^384 - 3474933`, `b = 11`). -/
def roasbeefTwistOptB11 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFCAFA0B
  b := 11
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF543C2D2AD7E2C5DBDE01406EB73896C9BE6B508B0374D0D1
  t := 0xabc3d2d5281d3a2421febf9148c769364194af74fc56293b
  s := 0x11678f60974f58eced6debf09a4f412b7514623f6d47f6df9

/-- `Roasbeef Lean-Certified` (`p = 2^384 - 2^192 - 7036553`, `b = 7`, negative trace `t < 0`). -/
def roasbeefLeanCert384k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF94A177
  b := 7
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF1232A9EB53D369B8824641EC31FA9028AB47EA7B46F762DD
  t := -0x1232a9eb53d369b8824641ec31fa9028ab47ea7b4762c165
  s := 0x1276aa3d77a031d71d59eca08bc8fa8713e6496d3d2042e01

/-- All five 384-bit `secp384k1` candidates. -/
def allSecp384k1Candidates : List J0CurveParams :=
  [callebtc384k1, roasbeefMain384k1, roasbeefSmallC384k1, roasbeefTwistOptB11, roasbeefLeanCert384k1]

/-- Minimal GLV cube-root parameters for `Roasbeef Twist-Optimal b=11`. -/
def glvRoasbeefTwistOptB11 : GLVParams where
  beta := 0x42345ce2f70902824bab8887bf21a7b56f2b89a3a7db994f769a8fbaea75977c9fcadac3ff86c484ead9d8027a35a0a9
  lam  := 0xa745e34131e1548dc2c3914390f447cb1d1f901587fdb91df95045018fe3193074f796f78e1563e183351a5edff16839

/-- Exact 220-bit quadratic-twist prime quotient of `secp256k1`'s `E₃`. -/
def secp256k1_q_twist : ℕ :=
  1013176677300131846900870239606035638738100997248092069256697437031

/-- Exact 383-bit quadratic-twist prime quotient of `callebtc/secp384k1`'s `E₃`. -/
def qTwCallebtc : ℕ :=
  0x555555555555555555555555555555555555555555555555d30843da265380dfd0884f8a23cdc3ccec2b60bda0935ebb

/-- Exact 383-bit quadratic-twist prime quotient of `Roasbeef Main`'s `E₃`. -/
def qTwRoasbeefMain : ℕ :=
  0x555555555555555555555555555555555555555555555555f32c6317a84bf84454345c983bc0f63a433ef124d9540085

/-- Exact 381-bit quadratic-twist prime quotient of `Roasbeef Smallest-c`'s `E₃`. -/
def qTwRoasbeefSmallC : ℕ :=
  0x1c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c7244c640b0bca06a403ed7daa861b85324231d8fa820d2b15

/-- Exact 383-bit quadratic-twist prime quotient of `Roasbeef Twist-Optimal b=11`'s `E₃`. -/
def qTwRoasbeefTwistOpt : ℕ :=
  0x5555555555555555555555555555555555555555555555558e969b9c62b468b6b5ff95306d97cdbcc086e526feb5b66d

/-- Exact 367-bit quadratic-twist prime quotient of `Roasbeef Lean-Certified`'s `E₃`. -/
def qTwRoasbeefLeanCert : ℕ :=
  0x68a4763a300365d716c3af1c3e8bed3a9f9ac7eb23f74eb62dbdded99c444e070cf83f811a41d1d195a7d5bd3f7b

/-- Exact 279-bit sextic-twist `E₁` prime quotient of `callebtc/secp384k1`. -/
def q_calle_E1 : ℕ :=
  0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e67

/-- Exact 373-bit large prime factor of `roasbeefTwistOptB11.n - 1`. -/
def q373_twistOpt : ℕ :=
  0x1bdd2b899406f74ae26501bdd2b899406f74ae26501bdd2b76e1fa779a1c2a6f01863b42097e5296d44a5fd7671fdf

/-- Exact 333-bit large prime factor of `roasbeefLeanCert384k1.n - 1`. -/
def q333_leanCert : ℕ :=
  9617164646824619166095779583336927625023559635819942655277338272555619476217081914292673686176262571

/-- Cheon auxiliary-input discrete-log complexity bound `⌊√(n / d)⌋ + ⌊√d⌋`. -/
def cheonCost (n d : ℕ) : ℕ := Nat.sqrt (n / d) + Nat.sqrt d

/-- Cheon `d`-SDH complexity bound `⌊√(n / d)⌋ + d`. -/
def cheonSDHCost (n d : ℕ) : ℕ := Nat.sqrt (n / d) + d

/-- Witnessed `125.72`-bit smooth divisor of `callebtc384k1.n - 1`. -/
def d_calle_nm1 : ℕ :=
  2 * 3 * 5 * 19 * 15013 * 22720843 * 13349669693 * 26979815348047

/-- Concrete base-point coordinates `(x, y)` for all five 384-bit `secp384k1` candidates. -/
def G_roasbeefTwistOptB11_x : ℕ := 2
def G_roasbeefTwistOptB11_y : ℕ :=
  37397767809809652435105539740328135431233953391504884757485441989259737835337178682533918210135092104262620844329686

def G_callebtc384k1_x : ℕ := 4
def G_callebtc384k1_y : ℕ :=
  28932986600017644490200587387526711123108215001712462470246128541483392391400910083434324393245392184325488523663774

def G_roasbeefMain384k1_x : ℕ := 1
def G_roasbeefMain384k1_y : ℕ :=
  17975744290029213815715105434958535767101911572365327988921988694619131859710015433378175485883633793802613942059109

def G_roasbeefSmallC384k1_x : ℕ := 1
def G_roasbeefSmallC384k1_y : ℕ :=
  20924534958079118229131144727685246713555654155708200500522120923988119801041094985296381470855521303356327350358634

def G_roasbeefLeanCert384k1_x : ℕ := 1
def G_roasbeefLeanCert384k1_y : ℕ :=
  27037821426199888100854561441390860832971296556430328211659819838715460219727018472406154129671943173703436054020994

theorem roasbeefTwistOptB11_n_ne_zero : roasbeefTwistOptB11.n ≠ 0 := by decide
theorem callebtc384k1_n_ne_zero : callebtc384k1.n ≠ 0 := by decide
theorem roasbeefMain384k1_n_ne_zero : roasbeefMain384k1.n ≠ 0 := by decide
theorem roasbeefSmallC384k1_n_ne_zero : roasbeefSmallC384k1.n ≠ 0 := by decide
theorem roasbeefLeanCert384k1_n_ne_zero : roasbeefLeanCert384k1.n ≠ 0 := by decide

instance instNeZeroRoasbeefTwistOptB11N : NeZero roasbeefTwistOptB11.n := ⟨roasbeefTwistOptB11_n_ne_zero⟩
instance instNeZeroCallebtc384k1N : NeZero callebtc384k1.n := ⟨callebtc384k1_n_ne_zero⟩
instance instNeZeroRoasbeefMain384k1N : NeZero roasbeefMain384k1.n := ⟨roasbeefMain384k1_n_ne_zero⟩
instance instNeZeroRoasbeefSmallC384k1N : NeZero roasbeefSmallC384k1.n := ⟨roasbeefSmallC384k1_n_ne_zero⟩
instance instNeZeroRoasbeefLeanCert384k1N : NeZero roasbeefLeanCert384k1.n := ⟨roasbeefLeanCert384k1_n_ne_zero⟩

/-- Predicate asserting that `c.p` is prime, `(px, py)` is a nonsingular affine point `G` on
`c.curve` over `ZMod c.p`, and `c.n • G = 0`. -/
def HasOrderMultiplePoint (c : J0CurveParams) (px py : ℕ) : Prop :=
  ∃ (hp : Fact c.p.Prime),
    letI : Fact c.p.Prime := hp
    ∃ (hns : c.curve.toAffine.Nonsingular (px : ZMod c.p) (py : ZMod c.p)),
      c.n • (WeierstrassCurve.Affine.Point.some (px : ZMod c.p) (py : ZMod c.p) hns) = 0

/-- Predicate asserting that `c.p` is prime and `(px, py)` is a nonsingular generator `G` on
`c.curve` over `ZMod c.p` with exact order `c.n`, cofactor `h = 1`, `#E(𝔽_p) = c.n`, `⟨G⟩ = ⊤`,
and bijection `x ↦ x.val • G : ZMod c.n ≃ E(𝔽_p)`. -/
def HasCofactorOneGenerator (c : J0CurveParams) [NeZero c.n] (px py : ℕ) : Prop :=
  ∃ (hp : Fact c.p.Prime),
    letI : Fact c.p.Prime := hp
    ∃ (hns : c.curve.toAffine.Nonsingular (px : ZMod c.p) (py : ZMod c.p)),
      let G : c.curve.toAffine.Point := .some (px : ZMod c.p) (py : ZMod c.p) hns
      c.n • G = 0 ∧
      addOrderOf G = c.n ∧
      (AddSubgroup.zmultiples G).index = 1 ∧
      Fintype.card c.curve.toAffine.Point = c.n ∧
      AddSubgroup.zmultiples G = ⊤ ∧
      Function.Bijective (fun x : ZMod c.n => x.val • G)

/-- Predicate asserting that `p` is prime and `(px, py)` is a nonsingular point `G` of exact order
`n` on the prime-field short Weierstrass curve `y² = x³ + a x + b` with `#E(𝔽_p) = n`. -/
def HasShortWeierstrassCofactorOne (p n : ℕ) (a b : ZMod p) (px py : ℕ) : Prop :=
  ∃ (hp : Fact p.Prime),
    letI : Fact p.Prime := hp
    ∃ (hns : (shortWeierstrass a b).toAffine.Nonsingular (px : ZMod p) (py : ZMod p)),
      let G : (shortWeierstrass a b).toAffine.Point := .some (px : ZMod p) (py : ZMod p) hns
      addOrderOf G = n ∧
      Fintype.card (shortWeierstrass a b).toAffine.Point = n

/-- Predicate asserting that `p` is prime, `(px, py)` is a nonsingular point `G` on
`y² = x³ + a x + b` over `ZMod p`, and the additive exponential sum over `k ∈ (ℤ/nℤ) \ {0}`
satisfies the sharp Weil bound `≤ 4 √p` (for `η ≠ 0`) and `≤ 3 √p` (for `η = 0, ξ ≠ 0`). -/
def SatisfiesSharpWeil (p n : ℕ) [NeZero n] (a b : ZMod p) (px py : ℕ) : Prop :=
  ∃ (hp : Fact p.Prime),
    letI : Fact p.Prime := hp
    ∃ (hns : (shortWeierstrass a b).toAffine.Nonsingular (px : ZMod p) (py : ZMod p)),
      let G : (shortWeierstrass a b).toAffine.Point := .some (px : ZMod p) (py : ZMod p) hns
      ∀ (ξ η : ZMod p), ξ ≠ 0 ∨ η ≠ 0 →
        ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            Complex.exp (2 * Real.pi * Complex.I *
              ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) /
              (p : ℂ))‖ ≤
          if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ)

/-! ## 3. Exact `NIST P-521` (`secp521r1`) Curve Parameters, Seed Map, and Ideal 2D Coset QFT -/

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

/-- Exact Frobenius trace of `NIST P-521`: `t = p + 1 - n`. -/
def p521_trace : ℤ := (p521_p : ℤ) + 1 - (p521_n : ℤ)

/-- Exact 461-bit largest prime cofactor `q_twist` of `NIST P-521`'s quadratic twist. -/
def p521_q_twist : ℕ :=
  4425519345383052063960940216361212373866754693415047924167660586115655637650866586571630996155993224198113180285273286296779187895872675299

/-- Exact 391-bit largest prime factor of `p521_n - 1`. -/
def p521_nm1_p391 : ℕ :=
  3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943

/-- Exact 64-bit prime factor of `p521_q_twist - 1`. -/
def p521_qtw_m1_q64 : ℕ := 17135746471159402007

/-- Exact 365-bit largest prime factor of `p521_q_twist - 1`. -/
def p521_qtw_m1_q365 : ℕ :=
  47716642847388603226104223354209414189556555247849502674268334773983198941519327053502864208242917247537154897

/-- Exact 277-bit largest prime factor of `|D| = 4 * p521_p - (p521_p + 1 - p521_n)^2`. -/
def p521_cm_q277 : ℕ :=
  138298652747358842965743345485413771865912754372429546592626819314973080829589786121

theorem p521_n_ne_zero : p521_n ≠ 0 := by decide
theorem p521_q_twist_ne_zero : p521_q_twist ≠ 0 := by decide

instance instNeZeroP521N : NeZero p521_n := ⟨p521_n_ne_zero⟩
instance instNeZeroP521QTwist : NeZero p521_q_twist := ⟨p521_q_twist_ne_zero⟩

/-- Published 160-bit NIST `P-521` seed `d09e8800291cb85396cc6717393284aaa0da64ba`. -/
def p521_seed_bytes_nat : ℕ := 0xD09E8800291CB85396CC6717393284AAA0DA64BA

/-- Exact POSIX `drand48` 48-bit LCG step `x ↦ (0x5DEECE66D * x + 0xB) mod 2^48`. -/
def drand48Step (x : ℕ) : ℕ := (0x5DEECE66D * x + 0xB) % 2 ^ 48

/-- Extract `n` big-endian top-8-bit bytes from iterating `drand48Step`. -/
def drand48BytesNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, x, acc =>
    let x' := drand48Step x
    drand48BytesNat n x' (acc * 256 + x' / 2 ^ 40)

/-- Canonical additive character `e(x / n) = exp(2πi · x.val / n)` on `ZMod n`. -/
noncomputable def zmodChar (n : ℕ) [NeZero n] (x : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (n : ℂ))

/-- Exact 2D coset-QFT amplitude of ideal Shor period finding for secret key `k : ZMod n`. -/
noncomputable def shorCosetQft2D (n : ℕ) [NeZero n] (k r c d : ZMod n) : ℂ :=
  ((n : ℝ) * Real.sqrt (n : ℝ) : ℂ)⁻¹ *
    ∑ b : ZMod n, zmodChar n (c * (r - b * k) + d * b)

/-- Roetteler–Naehrig–Svore–Lauterberg (2017) logical-qubit count `9 b + 2 ⌈log₂ b⌉ + 10`. -/
def rnslLogicalQubits (b ceilLog2b : ℕ) : ℕ := 9 * b + 2 * ceilLog2b + 10

/-! ## 4. Orbit-Equivariant Generic Group Model (`GLV-6` & Plain `m = 1`) and AI-GGM -/

/-- The 6 elements `![1, -1, ω, -ω, ω², -ω²]` generated by negation and a cube root of unity `ω`. -/
def glvElem {N : ℕ} (ω : ZMod N) : Fin 6 → ZMod N :=
  ![1, -1, ω, -ω, ω ^ 2, -(ω ^ 2)]

/-- Orbit-collision observation returned when a new handle is compared against `0`
and against all `k` prior handles under all `m` free multipliers. -/
structure OrbitObs (k m : ℕ) where
  isZero : Bool
  hits : Fin k → Fin m → Bool
  deriving DecidableEq

/-- Concrete orbit-collision observation on scalar values `vals : Fin k → ZMod N` and `v`. -/
def orbitObs {N m k : ℕ} (mults : Fin m → ZMod N) (vals : Fin k → ZMod N) (v : ZMod N) :
    OrbitObs k m where
  isZero := decide (v = 0)
  hits := fun j g => decide (v = mults g * vals j)

/-- Adaptive `OrbitTree`: holds `k` group handles with `rem` remaining group-operation queries. -/
inductive OrbitTree (N m : ℕ) (Out : Type) : ℕ → ℕ → Type where
  | done {k : ℕ} (out : Out) : OrbitTree N m Out k 0
  | step {k rem : ℕ}
      (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
      (next : OrbitObs k m → OrbitTree N m Out (k + 1) rem) :
      OrbitTree N m Out k (rem + 1)

/-- Execute an `OrbitTree` on scalar handle values `vals : Fin k → ZMod N`. -/
def OrbitTree.run {N m : ℕ} (mults : Fin m → ZMod N) {Out : Type} :
    ∀ {k rem : ℕ}, (Fin k → ZMod N) → OrbitTree N m Out k rem → Out
  | _, 0, _, .done out => out
  | _, _ + 1, vals, .step c₀ coeffs next =>
      let v : ZMod N := c₀ + ∑ j : Fin _, coeffs j * vals j
      (next (orbitObs mults vals v)).run mults (Fin.snoc vals v)

/-- Adaptive `q`-query orbit-equivariant generic adversary over `ZMod N`. -/
structure OrbitGenericAdv (N m q : ℕ) where
  tree : OrbitObs 1 m → OrbitTree N m (ZMod N) 2 q

/-- Run an `OrbitGenericAdv` on secret scalar `x : ZMod N`. -/
def OrbitGenericAdv.run {N m q : ℕ} (mults : Fin m → ZMod N) (A : OrbitGenericAdv N m q)
    (x : ZMod N) : ZMod N :=
  (A.tree (orbitObs mults ![1] x)).run mults ![1, x]

/-- Exact number of secrets `x : ZMod N` solved by `A`. -/
def orbitWinCount {N m q : ℕ} [NeZero N] (mults : Fin m → ZMod N)
    (A : OrbitGenericAdv N m q) : ℕ :=
  (Finset.univ.filter fun x : ZMod N => A.run mults x = x).card

/-- GLV-6 orbit-equivariant `q`-query generic adversary (`m = 6`). -/
abbrev GLVGenericAdv (N q : ℕ) := OrbitGenericAdv N 6 q

/-- Number of secrets `x : ZMod N` solved by a `GLVGenericAdv` under `G₆ = {±1, ±ω, ±ω²}`. -/
def glvWinCount {N q : ℕ} [NeZero N] (ω : ZMod N) (A : GLVGenericAdv N q) : ℕ :=
  orbitWinCount (glvElem ω) A

/-- Plain (non-GLV) `q`-query generic adversary in the identical affine-query model (`m = 1`). -/
abbrev PlainGenericAdv (N q : ℕ) := OrbitGenericAdv N 1 q

/-- Number of secrets `x : ZMod N` solved by a `PlainGenericAdv` (`G₁ = {1}`). -/
def plainWinCount {N q : ℕ} [NeZero N] (A : PlainGenericAdv N q) : ℕ :=
  orbitWinCount ![1] A

/-- Deterministic labeled generic algorithm with `k` handles and `rem` remaining queries. -/
inductive GenericTree (N : ℕ) (L Out : Type) : ℕ → ℕ → Type where
  | done {k : ℕ} (out : Out) : GenericTree N L Out k 0
  | step {k rem : ℕ}
      (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
      (next : L → GenericTree N L Out (k + 1) rem) :
      GenericTree N L Out k (rem + 1)

/-- Execute a `GenericTree` against encoding bijection `σ : ZMod N ≃ L`. -/
def GenericTree.run {N : ℕ} {L Out : Type} {k rem : ℕ}
    (σ : ZMod N ≃ L) (vals : Fin k → ZMod N) : GenericTree N L Out k rem → Out
  | .done out => out
  | .step c₀ coeffs next =>
      let v : ZMod N := c₀ + ∑ j : Fin k, coeffs j * vals j
      (next (σ v)).run σ (Fin.snoc vals v)

/-- Auxiliary-Input Generic Group Model (AI-GGM) adversary with `S`-bit preprocessing advice
and `T` online group operations over `ZMod N` with label space `L`. -/
structure AIGenericAdversary (N : ℕ) (L : Type) (S T : ℕ) where
  preprocess : (ZMod N ≃ L) → Fin (2 ^ S)
  online : Fin (2 ^ S) → L → L → GenericTree N L (ZMod N) 2 T

/-- Run the online phase of an `AIGenericAdversary`. -/
def runOnline {N : ℕ} {L : Type} {S T : ℕ} (A : AIGenericAdversary N L S T)
    (a : Fin (2 ^ S)) (σ : ZMod N ≃ L) (x : ZMod N) : ZMod N :=
  (A.online a (σ 1) (σ x)).run σ ![1, x]

/-- Number of challenges `x : ZMod N` solved by `online a` under encoding `σ`. -/
noncomputable def onlineWinCount {N : ℕ} [NeZero N] {L : Type} {S T : ℕ}
    (A : AIGenericAdversary N L S T) (a : Fin (2 ^ S)) (σ : ZMod N ≃ L) : ℕ :=
  open Classical in
  (Finset.univ.filter fun x : ZMod N => runOnline A a σ x = x).card

/-- Total winning `(σ, x)` pairs across all encodings `σ : ZMod N ≃ L` and challenges `x : ZMod N`. -/
noncomputable def aiTotalWinCount {N : ℕ} [NeZero N] {L : Type} [Fintype L] [DecidableEq L]
    {S T : ℕ} (A : AIGenericAdversary N L S T) : ℕ :=
  ∑ σ : (ZMod N ≃ L), onlineWinCount A (A.preprocess σ) σ

/-! ## 5. Semaev Summation Polynomials `S₃` and `S₄` and `NIST P-521` Rank-5 Nodes/Weights -/

/-- Exact 3rd Semaev summation polynomial `S₃(a, b; x₁, x₂, x₃)` for `y² = x³ + a x + b`. -/
def semaevS3 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) : R :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2 - 2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b) * x₃ +
    (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)

/-- Quadratic coefficients `(A, B, C)` of `S₃(a, b; x₁, x₂, x₃) = A x₃² + B x₃ + C`. -/
def semaevS3A {R : Type*} [CommRing R] (x₁ x₂ : R) : R := (x₁ - x₂) ^ 2
def semaevS3B {R : Type*} [CommRing R] (a b x₁ x₂ : R) : R :=
  -2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b)
def semaevS3C {R : Type*} [CommRing R] (a b x₁ x₂ : R) : R :=
  (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)

/-- Five rational Waring nodes `s₁, …, s₅ ∈ 𝔽_{p₅₂₁}` for `NIST P-521`'s `S₃`. -/
def p521S3Node (i : Fin 5) : ℕ :=
  match i with
  | 0 => 0x0
  | 1 => 0x1
  | 2 => 0x2
  | 3 => 0x1d2dcd2991fd4df9af141ebfeba1b23c95c68b9b60cf1211121ff8f52f953481f7a68992a55e7a0f9ee47784f1357352e26b23c488a625c6dbc103226480334bb0e
  | 4 => 0x1bf3311b7b0b885b4bd423a866b9d3ce65af77dbb5f473eb0bc5124d37788f0c6b65d21a8d5f8b1d41841a93602e0f8a6aa142fde47fabc87f795d7b625c6a69256

/-- Five rational Waring weights `w₁, …, w₅ ∈ 𝔽_{p₅₂₁}` for `NIST P-521`'s `S₃`. -/
def p521S3Weight (i : Fin 5) : ℕ :=
  match i with
  | 0 => 0x50c8be91de41fe94e0f57596b216a383800eadc3fc9749e14fd7c650f4f35b9be97e984ea49db4703e3ef7391bfb0aab0e9cabde3ff8d7989cefa0b266b5e657f6
  | 1 => 0x8362bc1186a0bc6f883ab284ff41dfe24fbec04583d538ebd82b8dbcdb3c99fe12d2d76b437ce86203e7c8ef54c3598cf64c3b7cfc99d732772fe12f8345f3346e
  | 2 => 0x10f66bb6e49874c158e146af4bdd15cee74ae585eba8b1e853fc545e3cf90a1ec9c0440d9d9533d55e3cf5dc4eb97e98b934cc0e8aabd4daa587913b6f15b4bf765
  | 3 => 0x190a0df39481b582e307fc19343e9d90fe7eabd5c8a299337d4193d9740a498ae9bed708114fc8a38870b62ec922ec4e1b954ae7ae771e573f56b6e76c64603d4b6
  | 4 => 0x8bcceab5097aa0b7d83bab5c4cec469bd3997c3b3adecb75c41e28771f9acfcacbbcdeeb29959b9f52fe7f26117aed5aae75a941313e1e169dfbfbf05e62d6a77f

/-- Exact resultant of two quadratics `A₁ z² + B₁ z + C₁` and `A₂ z² + B₂ z + C₂` in `z`. -/
def quadResultant {R : Type*} [CommRing R] (A₁ B₁ C₁ A₂ B₂ C₂ : R) : R :=
  (A₁ * C₂ - A₂ * C₁) ^ 2 - (A₁ * B₂ - A₂ * B₁) * (B₁ * C₂ - B₂ * C₁)

/-- Exact 4th Semaev summation polynomial `S₄(a, b; x₁, x₂, x₃, x₄) = Res_z(S₃(x₁, x₂, z), S₃(x₃, x₄, z))`. -/
def semaevS4 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ : R) : R :=
  quadResultant
    (semaevS3A x₁ x₂) (semaevS3B a b x₁ x₂) (semaevS3C a b x₁ x₂)
    (semaevS3A x₃ x₄) (semaevS3B a b x₃ x₄) (semaevS3C a b x₃ x₄)

/-- Generic quartic coefficients `(c₄, c₃, c₂, c₁, c₀)` of `Res_z(A z² + B z + C, S₃(x₃, x₄, z))` in `x₃`. -/
def semaevS4GenCoeffs {R : Type*} [CommRing R] (a b x₄ A B C : R) : R × R × R × R × R :=
  let a2 := (1 : R)
  let a1 := -2 * x₄
  let a0 := x₄ ^ 2
  let b2 := -2 * x₄
  let b1 := -2 * (x₄ ^ 2 + a)
  let b0 := -2 * a * x₄ - 4 * b
  let c2 := x₄ ^ 2
  let c1 := -2 * a * x₄ - 4 * b
  let c0 := a ^ 2 - 4 * b * x₄
  let p2 := A * c2 - C * a2
  let p1 := A * c1 - C * a1
  let p0 := A * c0 - C * a0
  let q2 := A * b2 - B * a2
  let q1 := A * b1 - B * a1
  let q0 := A * b0 - B * a0
  let r2 := B * c2 - C * b2
  let r1 := B * c1 - C * b1
  let r0 := B * c0 - C * b0
  (p2 ^ 2 - q2 * r2,
   2 * p2 * p1 - (q2 * r1 + q1 * r2),
   p1 ^ 2 + 2 * p2 * p0 - (q2 * r0 + q1 * r1 + q0 * r2),
   2 * p1 * p0 - (q1 * r0 + q0 * r1),
   p0 ^ 2 - q0 * r0)

/-- Exact quartic coefficients `(c₄, c₃, c₂, c₁, c₀)` of `S₄(a, b; x₁, x₂, x₃, x₄)` in `x₃`. -/
def semaevS4Coeffs {R : Type*} [CommRing R] (a b x₁ x₂ x₄ : R) : R × R × R × R × R :=
  semaevS4GenCoeffs a b x₄ (semaevS3A x₁ x₂) (semaevS3B a b x₁ x₂) (semaevS3C a b x₁ x₂)

/-- Exact discriminant of a quartic `c₄ X⁴ + c₃ X³ + c₂ X² + c₁ X + c₀`. -/
def quarticDisc {R : Type*} [CommRing R] (c₄ c₃ c₂ c₁ c₀ : R) : R :=
  256 * c₄ ^ 3 * c₀ ^ 3 - 192 * c₄ ^ 2 * c₃ * c₁ * c₀ ^ 2 - 128 * c₄ ^ 2 * c₂ ^ 2 * c₀ ^ 2 +
  144 * c₄ ^ 2 * c₂ * c₁ ^ 2 * c₀ - 27 * c₄ ^ 2 * c₁ ^ 4 + 144 * c₄ * c₃ ^ 2 * c₂ * c₀ ^ 2 -
  6 * c₄ * c₃ ^ 2 * c₁ ^ 2 * c₀ - 80 * c₄ * c₃ * c₂ ^ 2 * c₁ * c₀ + 18 * c₄ * c₃ * c₂ * c₁ ^ 3 +
  16 * c₄ * c₂ ^ 4 * c₀ - 4 * c₄ * c₂ ^ 3 * c₁ ^ 2 - 27 * c₃ ^ 4 * c₀ ^ 2 +
  18 * c₃ ^ 3 * c₂ * c₁ * c₀ - 4 * c₃ ^ 3 * c₁ ^ 3 - 4 * c₃ ^ 2 * c₂ ^ 3 * c₀ +
  c₃ ^ 2 * c₂ ^ 2 * c₁ ^ 2

/-- Generic Ferrari resolvent root of `Res_z(A z² + B z + C, S₃(x₃, w, z))` in terms of `(A, B, C)`. -/
def semaevS4GenResolventRoot {R : Type*} [CommRing R] (a b w A B C : R) : R :=
  let p2 := w ^ 2
  let p1 := -(2 * a * w + 4 * b)
  let p0 := a ^ 2 - 4 * b * w
  2 * p2 * C ^ 2 + (-2 * w * p2 + p1) * (-B * C) + (w ^ 2 * p2 + p0) * (B ^ 2 - 2 * A * C) +
    (-2 * w * p1) * (2 * A * C) + (w ^ 2 * p1 - 2 * w * p0) * (-A * B) + 2 * w ^ 2 * p0 * A ^ 2

/-- Explicit symmetric polynomial root `θ(u, v; w)` of the Ferrari resolvent cubic of `S₄`. -/
def semaevS4ResolventRoot {R : Type*} [CommRing R] (a b u v w : R) : R :=
  semaevS4GenResolventRoot a b w (semaevS3A u v) (semaevS3B a b u v) (semaevS3C a b u v)

/-! ## 6. Mixed-Radix Quotient Polynomial Algebra `BoxAlg` & Dynamic Polynomial Calculus -/

/-- Multi-index in the mixed-radix box `∏ i, Fin (B i)`. -/
abbrev BoxIdx {n : ℕ} (B : Fin n → ℕ) := ∀ i : Fin n, Fin (B i)

/-- Truncated polynomial in `R_B = K[y₁, …, yₙ] / ⟨yᵢ^{B i}⟩` stored by coefficients. -/
abbrev BoxPoly (K : Type*) {n : ℕ} (B : Fin n → ℕ) := BoxIdx B → K

/-- Total degree of a box multi-index `e`. -/
def boxDeg {n : ℕ} {B : Fin n → ℕ} (e : BoxIdx B) : ℕ :=
  ∑ i : Fin n, (e i).val

/-- Coordinate-`i` decrement of a multi-index `e` (when `0 < (e i).val`). -/
def boxDec {n : ℕ} {B : Fin n → ℕ} (e : BoxIdx B) (i : Fin n) (h : 0 < (e i).val) : BoxIdx B :=
  Function.update e i ⟨(e i).val - 1, by have := (e i).isLt; omega⟩

/-- Coordinate-`i` increment of a multi-index `e` (when `(e i).val + 1 < B i`). -/
def boxInc {n : ℕ} {B : Fin n → ℕ} (e : BoxIdx B) (i : Fin n) (h : (e i).val + 1 < B i) : BoxIdx B :=
  Function.update e i ⟨(e i).val + 1, h⟩

/-- Zero multi-index in `BoxIdx B`. -/
def boxZero {n : ℕ} {B : Fin n → ℕ} (hB : ∀ i, 1 ≤ B i) : BoxIdx B :=
  fun i => ⟨0, by have := hB i; omega⟩

/-- Weighted degree-1 shift operator on `BoxPoly K B`. -/
def wRaiseOp {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (w : Fin n → K) (f : BoxPoly K B) : BoxPoly K B :=
  fun e => ∑ i : Fin n, if h : 0 < (e i).val then w i * f (boxDec e i h) else 0

/-- Multi-block index across `t` variable blocks. -/
abbrev MBoxIdx {t : ℕ} {k : Fin t → ℕ} (B : ∀ a : Fin t, Fin (k a) → ℕ) :=
  ∀ a : Fin t, BoxIdx (B a)

/-- Multi-block truncated polynomial across `t` variable blocks. -/
abbrev MBoxPoly (K : Type*) {t : ℕ} {k : Fin t → ℕ} (B : ∀ a : Fin t, Fin (k a) → ℕ) :=
  MBoxIdx B → K

/-- Block-`a` weighted degree-1 shift operator on `MBoxPoly K B`. -/
def mRaiseOp {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (w : ∀ a : Fin t, Fin (k a) → K) (a : Fin t) (f : MBoxPoly K B) : MBoxPoly K B :=
  fun e => wRaiseOp (w a) (fun x => f (Function.update e a x)) (e a)

/-- Zero multi-index across `t` blocks. -/
def mBoxZero {t : ℕ} {k : Fin t → ℕ} {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (hB : ∀ a i, 1 ≤ B a i) : MBoxIdx B :=
  fun a => boxZero (hB a)

/-- Unit delta polynomial in `MBoxPoly K B`. -/
def mBoxDelta {K : Type*} [Zero K] [One K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (e₀ : MBoxIdx B) : MBoxPoly K B :=
  fun e => if e = e₀ then 1 else 0

/-- Constant `1` polynomial in `MBoxPoly K B`. -/
def mBoxOne {K : Type*} [Zero K] [One K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i) : MBoxPoly K B :=
  mBoxDelta (mBoxZero hB)

/-- Total degree of a multi-block index `e`. -/
def mBoxTotalDeg {t : ℕ} {k : Fin t → ℕ} {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (e : MBoxIdx B) : ℕ :=
  ∑ a : Fin t, boxDeg (e a)

/-- Decrement coordinate `(a, j)` in a multi-block index `e`. -/
def mBoxDec {t : ℕ} {k : Fin t → ℕ} {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (e : MBoxIdx B) (a : Fin t) (j : Fin (k a)) (h : 0 < (e a j).val) : MBoxIdx B :=
  Function.update e a (boxDec (e a) j h)

/-- Increment coordinate `(a, j)` in a multi-block index `e`. -/
def mBoxInc {t : ℕ} {k : Fin t → ℕ} {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (e : MBoxIdx B) (a : Fin t) (j : Fin (k a)) (h : (e a j).val + 1 < B a j) : MBoxIdx B :=
  Function.update e a (boxInc (e a) j h)

/-- Set coordinate `(a, j)` to its top digit `B a j - 1`. -/
def mBoxTop {t : ℕ} {k : Fin t → ℕ} {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (hB : ∀ a i, 1 ≤ B a i) (e : MBoxIdx B) (a : Fin t) (j : Fin (k a)) : MBoxIdx B :=
  Function.update e a (Function.update (e a) j ⟨B a j - 1, by have := hB a j; omega⟩)

/-- Exact variable multiplication `z_{a,j} · f` in the mixed-radix quotient ring
`K[z_{a,j}] / ⟨z_{a,j}^{B a j} - ∑_{d < B a j} rem a j d · z_{a,j}^d⟩`. -/
def varMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ (a : Fin t) (j : Fin (k a)), Fin (B a j) → K)
    (a : Fin t) (j : Fin (k a)) (f : MBoxPoly K B) : MBoxPoly K B :=
  fun e =>
    (if h : 0 < (e a j).val then f (mBoxDec e a j h) else 0) +
    rem a j (e a j) * f (mBoxTop hB e a j)

/-- Pure truncated variable shift `z_{a,j} · f (mod z_{a,j}^{B a j})` (i.e. `varMul` with `rem = 0`). -/
def truncVarMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (a : Fin t) (j : Fin (k a)) (f : MBoxPoly K B) :
    MBoxPoly K B :=
  fun e => if h : 0 < (e a j).val then f (mBoxDec e a j h) else 0

private lemma varMul_zero {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) :
    varMul hB rem a j (0 : MBoxPoly K B) = 0 := by
  funext e; simp [varMul]

private lemma varMul_add {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (f g : MBoxPoly K B) :
    varMul hB rem a j (f + g) = varMul hB rem a j f + varMul hB rem a j g := by
  funext e; simp only [varMul, Pi.add_apply]; split_ifs <;> ring

private lemma varMul_smul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (c : K) (f : MBoxPoly K B) :
    varMul hB rem a j (c • f) = c • varMul hB rem a j f := by
  funext e; simp only [varMul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma varMul_sum {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a))
    {ι : Type*} (s : Finset ι) (F : ι → MBoxPoly K B) :
    varMul hB rem a j (∑ x ∈ s, F x) = ∑ x ∈ s, varMul hB rem a j (F x) := by
  induction s using Finset.induction_on with
  | empty => simp [varMul_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, varMul_add, ih]

private lemma mBoxDec_eval_ne {t : ℕ} {k : Fin t → ℕ} {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (e : MBoxIdx B) (a₁ : Fin t) (j₁ : Fin (k a₁)) (h : 0 < (e a₁ j₁).val)
    (a₂ : Fin t) (j₂ : Fin (k a₂)) (hne : (⟨a₁, j₁⟩ : Sigma (fun a => Fin (k a))) ≠ ⟨a₂, j₂⟩) :
    mBoxDec e a₁ j₁ h a₂ j₂ = e a₂ j₂ := by
  unfold mBoxDec boxDec
  by_cases ha : a₂ = a₁
  · subst ha
    have hj : j₂ ≠ j₁ := fun hjeq => hne (by subst hjeq; rfl)
    simp [Function.update_self, Function.update_of_ne hj]
  · simp [Function.update_of_ne ha]

private lemma mBoxTop_eval_ne {t : ℕ} {k : Fin t → ℕ} {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (hB : ∀ a i, 1 ≤ B a i) (e : MBoxIdx B) (a₁ : Fin t) (j₁ : Fin (k a₁))
    (a₂ : Fin t) (j₂ : Fin (k a₂)) (hne : (⟨a₁, j₁⟩ : Sigma (fun a => Fin (k a))) ≠ ⟨a₂, j₂⟩) :
    mBoxTop hB e a₁ j₁ a₂ j₂ = e a₂ j₂ := by
  unfold mBoxTop
  by_cases ha : a₂ = a₁
  · subst ha
    have hj : j₂ ≠ j₁ := fun hjeq => hne (by subst hjeq; rfl)
    simp [Function.update_self, Function.update_of_ne hj]
  · simp [Function.update_of_ne ha]

/-- Commutativity of variable multiplication in the mixed-radix quotient algebra. -/
theorem varMul_comm {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K)
    (a₁ : Fin t) (j₁ : Fin (k a₁)) (a₂ : Fin t) (j₂ : Fin (k a₂)) (f : MBoxPoly K B) :
    varMul hB rem a₁ j₁ (varMul hB rem a₂ j₂ f) =
      varMul hB rem a₂ j₂ (varMul hB rem a₁ j₁ f) := by
  by_cases heq : (⟨a₁, j₁⟩ : Sigma (fun a => Fin (k a))) = ⟨a₂, j₂⟩
  · cases heq; rfl
  · have hne21 : (⟨a₂, j₂⟩ : Sigma (fun a => Fin (k a))) ≠ ⟨a₁, j₁⟩ := Ne.symm heq
    funext e
    simp only [varMul]
    have htop1_2 : mBoxTop hB e a₁ j₁ a₂ j₂ = e a₂ j₂ := mBoxTop_eval_ne hB e a₁ j₁ a₂ j₂ heq
    have htop2_1 : mBoxTop hB e a₂ j₂ a₁ j₁ = e a₁ j₁ := mBoxTop_eval_ne hB e a₂ j₂ a₁ j₁ hne21
    have htop_comm : mBoxTop hB (mBoxTop hB e a₁ j₁) a₂ j₂ = mBoxTop hB (mBoxTop hB e a₂ j₂) a₁ j₁ := by
      funext a j
      by_cases h1 : (⟨a₁, j₁⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
      · cases h1
        rw [mBoxTop_eval_ne hB _ a₂ j₂ a₁ j₁ hne21]
        simp [mBoxTop]
      · by_cases h2 : (⟨a₂, j₂⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
        · cases h2
          rw [mBoxTop_eval_ne hB _ a₁ j₁ a₂ j₂ heq]
          simp [mBoxTop]
        · rw [mBoxTop_eval_ne hB _ a₂ j₂ a j h2, mBoxTop_eval_ne hB _ a₁ j₁ a j h1,
              mBoxTop_eval_ne hB _ a₁ j₁ a j h1, mBoxTop_eval_ne hB _ a₂ j₂ a j h2]
    by_cases h1 : 0 < (e a₁ j₁).val
    · have hdec1_2 : mBoxDec e a₁ j₁ h1 a₂ j₂ = e a₂ j₂ := mBoxDec_eval_ne e a₁ j₁ h1 a₂ j₂ heq
      have h1_top2 : 0 < (mBoxTop hB e a₂ j₂ a₁ j₁).val := by rw [htop2_1]; exact h1
      have hdec1_top2 : mBoxTop hB (mBoxDec e a₁ j₁ h1) a₂ j₂ = mBoxDec (mBoxTop hB e a₂ j₂) a₁ j₁ h1_top2 := by
        funext a j
        by_cases ha1 : (⟨a₁, j₁⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
        · cases ha1
          rw [mBoxTop_eval_ne hB _ a₂ j₂ a₁ j₁ hne21]
          ext; simp [mBoxDec, boxDec, htop2_1]
        · by_cases ha2 : (⟨a₂, j₂⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
          · cases ha2
            rw [mBoxDec_eval_ne _ a₁ j₁ h1_top2 a₂ j₂ heq]
            simp [mBoxTop]
          · rw [mBoxTop_eval_ne hB _ a₂ j₂ a j ha2, mBoxDec_eval_ne e a₁ j₁ h1 a j ha1,
                mBoxDec_eval_ne _ a₁ j₁ h1_top2 a j ha1, mBoxTop_eval_ne hB e a₂ j₂ a j ha2]
      by_cases h2 : 0 < (e a₂ j₂).val
      · have hdec2_1 : mBoxDec e a₂ j₂ h2 a₁ j₁ = e a₁ j₁ := mBoxDec_eval_ne e a₂ j₂ h2 a₁ j₁ hne21
        have h2_dec1 : 0 < (mBoxDec e a₁ j₁ h1 a₂ j₂).val := by rw [hdec1_2]; exact h2
        have h1_dec2 : 0 < (mBoxDec e a₂ j₂ h2 a₁ j₁).val := by rw [hdec2_1]; exact h1
        have h2_top1 : 0 < (mBoxTop hB e a₁ j₁ a₂ j₂).val := by rw [htop1_2]; exact h2
        have hdec_comm : mBoxDec (mBoxDec e a₁ j₁ h1) a₂ j₂ h2_dec1 =
            mBoxDec (mBoxDec e a₂ j₂ h2) a₁ j₁ h1_dec2 := by
          funext a j
          by_cases ha1 : (⟨a₁, j₁⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
          · cases ha1
            rw [mBoxDec_eval_ne _ a₂ j₂ h2_dec1 a₁ j₁ hne21]
            ext
            have hL : (mBoxDec e a₁ j₁ h1 a₁ j₁).val = (e a₁ j₁).val - 1 := by simp [mBoxDec, boxDec]
            have hR : (mBoxDec (mBoxDec e a₂ j₂ h2) a₁ j₁ h1_dec2 a₁ j₁).val =
                (mBoxDec e a₂ j₂ h2 a₁ j₁).val - 1 := by simp [mBoxDec, boxDec]
            rw [hL, hR, hdec2_1]
          · by_cases ha2 : (⟨a₂, j₂⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
            · cases ha2
              rw [mBoxDec_eval_ne _ a₁ j₁ h1_dec2 a₂ j₂ heq]
              ext
              have hL : (mBoxDec (mBoxDec e a₁ j₁ h1) a₂ j₂ h2_dec1 a₂ j₂).val =
                  (mBoxDec e a₁ j₁ h1 a₂ j₂).val - 1 := by simp [mBoxDec, boxDec]
              have hR : (mBoxDec e a₂ j₂ h2 a₂ j₂).val = (e a₂ j₂).val - 1 := by simp [mBoxDec, boxDec]
              rw [hL, hR, hdec1_2]
            · rw [mBoxDec_eval_ne _ a₂ j₂ h2_dec1 a j ha2, mBoxDec_eval_ne e a₁ j₁ h1 a j ha1,
                  mBoxDec_eval_ne _ a₁ j₁ h1_dec2 a j ha1, mBoxDec_eval_ne e a₂ j₂ h2 a j ha2]
        have hdec2_top1 : mBoxTop hB (mBoxDec e a₂ j₂ h2) a₁ j₁ =
            mBoxDec (mBoxTop hB e a₁ j₁) a₂ j₂ h2_top1 := by
          funext a j
          by_cases ha2 : (⟨a₂, j₂⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
          · cases ha2
            rw [mBoxTop_eval_ne hB _ a₁ j₁ a₂ j₂ heq]
            ext; simp [mBoxDec, boxDec, htop1_2]
          · by_cases ha1 : (⟨a₁, j₁⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
            · cases ha1
              rw [mBoxDec_eval_ne _ a₂ j₂ h2_top1 a₁ j₁ hne21]
              simp [mBoxTop]
            · rw [mBoxTop_eval_ne hB _ a₁ j₁ a j ha1, mBoxDec_eval_ne e a₂ j₂ h2 a j ha2,
                  mBoxDec_eval_ne _ a₂ j₂ h2_top1 a j ha2, mBoxTop_eval_ne hB e a₁ j₁ a j ha1]
        rw [dite_eq_left h1, dite_eq_left h2_dec1, dite_eq_left h2_top1,
            dite_eq_left h2, dite_eq_left h1_dec2, dite_eq_left h1_top2,
            hdec1_2, hdec2_1, htop1_2, htop2_1, hdec_comm, hdec1_top2, hdec2_top1, htop_comm]
        ring
      · have h2_dec1 : ¬(0 < (mBoxDec e a₁ j₁ h1 a₂ j₂).val) := by rw [hdec1_2]; exact h2
        have h2_top1 : ¬(0 < (mBoxTop hB e a₁ j₁ a₂ j₂).val) := by rw [htop1_2]; exact h2
        rw [dite_eq_left h1, dite_eq_right h2_dec1, dite_eq_right h2_top1,
            dite_eq_right h2, dite_eq_left h1_top2,
            hdec1_2, htop1_2, htop2_1, hdec1_top2, htop_comm]
        ring
    · have h1_top2 : ¬(0 < (mBoxTop hB e a₂ j₂ a₁ j₁).val) := by rw [htop2_1]; exact h1
      by_cases h2 : 0 < (e a₂ j₂).val
      · have hdec2_1 : mBoxDec e a₂ j₂ h2 a₁ j₁ = e a₁ j₁ := mBoxDec_eval_ne e a₂ j₂ h2 a₁ j₁ hne21
        have h1_dec2 : ¬(0 < (mBoxDec e a₂ j₂ h2 a₁ j₁).val) := by rw [hdec2_1]; exact h1
        have h2_top1 : 0 < (mBoxTop hB e a₁ j₁ a₂ j₂).val := by rw [htop1_2]; exact h2
        have hdec2_top1 : mBoxTop hB (mBoxDec e a₂ j₂ h2) a₁ j₁ =
            mBoxDec (mBoxTop hB e a₁ j₁) a₂ j₂ h2_top1 := by
          funext a j
          by_cases ha2 : (⟨a₂, j₂⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
          · cases ha2
            rw [mBoxTop_eval_ne hB _ a₁ j₁ a₂ j₂ heq]
            ext; simp [mBoxDec, boxDec, htop1_2]
          · by_cases ha1 : (⟨a₁, j₁⟩ : Sigma (fun a => Fin (k a))) = ⟨a, j⟩
            · cases ha1
              rw [mBoxDec_eval_ne _ a₂ j₂ h2_top1 a₁ j₁ hne21]
              simp [mBoxTop]
            · rw [mBoxTop_eval_ne hB _ a₁ j₁ a j ha1, mBoxDec_eval_ne e a₂ j₂ h2 a j ha2,
                  mBoxDec_eval_ne _ a₂ j₂ h2_top1 a j ha2, mBoxTop_eval_ne hB e a₁ j₁ a j ha1]
        rw [dite_eq_right h1, dite_eq_left h2_top1, dite_eq_left h2, dite_eq_right h1_dec2,
            dite_eq_right h1_top2, hdec2_1, htop1_2, htop2_1, hdec2_top1, htop_comm]
        ring
      · have h2_top1 : ¬(0 < (mBoxTop hB e a₁ j₁ a₂ j₂).val) := by rw [htop1_2]; exact h2
        rw [dite_eq_right h1, dite_eq_right h2_top1, dite_eq_right h2, dite_eq_right h1_top2,
            htop1_2, htop2_1, htop_comm]
        ring

private lemma varMul_pow_B_eq_sum_rem {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (f : MBoxPoly K B) :
    (varMul hB rem a j)^[B a j] f =
      ∑ d : Fin (B a j), rem a j d • (varMul hB rem a j)^[d.val] f := by
  -- Prove on the basis `mBoxDelta e₀` first, then extend by linearity!
  have hbasis : ∀ e₀ : MBoxIdx B, (e₀ a j).val = 0 →
      (varMul hB rem a j)^[B a j] (mBoxDelta e₀) =
        ∑ d : Fin (B a j), rem a j d • (varMul hB rem a j)^[d.val] (mBoxDelta e₀) := by
    intro e₀ he₀
    have hpow_lt : ∀ m : ℕ, (hm : m < B a j) →
        (varMul hB rem a j)^[m] (mBoxDelta e₀) =
          mBoxDelta (Function.update e₀ a (Function.update (e₀ a) j ⟨m, hm⟩)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        simp only [Function.iterate_zero, id_eq]
        congr 1; funext a' j'
        by_cases ha : a' = a
        · subst ha
          by_cases hj : j' = j
          · subst hj; ext; simp [he₀]
          · simp [Function.update_of_ne hj]
        · simp [Function.update_of_ne ha]
      | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply', ih (by omega)]
        funext e
        simp only [varMul, mBoxDelta]
        have htop_ne : mBoxTop hB e a j ≠ Function.update e₀ a (Function.update (e₀ a) j ⟨m, by omega⟩) := by
          intro heq
          have hv := congrArg (fun g => (g a j).val) heq
          simp [mBoxTop] at hv
          omega
        simp only [htop_ne, ↓reduceIte, mul_zero, add_zero]
        by_cases hpos : 0 < (e a j).val
        · rw [dite_eq_left hpos]
          by_cases hEq : mBoxDec e a j hpos = Function.update e₀ a (Function.update (e₀ a) j ⟨m, by omega⟩)
          · have hEq' : e = Function.update e₀ a (Function.update (e₀ a) j ⟨m + 1, hm⟩) := by
              funext a' j'
              by_cases ha : a' = a
              · subst ha
                by_cases hj : j' = j
                · subst hj
                  have hv := congrArg (fun g => (g a' j').val) hEq
                  simp [mBoxDec, boxDec] at hv
                  ext; simp; omega
                · have hv := congrArg (fun g => g a' j') hEq
                  simpa [mBoxDec, boxDec, Function.update_of_ne hj] using hv
              · have hv := congrArg (fun g => g a' j') hEq
                simpa [mBoxDec, Function.update_of_ne ha] using hv
            simp only [hEq, hEq', ↓reduceIte]
          · have hEq' : e ≠ Function.update e₀ a (Function.update (e₀ a) j ⟨m + 1, hm⟩) := by
              intro heq; apply hEq
              subst heq; funext a' j'
              by_cases ha : a' = a
              · subst ha
                by_cases hj : j' = j
                · subst hj; ext; simp [mBoxDec, boxDec]
                · simp [mBoxDec, boxDec, Function.update_of_ne hj]
              · simp [mBoxDec, Function.update_of_ne ha]
            simp only [hEq, hEq', ↓reduceIte]
        · have hEq' : e ≠ Function.update e₀ a (Function.update (e₀ a) j ⟨m + 1, hm⟩) := by
            intro heq
            have hv := congrArg (fun g => (g a j).val) heq
            simp at hv; omega
          rw [dite_eq_right hpos]; simp only [hEq', ↓reduceIte]
    have hB1 : B a j = (B a j - 1) + 1 := by have := hB a j; omega
    conv_lhs => rw [hB1, Function.iterate_succ_apply', hpow_lt (B a j - 1) (by omega)]
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hrhs :
        (∑ d : Fin (B a j), rem a j d * ((varMul hB rem a j)^[d.val] (mBoxDelta e₀)) e) =
        rem a j (e a j) * (if mBoxTop hB e a j =
            Function.update e₀ a (Function.update (e₀ a) j ⟨B a j - 1, by omega⟩) then 1 else 0) := by
      rw [Finset.sum_eq_single (e a j)]
      · rw [hpow_lt (e a j).val (e a j).isLt]
        simp only [mBoxDelta]
        congr 1
        by_cases hEq : e = Function.update e₀ a (Function.update (e₀ a) j (e a j))
        · have htop : mBoxTop hB e a j = Function.update e₀ a (Function.update (e₀ a) j ⟨B a j - 1, by omega⟩) := by
            rw [hEq]; funext a' j'
            by_cases ha : a' = a
            · subst ha
              by_cases hj : j' = j
              · subst hj; simp [mBoxTop]
              · simp [mBoxTop, Function.update_of_ne hj]
            · simp [mBoxTop, Function.update_of_ne ha]
          simp only [Fin.eta]
          split_ifs
          rfl
        · have htop : mBoxTop hB e a j ≠ Function.update e₀ a (Function.update (e₀ a) j ⟨B a j - 1, by omega⟩) := by
            intro htop; apply hEq
            funext a' j'
            by_cases ha : a' = a
            · subst ha
              by_cases hj : j' = j
              · subst hj; simp
              · have hv := congrArg (fun g => g a' j') htop
                simpa [mBoxTop, Function.update_of_ne hj] using hv
            · have hv := congrArg (fun g => g a' j') htop
              simpa [mBoxTop, Function.update_of_ne ha] using hv
          simp only [Fin.eta]
          split_ifs
          rfl
      · intro d _ hne
        rw [hpow_lt d.val d.isLt]
        simp only [mBoxDelta]
        have hne_e : e ≠ Function.update e₀ a (Function.update (e₀ a) j d) := by
          intro heq; apply hne
          have hv := congrArg (fun g => g a j) heq
          simpa using hv.symm
        simp only [hne_e, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hrhs]
    simp only [varMul, mBoxDelta]
    have hdec_zero : (if h : 0 < (e a j).val then
        (if mBoxDec e a j h = Function.update e₀ a (Function.update (e₀ a) j ⟨B a j - 1, by omega⟩)
          then (1 : K) else 0) else 0) = 0 := by
      split_ifs with hpos hEq
      · exfalso
        have hv := congrArg (fun g => (g a j).val) hEq
        simp [mBoxDec, boxDec] at hv
        have hlt := (e a j).isLt
        omega
      · rfl
      · rfl
    rw [hdec_zero, zero_add]
  -- Every `f` is a linear combination of `(varMul hB rem a j)^[(e a j).val] (mBoxDelta e₀)`!
  have hiter_add : ∀ m (g₁ g₂ : MBoxPoly K B),
      (varMul hB rem a j)^[m] (g₁ + g₂) = (varMul hB rem a j)^[m] g₁ + (varMul hB rem a j)^[m] g₂ := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro g₁ g₂; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, varMul_add]
  have hiter_smul : ∀ m (c : K) (g : MBoxPoly K B),
      (varMul hB rem a j)^[m] (c • g) = c • (varMul hB rem a j)^[m] g := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro c g; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, varMul_smul]
  have hiter_sum : ∀ m {ι : Type} (s : Finset ι) (F : ι → MBoxPoly K B),
      (varMul hB rem a j)^[m] (∑ x ∈ s, F x) = ∑ x ∈ s, (varMul hB rem a j)^[m] (F x) := by
    intro m ι s F
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, varMul_zero]
    | insert x s hx ih => simp [Finset.sum_insert hx, hiter_add, ih]
  have hf_decomp : f = ∑ e : MBoxIdx B, f e • mBoxDelta e := by
    funext e'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mBoxDelta]
    rw [Finset.sum_eq_single e']
    · simp
    · intro e _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdelta_any : ∀ e₀ : MBoxIdx B,
      (varMul hB rem a j)^[B a j] (mBoxDelta e₀) =
        ∑ d : Fin (B a j), rem a j d • (varMul hB rem a j)^[d.val] (mBoxDelta e₀) := by
    intro e₀
    let e_base : MBoxIdx B := Function.update e₀ a (Function.update (e₀ a) j ⟨0, by have := hB a j; omega⟩)
    have he_base0 : (e_base a j).val = 0 := by simp [e_base]
    have hstep : mBoxDelta e₀ = (varMul hB rem a j)^[(e₀ a j).val] (mBoxDelta e_base) := by
      -- Same induction as `hpow_lt`!
      have hpow_lt : ∀ m : ℕ, (hm : m < B a j) →
          (varMul hB rem a j)^[m] (mBoxDelta e_base) =
            mBoxDelta (Function.update e_base a (Function.update (e_base a) j ⟨m, hm⟩)) := by
        intro m
        induction m with
        | zero =>
          intro hm; simp only [Function.iterate_zero, id_eq]; congr 1
          funext a' j'
          by_cases ha : a' = a
          · subst ha
            by_cases hj : j' = j
            · subst hj; ext; simp [he_base0]
            · simp [Function.update_of_ne hj]
          · simp [Function.update_of_ne ha]
        | succ m ih =>
          intro hm
          rw [Function.iterate_succ_apply', ih (by omega)]
          funext e; simp only [varMul, mBoxDelta]
          have htop_ne : mBoxTop hB e a j ≠ Function.update e_base a (Function.update (e_base a) j ⟨m, by omega⟩) := by
            intro heq; have hv := congrArg (fun g => (g a j).val) heq; simp [mBoxTop] at hv; omega
          simp only [htop_ne, ↓reduceIte, mul_zero, add_zero]
          by_cases hpos : 0 < (e a j).val
          · rw [dite_eq_left hpos]
            by_cases hEq : mBoxDec e a j hpos = Function.update e_base a (Function.update (e_base a) j ⟨m, by omega⟩)
            · have hEq' : e = Function.update e_base a (Function.update (e_base a) j ⟨m + 1, hm⟩) := by
                funext a' j'
                by_cases ha : a' = a
                · subst ha
                  by_cases hj : j' = j
                  · subst hj; have hv := congrArg (fun g => (g a' j').val) hEq
                    simp [mBoxDec, boxDec] at hv; ext; simp; omega
                  · have hv := congrArg (fun g => g a' j') hEq
                    simpa [mBoxDec, boxDec, Function.update_of_ne hj] using hv
                · have hv := congrArg (fun g => g a' j') hEq
                  simpa [mBoxDec, Function.update_of_ne ha] using hv
              simp only [hEq, hEq', ↓reduceIte]
            · have hEq' : e ≠ Function.update e_base a (Function.update (e_base a) j ⟨m + 1, hm⟩) := by
                intro heq; apply hEq; subst heq; funext a' j'
                by_cases ha : a' = a
                · subst ha
                  by_cases hj : j' = j
                  · subst hj; ext; simp [mBoxDec, boxDec]
                  · simp [mBoxDec, boxDec, Function.update_of_ne hj]
                · simp [mBoxDec, Function.update_of_ne ha]
              simp only [hEq, hEq', ↓reduceIte]
          · have hEq' : e ≠ Function.update e_base a (Function.update (e_base a) j ⟨m + 1, hm⟩) := by
              intro heq; have hv := congrArg (fun g => (g a j).val) heq; simp at hv; omega
            rw [dite_eq_right hpos]; simp only [hEq', ↓reduceIte]
      rw [hpow_lt (e₀ a j).val (e₀ a j).isLt]
      congr 1; funext a' j'
      by_cases ha : a' = a
      · subst ha
        by_cases hj : j' = j
        · subst hj; simp
        · simp [e_base]
      · simp [e_base, Function.update_of_ne ha]
    rw [hstep, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
        hbasis e_base he_base0, hiter_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hiter_smul, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  rw [hf_decomp, hiter_sum]
  conv_rhs =>
    arg 2; ext d
    rw [hiter_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  rw [hiter_smul, hdelta_any e₀, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hiter_smul, smul_comm]

/-- All coordinates `(a, j)` listed in a canonical order. -/
def allCoords {t : ℕ} (k : Fin t → ℕ) : List (Sigma fun a : Fin t => Fin (k a)) :=
  (List.finRange t).flatMap fun a => (List.finRange (k a)).map fun j => ⟨a, j⟩

private lemma mem_allCoords {t : ℕ} (k : Fin t → ℕ) (a : Fin t) (j : Fin (k a)) :
    (⟨a, j⟩ : Sigma fun a : Fin t => Fin (k a)) ∈ allCoords k := by
  unfold allCoords
  rw [List.mem_flatMap]
  exact ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

private lemma nodup_allCoords {t : ℕ} (k : Fin t → ℕ) : (allCoords k).Nodup := by
  unfold allCoords
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_finRange (k a)).map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange t).imp fun {a b} hab => ?_
  intro x hx1 hx2
  rw [List.mem_map] at hx1 hx2
  rcases hx1 with ⟨j₁, _, rfl⟩
  rcases hx2 with ⟨j₂, _, heq⟩
  exact hab (congrArg Sigma.fst heq).symm

/-- Monomial multiplication `z^{e₀} · f` in the mixed-radix quotient algebra. -/
def monMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (e₀ : MBoxIdx B) (f : MBoxPoly K B) : MBoxPoly K B :=
  (allCoords k).foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₀ p.1 p.2).val] acc) f

/-- Full polynomial multiplication `A · P` in the mixed-radix quotient algebra. -/
def polyMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (A P : MBoxPoly K B) : MBoxPoly K B :=
  ∑ e : MBoxIdx B, A e • monMul hB rem e P

private lemma monMul_zero {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (e₀ : MBoxIdx B) :
    monMul hB rem e₀ (0 : MBoxPoly K B) = 0 := by
  unfold monMul
  have hfold : ∀ l : List (Sigma fun a : Fin t => Fin (k a)),
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₀ p.1 p.2).val] acc) 0 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.foldr_cons, ih]
      induction (e₀ p.1 p.2).val with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, varMul_zero]
  exact hfold _

private lemma monMul_mBoxZero {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (f : MBoxPoly K B) :
    monMul hB rem (mBoxZero hB) f = f := by
  unfold monMul
  have hfold : ∀ l : List (Sigma fun a : Fin t => Fin (k a)),
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(mBoxZero hB p.1 p.2).val] acc) f = f := by
    intro l; induction l with
    | nil => rfl
    | cons p tl ih => simp [mBoxZero, boxZero]
  exact hfold _

theorem polyMul_add_left {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (A₁ A₂ P : MBoxPoly K B) :
    polyMul hB rem (A₁ + A₂) P = polyMul hB rem A₁ P + polyMul hB rem A₂ P := by
  unfold polyMul
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem polyMul_smul_left {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K) (A P : MBoxPoly K B) :
    polyMul hB rem (c • A) P = c • polyMul hB rem A P := by
  unfold polyMul
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem polyMul_one_left {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (P : MBoxPoly K B) :
    polyMul hB rem (mBoxOne hB) P = P := by
  unfold polyMul mBoxOne mBoxDelta
  rw [Finset.sum_eq_single (mBoxZero hB)]
  · simp [monMul_mBoxZero]
  · intro e _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma varMul_comm_iter {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a₁ : Fin t) (j₁ : Fin (k a₁))
    (a₂ : Fin t) (j₂ : Fin (k a₂)) (m : ℕ) (f : MBoxPoly K B) :
    varMul hB rem a₁ j₁ ((varMul hB rem a₂ j₂)^[m] f) =
      (varMul hB rem a₂ j₂)^[m] (varMul hB rem a₁ j₁ f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', varMul_comm, ih]

private lemma varMul_monMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (e : MBoxIdx B) (P : MBoxPoly K B) :
    varMul hB rem a j (monMul hB rem e P) =
      if h : (e a j).val + 1 < B a j then
        monMul hB rem (mBoxInc e a j h) P
      else
        ∑ d : Fin (B a j), rem a j d •
          monMul hB rem (Function.update e a (Function.update (e a) j d)) P := by
  -- Extract coordinate `(a, j)` from `allCoords k` using commutativity!
  have hfold_comm : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))) (e' : MBoxIdx B) (g : MBoxPoly K B),
      varMul hB rem a j (l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e' p.1 p.2).val] acc) g) =
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e' p.1 p.2).val] acc) (varMul hB rem a j g) := by
    intro l e' g
    induction l with
    | nil => rfl
    | cons p tl ih => simp only [List.foldr_cons]; rw [varMul_comm_iter, ih]
  have hfold_replace : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))) (hnd : l.Nodup)
      (hmem : (⟨a, j⟩ : Sigma fun a : Fin t => Fin (k a)) ∈ l) (m : ℕ) (e' : MBoxIdx B)
      (hm : m < B a j),
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(Function.update e' a (Function.update (e' a) j ⟨m, hm⟩) p.1 p.2).val] acc) P =
      (varMul hB rem a j)^[m]
        (l.foldr (fun p acc => if p = ⟨a, j⟩ then acc else (varMul hB rem p.1 p.2)^[(e' p.1 p.2).val] acc) P) := by
    intro l
    induction l with
    | nil => intro _ hmem; cases hmem
    | cons p tl ih =>
      intro hnd hmem m e' hm
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      by_cases hp : p = ⟨a, j⟩
      · subst hp
        simp only [↓reduceIte]
        have htl_eq :
            tl.foldr (fun q acc => (varMul hB rem q.1 q.2)^[(Function.update e' a (Function.update (e' a) j ⟨m, hm⟩) q.1 q.2).val] acc) P =
            tl.foldr (fun q acc => if q = ⟨a, j⟩ then acc else (varMul hB rem q.1 q.2)^[(e' q.1 q.2).val] acc) P := by
          have haux : ∀ (l' : List (Sigma fun a : Fin t => Fin (k a))), (⟨a, j⟩ ∉ l') →
              l'.foldr (fun q acc => (varMul hB rem q.1 q.2)^[(Function.update e' a (Function.update (e' a) j ⟨m, hm⟩) q.1 q.2).val] acc) P =
              l'.foldr (fun q acc => if q = ⟨a, j⟩ then acc else (varMul hB rem q.1 q.2)^[(e' q.1 q.2).val] acc) P := by
            intro l'
            induction l' with
            | nil => intro _; rfl
            | cons q rest ihr =>
              intro hnot
              have hqne : q ≠ ⟨a, j⟩ := fun h => hnot (h ▸ List.mem_cons_self)
              have hrest : ⟨a, j⟩ ∉ rest := fun h => hnot (List.mem_cons_of_mem q h)
              simp only [List.foldr_cons, hqne, ↓reduceIte, ihr hrest]
              congr 2
              rcases q with ⟨a', j'⟩
              by_cases ha' : a' = a
              · subst ha'
                have hj' : j' ≠ j := fun h => hqne (by subst h; rfl)
                simp [Function.update_of_ne hj']
              · simp [Function.update_of_ne ha']
          exact haux tl hnd.1
        rw [htl_eq]
        simp
      · simp only [hp, ↓reduceIte]
        have hmem_tl : (⟨a, j⟩ : Sigma fun a : Fin t => Fin (k a)) ∈ tl :=
          (List.mem_cons.mp hmem).resolve_left (Ne.symm hp)
        rw [ih hnd.2 hmem_tl m e' hm]
        have hpeq : (Function.update e' a (Function.update (e' a) j ⟨m, hm⟩) p.1 p.2).val = (e' p.1 p.2).val := by
          rcases p with ⟨a', j'⟩
          by_cases ha' : a' = a
          · subst ha'
            have hj' : j' ≠ j := fun h => hp (by subst h; rfl)
            simp [Function.update_of_ne hj']
          · simp [Function.update_of_ne ha']
        rw [hpeq]
        -- Commute `(varMul p)^[e' p]` and `(varMul a j)^[m]`!
        have hcomm_both : ∀ r₁ r₂ (g : MBoxPoly K B),
            (varMul hB rem p.1 p.2)^[r₁] ((varMul hB rem a j)^[r₂] g) =
            (varMul hB rem a j)^[r₂] ((varMul hB rem p.1 p.2)^[r₁] g) := by
          intro r₁ r₂
          induction r₂ with
          | zero => intro _; rfl
          | succ r₂ ihr₂ =>
            intro g
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← varMul_comm_iter, ihr₂]
        exact hcomm_both _ _ _
  let P_rest := (allCoords k).foldr
    (fun p acc => if p = ⟨a, j⟩ then acc else (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) P
  have he_self : Function.update e a (Function.update (e a) j (e a j)) = e := by
    funext a' j'
    by_cases ha' : a' = a
    · subst ha'; by_cases hj' : j' = j <;> simp
    · simp [Function.update_of_ne ha']
  have hmon_e : monMul hB rem e P = (varMul hB rem a j)^[(e a j).val] P_rest := by
    unfold monMul
    have h := hfold_replace (allCoords k) (nodup_allCoords k) (mem_allCoords k a j)
      (e a j).val e (e a j).isLt
    simpa [he_self, P_rest] using h
  rw [hmon_e, ← Function.iterate_succ_apply' (varMul hB rem a j)]
  by_cases hlt : (e a j).val + 1 < B a j
  · rw [dite_eq_left hlt]
    unfold monMul mBoxInc boxInc
    exact (hfold_replace (allCoords k) (nodup_allCoords k) (mem_allCoords k a j)
      ((e a j).val + 1) e hlt).symm
  · rw [dite_eq_right hlt]
    have hBeq : (e a j).val.succ = B a j := by have := (e a j).isLt; omega
    rw [hBeq, varMul_pow_B_eq_sum_rem hB rem a j P_rest]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    unfold monMul
    exact (hfold_replace (allCoords k) (nodup_allCoords k) (mem_allCoords k a j)
      d.val e d.isLt).symm

/-- **Associativity of variable multiplication with `polyMul`:**
`varMul (polyMul A P) = polyMul (varMul A) P`! -/
theorem varMul_polyMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (A P : MBoxPoly K B) :
    varMul hB rem a j (polyMul hB rem A P) = polyMul hB rem (varMul hB rem a j A) P := by
  unfold polyMul
  rw [varMul_sum]
  have hL :
      (∑ e : MBoxIdx B, varMul hB rem a j (A e • monMul hB rem e P)) =
      (∑ e : MBoxIdx B, if h : (e a j).val + 1 < B a j then
        A e • monMul hB rem (mBoxInc e a j h) P else 0) +
      (∑ e : MBoxIdx B, if (e a j).val + 1 < B a j then 0 else
        ∑ d : Fin (B a j), (rem a j d * A e) •
          monMul hB rem (Function.update e a (Function.update (e a) j d)) P) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [varMul_smul, varMul_monMul]
    by_cases h : (e a j).val + 1 < B a j
    · rw [dite_eq_left h, dite_eq_left h]; simp only [h, ↓reduceIte, add_zero]
    · rw [dite_eq_right h, dite_eq_right h]; simp only [h, ↓reduceIte, zero_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [smul_smul, mul_comm]
  rw [hL]
  have hR :
      (∑ e : MBoxIdx B, varMul hB rem a j A e • monMul hB rem e P) =
      (∑ e : MBoxIdx B, (if h : 0 < (e a j).val then A (mBoxDec e a j h) else 0) •
        monMul hB rem e P) +
      (∑ e : MBoxIdx B, (rem a j (e a j) * A (mBoxTop hB e a j)) • monMul hB rem e P) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [varMul, add_smul]
  rw [hR]
  congr 1
  · -- First sum: bijection `e ↦ mBoxInc e a j h` between `{e | e_aj + 1 < B}` and `{e | 0 < e_aj}`!
    have hL1 :
        (∑ e : MBoxIdx B, if h : (e a j).val + 1 < B a j then
          A e • monMul hB rem (mBoxInc e a j h) P else 0) =
        ∑ e ∈ Finset.univ.filter (fun e : MBoxIdx B => (e a j).val + 1 < B a j),
          if h : (e a j).val + 1 < B a j then A e • monMul hB rem (mBoxInc e a j h) P else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : (e a j).val + 1 < B a j <;> simp [h]
    rw [hL1]
    have hR1 :
        (∑ e : MBoxIdx B, (if h : 0 < (e a j).val then A (mBoxDec e a j h) else 0) • monMul hB rem e P) =
        ∑ e ∈ Finset.univ.filter (fun e : MBoxIdx B => 0 < (e a j).val),
          if h : 0 < (e a j).val then A (mBoxDec e a j h) • monMul hB rem e P else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : 0 < (e a j).val
      · simp [h]
      · simp [h]
    rw [hR1]
    refine Finset.sum_bij
      (fun e he => mBoxInc e a j (Finset.mem_filter.mp he).2)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mBoxInc, boxInc]⟩)
      (fun e₁ he₁ e₂ he₂ heq => by
        funext a' j'
        by_cases ha' : a' = a
        · subst ha'
          by_cases hj' : j' = j
          · subst hj'
            have hv := congrArg (fun g => (g a' j').val) heq
            simp [mBoxInc, boxInc] at hv
            exact Fin.ext hv
          · have hv := congrArg (fun g => g a' j') heq
            simpa [mBoxInc, boxInc, Function.update_of_ne hj'] using hv
        · have hv := congrArg (fun g => g a' j') heq
          simpa [mBoxInc, Function.update_of_ne ha'] using hv)
      (fun e he => by
        have hpos : 0 < (e a j).val := (Finset.mem_filter.mp he).2
        refine ⟨mBoxDec e a j hpos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (e a j).isLt; simp [mBoxDec, boxDec]; omega⟩, ?_⟩
        funext a' j'
        by_cases ha' : a' = a
        · subst ha'
          by_cases hj' : j' = j
          · subst hj'; ext; simp [mBoxInc, mBoxDec, boxInc, boxDec]; omega
          · simp [mBoxInc, mBoxDec, boxInc, boxDec, Function.update_of_ne hj']
        · simp [mBoxInc, mBoxDec, Function.update_of_ne ha'])
      (fun e he => by
        have hlt : (e a j).val + 1 < B a j := (Finset.mem_filter.mp he).2
        have hpos : 0 < (mBoxInc e a j hlt a j).val := by simp [mBoxInc, boxInc]
        rw [dite_eq_left hlt, dite_eq_left hpos]
        congr 2
        funext a' j'
        by_cases ha' : a' = a
        · subst ha'
          by_cases hj' : j' = j
          · subst hj'; ext; simp [mBoxDec, mBoxInc, boxDec, boxInc]
          · simp [mBoxDec, mBoxInc, boxDec, boxInc]
        · simp [mBoxDec, mBoxInc, Function.update_of_ne ha'])
  · -- Second sum: bijection `(e_top, d) ↦ update e_top (a,j) d`!
    have hL2 :
        (∑ e : MBoxIdx B, if (e a j).val + 1 < B a j then 0 else
          ∑ d : Fin (B a j), (rem a j d * A e) •
            monMul hB rem (Function.update e a (Function.update (e a) j d)) P) =
        ∑ p ∈ (Finset.univ.filter (fun e : MBoxIdx B => ¬((e a j).val + 1 < B a j))) ×ˢ
              (Finset.univ : Finset (Fin (B a j))),
          (rem a j p.2 * A p.1) • monMul hB rem (Function.update p.1 a (Function.update (p.1 a) j p.2)) P := by
      rw [Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> rfl
    rw [hL2]
    refine Finset.sum_bij
      (fun p _ => Function.update p.1 a (Function.update (p.1 a) j p.2))
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have ht₁ : (p₁.1 a j).val = B a j - 1 := by
          have := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
          have := (p₁.1 a j).isLt; omega
        have ht₂ : (p₂.1 a j).val = B a j - 1 := by
          have := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
          have := (p₂.1 a j).isLt; omega
        have hd : p₁.2 = p₂.2 := by
          have hv := congrArg (fun g => g a j) heq; simpa using hv
        refine Prod.ext ?_ hd
        funext a' j'
        by_cases ha' : a' = a
        · subst ha'
          by_cases hj' : j' = j
          · subst hj'; exact Fin.ext (ht₁.trans ht₂.symm)
          · have hv := congrArg (fun g => g a' j') heq
            simpa [Function.update_of_ne hj'] using hv
        · have hv := congrArg (fun g => g a' j') heq
          simpa [Function.update_of_ne ha'] using hv)
      (fun e _ => by
        refine ⟨(mBoxTop hB e a j, e a j),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [mBoxTop]; have := hB a j; omega⟩, Finset.mem_univ _⟩, ?_⟩
        funext a' j'
        by_cases ha' : a' = a
        · subst ha'
          by_cases hj' : j' = j
          · subst hj'; simp
          · simp [mBoxTop]
        · simp [mBoxTop, Function.update_of_ne ha'])
      (fun p hp => by
        have ht : (p.1 a j).val = B a j - 1 := by
          have := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          have := (p.1 a j).isLt; omega
        have htop_eq : mBoxTop hB (Function.update p.1 a (Function.update (p.1 a) j p.2)) a j = p.1 := by
          funext a' j'
          by_cases ha' : a' = a
          · subst ha'
            by_cases hj' : j' = j
            · subst hj'; ext; simp [mBoxTop, ht]
            · simp [mBoxTop, Function.update_of_ne hj']
          · simp [mBoxTop, Function.update_of_ne ha']
        simp [htop_eq])

private lemma varMul_monMul_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (e : MBoxIdx B) (P : MBoxPoly K B) :
    varMul hB rem a j (monMul hB rem e P) = monMul hB rem e (varMul hB rem a j P) := by
  unfold monMul
  have hfold : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))) (g : MBoxPoly K B),
      varMul hB rem a j (l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) g) =
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) (varMul hB rem a j g) := by
    intro l g
    induction l with
    | nil => rfl
    | cons p tl ih => simp only [List.foldr_cons]; rw [varMul_comm_iter, ih]
  exact hfold _ _

theorem varMul_polyMul_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (A P : MBoxPoly K B) :
    varMul hB rem a j (polyMul hB rem A P) = polyMul hB rem A (varMul hB rem a j P) := by
  unfold polyMul
  rw [varMul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [varMul_smul, varMul_monMul_right]

private lemma monMul_add_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (e : MBoxIdx B) (P₁ P₂ : MBoxPoly K B) :
    monMul hB rem e (P₁ + P₂) = monMul hB rem e P₁ + monMul hB rem e P₂ := by
  unfold monMul
  have hiter_add : ∀ (a : Fin t) (j : Fin (k a)) (m : ℕ) (g₁ g₂ : MBoxPoly K B),
      (varMul hB rem a j)^[m] (g₁ + g₂) = (varMul hB rem a j)^[m] g₁ + (varMul hB rem a j)^[m] g₂ := by
    intro a j m; induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro g₁ g₂; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, varMul_add]
  have hfold : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))),
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) (P₁ + P₂) =
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) P₁ +
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) P₂ := by
    intro l; induction l with
    | nil => rfl
    | cons p tl ih => simp only [List.foldr_cons, ih, hiter_add]
  exact hfold _

private lemma monMul_smul_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (e : MBoxIdx B) (c : K) (P : MBoxPoly K B) :
    monMul hB rem e (c • P) = c • monMul hB rem e P := by
  unfold monMul
  have hiter_smul : ∀ (a : Fin t) (j : Fin (k a)) (m : ℕ) (g : MBoxPoly K B),
      (varMul hB rem a j)^[m] (c • g) = c • (varMul hB rem a j)^[m] g := by
    intro a j m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro g; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, varMul_smul]
  have hfold : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))),
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) (c • P) =
      c • l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) P := by
    intro l; induction l with
    | nil => rfl
    | cons p tl ih => simp only [List.foldr_cons, ih, hiter_smul]
  exact hfold _

theorem polyMul_add_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (A P₁ P₂ : MBoxPoly K B) :
    polyMul hB rem A (P₁ + P₂) = polyMul hB rem A P₁ + polyMul hB rem A P₂ := by
  unfold polyMul
  simp only [monMul_add_right, smul_add, Finset.sum_add_distrib]

theorem polyMul_smul_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K) (A P : MBoxPoly K B) :
    polyMul hB rem A (c • P) = c • polyMul hB rem A P := by
  unfold polyMul
  simp only [monMul_smul_right, smul_comm _ c, Finset.smul_sum]

theorem polyMul_zero_left {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (P : MBoxPoly K B) :
    polyMul hB rem 0 P = 0 := by
  unfold polyMul; simp

theorem polyMul_zero_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (A : MBoxPoly K B) :
    polyMul hB rem A 0 = 0 := by
  unfold polyMul; simp [monMul_zero]

private lemma polyMul_sum_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) {ι : Type*} (s : Finset ι) (A : MBoxPoly K B)
    (F : ι → MBoxPoly K B) :
    polyMul hB rem A (∑ x ∈ s, F x) = ∑ x ∈ s, polyMul hB rem A (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyMul_zero_right]
  | insert x s hx ih => simp [Finset.sum_insert hx, polyMul_add_right, ih]

private lemma varMul_iter_mBoxDelta {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (e₀ : MBoxIdx B)
    (he₀ : (e₀ a j).val = 0) (m : ℕ) (hm : m < B a j) :
    (varMul hB rem a j)^[m] (mBoxDelta e₀) =
      mBoxDelta (Function.update e₀ a (Function.update (e₀ a) j ⟨m, hm⟩)) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    congr 1; funext a' j'
    by_cases ha : a' = a
    · subst ha
      by_cases hj : j' = j
      · subst hj; ext; simp [he₀]
      · simp [Function.update_of_ne hj]
    · simp [Function.update_of_ne ha]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    funext e
    simp only [varMul, mBoxDelta]
    have htop_ne : mBoxTop hB e a j ≠ Function.update e₀ a (Function.update (e₀ a) j ⟨m, by omega⟩) := by
      intro heq
      have hv := congrArg (fun g => (g a j).val) heq
      simp [mBoxTop] at hv; omega
    simp only [htop_ne, ↓reduceIte, mul_zero, add_zero]
    by_cases hpos : 0 < (e a j).val
    · rw [dite_eq_left hpos]
      by_cases hEq : mBoxDec e a j hpos = Function.update e₀ a (Function.update (e₀ a) j ⟨m, by omega⟩)
      · have hEq' : e = Function.update e₀ a (Function.update (e₀ a) j ⟨m + 1, hm⟩) := by
          funext a' j'
          by_cases ha : a' = a
          · subst ha
            by_cases hj : j' = j
            · subst hj
              have hv := congrArg (fun g => (g a' j').val) hEq
              simp [mBoxDec, boxDec] at hv; ext; simp; omega
            · have hv := congrArg (fun g => g a' j') hEq
              simpa [mBoxDec, boxDec, Function.update_of_ne hj] using hv
          · have hv := congrArg (fun g => g a' j') hEq
            simpa [mBoxDec, Function.update_of_ne ha] using hv
        simp only [hEq, hEq', ↓reduceIte]
      · have hEq' : e ≠ Function.update e₀ a (Function.update (e₀ a) j ⟨m + 1, hm⟩) := by
          intro heq; apply hEq; subst heq; funext a' j'
          by_cases ha : a' = a
          · subst ha
            by_cases hj : j' = j
            · subst hj; ext; simp [mBoxDec, boxDec]
            · simp [mBoxDec, boxDec, Function.update_of_ne hj]
          · simp [mBoxDec, Function.update_of_ne ha]
        simp only [hEq, hEq', ↓reduceIte]
    · have hEq' : e ≠ Function.update e₀ a (Function.update (e₀ a) j ⟨m + 1, hm⟩) := by
        intro heq; have hv := congrArg (fun g => (g a j).val) heq; simp at hv; omega
      rw [dite_eq_right hpos]; simp only [hEq', ↓reduceIte]

private lemma monMul_mBoxOne {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (e : MBoxIdx B) :
    monMul hB rem e (mBoxOne hB) = mBoxDelta e := by
  unfold monMul mBoxOne
  have hfold : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))), l.Nodup →
      l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) (mBoxDelta (mBoxZero hB)) =
      mBoxDelta (fun a j => if (⟨a, j⟩ : Sigma fun a => Fin (k a)) ∈ l then e a j else mBoxZero hB a j) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons, ih hnd.2]
      have hzero : ((fun a j => if (⟨a, j⟩ : Sigma fun a => Fin (k a)) ∈ tl then e a j else mBoxZero hB a j) p.1 p.2).val = 0 := by
        simp [hnd.1, mBoxZero, boxZero]
      rw [varMul_iter_mBoxDelta hB rem p.1 p.2 _ hzero (e p.1 p.2).val (e p.1 p.2).isLt]
      congr 1; funext a j
      by_cases hmem : (⟨a, j⟩ : Sigma fun a => Fin (k a)) = p
      · rcases p with ⟨a₀, j₀⟩
        injection hmem with ha hj
        subst ha
        have hj' : j = j₀ := eq_of_heq hj
        subst hj'
        simp
      · have hne : p ≠ ⟨a, j⟩ := Ne.symm hmem
        simp only [List.mem_cons, hmem, false_or]
        rcases p with ⟨a₀, j₀⟩
        by_cases ha : a = a₀
        · subst ha
          have hj : j ≠ j₀ := fun h => hne (by subst h; rfl)
          simp [Function.update_of_ne hj]
        · simp [Function.update_of_ne ha]
  rw [hfold (allCoords k) (nodup_allCoords k)]
  congr 1; funext a j
  simp [mem_allCoords]

theorem polyMul_one_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (A : MBoxPoly K B) :
    polyMul hB rem A (mBoxOne hB) = A := by
  unfold polyMul
  funext e'
  simp only [monMul_mBoxOne, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mBoxDelta]
  rw [Finset.sum_eq_single e']
  · simp
  · intro e _ hne; simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem polyMul_assoc {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (A B₁ C : MBoxPoly K B) :
    polyMul hB rem (polyMul hB rem A B₁) C = polyMul hB rem A (polyMul hB rem B₁ C) := by
  have hmon : ∀ (e : MBoxIdx B) (X Y : MBoxPoly K B),
      monMul hB rem e (polyMul hB rem X Y) = polyMul hB rem (monMul hB rem e X) Y := by
    intro e X Y
    unfold monMul
    have hiter : ∀ (a : Fin t) (j : Fin (k a)) (m : ℕ) (X' : MBoxPoly K B),
        (varMul hB rem a j)^[m] (polyMul hB rem X' Y) = polyMul hB rem ((varMul hB rem a j)^[m] X') Y := by
      intro a j m
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro X'; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, varMul_polyMul]
    have hfold : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))),
        l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) (polyMul hB rem X Y) =
        polyMul hB rem (l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e p.1 p.2).val] acc) X) Y := by
      intro l; induction l with
      | nil => rfl
      | cons p tl ih => simp only [List.foldr_cons, ih, hiter]
    exact hfold _
  rw [show polyMul hB rem A (polyMul hB rem B₁ C) = ∑ e : MBoxIdx B, A e • monMul hB rem e (polyMul hB rem B₁ C) from rfl]
  rw [show polyMul hB rem A B₁ = ∑ e : MBoxIdx B, A e • monMul hB rem e B₁ from rfl]
  have hsum_left : ∀ {ι : Type} (s : Finset ι) (F : ι → MBoxPoly K B),
      polyMul hB rem (∑ x ∈ s, F x) C = ∑ x ∈ s, polyMul hB rem (F x) C := by
    intro ι s F
    classical
    induction s using Finset.induction_on with
    | empty => simp [polyMul_zero_left]
    | insert x s hx ih => simp [Finset.sum_insert hx, polyMul_add_left, ih]
  rw [hsum_left]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [polyMul_smul_left, hmon]

theorem polyMul_comm {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (A P : MBoxPoly K B) :
    polyMul hB rem A P = polyMul hB rem P A := by
  have hmon_comm : ∀ (e₁ e₂ : MBoxIdx B) (g : MBoxPoly K B),
      monMul hB rem e₁ (monMul hB rem e₂ g) = monMul hB rem e₂ (monMul hB rem e₁ g) := by
    intro e₁ e₂ g
    unfold monMul
    have hvar_fold : ∀ (a : Fin t) (j : Fin (k a)) (l : List (Sigma fun a : Fin t => Fin (k a))) (g' : MBoxPoly K B),
        varMul hB rem a j (l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₂ p.1 p.2).val] acc) g') =
        l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₂ p.1 p.2).val] acc) (varMul hB rem a j g') := by
      intro a j l g'
      induction l with
      | nil => rfl
      | cons p tl ih => simp only [List.foldr_cons]; rw [varMul_comm_iter, ih]
    have hiter_fold : ∀ (a : Fin t) (j : Fin (k a)) (m : ℕ) (g' : MBoxPoly K B),
        (varMul hB rem a j)^[m] ((allCoords k).foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₂ p.1 p.2).val] acc) g') =
        (allCoords k).foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₂ p.1 p.2).val] acc) ((varMul hB rem a j)^[m] g') := by
      intro a j m
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro g'; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hvar_fold]
    have hfold : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))),
        l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₁ p.1 p.2).val] acc)
          ((allCoords k).foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₂ p.1 p.2).val] acc) g) =
        (allCoords k).foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₂ p.1 p.2).val] acc)
          (l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₁ p.1 p.2).val] acc) g) := by
      intro l; induction l with
      | nil => rfl
      | cons p tl ih => simp only [List.foldr_cons, ih, hiter_fold]
    exact hfold _
  have hP_decomp : P = ∑ e₂ : MBoxIdx B, P e₂ • monMul hB rem e₂ (mBoxOne hB) := by
    simpa [polyMul] using (polyMul_one_right hB rem P).symm
  have hA_decomp : A = ∑ e₁ : MBoxIdx B, A e₁ • monMul hB rem e₁ (mBoxOne hB) := by
    simpa [polyMul] using (polyMul_one_right hB rem A).symm
  unfold polyMul
  conv_lhs =>
    arg 2; ext e₁
    rw [hP_decomp]
  have hmon_sum : ∀ (e₁ : MBoxIdx B) {ι : Type} (s : Finset ι) (F : ι → MBoxPoly K B),
      monMul hB rem e₁ (∑ x ∈ s, F x) = ∑ x ∈ s, monMul hB rem e₁ (F x) := by
    intro e₁ ι s F
    classical
    induction s using Finset.induction_on with
    | empty => simp [monMul_zero]
    | insert x s hx ih => simp [Finset.sum_insert hx, monMul_add_right, ih]
  conv_lhs =>
    arg 2; ext e₁
    rw [hmon_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  conv_rhs =>
    rw [hA_decomp, hmon_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [monMul_smul_right, monMul_smul_right, smul_comm (A e₁) (P e₂), hmon_comm]

/-- Wrapper making the mixed-radix quotient algebra `MBoxPoly K B` (with multiplication `polyMul hB rem`
and unit `mBoxOne hB`) a bona fide `CommRing`, so literal `semaevS3` and `semaevS4` evaluate directly. -/
@[ext]
structure BoxAlg (K : Type*) [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) where
  val : MBoxPoly K B

instance boxAlgCommRing {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) : CommRing (BoxAlg K hB rem) where
  zero := ⟨0⟩
  one := ⟨mBoxOne hB⟩
  add f g := ⟨f.val + g.val⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  mul f g := ⟨polyMul hB rem f.val g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul z f := ⟨z • f.val⟩
  add_assoc a b c := by ext e; exact add_assoc _ _ _
  zero_add a := by ext e; exact zero_add _
  add_zero a := by ext e; exact add_zero _
  add_comm a b := by ext e; exact add_comm _ _
  nsmul_zero a := BoxAlg.ext (zero_nsmul a.val)
  nsmul_succ n a := BoxAlg.ext (succ_nsmul a.val n)
  zsmul_zero' a := BoxAlg.ext (zero_zsmul a.val)
  zsmul_succ' n a := BoxAlg.ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n a := BoxAlg.ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel a := by ext e; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext e; exact sub_eq_add_neg _ _
  left_distrib a b c := BoxAlg.ext (polyMul_add_right hB rem a.val b.val c.val)
  right_distrib a b c := BoxAlg.ext (polyMul_add_left hB rem a.val b.val c.val)
  zero_mul a := BoxAlg.ext (polyMul_zero_left hB rem a.val)
  mul_zero a := BoxAlg.ext (polyMul_zero_right hB rem a.val)
  mul_assoc a b c := BoxAlg.ext (polyMul_assoc hB rem a.val b.val c.val)
  one_mul a := BoxAlg.ext (polyMul_one_left hB rem a.val)
  mul_one a := BoxAlg.ext (polyMul_one_right hB rem a.val)
  mul_comm a b := BoxAlg.ext (polyMul_comm hB rem a.val b.val)

/-- Constant scalar embedding `K → BoxAlg K hB rem`. -/
def boxConst {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K) : BoxAlg K hB rem :=
  ⟨c • mBoxOne hB⟩

/-- Affine mixed-radix encoding `x_a = c_a + ∑_{j} w_{a,j} z_{a,j}` for block `a : Fin t`. -/
def boxAffine {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K)
    (c : K) (w : ∀ a : Fin t, Fin (k a) → K) (a : Fin t) : BoxAlg K hB rem :=
  ⟨c • mBoxOne hB + mRaiseOp w a (mBoxOne hB)⟩

/-- `f` has multidegree at most `D : Fin t → ℕ`. -/
def HasMultidegLe {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (D : Fin t → ℕ) (f : MBoxPoly K B) : Prop :=
  ∀ e : MBoxIdx B, (∃ a : Fin t, D a < boxDeg (e a)) → f e = 0

/-- `f` has total degree at most `D : ℕ`. -/
def HasTotalDegLe {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (D : ℕ) (f : MBoxPoly K B) : Prop :=
  ∀ e : MBoxIdx B, D < mBoxTotalDeg e → f e = 0

/-- Dynamic multidegree-`D` Polynomial Calculus derivability from initial polynomial `P` in the
mixed-radix quotient algebra `K[z] / ⟨z_{a,j}^{B_{a,j}} - rem_{a,j}(z_{a,j})⟩`. -/
inductive MultidegPC {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (D : Fin t → ℕ) (P : MBoxPoly K B) :
    MBoxPoly K B → Prop
  | init_P : HasMultidegLe D P → MultidegPC hB rem D P P
  | zero : MultidegPC hB rem D P 0
  | add {f g : MBoxPoly K B} :
      MultidegPC hB rem D P f → MultidegPC hB rem D P g → MultidegPC hB rem D P (f + g)
  | smul (c : K) {f : MBoxPoly K B} :
      MultidegPC hB rem D P f → MultidegPC hB rem D P (c • f)
  | varMul (a : Fin t) (j : Fin (k a)) {f : MBoxPoly K B} :
      MultidegPC hB rem D P f → HasMultidegLe D (varMul hB rem a j f) →
      MultidegPC hB rem D P (varMul hB rem a j f)

/-- Dynamic total-degree-`D` Polynomial Calculus derivability from initial polynomial `P` in the
mixed-radix quotient algebra `K[z] / ⟨z_{a,j}^{B_{a,j}} - rem_{a,j}(z_{a,j})⟩`. -/
inductive TotalDegPC {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (D : ℕ) (P : MBoxPoly K B) :
    MBoxPoly K B → Prop
  | init_P : HasTotalDegLe D P → TotalDegPC hB rem D P P
  | zero : TotalDegPC hB rem D P 0
  | add {f g : MBoxPoly K B} :
      TotalDegPC hB rem D P f → TotalDegPC hB rem D P g → TotalDegPC hB rem D P (f + g)
  | smul (c : K) {f : MBoxPoly K B} :
      TotalDegPC hB rem D P f → TotalDegPC hB rem D P (c • f)
  | varMul (a : Fin t) (j : Fin (k a)) {f : MBoxPoly K B} :
      TotalDegPC hB rem D P f → HasTotalDegLe D (varMul hB rem a j f) →
      TotalDegPC hB rem D P (varMul hB rem a j f)

/-- Unbounded-degree dynamic Polynomial Calculus derivation sequence `L` (head = most recently
derived polynomial) from initial polynomial `P` in the mixed-radix quotient algebra. -/
inductive PCStep {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (P : MBoxPoly K B) :
    List (MBoxPoly K B) → Prop
  | nil : PCStep hB rem P []
  | init_P {L : List (MBoxPoly K B)} : PCStep hB rem P L → PCStep hB rem P (P :: L)
  | zero {L : List (MBoxPoly K B)} : PCStep hB rem P L → PCStep hB rem P (0 :: L)
  | add {L : List (MBoxPoly K B)} {f g : MBoxPoly K B} :
      PCStep hB rem P L → f ∈ L → g ∈ L → PCStep hB rem P ((f + g) :: L)
  | smul {L : List (MBoxPoly K B)} {f : MBoxPoly K B} (c : K) :
      PCStep hB rem P L → f ∈ L → PCStep hB rem P ((c • f) :: L)
  | varMul {L : List (MBoxPoly K B)} {f : MBoxPoly K B} (a : Fin t) (j : Fin (k a)) :
      PCStep hB rem P L → f ∈ L → PCStep hB rem P (varMul hB rem a j f :: L)

/-- Number of nonzero monomials in a polynomial `f : MBoxPoly K B`. -/
noncomputable def polySupportSize {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (f : MBoxPoly K B) : ℕ :=
  letI := Classical.decEq K
  (Finset.univ.filter fun e : MBoxIdx B => f e ≠ 0).card

/-- Total monomial size (sum of support sizes of all lines) of a dynamic PC proof `L`. -/
noncomputable def proofMonomialSize {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (L : List (MBoxPoly K B)) : ℕ :=
  (L.map polySupportSize).sum

/-! ## 7. Headline Statements (49 Unconditional Theorems) -/

/-! ### 7A. Unconditional Primality of All 18 Giant `secp384k1` Primes (19 Theorems) -/

/-- Primality of the 373-bit prime factor `q373_twistOpt` of `roasbeefTwistOptB11.n - 1`. -/
theorem q373_twistOpt_prime : Nat.Prime q373_twistOpt := by sorry

/-- Primality of the 384-bit group order `roasbeefTwistOptB11.n`. -/
theorem roasbeefTwistOptB11_n_prime : Nat.Prime roasbeefTwistOptB11.n := by sorry

/-- Primality of the 384-bit field prime `roasbeefTwistOptB11.p`. -/
theorem roasbeefTwistOptB11_p_prime : Nat.Prime roasbeefTwistOptB11.p := by sorry

/-- Primality of the 383-bit quadratic-twist prime `qTwRoasbeefTwistOpt`. -/
theorem qTwRoasbeefTwistOpt_prime : Nat.Prime qTwRoasbeefTwistOpt := by sorry

/-- Primality of the 384-bit group order `callebtc384k1.n`. -/
theorem callebtc384k1_n_prime : Nat.Prime callebtc384k1.n := by sorry

/-- Primality of the 384-bit field prime `callebtc384k1.p`. -/
theorem callebtc384k1_p_prime : Nat.Prime callebtc384k1.p := by sorry

/-- Primality of the 383-bit quadratic-twist prime `qTwCallebtc`. -/
theorem qTwCallebtc_prime : Nat.Prime qTwCallebtc := by sorry

/-- Primality of the 279-bit sextic-twist `E₁` prime `q_calle_E1`. -/
theorem q_calle_E1_prime : Nat.Prime q_calle_E1 := by sorry

/-- Primality of the 384-bit group order `roasbeefMain384k1.n`. -/
theorem roasbeefMain384k1_n_prime : Nat.Prime roasbeefMain384k1.n := by sorry

/-- Primality of the 384-bit field prime `roasbeefMain384k1.p`. -/
theorem roasbeefMain384k1_p_prime : Nat.Prime roasbeefMain384k1.p := by sorry

/-- Primality of the 383-bit quadratic-twist prime `qTwRoasbeefMain`. -/
theorem qTwRoasbeefMain_prime : Nat.Prime qTwRoasbeefMain := by sorry

/-- Primality of the 384-bit group order `roasbeefSmallC384k1.n`. -/
theorem roasbeefSmallC384k1_n_prime : Nat.Prime roasbeefSmallC384k1.n := by sorry

/-- Primality of the 384-bit field prime `roasbeefSmallC384k1.p`. -/
theorem roasbeefSmallC384k1_p_prime : Nat.Prime roasbeefSmallC384k1.p := by sorry

/-- Primality of the 381-bit quadratic-twist prime `qTwRoasbeefSmallC`. -/
theorem qTwRoasbeefSmallC_prime : Nat.Prime qTwRoasbeefSmallC := by sorry

/-- Primality of the 333-bit prime factor `q333_leanCert` of `roasbeefLeanCert384k1.n - 1`. -/
theorem q333_leanCert_prime : Nat.Prime q333_leanCert := by sorry

/-- Primality of the 384-bit group order `roasbeefLeanCert384k1.n`. -/
theorem roasbeefLeanCert384k1_n_prime : Nat.Prime roasbeefLeanCert384k1.n := by sorry

/-- Primality of the 384-bit field prime `roasbeefLeanCert384k1.p`. -/
theorem roasbeefLeanCert384k1_p_prime : Nat.Prime roasbeefLeanCert384k1.p := by sorry

/-- Primality of the 367-bit quadratic-twist prime `qTwRoasbeefLeanCert`. -/
theorem qTwRoasbeefLeanCert_prime : Nat.Prime qTwRoasbeefLeanCert := by sorry

/-- Master bundle asserting unconditional primality of all 18 giant `279–384`-bit primes across
all five `secp384k1` candidates. -/
theorem all_secp384k1_eighteen_primes_certified :
    (∀ c ∈ allSecp384k1Candidates, Nat.Prime c.p ∧ Nat.Prime c.n) ∧
    Nat.Prime q373_twistOpt ∧
    Nat.Prime q333_leanCert ∧
    Nat.Prime qTwRoasbeefTwistOpt ∧
    Nat.Prime qTwCallebtc ∧
    Nat.Prime qTwRoasbeefMain ∧
    Nat.Prime qTwRoasbeefSmallC ∧
    Nat.Prime qTwRoasbeefLeanCert ∧
    Nat.Prime q_calle_E1 := by sorry

/-! ### 7B. Concrete Base Points, Cofactor-1 `n < p` Hasse Closure, Cheon, Exact MOV, & Sharp Weil (17 Theorems) -/

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_n_nsmul_G :
    HasOrderMultiplePoint roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y := by
  sorry

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `callebtc384k1`. -/
theorem callebtc384k1_n_nsmul_G :
    HasOrderMultiplePoint callebtc384k1 G_callebtc384k1_x G_callebtc384k1_y := by sorry

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `roasbeefMain384k1`. -/
theorem roasbeefMain384k1_n_nsmul_G :
    HasOrderMultiplePoint roasbeefMain384k1 G_roasbeefMain384k1_x G_roasbeefMain384k1_y := by sorry

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `roasbeefSmallC384k1`. -/
theorem roasbeefSmallC384k1_n_nsmul_G :
    HasOrderMultiplePoint roasbeefSmallC384k1 G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y := by
  sorry

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `roasbeefLeanCert384k1`. -/
theorem roasbeefLeanCert384k1_n_nsmul_G :
    HasOrderMultiplePoint roasbeefLeanCert384k1 G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y := by
  sorry

/-- Unconditional cofactor-1 group-order closure (`#E(𝔽_p) = c.n`, `h = 1`, `⟨G⟩ = ⊤`, and bijection
`ZMod c.n ≃ E(𝔽_p)`) across all five 384-bit `secp384k1` candidates (including all four `n < p` curves). -/
theorem all_five_secp384k1_cofactor_one_and_bijective :
    HasCofactorOneGenerator roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y ∧
    HasCofactorOneGenerator callebtc384k1 G_callebtc384k1_x G_callebtc384k1_y ∧
    HasCofactorOneGenerator roasbeefMain384k1 G_roasbeefMain384k1_x G_roasbeefMain384k1_y ∧
    HasCofactorOneGenerator roasbeefSmallC384k1 G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y ∧
    HasCofactorOneGenerator roasbeefLeanCert384k1 G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y := by
  sorry

/-- Unconditional universal Cheon `n - 1` immunity floor (`> 2^186`) on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_cheon_nm1_floor_unconditional
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 186 < cheonCost roasbeefTwistOptB11.n d ∧
    2 ^ 186 < cheonSDHCost roasbeefTwistOptB11.n d := by sorry

/-- Unconditional `> 2^56×` Cheon separation (`roasbeefTwistOptB11` vs `callebtc384k1`). -/
theorem callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < cheonCost roasbeefTwistOptB11.n d := by sorry

/-- Exact 383-bit MOV embedding degree on `roasbeefTwistOptB11`: `orderOf(p mod n) = (n - 1) / 2 > 2^382`. -/
theorem roasbeefTwistOptB11_embedding_degree_exact :
    orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) =
      (roasbeefTwistOptB11.n - 1) / 2 ∧
    2 ^ 382 < orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) := by sorry

/-- Exact 382-bit doubling-orbit period on `roasbeefTwistOptB11`: `orderOf(2 mod n) = (n - 1) / 4 > 2^381`. -/
theorem roasbeefTwistOptB11_doubling_order_exact :
    orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 ∧
    2 ^ 381 < orderOf (2 : ZMod roasbeefTwistOptB11.n) := by sorry

/-- Exact 383-bit MOV embedding degree on `roasbeefLeanCert384k1`: `orderOf(p mod n) = (n - 1) / 2 > 2^382`. -/
theorem roasbeefLeanCert384k1_embedding_degree_exact :
    orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) =
      (roasbeefLeanCert384k1.n - 1) / 2 ∧
    2 ^ 382 < orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) := by sorry

/-- Exact 383-bit doubling-orbit period on `roasbeefLeanCert384k1`: `orderOf(2 mod n) = (n - 1) / 3 > 2^382`. -/
theorem roasbeefLeanCert384k1_doubling_order_exact :
    orderOf (2 : ZMod roasbeefLeanCert384k1.n) = (roasbeefLeanCert384k1.n - 1) / 3 ∧
    2 ^ 382 < orderOf (2 : ZMod roasbeefLeanCert384k1.n) := by sorry

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_expSum_sharp_weil :
    SatisfiesSharpWeil roasbeefTwistOptB11.p roasbeefTwistOptB11.n 0
      (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)
      G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y := by sorry

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `callebtc384k1`. -/
theorem callebtc384k1_expSum_sharp_weil :
    SatisfiesSharpWeil callebtc384k1.p callebtc384k1.n 0
      (callebtc384k1.b : ZMod callebtc384k1.p)
      G_callebtc384k1_x G_callebtc384k1_y := by sorry

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `roasbeefMain384k1`. -/
theorem roasbeefMain384k1_expSum_sharp_weil :
    SatisfiesSharpWeil roasbeefMain384k1.p roasbeefMain384k1.n 0
      (roasbeefMain384k1.b : ZMod roasbeefMain384k1.p)
      G_roasbeefMain384k1_x G_roasbeefMain384k1_y := by sorry

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `roasbeefSmallC384k1`. -/
theorem roasbeefSmallC384k1_expSum_sharp_weil :
    SatisfiesSharpWeil roasbeefSmallC384k1.p roasbeefSmallC384k1.n 0
      (roasbeefSmallC384k1.b : ZMod roasbeefSmallC384k1.p)
      G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y := by sorry

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `roasbeefLeanCert384k1`. -/
theorem roasbeefLeanCert384k1_expSum_sharp_weil :
    SatisfiesSharpWeil roasbeefLeanCert384k1.p roasbeefLeanCert384k1.n 0
      (roasbeefLeanCert384k1.b : ZMod roasbeefLeanCert384k1.p)
      G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y := by sorry

/-! ### 7C. Unconditional Radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Direct Dynamic PC Floors (3 Theorems) -/

/-- Exact 384-bit dense Macaulay layer-width binomial lower bounds and sparse PC size thresholds. -/
theorem secp384k1_macaulay_and_sparse_arithmetic :
    2 ^ 208 < Nat.choose 256 67 ∧
    2 ^ 204 < Nat.choose 288 58 ∧
    2 ^ 43 < (17046077302411 : ℕ) ∧
    2 ^ 64 < (26981184434653034496 : ℕ) := by sorry

/-- Unconditional radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) direct dynamic PC lockout,
dense Macaulay layer counts, sparse PC monomial-size lower bounds, and exact `S₄` leading-coefficient /
discriminant identities on literal `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_semaev_pc_floor :
    (2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod roasbeefTwistOptB11.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod roasbeefTwistOptB11.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
      ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
      ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
        17046077302411 ≤ proofMonomialSize L) ∧
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod roasbeefTwistOptB11.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod roasbeefTwistOptB11.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
      ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
      ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
        26981184434653034496 ≤ proofMonomialSize L) ∧
    (∀ x₁ x₂ x₄ : ZMod roasbeefTwistOptB11.p,
      (semaevS4Coeffs (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄).1 =
        semaevS3 (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄ ^ 2 ∧
      let (c₄, c₃, c₂, c₁, c₀) :=
        semaevS4Coeffs (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄
      let θ₁ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄
      let θ₂ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₁ x₄ x₂
      let θ₃ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₂ x₄ x₁
      quarticDisc c₄ c₃ c₂ c₁ c₀ = ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2) := by sorry

/-- Simultaneous unconditional radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) direct dynamic PC
lockout across all five 384-bit `secp384k1` candidates. -/
theorem all_secp384k1_semaev_pc_and_macaulay_floors :
    (2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
    (∀ c ∈ allSecp384k1Candidates,
      ∃ _ : Fact c.p.Prime,
        (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod c.p)
           (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
           (xR c₀ c₁ : ZMod c.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod c.p)
           (_hw : ∀ i j, w i j ≠ 0),
          let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
          let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (c.b : ZMod c.p))
            (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
          ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
          ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
          ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
            17046077302411 ≤ proofMonomialSize L) ∧
        (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod c.p)
           (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
           (xR c₀ c₁ c₂ : ZMod c.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod c.p)
           (_hw : ∀ i j, w i j ≠ 0),
          let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
          let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (c.b : ZMod c.p))
            (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
            (boxConst hB2 rem xR)).val
          ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
          ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
          ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
            26981184434653034496 ≤ proofMonomialSize L)) := by sorry

/-! ### 7D. Zero-Hypothesis `roasbeefTwistOptB11` Seven-Shield Semaev PC Fortress & Companions (4 Theorems) -/

/-- Unconditional plain (`m = 1`) affine-query GGM `> 2^191` query floor on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_plain_ggm_unconditional
    {q : ℕ} (A : PlainGenericAdv roasbeefTwistOptB11.n q)
    (hprob : roasbeefTwistOptB11.n ≤ 2 * plainWinCount A) :
    2 ^ 191 < q := by sorry

/-- Unconditional GLV-6 orbit-equivariant GGM `> 2^190` query floor on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_glv6_ggm_unconditional
    {q : ℕ} (A : GLVGenericAdv roasbeefTwistOptB11.n q)
    (hprob : roasbeefTwistOptB11.n ≤ 2 * glvWinCount (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A) :
    2 ^ 190 < q := by sorry

/-- Unconditional Auxiliary-Input GGM `S · T²` precomputation vise on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_ai_ggm_unconditional
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = roasbeefTwistOptB11.n)
    {S T : ℕ} (A : AIGenericAdversary roasbeefTwistOptB11.n L S T)
    (hprob : roasbeefTwistOptB11.n.factorial * roasbeefTwistOptB11.n ≤ 2 * aiTotalWinCount A) :
    (roasbeefTwistOptB11.n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
    (S ≤ T → 2 ^ 126 < T) ∧
    (S ≤ 2 ^ 64 → 2 ^ 157 < T) ∧
    (S = 0 → 2 ^ 189 < T) := by sorry

/-- Capstone 1: Zero-hypothesis Seven-Shield Semaev PC Fortress for `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_seven_shield_semaev_pc_fortress :
    ((Nat.Prime roasbeefTwistOptB11.p ∧ Nat.Prime roasbeefTwistOptB11.n ∧
      Nat.Prime q373_twistOpt ∧ Nat.Prime qTwRoasbeefTwistOpt) ∧
     AlgebraicCoreValid roasbeefTwistOptB11 ∧
     GLVCubeRootValid roasbeefTwistOptB11 glvRoasbeefTwistOptB11 ∧
     (roasbeefTwistOptB11.n < roasbeefTwistOptB11.p ∧
      HasCofactorOneGenerator roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y) ∧
     SatisfiesSharpWeil roasbeefTwistOptB11.p roasbeefTwistOptB11.n 0
       (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)
       G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y) ∧
    ((∀ (q : ℕ) (A : GLVGenericAdv roasbeefTwistOptB11.n q),
        roasbeefTwistOptB11.n ≤
          2 * glvWinCount (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A →
        2 ^ 190 < q) ∧
     2 ^ 63 * Nat.sqrt secp256k1.n < Nat.sqrt roasbeefTwistOptB11.n) ∧
    (∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = roasbeefTwistOptB11.n →
      ∀ (S T : ℕ) (A : AIGenericAdversary roasbeefTwistOptB11.n L S T),
        roasbeefTwistOptB11.n.factorial * roasbeefTwistOptB11.n ≤ 2 * aiTotalWinCount A →
        (roasbeefTwistOptB11.n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
        (S ≤ T → 2 ^ 126 < T) ∧ (S ≤ 2 ^ 64 → 2 ^ 157 < T) ∧ (S = 0 → 2 ^ 189 < T)) ∧
    (2 ^ 127 * secp256k1.n < roasbeefTwistOptB11.n) ∧
    ((∀ d : ℕ, d ∣ roasbeefTwistOptB11.n - 1 →
        2 ^ 186 < cheonCost roasbeefTwistOptB11.n d ∧
        2 ^ 186 < cheonSDHCost roasbeefTwistOptB11.n d ∧
        2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < cheonCost roasbeefTwistOptB11.n d) ∧
     orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 2 ∧
     2 ^ 382 < orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) ∧
     orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 ∧
     2 ^ 381 < orderOf (2 : ZMod roasbeefTwistOptB11.n)) ∧
    ((3 : ℤ) ∣ roasbeefTwistOptB11.twistE3 ∧
     roasbeefTwistOptB11.quadTwistOrder = 3 * qTwRoasbeefTwistOpt ∧
     2 ^ 382 < qTwRoasbeefTwistOpt ∧
     2 ^ 191 < Nat.sqrt qTwRoasbeefTwistOpt ∧
     2 ^ 81 * Nat.sqrt (secp256k1.quadTwistOrder / 114286177161) <
       Nat.sqrt (roasbeefTwistOptB11.quadTwistOrder / 3)) ∧
    ((2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
     (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod roasbeefTwistOptB11.p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod roasbeefTwistOptB11.p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
       ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
         17046077302411 ≤ proofMonomialSize L) ∧
     (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod roasbeefTwistOptB11.p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ c₂ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod roasbeefTwistOptB11.p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
         (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
       ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
         26981184434653034496 ≤ proofMonomialSize L) ∧
     (∀ (F W₂ W₃ : ℕ), 0 < F →
       2 * roasbeefTwistOptB11.n ≤ F * (W₂ - F ^ 2) → F ^ 2 ≤ W₂ →
       6 * roasbeefTwistOptB11.n ≤ F ^ 2 * (W₃ - F ^ 2) → F ^ 2 ≤ W₃ →
       27 * roasbeefTwistOptB11.n ^ 2 ≤ W₂ ^ 3 ∧ 24 * roasbeefTwistOptB11.n ≤ W₃ ^ 2)) := by
  sorry

/-! ### 7E. Zero-Hypothesis `NIST P-521` Seven-Shield Semaev PC Fortress & Companions (5 Theorems) -/

/-- Unconditional `> 2^128` MOV embedding-degree lower bound on `NIST P-521`. -/
theorem p521_embedding_degree_ge_2_128_unconditional :
    474718379618795181125750633442638777134 ∣ orderOf (p521_p : ZMod p521_n) ∧
    2 ^ 128 < orderOf (p521_p : ZMod p521_n) := by sorry

/-- Unconditional `> 2^93` quadratic-twist MOV embedding-degree lower bound on `NIST P-521`. -/
theorem p521_twist_embedding_degree_ge_2_93_unconditional :
    p521_q_twist - 1 =
      2 * 3 * 2389 * 377593 * p521_qtw_m1_q64 * p521_qtw_m1_q365 ∧
    15457637284392651583967641739 ∣ orderOf (p521_p : ZMod p521_q_twist) ∧
    2 ^ 93 < orderOf (p521_p : ZMod p521_q_twist) := by sorry

/-- Unconditional plain (`m = 1`) affine-query GGM `> 2^260` query floor on `NIST P-521`. -/
theorem p521_plain_ggm_half_gt_2pow260
    {q : ℕ} (A : PlainGenericAdv p521_n q)
    (hprob : p521_n ≤ 2 * plainWinCount A) :
    2 ^ 260 < q := by sorry

/-- Unconditional Auxiliary-Input GGM `S · T²` precomputation vise on `NIST P-521`. -/
theorem p521_ai_ggm_floors
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = p521_n)
    {S T : ℕ} (A : AIGenericAdversary p521_n L S T)
    (hprob : p521_n.factorial * p521_n ≤ 2 * aiTotalWinCount A) :
    (p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
    (S ≤ T → 2 ^ 172 < T) ∧
    (S ≤ 2 ^ 64 → 2 ^ 226 < T) ∧
    (S = 0 → 2 ^ 258 < T) := by sorry

/-- Capstone 2: Zero-hypothesis Seven-Shield Semaev PC Fortress for `NIST P-521`. -/
theorem nist_p521_seven_shield_semaev_pc_fortress :
    ((Nat.Prime p521_p ∧ Nat.Prime p521_n ∧ Nat.Prime p521_q_twist ∧
      Nat.Prime p521_nm1_p391 ∧ Nat.Prime p521_qtw_m1_q365 ∧ Nat.Prime p521_cm_q277) ∧
     HasShortWeierstrassCofactorOne p521_p p521_n (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_Gx p521_Gy ∧
     (p521_n ≠ p521_p ∧ p521_trace ≠ 0 ∧ p521_trace ≠ 1 ∧ p521_trace ^ 2 < 4 * (p521_p : ℤ)) ∧
     (drand48BytesNat 20 (drand48Step^[20 * 1135] (871002724 * 2 ^ 16 + 0x330E)) 0 = p521_seed_bytes_nat) ∧
     Squarefree (4 * p521_p - (p521_p + 1 - p521_n) ^ 2)) ∧
    ((orderOf (p521_p : ZMod p521_n) = (p521_n - 1) / 4 ∧ 2 ^ 518 < orderOf (p521_p : ZMod p521_n)) ∧
     (orderOf (2 : ZMod p521_n) = (p521_n - 1) / 2 ∧ 2 ^ 519 < orderOf (2 : ZMod p521_n)) ∧
     (orderOf (p521_p : ZMod p521_q_twist) = (p521_q_twist - 1) / 6 ∧
      2 ^ 457 < orderOf (p521_p : ZMod p521_q_twist)) ∧
     orderOf (2 : ZMod p521_q_twist) = p521_q_twist - 1 ∧
     2 ^ 460 < p521_q_twist) ∧
    SatisfiesSharpWeil p521_p p521_n (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_Gx p521_Gy ∧
    ((∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = p521_n →
        ∀ (S T : ℕ) (A : AIGenericAdversary p521_n L S T),
          p521_n.factorial * p521_n ≤ 2 * aiTotalWinCount A →
          (p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
          (S ≤ T → 2 ^ 172 < T) ∧ (S ≤ 2 ^ 64 → 2 ^ 226 < T) ∧ (S = 0 → 2 ^ 258 < T)) ∧
     2 ^ 265 * secp256k1.n < p521_n ∧
     2 ^ 137 * roasbeefTwistOptB11.n < p521_n) ∧
    ((∀ x₁ x₂ x₃ : ZMod p521_p,
        semaevS3 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₃ =
          ∑ m : Fin 5,
            (p521S3Weight m : ZMod p521_p) *
              ((x₁ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
              ((x₂ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
              ((x₃ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3))) ∧
     (∀ x₁ x₂ x₄ : ZMod p521_p,
        (semaevS4Coeffs (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄).1 =
          semaevS3 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄ ^ 2 ∧
        let (c₄, c₃, c₂, c₁, c₀) :=
          semaevS4Coeffs (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄
        let θ₁ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄
        let θ₂ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₄ x₂
        let θ₃ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₂ x₄ x₁
        quarticDisc c₄ c₃ c₂ c₁ c₀ = ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2)) ∧
    ((2 ^ 282 < Nat.choose 348 90 ∧ 2 ^ 271 < Nat.choose 390 75) ∧
     (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 174), Fin 2 → ZMod p521_p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ : ZMod p521_p) (w : ∀ _ : Fin 2, Fin 174 → ZMod p521_p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 2) (_ : Fin 174), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS3 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 174) hB2 rem 89 P (mBoxOne (k := fun _ => 174) hB2) ∧
       ∀ L, PCStep (k := fun _ => 174) hB2 rem P L → mBoxOne (k := fun _ => 174) hB2 ∈ L →
         482106187488880783 ≤ proofMonomialSize L) ∧
     (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 130), Fin 2 → ZMod p521_p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ c₂ : ZMod p521_p) (w : ∀ _ : Fin 3, Fin 130 → ZMod p521_p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 3) (_ : Fin 130), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS4 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
         (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 130) hB2 rem 74 P (mBoxOne (k := fun _ => 130) hB2) ∧
       ∀ L, PCStep (k := fun _ => 130) hB2 rem P L → mBoxOne (k := fun _ => 130) hB2 ∈ L →
         1477294451229287448576 ≤ proofMonomialSize L) ∧
     (∀ (F W₂ W₃ : ℕ), 0 < F →
       2 * p521_n ≤ F * (W₂ - F ^ 2) → F ^ 2 ≤ W₂ →
       6 * p521_n ≤ F ^ 2 * (W₃ - F ^ 2) → F ^ 2 ≤ W₃ →
       27 * p521_n ^ 2 ≤ W₂ ^ 3 ∧ 24 * p521_n ≤ W₃ ^ 2)) ∧
    ((∀ k r : ZMod p521_n,
        ∑ c ∈ Finset.univ.filter (fun c : ZMod p521_n => c ≠ 0),
          ‖shorCosetQft2D p521_n k r c (c * k)‖ ^ 2 = ((p521_n : ℝ) - 1) / (p521_n : ℝ)) ∧
     1 - (1 : ℝ) / (2 ^ 520 : ℝ) < ((p521_n : ℝ) - 1) / (p521_n : ℝ) ∧
     rnslLogicalQubits 521 10 = 4719 ∧
     500 * 521 ^ 3 < 2 ^ 37 ∧
     2 ^ 26 * (500 * 521 ^ 3) < 2 ^ 63 ∧
     2 ^ 90 * (500 * 521 ^ 3) < 2 ^ 127) := by sorry

/-! ### 7F. Cross-Curve Unconditional Numeric Ladder (1 Theorem) -/

/-- Capstone 3: Cross-curve unconditional numeric ladder (`secp256k1 → roasbeefTwistOptB11 → NIST P-521`). -/
theorem secp256k1_secp384k1_p521_unconditional_ladder :
    (Nat.Prime secp256k1.p ∧ Nat.Prime secp256k1.n ∧ Nat.Prime secp256k1_q_twist ∧
     Nat.Prime roasbeefTwistOptB11.p ∧ Nat.Prime roasbeefTwistOptB11.n ∧ Nat.Prime qTwRoasbeefTwistOpt ∧
     Nat.Prime p521_p ∧ Nat.Prime p521_n ∧ Nat.Prime p521_q_twist) ∧
    (2 ^ 127 * secp256k1.n < roasbeefTwistOptB11.n ∧
     2 ^ 137 * roasbeefTwistOptB11.n < p521_n ∧
     2 ^ 163 * secp256k1_q_twist < qTwRoasbeefTwistOpt ∧
     2 ^ 77 * qTwRoasbeefTwistOpt < p521_q_twist) ∧
    (2 ^ 139 < Nat.choose 170 46 ∧
     2 ^ 208 < Nat.choose 256 67 ∧
     2 ^ 282 < Nat.choose 348 90 ∧
     2 ^ 141 < Nat.choose 192 42 ∧
     2 ^ 204 < Nat.choose 288 58 ∧
     2 ^ 271 < Nat.choose 390 75) ∧
    ((1979791181 : ℕ) < 17046077302411 ∧
     (17046077302411 : ℕ) < 482106187488880783 ∧
     (123121431443729940 : ℕ) < 26981184434653034496 ∧
     (26981184434653034496 : ℕ) < 1477294451229287448576) := by sorry

end Secp384k1Fortress
