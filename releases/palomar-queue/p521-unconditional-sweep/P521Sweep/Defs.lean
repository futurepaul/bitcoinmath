module

public import P521Sweep.P521Base
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Matrix.Basic

/-!
# Shared Public Mathematical Interface for `p521-unconditional-sweep`

All public statement definitions shared identically between `Challenge.lean` and `Solution.lean`
(compiled under default recursion depth and default heartbeat limit, with zero internal proof
witnesses):
1. Boolean cubes (`Cube`, `encodeNat`, `decodeNat`, `splitLowBits`), sign-rank (`boolSign`,
   `boolSignMatrix`, `SignRealizes`, `signRank`), and unbounded-error communication (`UPPProtocol`).
2. Depth-2 threshold circuit models (`linSum`, `RealLTF`, `evalLTF`, `evalThSRealLTF`,
   `evalMajSRealLTF`, `Depth2ThrCircuit`, `Depth2MajCircuit`), Muroga weight ceiling
   (`murogaCoordBound`, `murogaWeightBound`), and layered-DAG `TC⁰` circuits (`weightedSum`,
   `TC0Layer`, `TC0DAG`, `TC0Circuit`).
3. Discrete indicator Fourier sum (`indicatorFourierSum`).
4. Short-Weierstrass generator-averaged `lsb(k)` targets (`swCurve`, `swAffCurve`, `swPtX`,
   `swPtY`, `p521_G_sw`, `swValidPred`, `swValidSet`, `swEvenYDlog`, `swLsbAtGen`) and single-key
   `NIST P-521` curve-membership targets (`isValidP521XNat`, `isValidP521XBool`,
   `p521SplitSignMatrix`).
5. Exact `x`-only routed rational-bank and single-shared-polynomial-wire Möbius algebraic ECDLP
   models (`swCubic`, `swReduceA`, `swReduceB`, `tracePoly`, `IsXOnlyRouter`, `RoutedRatBank`,
   `SharedPolyWireCircuit`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace P521Sweep

open scoped BigOperators Polynomial

/-! ## 1. Boolean Cubes, Bit-Splits, Sign-Rank, & `UPP` Communication Protocols -/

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

/-! ## 2. Depth-2 Threshold Circuits, Muroga Bound, & Layered-DAG `TC⁰` Circuits -/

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

/-- Completely unrestricted depth-2 threshold circuit (`THR_s ∘ THR`, arbitrary real weights on both layers). -/
structure Depth2ThrCircuit (n s : ℕ) where
  bottom : Fin s → RealLTF n
  top : RealLTF s

/-- Evaluate a `Depth2ThrCircuit n s` on `x : Cube n`. -/
noncomputable def Depth2ThrCircuit.eval {n s : ℕ} (C : Depth2ThrCircuit n s) (x : Cube n) : Bool :=
  C.top.eval (fun m => (C.bottom m).eval x)

/-- Unit-top-weight depth-2 threshold / majority circuit (`MAJ_s ∘ RealLTF`, `TH_t^s ∘ RealLTF`,
arbitrary real weights on all `s` bottom LTF gates). -/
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

/-- Per-coordinate Muroga–Toda–Takasu–Hadamard integer-weight bound on `s` Boolean inputs:
`⌊√((s + 1)^(s + 1)) / 2^s⌋`. -/
def murogaCoordBound (s : ℕ) : ℕ :=
  Nat.sqrt ((s + 1) ^ (s + 1)) / 2 ^ s

/-- `ℓ₁` weight-sum ceiling for any real-weight `RealLTF s` on `{0, 1}^s`:
`s * ⌊√((s + 1)^(s + 1)) / 2^s⌋`. -/
def murogaWeightBound (s : ℕ) : ℕ :=
  s * murogaCoordBound s

/-- Weighted integer sum of previous-layer Boolean wire values:
`∑ (w, wt) ∈ ws, if prev w then wt else 0`. -/
def weightedSum {prevWires : ℕ} (ws : List (Fin prevWires × ℤ))
    (prev : Fin prevWires → Bool) : ℤ :=
  (ws.map fun p => if prev p.1 then p.2 else 0).sum

/-- A single layer of `numGates` linear threshold (LTF) gates over `prevWires` input wires.
Gate `g` outputs `true` iff `threshold g ≤ weightedSum (inputs g) prev`. -/
structure TC0Layer (prevWires numGates : ℕ) where
  inputs : Fin numGates → List (Fin prevWires × ℤ)
  threshold : Fin numGates → ℤ

/-- Evaluate one `TC0Layer` given the Boolean values of the previous layer's wires. -/
def TC0Layer.eval {prevWires numGates : ℕ} (L : TC0Layer prevWires numGates)
    (prev : Fin prevWires → Bool) (g : Fin numGates) : Bool :=
  decide (L.threshold g ≤ weightedSum (L.inputs g) prev)

/-- Layered-DAG `TC⁰` circuit of depth `d` and output width `w` on `n` Boolean inputs:
layer `0` supplies all `2 * n + 2` literals and constants (`x_i`, `¬x_i`, `false`, `true`);
layers `1, ..., d` are arbitrary layers of integer-weighted linear threshold gates with
arbitrary fan-out across layers. -/
inductive TC0DAG (n : ℕ) : ℕ → ℕ → Type where
  | base : TC0DAG n 0 (2 * n + 2)
  | layer {d w m : ℕ} (prev : TC0DAG n d w) (L : TC0Layer w m) : TC0DAG n (d + 1) m

/-- A complete depth-`d` `TC⁰` circuit on `n` bits is a `TC0DAG n d 1` (single output wire). -/
abbrev TC0Circuit (n d : ℕ) := TC0DAG n d 1

/-- Total number of threshold gates in a `TC0DAG` (strictly counting layers `1..d`). -/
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

/-! ## 3. Discrete Indicator Fourier Sum -/

/-- Unnormalized discrete additive Fourier transform of the indicator of `I ⊆ ZMod N`:
`∑ x ∈ I, stdAddChar (ξ * x)`. -/
noncomputable def indicatorFourierSum {N : ℕ} [NeZero N] (I : Finset (ZMod N)) (ξ : ZMod N) : ℂ :=
  ∑ x ∈ I, ZMod.stdAddChar (ξ * x)

/-! ## 4. Short-Weierstrass Curve Coordinates, Generator-Averaged `lsb(k)`, & `isValidP521X` -/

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

/-- Literal `NIST P-521` generator viewed on `swAffCurve p521_p (-3) p521_b`
(definitionally identical to `p521_affCurve`). -/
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

/-- 521-bit Boolean predicate `isValidP521XBool` for single-key `NIST P-521` `x`-coordinate
membership on `Cube 521`. -/
noncomputable def isValidP521XBool (xb : Cube 521) : Bool :=
  isValidP521XNat (decodeNat xb)

/-- Sign matrix of `isValidP521XBool` across the low-bits split
`(u : Fin (2^a), v : Fin (2^bSplit))`. -/
noncomputable def p521SplitSignMatrix (a bSplit : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ bSplit)) ℝ :=
  boolSignMatrix (fun u v => isValidP521XBool (splitLowBits a bSplit 521 0 u v))

/-! ## 5. Exact `x`-Only Routed Rational-Bank & Shared-Polynomial-Wire Möbius ECDLP Models -/

/-- The right-hand cubic `g(X) = X³ + a·X + b ∈ 𝔽_p[X]`. -/
noncomputable def swCubic {p : ℕ} (a b : ZMod p) : (ZMod p)[X] :=
  Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b

/-- Even part `A(X)` in the canonical reduction `P(X, Y) ≡ A(X) + Y·B(X) (mod Y² - (X³ + aX + b))`. -/
noncomputable def swReduceA {p : ℕ} (a b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 0 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (swCubic a b) ^ (m 1 / 2)
    else 0

/-- Odd part `B(X)` in the canonical reduction `P(X, Y) ≡ A(X) + Y·B(X) (mod Y² - (X³ + aX + b))`. -/
noncomputable def swReduceB {p : ℕ} (a b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 1 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (swCubic a b) ^ (m 1 / 2)
    else 0

/-- An `x`-only (sign-invariant) router: `route (x, y) = route (x, -y)` for every `(x, y)`. -/
def IsXOnlyRouter {p B : ℕ} (route : ZMod p × ZMod p → Fin B) : Prop :=
  ∀ x y : ZMod p, route (x, y) = route (x, -y)

/-- Independent-branch routed rational bank: an arbitrary routing function selecting among `B`
bivariate rational branches `num j / den j`. -/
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

/-- A bucket `j : Fin B` is *used* if at least one nonzero curve point `k • G` routes to `j`. -/
def RoutedRatBank.IsUsedBucket {p B : ℕ} [Fact p.Prime] {a b : ZMod p}
    (bank : RoutedRatBank p B) (G : (swAffCurve p a b).Point) (n : ℕ) (j : Fin B) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ bank.route (swPtX G k, swPtY G k) = j

/-- Exact univariate negation-trace numerator polynomial
`Q_A(2 P_A - n Q_A) - g(X) Q_B(2 P_B - n Q_B)` on `y² = x³ + a·x + b`. -/
noncomputable def tracePoly {p : ℕ} (a b : ZMod p) (n : ℕ)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) : (ZMod p)[X] :=
  let PA := swReduceA a b P
  let PB := swReduceB a b P
  let QA := swReduceA a b Q
  let QB := swReduceB a b Q
  QA * (2 * PA - Polynomial.C (n : ZMod p) * QA) -
    swCubic a b * QB * (2 * PB - Polynomial.C (n : ZMod p) * QB)

/-- A single-shared-polynomial-wire routed Möbius circuit: one polynomial wire `w(X, Y)` and
per-bucket Möbius combiners `(c_j + a_j·w)/(d_j + b_j·w)`. -/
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

end P521Sweep
