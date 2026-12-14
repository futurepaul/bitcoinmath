module

public import BlockSquaring.CurvePrimes
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Shared Mathematical Interface Definitions for `bitcoin-block-squaring-deg2-deg3`

Defines all pure-Mathlib4 public mathematical objects shared verbatim between `Challenge.lean`
and `Solution.lean` in namespace `BlockSquaring`:
1. Binary arithmetic (`boolToZ2`, `z2ToBool`), `AND/XOR/1` straight-line circuits
   (`MCAffine`, `MCGate`, `MCProgram`, `MCCircuit`), and helper-AND gate count
   (`mcWireReadByGate`, `mcProgramHelperCount`, `mcCircuitHelperCount`, `affSubspace`).
2. Complex unit-circle additive character `eCircle`, little-endian bit decoding `bitDecode`,
   binary inner product `bitInner`, Walsh–Riesz sums `walshRieszSum`, discrete Fejér kernel
   `fejerKernel`, and shifted trapezoidal reproducing kernel `trapKernel`.
3. Shifted short-Weierstrass polynomials `shiftedWeierstrassPoly` and global shift-smoothness
   `GloballyShiftSmooth`.
4. Exact Boolean polynomial degree `HasBoolDegLe`, recursive block-squaring bound `iterBlockBound`,
   signed integer threshold (`ComputedByIntThresholdOfPolyDeg`) and unweighted majority
   (`ComputedByMajOfPolyDeg`) circuits over degree-`≤ d` `GF(2)` polynomials.
5. Literal Bitcoin `secp256k1` (`isValidSecpXMod`, `isValidSecpXStrict`) and `NIST P-521`
   (`isValidP521XMod`, `isValidP521XStrict`) `x`-coordinate validity predicates.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BlockSquaring

open scoped BigOperators Polynomial

/-! ## 1. `𝔽₂` Helpers & Straight-Line `AND/XOR/1` Multiplicative-Complexity Circuits -/

/-- Canonical embedding `Bool → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-- Canonical inverse `ZMod 2 → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def z2ToBool (a : ZMod 2) : Bool :=
  a == 1

/-- An `𝔽₂`-affine linear form `const ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

/-- Evaluation of an `𝔽₂`-affine linear form on `k` Boolean wire values. -/
def MCAffine.eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (L.mask i && v i)) L.const

/-- One `AND` gate multiplying two arbitrary `𝔽₂`-affine combinations of the `k` existing wires. -/
structure MCGate (k : ℕ) : Type where
  left : MCAffine k
  right : MCAffine k

/-- A straight-line program of `g` `AND` gates over `n` primary Boolean inputs. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | nil : MCProgram n 0
  | snoc {k : ℕ} (prev : MCProgram n k) (gate : MCGate (n + k)) : MCProgram n (k + 1)

/-- Evaluation of all `n + k` wires (primary inputs followed by gate outputs) of an `MCProgram`. -/
def MCProgram.evalWires {n : ℕ} : {k : ℕ} → MCProgram n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .nil, x => fun i => x (Fin.cast (Nat.add_zero n) i)
  | _ + 1, .snoc prev gate, x =>
      let w := prev.evalWires x
      let out := gate.left.eval w && gate.right.eval w
      Fin.snoc (α := fun _ => Bool) w out

/-- An unrestricted non-bilinear `AND/XOR/1` circuit with `mcSize` `AND` gates and `m` outputs. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

/-- Evaluation of an `MCCircuit` on an `n`-bit input. -/
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.prog.evalWires x)

/-- Exact functional computation predicate for an `MCCircuit`. -/
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-! ## 2. Discrete Fourier Kernel & Walsh–Riesz Sums -/

/-- Complex unit-circle additive character `e(θ) = exp(2πi θ)`. -/
noncomputable def eCircle (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

/-- Little-endian natural decoding of an `m`-bit Boolean vector `x : Fin m → Bool`. -/
def bitDecode {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then 2 ^ j.val else 0

/-- Binary inner product `⟨a, x⟩ mod 2` for `a, x : Fin m → Bool`. -/
def bitInner {m : ℕ} (a x : Fin m → Bool) : ZMod 2 :=
  ∑ j : Fin m, boolToZ2 (a j) * boolToZ2 (x j)

/-- Real `±1` sign `(-1)^z` for `z : ZMod 2`. -/
def z2SignR (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

/-- Binary Walsh–Riesz exponential sum on `[0, 2^m)`:
`F_a(θ) = ∑_{x ∈ {0,1}^m} (-1)^{⟨a, x⟩} e(x θ)`. -/
noncomputable def walshRieszSum {m : ℕ} (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)

/-- Discrete Fejér kernel `K_R(φ) = ∑_{|k| < R} (1 - |k| / R) e(k φ)`. -/
noncomputable def fejerKernel (R : ℕ) (φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
    ((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℂ) * eCircle ((k : ℝ) * φ)

/-- Shifted trapezoidal (generalized de la Vallée Poussin) reproducing kernel:
`T_{A, B, c}(φ) = e(c φ) · (A K_A(φ) - B K_B(φ)) / (A - B)`. -/
noncomputable def trapKernel (A B c : ℕ) (φ : ℝ) : ℂ :=
  eCircle ((c : ℝ) * φ) *
    (((A : ℂ) * fejerKernel A φ - (B : ℂ) * fejerKernel B φ) / ((A - B : ℕ) : ℂ))

/-! ## 3. Shifted Short-Weierstrass Cubics & Global Shift-Smoothness -/

/-- Shifted short-Weierstrass cubic `(X + s)³ + a (X + s) + b` as a polynomial over `ZMod p`. -/
noncomputable def shiftedWeierstrassPoly {p : ℕ} (a b s : ZMod p) : (ZMod p)[X] :=
  (Polynomial.X + Polynomial.C s) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C s) + Polynomial.C b

/-- A short Weierstrass cubic `X³ + a X + b` over `ZMod p` is **globally shift-smooth** if over
every field extension `K` of `ZMod p`, `H` has no repeated roots and `H(X)` and `H(X + c)` share
no common roots for every `c ≠ 0` in `ZMod p`. -/
def GloballyShiftSmooth {p : ℕ} [Fact p.Prime] (a b : ZMod p) : Prop :=
  ∀ (K : Type) [Field K] [CharP K p],
    let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
    (∀ c : ZMod p, c ≠ 0 → ∀ x : K,
      ¬ (x ^ 3 + φ a * x + φ b = 0 ∧ (x + φ c) ^ 3 + φ a * (x + φ c) + φ b = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + φ a * x + φ b = 0 ∧ 3 * x ^ 2 + φ a = 0))

/-! ## 4. Boolean Polynomial Degree, Block-Squaring Bound, & Circuit Models -/

/-- Exact Boolean polynomial degree `≤ d` predicate on `(Fin m → Bool) → ZMod 2` via
iterated discrete derivatives (`HasBoolDegLe 0` = constant, `HasBoolDegLe 1` = affine, etc.). -/
def HasBoolDegLe {m : ℕ} : ℕ → ((Fin m → Bool) → ZMod 2) → Prop
  | 0, f => ∃ c : ZMod 2, ∀ x, f x = c
  | d + 1, f => ∀ h : Fin m → Bool,
      HasBoolDegLe d (fun x => f (fun i => xor (x i) (h i)) + f x)

/-- Recursive correlation upper bound produced by `rs.length` nested block-squaring steps with
block widths `rs : List ℕ` above a base affine error `base`. -/
noncomputable def iterBlockBound (base : ℝ) : List ℕ → ℝ
  | [] => base
  | r :: rest => Real.sqrt (((2 ^ r : ℕ) : ℝ)⁻¹ + iterBlockBound base rest)

/-- Sign map `Bool → {1, -1} ⊂ ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Boolean quadratic-residue indicator via `quadraticChar`. -/
noncomputable def isQRBool {p : ℕ} [Fact p.Prime] (u : ZMod p) : Bool :=
  if quadraticChar (ZMod p) u = 1 then true else false

/-- A `±1`-valued target `target : (Fin m → Bool) → ℝ` is computed by a weight-`≤ W` integer
linear threshold gate over degree-`≤ d` `GF(2)` polynomials (`THR_W ∘ Poly_d`).
Requires strictly positive signed margin (ties excluded); any constant bias represented by a
degree-`0` constant polynomial counts toward `W`. -/
def ComputedByIntThresholdOfPolyDeg {m : ℕ} (d W : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (s : ℕ) (w : Fin s → ℤ) (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    (∑ i : Fin s, (w i).natAbs) ≤ W ∧
    ∀ x : Fin m → Bool, 0 < target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x)

/-- A `±1`-valued target is computed by an unweighted majority gate of fan-in `s` over
degree-`≤ d` `GF(2)` polynomials (`MAJ_s ∘ Poly_d`; negations are absorbed into `+ 1`, strictly
positive signed margin with ties excluded, any degree-`0` bias counted in fan-in `s`). -/
def ComputedByMajOfPolyDeg {m : ℕ} (d s : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    ∀ x : Fin m → Bool, 0 < target x * ∑ i : Fin s, z2SignR (polys i x)

/-- `true` iff wire index `w` is read by the left or right affine input of at least one AND gate
in `P : MCProgram m g`. Because gate `k` only accesses wires `< m + k`, gate `j`'s output wire
`m + j` is read iff some strictly later AND gate `k > j` consumes it (i.e., gate `j` is a
non-terminal "helper" AND gate rather than a terminal AND gate). -/
def mcWireReadByGate {m : ℕ} : {g : ℕ} → MCProgram m g → ℕ → Bool
  | 0, .nil, _ => false
  | k + 1, .snoc prev gate, w =>
      mcWireReadByGate prev w ||
      if h : w < m + k then
        gate.left.mask ⟨w, h⟩ || gate.right.mask ⟨w, h⟩
      else false

/-- Number of non-terminal ("helper") AND gates in `P : MCProgram m g` — i.e., AND gates whose
output wire feeds into at least one later AND gate. Terminal AND gates (feeding only into the
final XOR output) contribute `0` to this count and may be arbitrarily numerous. -/
def mcProgramHelperCount {m g : ℕ} (P : MCProgram m g) : ℕ :=
  (Finset.univ.filter fun j : Fin g => mcWireReadByGate P (m + j.val) = true).card

/-- Number of non-terminal ("helper") AND gates in an arbitrary-depth `MCCircuit`. -/
def mcCircuitHelperCount {m r : ℕ} (C : MCCircuit m r) : ℕ :=
  mcProgramHelperCount C.prog

/-- Affine subspace of `{0,1}^m` cut out by a list of `𝔽₂`-affine linear equations `⟨a, x⟩ + b = 0`. -/
def affSubspace {m : ℕ} (eqs : List ((Fin m → Bool) × ZMod 2)) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun x => ∀ e ∈ eqs, bitInner e.1 x + e.2 = 0

/-! ## 5. Literal Bitcoin `secp256k1` & `NIST P-521` Validity Predicates -/

/-- Literal Bitcoin `secp256k1` `x`-coordinate validity predicate on `m`-bit inputs (mod `secp256k1_p`):
`true` iff `∃ y : ZMod secp256k1_p, y² = x³ + 7`. For `m = 255`, every `bitDecode x < 2^255 < p`
is automatically canonical. -/
noncomputable def isValidSecpXMod (m : ℕ) (x : Fin m → Bool) : Bool :=
  isQRBool ((bitDecode x : ZMod secp256k1_p) ^ 3 + (7 : ZMod secp256k1_p))

/-- Literal full-width 256-bit Bitcoin `secp256k1` `x`-coordinate validity predicate:
`true` iff `bitDecode x < secp256k1_p` AND `∃ y : ZMod secp256k1_p, y² = x³ + 7`. -/
noncomputable def isValidSecpXStrict (x : Fin 256 → Bool) : Bool :=
  decide (bitDecode x < secp256k1_p) && isValidSecpXMod 256 x

/-- Literal `NIST P-521` `x`-coordinate validity predicate on `m`-bit inputs (mod `p521_p`):
`true` iff `∃ y : ZMod p521_p, y² = x³ - 3x + p521_b`. For `m = 520`, every `bitDecode x < 2^520 < p521_p`
is automatically canonical. -/
noncomputable def isValidP521XMod (m : ℕ) (x : Fin m → Bool) : Bool :=
  isQRBool ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
    (p521_b : ZMod p521_p))

/-- Literal full-width 521-bit `NIST P-521` `x`-coordinate validity predicate:
`true` iff `bitDecode x < p521_p` AND `∃ y : ZMod p521_p, y² = x³ - 3x + p521_b`. -/
noncomputable def isValidP521XStrict (x : Fin 521 → Bool) : Bool :=
  decide (bitDecode x < p521_p) && isValidP521XMod 521 x

end BlockSquaring
