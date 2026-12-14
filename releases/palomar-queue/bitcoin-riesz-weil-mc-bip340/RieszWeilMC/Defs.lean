module

public import RieszWeilMC.CurvePrimes
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Shared Public Mathematical Interface for `bitcoin-riesz-weil-mc-bip340`

All public Track 33 statement definitions shared identically between `Challenge.lean` and
`Solution.lean` (compiled under default recursion depth and default heartbeats, with zero
internal proof witnesses):
1. Unrestricted arbitrary-depth `MCCircuit` (`AND/XOR/1`) and full 16-gate `B2Circuit` models,
   plus `affSubspace`, `linComb`, and `chi`.
2. Sign-rank (`boolSign`, `boolSignMatrix`, `SignRealizes`, `signRank`) and unbounded-error
   communication protocol (`UPPProtocol`) definitions.
3. Discrete Walsh–Riesz sums, subset Riesz products, Fejér & trapezoidal reproducing kernels,
   Boolean degree-`≤ d` (`HasBoolDegLe`), `MAJ ∘ Poly_d` (`ComputedByMajOfPolyDeg`), and
   anti-aliased `sineMask`.
4. Literal `secp256k1` (`255`-bit) and `NIST P-521` (`520`-bit) curve-membership, Taproot
   symmetric ECDLP, arbitrary bit-partition (`PartitionLeft`/`PartitionRight`), and truncated
   multi-output scalar-multiplication (`secp256k1SmulLow22`, `p521SmulLow81`) targets.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace RieszWeilMC

open scoped BigOperators Classical

/-! ## 1. Boolean / `𝔽₂`, `MCCircuit`, & `B2Circuit` Models -/

/-- Convert a Boolean bit to `𝔽₂ = ZMod 2`. -/
def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-- Convert an element of `𝔽₂ = ZMod 2` back to `Bool`. -/
def z2ToBool (a : ZMod 2) : Bool :=
  a == 1

/-- Canonical coordinate equivalence between `(Fin N → Bool)` and `(Fin N → ZMod 2)`. -/
def boolVecToZ2 (N : ℕ) : (Fin N → Bool) ≃ (Fin N → ZMod 2) where
  toFun x i := boolToZ2 (x i)
  invFun v i := z2ToBool (v i)
  left_inv x := by
    funext i
    dsimp only
    cases x i <;> rfl
  right_inv v := by
    funext i
    dsimp only
    match v i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-! ### Unrestricted Arbitrary-Depth Multiplicative-Complexity Circuit Model (`MCCircuit`) -/

/-- An `𝔽₂`-affine linear form `const ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

/-- Evaluate an `𝔽₂`-affine form on `k` Boolean wires. -/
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

/-- Evaluate all `n + k` wires (inputs followed by gate outputs) of an `MCProgram`. -/
def MCProgram.evalWires {n : ℕ} : {k : ℕ} → MCProgram n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .nil, x => fun i => x (Fin.cast (Nat.add_zero n) i)
  | _ + 1, .snoc prev gate, x =>
      let w := prev.evalWires x
      let out := gate.left.eval w && gate.right.eval w
      Fin.snoc (α := fun _ => Bool) w out

/-- An unrestricted arbitrary-depth `AND/XOR/1` circuit with `mcSize` `AND` gates and `m` outputs. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

/-- Evaluate an `MCCircuit` on an `n`-bit input vector. -/
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.prog.evalWires x)

/-- Predicate stating that `C` computes the vector-valued Boolean map `F`. -/
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-! ### Full 16-Gate Binary Basis `B₂` Circuit Model (`B2Circuit`) -/

/-- An arbitrary two-input Boolean gate operation over `B₂`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- Whether a two-input Boolean gate depends nontrivially on both inputs. -/
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

/-- Whether a two-input Boolean gate is `XOR` or `XNOR`. -/
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- Whether a two-input Boolean gate is one of the 8 nonlinear (`AND`-type) gates in `B₂`. -/
def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

/-- Wire reference in a `B₂` straight-line program with `n` inputs and `g` preceding gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

/-- Lift a wire reference across one additional gate. -/
def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

/-- Single gate in a `B₂` straight-line program. -/
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

/-- Remap wire references inside a `B2Gate`. -/
def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

/-- Straight-line program over the full 16-gate binary basis `B₂`. -/
inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

/-- Multi-output circuit over the full 16-gate binary basis `B₂`. -/
structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

/-- Evaluate all gate outputs of a `B2Program`. -/
def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

/-- Evaluate any wire reference in a `B2Program`. -/
def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u

/-- Evaluate a `B2Circuit` on an `n`-bit input vector. -/
def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

/-- Predicate stating that a `B2Circuit` computes the vector-valued Boolean map `F`. -/
def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Extract all gates of a `B2Program` indexed by `Fin g`. -/
def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases (line.mapWires B2Wire.castSucc) (fun u => (prev.lines u).mapWires B2Wire.castSucc)

/-- Number of nonlinear (`AND`-type) gates in a `B2Program`. -/
def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  (Finset.univ.filter fun u : Fin g => isAndTypeB2Op (P.lines u).op = true).card

/-- Number of nonlinear (`AND`-type) gates in a `B2Circuit`. -/
def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nonlinearGateCount


/-- Pointwise `𝔽₂`-linear combination `∑ j : Fin h, c j • g j` in `X → ZMod 2`. -/
def linComb {X : Type*} {h : ℕ} (c : Fin h → ZMod 2) (g : Fin h → (X → ZMod 2)) : X → ZMod 2 :=
  ∑ j : Fin h, c j • g j


/-- The `𝔽₂`-subspace of all affine Boolean functions on `Fin n → Bool`. -/
def affSubspace (n : ℕ) : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({(fun _ => (1 : ZMod 2))} ∪ Set.range (fun i : Fin n => fun x : Fin n → Bool => boolToZ2 (x i)))

/-- Sign character `(-1)^b` in `ℚ`. -/
def chi (b : ZMod 2) : ℚ := if b = 0 then 1 else -1


/-! ## 2. Sign-Rank & Unbounded-Error `UPP` Communication Protocol Models -/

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

/-! ## 3. Finite-Sum Walsh–Riesz Sums, Reproducing Kernels, `MAJ ∘ Poly_d`, & `sineMask` -/

/-- Complex unit-circle additive character `e(θ) = exp(2πi θ)`. -/
noncomputable def eCircle (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

/-- Little-endian natural decoding of an `m`-bit Boolean vector `x : Fin m → Bool`. -/
def bitDecode {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then 2 ^ j.val else 0

/-- Binary inner product `⟨a, x⟩ mod 2` for `a, x : Fin m → Bool`. -/
def bitInner {m : ℕ} (a x : Fin m → Bool) : ZMod 2 :=
  ∑ j : Fin m, boolToZ2 (a j) * boolToZ2 (x j)

/-- Real sign `(-1)^z ∈ {-1, +1}` for `z : ZMod 2`. -/
def z2SignR (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- Binary Walsh–Riesz exponential sum on `[0, 2^m)`:
`F_a(θ) = ∑_{x ∈ {0,1}^m} (-1)^{⟨a, x⟩} e(x θ)`. -/
noncomputable def walshRieszSum {m : ℕ} (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)

/-- Subset Riesz product for an arbitrary bit subset `S ⊆ Fin m` and mask `a : Fin m → Bool`:
`R_{S, a}(θ) = ∏_{j ∈ S} (1 + (-1)^{a_j} e(2^j θ))`. -/
noncomputable def subsetRieszProd {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∏ j ∈ S, (1 + (z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ))

/-- Discrete Fejér kernel `K_R(φ) = ∑_{|k| < R} (1 - |k|/R) e(k φ) ≥ 0`. -/
noncomputable def fejerKernel (R : ℕ) (φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
    (((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℝ) : ℂ) * eCircle ((k : ℝ) * φ)

/-- Shifted trapezoidal (generalized de la Vallée Poussin) reproducing kernel:
`T_{A, B, c}(φ) = e(c φ) · (A K_A(φ) - B K_B(φ)) / (A - B)`. -/
noncomputable def trapKernel (A B c : ℕ) (φ : ℝ) : ℂ :=
  eCircle ((c : ℝ) * φ) *
    (((A : ℂ) * fejerKernel A φ - (B : ℂ) * fejerKernel B φ) / ((A - B : ℕ) : ℂ))

/-- Boolean degree `≤ d` predicate on `(Fin m → Bool) → ZMod 2` via `(d + 1)`-st discrete derivative. -/
def HasBoolDegLe {m : ℕ} : ℕ → ((Fin m → Bool) → ZMod 2) → Prop
  | 0, f => ∃ c : ZMod 2, ∀ x, f x = c
  | d + 1, f => ∀ h : Fin m → Bool,
      HasBoolDegLe d (fun x => f (fun i => xor (x i) (h i)) + f x)

/-- Depth-2 majority of `s` arbitrary Boolean polynomials of `𝔽₂`-degree `≤ d` (`MAJ_s ∘ Poly_d`). -/
def ComputedByMajOfPolyDeg {m : ℕ} (d s : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    (∀ x, target x ≠ 0 → 0 < target x * ∑ i : Fin s, z2SignR (polys i x))

/-- Convert an `𝔽₂`-vector `Fin m → ZMod 2` to a Boolean vector `Fin m → Bool`. -/
def vecToBool {m : ℕ} (v : Fin m → ZMod 2) : Fin m → Bool := fun i => z2ToBool (v i)

/-- Anti-aliased sine parity mask `s_q(t) = -sin(2π ((q-1)/2) t / q)` on `ZMod q`. -/
noncomputable def sineMask (q : ℕ) (t : ZMod q) : ℝ :=
  -Real.sin (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ))

/-- Half-frequency `h_q = (q - 1) / 2` in `ZMod q`. -/
def halfFreq (q : ℕ) : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)

/-! ## 4. Literal Bitcoin `secp256k1` & `NIST P-521` Target Predicates -/

/-- Canonical little-endian `m`-bit representation of a natural number `v < 2^m`. -/
def decodeFinBits {m : ℕ} (v : ℕ) (_hlt : v < 2 ^ m) : Fin m → Bool :=
  fun i => decide ((v / 2 ^ i.val) % 2 = 1)

/-- Taproot symmetric ECDLP bit `1_{n/4 < k < 3n/4}`: invariant under `k ↔ -k`. -/
def taprootMidScalarBit (n : ℕ) (k : ZMod n) : Bool :=
  decide (n < 4 * k.val ∧ 4 * k.val < 3 * n)

/-- Classical Boolean indicator for `IsSquare y` (avoids `Fintype.decidableExistsFintype`
over 256-bit / 521-bit `ZMod p` moduli). -/
noncomputable def isSquareBool {α : Type*} [Mul α] (y : α) : Bool :=
  @decide (IsSquare y) (Classical.propDecidable _)

/-- Curve membership predicate `isValidSecpX`: whether `x³ + 7` is a square in `𝔽_{secp256k1_p}`
on the 255-bit lower half-cube `[0, 2^255) ⊂ [0, p)`. -/
noncomputable def isValidSecpX (x : Fin 255 → Bool) : Bool :=
  isSquareBool ((bitDecode x : ZMod secp256k1_p) ^ 3 + ((7 : ℕ) : ZMod secp256k1_p))

/-- Signed curve membership `χ₂(x³ + 7) ∈ {-1, +1}` on `[0, 2^255)` for literal `secp256k1`. -/
noncomputable def secpValidSign (x : Fin 255 → Bool) : ℝ :=
  (quadraticChar (ZMod secp256k1_p) ((bitDecode x : ZMod secp256k1_p) ^ 3 + ((7 : ℕ) : ZMod secp256k1_p)) : ℝ)

/-- Curve membership predicate `isValidP521X`: whether `x³ - 3x + b₅₂₁` is a square in `𝔽_{p521_p}`
on the 520-bit lower half-cube `[0, 2^520) ⊂ [0, p)`. -/
noncomputable def isValidP521X (x : Fin 520 → Bool) : Bool :=
  isSquareBool ((bitDecode x : ZMod p521_p) ^ 3 + (-((3 : ℕ) : ZMod p521_p)) * (bitDecode x : ZMod p521_p) +
    (p521_b : ZMod p521_p))

/-- Signed curve membership `χ₂(x³ - 3x + b₅₂₁) ∈ {-1, +1}` on `[0, 2^520)` for literal `NIST P-521`. -/
noncomputable def p521ValidSign (x : Fin 520 → Bool) : ℝ :=
  (quadraticChar (ZMod p521_p)
    ((bitDecode x : ZMod p521_p) ^ 3 + (-((3 : ℕ) : ZMod p521_p)) * (bitDecode x : ZMod p521_p) +
      (p521_b : ZMod p521_p)) : ℝ)

/-- Left-player bit-vector type for an arbitrary subset `S ⊆ Fin m` of bit coordinates:
supported strictly inside `S` (zero outside `S`), of cardinality `2 ^ S.card`. -/
def PartitionLeft {m : ℕ} (S : Finset (Fin m)) : Type :=
  {u : Fin m → Bool // ∀ j : Fin m, j ∉ S → u j = false}

/-- Right-player bit-vector type for the complement `Sᶜ`:
supported strictly outside `S` (zero inside `S`), of cardinality `2 ^ (m - S.card)`. -/
def PartitionRight {m : ℕ} (S : Finset (Fin m)) : Type :=
  {v : Fin m → Bool // ∀ j : Fin m, j ∈ S → v j = false}

noncomputable instance instFintypePartitionLeft {m : ℕ} (S : Finset (Fin m)) :
    Fintype (PartitionLeft S) := by
  unfold PartitionLeft; infer_instance

noncomputable instance instFintypePartitionRight {m : ℕ} (S : Finset (Fin m)) :
    Fintype (PartitionRight S) := by
  unfold PartitionRight; infer_instance

/-- Merge Alice's bit vector on `S` with Bob's bit vector on `Sᶜ`. -/
def mergePartitionBits {m : ℕ} (S : Finset (Fin m))
    (u : PartitionLeft S) (v : PartitionRight S) : Fin m → Bool :=
  fun j => if j ∈ S then u.1 j else v.1 j

/-- Truncated 22-bit scalar multiplication output `k ↦ x_{0..21}(kG)` on literal Bitcoin `secp256k1`. -/
def secp256k1SmulLow22 (k : Fin 255 → Bool) (i : Fin 22) : Bool :=
  decide (((affPointX (bitDecode k • secp256k1_G)).val / 2 ^ i.val) % 2 = 1)

/-- Truncated 81-bit scalar multiplication output `k ↦ x_{0..80}(kG)` on literal `NIST P-521`. -/
def p521SmulLow81 (k : Fin 520 → Bool) (i : Fin 81) : Bool :=
  decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ i.val) % 2 = 1)

end RieszWeilMC
