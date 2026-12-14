module

public import BeyondDegUnaryEC.SecpCert12B
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Shared Public Mathematical Interface for `beyond-deg-filtration-and-unary-ec-mc`

Defines all public mathematical objects shared identically between `Challenge.lean` and
`Solution.lean` in namespace `BeyondDegUnaryEC` (with zero custom recursion/heartbeat/linter
overrides and zero internal proof witnesses):

1. Unrestricted arbitrary-depth `MCCircuit` (`AND/XOR/1`) and full 16-gate `B2Circuit` models,
   plus `affSubspace`, `linComb`, and `chi`.
2. Degree-`≤ d` Boolean polynomial spaces (`PolyLe`), coordinate faces (`CoordFace`, `facePoints`,
   `faceSum`, `faceRow`), decomposable `D`-blades (`linProd`), `3 × 3` `𝔽₂` determinants
   (`det3Z2`), the infinite sharp separation family `beyondSharpTarget`, canonical modular
   multiplication predicates (`ValidModMulPair`, `modMulBits`), `NIST P-521` rotated quarter
   faces (`p521RotFace15`), and Bitcoin `secp256k1` `k = 12` coordinate faces (`secp256k1Faces12`).
3. Discrete Walsh–Riesz exponential sums, subset Riesz products, reproducing kernels, `MAJ ∘ Poly_d`
   (`HasBoolDegLe`, `ComputedByMajOfPolyDeg`), anti-aliased `sineMask`, short Weierstrass curves,
   twin-invariant paired-sine weights, and literal Bitcoin `secp256k1` / `NIST P-521` unary
   modular squaring, `QR_p` modular square root, forward BIP-340 `lift_x`, and `NIST P-521`
   point decompression targets.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BeyondDegUnaryEC

open scoped BigOperators Classical

/-! ## 1. Boolean / `𝔽₂`, `MCCircuit`, & Full-`B₂` Circuit Models -/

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

/-- Predicate stating that `C` computes `F` on every input satisfying the promise `P`. -/
def MCCircuit.computesOn {n m : ℕ} (C : MCCircuit n m)
    (P : (Fin n → Bool) → Prop) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, P x → C.eval x = F x

/-- Predicate stating that `C` computes `F` on all inputs. -/
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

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

/-- Predicate stating that a `B2Circuit` computes `F` on every input satisfying the promise `P`. -/
def B2Circuit.computesOn {n m : ℕ} (C : B2Circuit n m)
    (P : (Fin n → Bool) → Prop) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, P x → C.eval x = F x

/-- Predicate stating that a `B2Circuit` computes `F` on all inputs. -/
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

/-! ## 2. Degree Filtration, Coordinate Faces, `D`-Blades, & Modular Multiplication Targets -/

/-- Boolean functions `(Fin N → Bool) → ZMod 2`. -/
abbrev F2Fun (N : ℕ) : Type := (Fin N → Bool) → ZMod 2

/-- Multilinear monomial `∏ i ∈ S, x_i` over `𝔽₂`. -/
def monom {N : ℕ} (S : Finset (Fin N)) : F2Fun N :=
  fun x => ∏ i ∈ S, boolToZ2 (x i)

/-- The `𝔽₂`-subspace of Boolean functions on `N` bits of ANF degree `≤ d`. -/
def PolyLe (N d : ℕ) : Submodule (ZMod 2) (F2Fun N) :=
  Submodule.span (ZMod 2) {f : F2Fun N | ∃ S : Finset (Fin N), S.card ≤ d ∧ f = monom S}

/-- An axis-aligned Boolean coordinate face specified by a `base` vector and a set `free` of free
coordinates. -/
structure CoordFace (N : ℕ) : Type where
  base : Fin N → Bool
  free : Finset (Fin N)

/-- Dimension of a coordinate face (`|F.free|`). -/
def CoordFace.dim {N : ℕ} (F : CoordFace N) : ℕ := F.free.card

/-- All `2 ^ F.dim` Boolean points lying on the coordinate face `F`. -/
def facePoints {N : ℕ} (F : CoordFace N) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun x : Fin N → Bool => ∀ i : Fin N, i ∉ F.free → x i = F.base i

/-- Parity sum `∑_{x ∈ facePoints F} f x` over `𝔽₂`. -/
def faceSum {N : ℕ} (F : CoordFace N) (f : F2Fun N) : ZMod 2 :=
  ∑ x ∈ facePoints F, f x

/-- Vector of coordinate-face parity sums across all `m` output bits of `func`. -/
def faceRow {N m : ℕ} (F : CoordFace N) (func : (Fin N → Bool) → Fin m → Bool) : Fin m → ZMod 2 :=
  fun j => faceSum F (fun x => boolToZ2 (func x j))

/-- Product of `D` homogeneous `𝔽₂`-linear forms specified by the rows of `L : Fin D → Fin N → ZMod 2`. -/
def linProd {N D : ℕ} (L : Fin D → Fin N → ZMod 2) : F2Fun N :=
  fun x => ∏ r : Fin D, ∑ i : Fin N, L r i * boolToZ2 (x i)

/-- Explicit `3 × 3` determinant over `𝔽₂`. -/
def det3Z2 (B : Fin 3 → Fin 3 → ZMod 2) : ZMod 2 :=
  B 0 0 * B 1 1 * B 2 2 + B 0 0 * B 1 2 * B 2 1 +
  B 0 1 * B 1 0 * B 2 2 + B 0 1 * B 1 2 * B 2 0 +
  B 0 2 * B 1 0 * B 2 1 + B 0 2 * B 1 1 * B 2 0

/-- Canonical `𝔽₂`-basis of `GaloisField 2 r` for `1 ≤ r`. -/
noncomputable def gf2Basis (r : ℕ) (hr : 1 ≤ r) : Module.Basis (Fin r) (ZMod 2) (GaloisField 2 r) :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 r) (GaloisField.finrank 2 (by omega : r ≠ 0))

/-- Infinite sharp separation family `(x, u, v) ↦ (⋀_{t < D - 2} x_t) ∧ (u ·_{GF(2^r)} v)` on
`N = (D - 2) + 2r` bits with `r` output bits. -/
noncomputable def beyondSharpTarget (D r : ℕ) (hr : 1 ≤ r)
    (z : Fin ((D - 2) + (r + r)) → Bool) : Fin r → Bool :=
  let b := gf2Basis r hr
  let pref : Bool := (List.finRange (D - 2)).foldl (fun acc t => acc && z ⟨t.1, by omega⟩) true
  let u : GaloisField 2 r := b.equivFun.symm fun i : Fin r => boolToZ2 (z ⟨(D - 2) + i.1, by omega⟩)
  let v : GaloisField 2 r := b.equivFun.symm fun j : Fin r => boolToZ2 (z ⟨(D - 2) + r + j.1, by omega⟩)
  fun k => pref && z2ToBool (b.repr (u * v) k)

/-- Bit `b` of a natural number `x` viewed in `𝔽₂ = ZMod 2`. -/
def bitZ2 (x b : ℕ) : ZMod 2 :=
  (((x / 2 ^ b) % 2 : ℕ) : ZMod 2)

/-- Little-endian natural decoding of an `n`-bit Boolean vector. -/
def bitsVal (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.1 else 0

/-- Little-endian `n`-bit encoding of a natural number `v`. -/
def natToBits (n v : ℕ) : Fin n → Bool :=
  fun i => decide ((v / 2 ^ i.1) % 2 = 1)

/-- First `n`-bit operand of a `2n`-bit input vector. -/
def fstBits {n : ℕ} (z : Fin (n + n) → Bool) : Fin n → Bool :=
  fun i => z (Fin.castAdd n i)

/-- Second `n`-bit operand of a `2n`-bit input vector. -/
def sndBits {n : ℕ} (z : Fin (n + n) → Bool) : Fin n → Bool :=
  fun j => z (Fin.natAdd n j)

/-- Concatenate two `n`-bit Boolean vectors into a `2n`-bit input vector. -/
def pairBits {n : ℕ} (vx vy : Fin n → Bool) : Fin (n + n) → Bool :=
  Fin.append vx vy

/-- Natural value of the first `n`-bit operand. -/
def xVal {n : ℕ} (z : Fin (n + n) → Bool) : ℕ := bitsVal n (fstBits z)

/-- Natural value of the second `n`-bit operand. -/
def yVal {n : ℕ} (z : Fin (n + n) → Bool) : ℕ := bitsVal n (sndBits z)

/-- Canonical valid-pair promise `0 ≤ x < p ∧ 0 ≤ y < p` for `n`-bit modular multiplication. -/
def ValidModMulPair (n p : ℕ) (z : Fin (n + n) → Bool) : Prop :=
  bitsVal n (fstBits z) < p ∧ bitsVal n (sndBits z) < p

/-- Literal `n`-bit modular multiplication `(x, y) ↦ (x * y) mod p`. -/
def modMulBits (n p : ℕ) (z : Fin (n + n) → Bool) : Fin n → Bool :=
  natToBits n ((bitsVal n (fstBits z) * bitsVal n (sndBits z)) % p)

/-- Axis-aligned rectangular coordinate face on `2n` bits where the low `w` bits of `x` are free
and the bits of `y` with `maskY.testBit j = true` are free above `baseY`. -/
def rectFace (n w baseY maskY : ℕ) : CoordFace (n + n) where
  base := pairBits (fun _ => false) (natToBits n baseY)
  free :=
    (Finset.univ.filter fun i : Fin n => i.1 < w).image (Fin.castAdd n) ∪
    (Finset.univ.filter fun j : Fin n => maskY.testBit j.1 = true).image (Fin.natAdd n)

/-- `NIST P-521` Mersenne modulus `2^521 - 1` (bit-shift form matching the `P521Cert15` kernel). -/
def p521Mod : ℕ := Nat.sub (Nat.shiftLeft 1 521) 1

/-- Canonical valid-pair promise `0 ≤ x, y < 2^521 - 1` for `NIST P-521` modular multiplication. -/
def ValidP521Pair (z : Fin (521 + 521) → Bool) : Prop :=
  ValidModMulPair 521 p521Mod z

/-- Literal `NIST P-521` `521`-bit modular multiplication `(x, y) ↦ (x * y) mod (2^521 - 1)`. -/
def p521MulBits (z : Fin (521 + 521) → Bool) : Fin 521 → Bool :=
  modMulBits 521 p521Mod z

/-- Cyclic rotation by `s : Fin 521` of the `534`-dim quarter face (`x < 2^519`, `y < 2^15`)
on `NIST P-521`. -/
def p521RotFace15 (s : Fin 521) : CoordFace (521 + 521) where
  base := fun _ => false
  free :=
    (Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).image (Fin.castAdd 521) ∪
    (Finset.univ.filter fun j : Fin 521 => j.1 < 15).image (Fin.natAdd 521)

/-- Bitcoin `secp256k1` field modulus `2^256 - 2^32 - 977` (bit-shift form matching `SecpCert12`). -/
def secp256k1P : ℕ := Nat.sub (Nat.sub (Nat.shiftLeft 1 256) (Nat.shiftLeft 1 32)) 977

/-- Canonical valid-pair promise `0 ≤ x, y < 2^256 - 2^32 - 977` for `secp256k1` modular multiplication. -/
def ValidSecp256k1Pair (z : Fin (256 + 256) → Bool) : Prop :=
  ValidModMulPair 256 secp256k1P z

/-- Literal Bitcoin `secp256k1` `256`-bit modular multiplication `(x, y) ↦ (x * y) mod secp256k1P`. -/
def secp256k1MulBits (z : Fin (256 + 256) → Bool) : Fin 256 → Bool :=
  modMulBits 256 secp256k1P z

/-- The 256 axis-aligned coordinate faces of dimension `≥ 264` (`w ∈ {254, 255}`, `y < 4096`)
used for the `secp256k1` `k = 12` full-span theorem. -/
def secp256k1Faces12 (i : Fin 256) : CoordFace (256 + 256) :=
  rectFace 256 (SecpCert12.faceWidth i.1) 0 (SecpCert12.faceMask i.1)

/-! ## 3. Discrete Walsh–Riesz Sums, Reproducing Kernels, `MAJ ∘ Poly_d`, & Elliptic Curves -/

/-- Complex unit-circle additive character `e(θ) = exp(2πi θ)`. -/
noncomputable def eCircle (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

/-- Little-endian natural decoding of an `m`-bit Boolean vector `x : Fin m → Bool`. -/
def bitDecode {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then 2 ^ j.val else 0

/-- Little-endian `m`-bit Boolean encoding of a natural number `n`. -/
def bitEncode (m : ℕ) (n : ℕ) : Fin m → Bool :=
  fun j => decide ((n / 2 ^ j.val) % 2 = 1)

/-- Binary inner product `⟨a, x⟩ mod 2` for `a, x : Fin m → Bool`. -/
def bitInner {m : ℕ} (a x : Fin m → Bool) : ZMod 2 :=
  ∑ j : Fin m, boolToZ2 (a j) * boolToZ2 (x j)

/-- Real sign `(-1)^z ∈ {-1, +1}` for `z : ZMod 2`. -/
def z2SignR (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- Binary Walsh–Riesz exponential sum on `[0, 2^m)`:
`F_a(θ) = ∑_{x ∈ {0,1}^m} (-1)^{⟨a, x⟩} e(x θ)`. -/
noncomputable def walshRieszSum {m : ℕ} (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)

/-- Subset Riesz product for an arbitrary bit subset `S ⊆ Fin m` and mask `a : Fin m → Bool`. -/
noncomputable def subsetRieszProd {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∏ j ∈ S, (1 + (z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ))

/-- Discrete Fejér kernel `K_R(φ) = ∑_{|k| < R} (1 - |k|/R) e(k φ) ≥ 0`. -/
noncomputable def fejerKernel (R : ℕ) (φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
    (((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℝ) : ℂ) * eCircle ((k : ℝ) * φ)

/-- Shifted trapezoidal (generalized de la Vallée Poussin) reproducing kernel. -/
noncomputable def trapKernel (A B c : ℕ) (φ : ℝ) : ℂ :=
  eCircle ((c : ℝ) * φ) *
    (((A : ℂ) * fejerKernel A φ - (B : ℂ) * fejerKernel B φ) / ((A - B : ℕ) : ℂ))

/-- Boolean degree `≤ d` predicate on `(Fin m → Bool) → ZMod 2` via `(d + 1)`-st discrete derivative. -/
def HasBoolDegLe {m : ℕ} : ℕ → ((Fin m → Bool) → ZMod 2) → Prop
  | 0, f => ∃ c : ZMod 2, ∀ x, f x = c
  | d + 1, f => ∀ h : Fin m → Bool,
      HasBoolDegLe d (fun x => f (fun i => xor (x i) (h i)) + f x)

/-- Depth-2 majority of `s` arbitrary Boolean polynomials of `𝔽₂`-degree `≤ d` (`MAJ_s ∘ Poly_d`).
Zero-valued inputs (`target x = 0`) are unconstrained (supporting promise-masked real targets). -/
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

/-- Subset of affine points `(x, y)` on `y² = x³ + a x + b` over `ZMod p` with `x.val < 2^m`. -/
def ellipticAffSub (p m : ℕ) [NeZero p] (a b : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧ xy.1.val < 2 ^ m

/-- Canonical even representative of the twin pair `{t, -t}` in `ZMod p` (odd `p`). -/
def evenTwin {p : ℕ} (t : ZMod p) : ZMod p :=
  if t.val % 2 = 0 then t else -t

/-- Canonical small representative (`< p/2`) of the twin pair `{t, -t}` in `ZMod p` (odd `p`). -/
def smallTwin {p : ℕ} (t : ZMod p) : ZMod p :=
  if 2 * t.val < p then t else -t

/-- Twin-invariant paired-sine agreement weight on `ZMod p`:
`W_agree(t) = sineMask p t * sin(2π t.val / p)`. -/
noncomputable def pairedSineAgree (p : ℕ) (t : ZMod p) : ℝ :=
  sineMask p t * Real.sin (2 * Real.pi * (t.val : ℝ) / (p : ℝ))

/-- Twin-invariant paired-sine minorant on `ZMod p`:
`W_minor(t) = sin²(π t.val / p) * sin²(2π t.val / p)`. -/
noncomputable def pairedSineMinor (p : ℕ) (t : ZMod p) : ℝ :=
  (Real.sin (Real.pi * (t.val : ℝ) / (p : ℝ))) ^ 2 *
    (Real.sin (2 * Real.pi * (t.val : ℝ) / (p : ℝ))) ^ 2

/-! ## 4. Literal Bitcoin `secp256k1` & `NIST P-521` Field Constants & Unary Targets -/

/-- The 256-bit field prime `p = 2^256 - 2^32 - 977` of Bitcoin's `secp256k1`. -/
def secp256k1_p : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- Exact `NIST P-521` (`secp521r1`) Mersenne prime field modulus `p = 2^521 - 1`. -/
def p521_p : ℕ := 2 ^ 521 - 1

/-- Exact `NIST P-521` short Weierstrass coefficient `b` (FIPS 186-4 / SEC 2). -/
def p521_b : ℕ :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- Literal `secp256k1` unary squaring LSB (`x ↦ (x² mod secp256k1_p) % 2`). -/
def secpQuadLSB (x : Fin 255 → Bool) : Bool :=
  decide (((bitDecode x : ZMod secp256k1_p) ^ 2).val % 2 = 1)

/-- Literal `secp256k1` unary squaring MSB (`x ↦ bit_255(x² mod secp256k1_p)`). -/
def secpQuadMSB (x : Fin 255 → Bool) : Bool :=
  decide (((((bitDecode x : ZMod secp256k1_p) ^ 2).val) / 2 ^ 255) % 2 = 1)

/-- Literal `NIST P-521` unary squaring LSB (`x ↦ (x² mod p521_p) % 2`). -/
def p521QuadLSB (x : Fin 520 → Bool) : Bool :=
  decide (((bitDecode x : ZMod p521_p) ^ 2).val % 2 = 1)

/-- Literal `NIST P-521` unary squaring MSB (`x ↦ bit_520(x² mod p521_p)`). -/
def p521QuadMSB (x : Fin 520 → Bool) : Bool :=
  decide (((((bitDecode x : ZMod p521_p) ^ 2).val) / 2 ^ 520) % 2 = 1)

/-- Literal `secp256k1` multi-output unary squaring `x ↦ (x² mod secp256k1_p)_{0..d-1}`. -/
def secpQuadLow (d : ℕ) (x : Fin 255 → Bool) (i : Fin d) : Bool :=
  decide (((((bitDecode x : ZMod secp256k1_p) ^ 2).val) / 2 ^ i.val) % 2 = 1)

/-- Literal `NIST P-521` multi-output unary squaring `x ↦ (x² mod p521_p)_{0..d-1}`. -/
def p521QuadLow (d : ℕ) (x : Fin 520 → Bool) (i : Fin d) : Bool :=
  decide (((((bitDecode x : ZMod p521_p) ^ 2).val) / 2 ^ i.val) % 2 = 1)

/-- Canonical full-width 256-bit `secp256k1` unary modular squaring `x ↦ x² mod secp256k1_p`. -/
def secpQuadFull (x : Fin 256 → Bool) (i : Fin 256) : Bool :=
  decide (((((bitDecode x : ZMod secp256k1_p) ^ 2).val) / 2 ^ i.val) % 2 = 1)

/-- Canonical full-width 521-bit `NIST P-521` unary modular squaring `x ↦ x² mod p521_p`. -/
def p521QuadFull (x : Fin 521 → Bool) (i : Fin 521) : Bool :=
  decide (((((bitDecode x : ZMod p521_p) ^ 2).val) / 2 ^ i.val) % 2 = 1)

/-- Canonical even square root of `y` in `ZMod p` (returns `0` if `y` is a non-residue). -/
noncomputable def canonicalEvenSqrt (p : ℕ) (y : ZMod p) : ZMod p :=
  if h : ∃ t : ZMod p, t ^ 2 = y then evenTwin (Classical.choose h) else 0

/-- Canonical small square root (`< p/2`) of `y` in `ZMod p`. -/
noncomputable def canonicalSmallSqrt (p : ℕ) (y : ZMod p) : ZMod p :=
  if h : ∃ t : ZMod p, t ^ 2 = y then smallTwin (Classical.choose h) else 0

/-- Literal `secp256k1` `QR_p` modular square root MSB (`bit 255` of `even-√y`). -/
noncomputable def secpSqrtEvenMSB (y : Fin 255 → Bool) : Bool :=
  decide (((canonicalEvenSqrt secp256k1_p (bitDecode y : ZMod secp256k1_p)).val / 2 ^ 255) % 2 = 1)

/-- Literal `secp256k1` `QR_p` modular square root LSB (`bit 0` of `small-√y`). -/
noncomputable def secpSqrtSmallLSB (y : Fin 255 → Bool) : Bool :=
  decide ((canonicalSmallSqrt secp256k1_p (bitDecode y : ZMod secp256k1_p)).val % 2 = 1)

/-- Literal `NIST P-521` `QR_p` modular square root MSB (`bit 520` of `even-√y`). -/
noncomputable def p521SqrtEvenMSB (y : Fin 520 → Bool) : Bool :=
  decide (((canonicalEvenSqrt p521_p (bitDecode y : ZMod p521_p)).val / 2 ^ 520) % 2 = 1)

/-- Literal `NIST P-521` `QR_p` modular square root LSB (`bit 0` of `small-√y`). -/
noncomputable def p521SqrtSmallLSB (y : Fin 520 → Bool) : Bool :=
  decide ((canonicalSmallSqrt p521_p (bitDecode y : ZMod p521_p)).val % 2 = 1)

/-- Literal forward Bitcoin BIP-340 `lift_x` (`y² = x³ + 7 mod secp256k1_p`):
MSB (`bit 255`) of the canonical even `y`-coordinate `y_even(x)`. -/
noncomputable def secpLiftXEvenMSB (x : Fin 255 → Bool) : Bool :=
  decide (((canonicalEvenSqrt secp256k1_p ((bitDecode x : ZMod secp256k1_p) ^ 3 + 7)).val / 2 ^ 255) % 2 = 1)

/-- Literal forward Bitcoin BIP-340 `lift_x` (`y² = x³ + 7 mod secp256k1_p`):
LSB of the canonical small `y`-coordinate `y_small(x)`. -/
noncomputable def secpLiftXSmallLSB (x : Fin 255 → Bool) : Bool :=
  decide ((canonicalSmallSqrt secp256k1_p ((bitDecode x : ZMod secp256k1_p) ^ 3 + 7)).val % 2 = 1)

/-- Literal forward `NIST P-521` point decompression (`y² = x³ - 3x + b₅₂₁ mod p521_p`):
MSB (`bit 520`) of the canonical even `y`-coordinate `y_even(x)`. -/
noncomputable def p521DecompressEvenMSB (x : Fin 520 → Bool) : Bool :=
  decide (((canonicalEvenSqrt p521_p
    ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
      (p521_b : ZMod p521_p))).val / 2 ^ 520) % 2 = 1)

/-- Literal forward `NIST P-521` point decompression (`y² = x³ - 3x + b₅₂₁ mod p521_p`):
LSB of the canonical small `y`-coordinate `y_small(x)`. -/
noncomputable def p521DecompressSmallLSB (x : Fin 520 → Bool) : Bool :=
  decide ((canonicalSmallSqrt p521_p
    ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
      (p521_b : ZMod p521_p))).val % 2 = 1)

end BeyondDegUnaryEC
