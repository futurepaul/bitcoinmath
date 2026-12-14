module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Shared Specification Definitions for `modmul-mc-secp-p521`

Matches `Challenge.lean` identically: defines the unrestricted arbitrary-depth Boolean
multiplicative-complexity circuit model (`MCCircuit`), the full 16-gate binary circuit model
(`B2Circuit`) with exact nonlinear AND-type gate counting (`isAndTypeB2Op`), ANF degree
filtration (`PolyLe`), coordinate faces (`CoordFace`, `facePoints`, `faceSum`, `faceRow`),
the exact sharpness benchmark (`sharpTarget`), unsigned little-endian binary modular
multiplication (`ValidModMulPair`, `modMulBits`), and the literal cryptographic instances
for NIST `P-521` (`p521Mod = 2^521 - 1`) and Bitcoin `secp256k1` (`secp256k1P = 2^256 - 2^32 - 977`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ModMulMC

open scoped BigOperators

/-! ### Boolean-to-`𝔽₂` Conversion -/

/-- Map a Boolean bit to the corresponding element of `𝔽₂ = ZMod 2`. -/
def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-! ### Unrestricted `MCCircuit` (AND/XOR/1, Arbitrary Depth & Fan-Out) -/

/-- An `𝔽₂`-affine linear form `const ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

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

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.prog.evalWires x)

/-- Promise-domain correctness: `C` matches `F` on every input `x` satisfying promise `P`. -/
def MCCircuit.computesOn {n m : ℕ} (C : MCCircuit n m)
    (P : (Fin n → Bool) → Prop) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, P x → C.eval x = F x

/-- Total correctness across the entire Boolean hypercube. -/
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-! ### Full 16-Gate `B₂` Circuit Model -/

/-- Any of the 16 binary Boolean operations in the full basis `B₂`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- Whether a binary Boolean operation depends essentially on both arguments. -/
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

/-- Whether a binary Boolean operation is binary linear/affine (`XOR` or `XNOR`). -/
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- Exact classification of the 8 nonlinear AND-type operations in `B₂` (as opposed to the 8
affine operations: 2 constants, 4 unary projections/negations, and `XOR`/`XNOR`). -/
def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

/-- Wire reference in a `B₂` circuit with `n` primary inputs and `g` gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g

def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

/-- One gate in a full-`B₂` circuit. -/
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

/-- Straight-line full-`B₂` program with `n` inputs and `g` binary gates. -/
inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

/-- Full 16-gate `B₂` circuit with `n` inputs, `m` outputs, and `size` total gates. -/
structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u

def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

/-- Promise-domain correctness for a full-`B₂` circuit. -/
def B2Circuit.computesOn {n m : ℕ} (C : B2Circuit n m)
    (P : (Fin n → Bool) → Prop) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, P x → C.eval x = F x

/-- Total correctness for a full-`B₂` circuit across the entire Boolean hypercube. -/
def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases (line.mapWires B2Wire.castSucc) (fun u => (prev.lines u).mapWires B2Wire.castSucc)

/-- Number of nonlinear AND-type gates in a `B₂` program. -/
def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  (Finset.univ.filter fun u : Fin g => isAndTypeB2Op (P.lines u).op = true).card

/-- Number of nonlinear AND-type gates in a `B₂` circuit. -/
def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nonlinearGateCount

/-! ### ANF Degree Filtration & Coordinate Faces -/

/-- `𝔽₂`-valued Boolean function on `N` bits. -/
abbrev F2Fun (N : ℕ) : Type := (Fin N → Bool) → ZMod 2

/-- Multilinear Boolean monomial `∏_{i ∈ S} x_i` over `𝔽₂`. -/
def monom {N : ℕ} (S : Finset (Fin N)) : F2Fun N :=
  fun x => ∏ i ∈ S, boolToZ2 (x i)

/-- Subspace of `𝔽₂`-valued Boolean functions of ANF degree `≤ d`. -/
def PolyLe (N d : ℕ) : Submodule (ZMod 2) (F2Fun N) :=
  Submodule.span (ZMod 2) {f : F2Fun N | ∃ S : Finset (Fin N), S.card ≤ d ∧ f = monom S}

/-- A Boolean coordinate face (subcube) in `{0, 1}^N`: coordinates outside `free` are fixed to `base`. -/
structure CoordFace (N : ℕ) : Type where
  base : Fin N → Bool
  free : Finset (Fin N)

def CoordFace.dim {N : ℕ} (F : CoordFace N) : ℕ := F.free.card

def facePoints {N : ℕ} (F : CoordFace N) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun x : Fin N → Bool => ∀ i : Fin N, i ∉ F.free → x i = F.base i

/-- Parity (XOR over `𝔽₂`) of a Boolean function summed across all `2^{F.dim}` points of face `F`. -/
def faceSum {N : ℕ} (F : CoordFace N) (f : F2Fun N) : ZMod 2 :=
  ∑ x ∈ facePoints F, f x

/-- Output parity row of a vector Boolean function `func` summed over coordinate face `F`. -/
def faceRow {N m : ℕ} (F : CoordFace N) (func : (Fin N → Bool) → Fin m → Bool) : Fin m → ZMod 2 :=
  fun j => faceSum F (fun x => boolToZ2 (func x j))

/-- Sharpness benchmark achieving exact `MC = D + r - 2`: `F(x, y)_j = (⋀_{i < D-1} x_i) ∧ y_j`. -/
def sharpTarget (D r : ℕ) (z : Fin ((D - 1) + r) → Bool) : Fin r → Bool :=
  fun j =>
    ((List.finRange (D - 1)).foldl (fun acc i => acc && z (Fin.castAdd r i)) true) &&
      z (Fin.natAdd (D - 1) j)

/-! ### Unsigned Little-Endian Binary Modular Multiplication & Cryptographic Instances -/

/-- Unsigned little-endian integer decoded from an `n`-bit Boolean vector. -/
def bitsToNat {n : ℕ} (v : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if v i then 2 ^ i.1 else 0

/-- Unsigned little-endian `n`-bit encoding of a natural number (mod `2^n`). -/
def natToBits (n a : ℕ) : Fin n → Bool :=
  fun i => a.testBit i.1

/-- First `n`-bit operand `x` of a `(2n)`-bit binary input `z`. -/
def leftHalf {n : ℕ} (z : Fin (n + n) → Bool) : Fin n → Bool :=
  fun i => z (Fin.castAdd n i)

/-- Second `n`-bit operand `y` of a `(2n)`-bit binary input `z`. -/
def rightHalf {n : ℕ} (z : Fin (n + n) → Bool) : Fin n → Bool :=
  fun j => z (Fin.natAdd n j)

/-- Decoded first operand `x ∈ [0, 2^n)`. -/
def xVal {n : ℕ} (z : Fin (n + n) → Bool) : ℕ := bitsToNat (leftHalf z)

/-- Decoded second operand `y ∈ [0, 2^n)`. -/
def yVal {n : ℕ} (z : Fin (n + n) → Bool) : ℕ := bitsToNat (rightHalf z)

/-- Canonical valid operand promise: both `n`-bit unsigned operands satisfy `x < p` and `y < p`. -/
def ValidModMulPair (n p : ℕ) (z : Fin (n + n) → Bool) : Prop :=
  xVal z < p ∧ yVal z < p

/-- Canonical unsigned little-endian modular multiplication `(x, y) ↦ (x * y) mod p`. -/
def modMulBits (n p : ℕ) (z : Fin (n + n) → Bool) : Fin n → Bool :=
  natToBits n ((xVal z * yVal z) % p)

/-- Literal NIST `P-521` Mersenne prime modulus `2^521 - 1`. -/
def p521Mod : ℕ := 2 ^ 521 - 1

/-- Canonical valid operand promise for NIST `P-521`: `0 ≤ x, y < 2^521 - 1`. -/
def ValidP521Pair (z : Fin (521 + 521) → Bool) : Prop :=
  ValidModMulPair 521 p521Mod z

/-- Literal NIST `P-521` modular multiplication `(x, y) ↦ (x * y) mod (2^521 - 1)` in 521-bit little-endian binary. -/
def p521MulBits (z : Fin (521 + 521) → Bool) : Fin 521 → Bool :=
  modMulBits 521 p521Mod z

/-- Literal Bitcoin `secp256k1` prime modulus `2^256 - 2^32 - 977`. -/
def secp256k1P : ℕ := 2 ^ 256 - 2 ^ 32 - 977

/-- Canonical valid operand promise for Bitcoin `secp256k1`: `0 ≤ x, y < 2^256 - 2^32 - 977`. -/
def ValidSecp256k1Pair (z : Fin (256 + 256) → Bool) : Prop :=
  ValidModMulPair 256 secp256k1P z

/-- Literal Bitcoin `secp256k1` modular multiplication `(x, y) ↦ (x * y) mod secp256k1P` in 256-bit little-endian binary. -/
def secp256k1MulBits (z : Fin (256 + 256) → Bool) : Fin 256 → Bool :=
  modMulBits 256 secp256k1P z

end ModMulMC
