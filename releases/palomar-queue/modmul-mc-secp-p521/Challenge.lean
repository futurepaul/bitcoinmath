module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

/-! ### Headline Theorems -/

/-- Exact pointwise simulation of any full 16-gate `B₂` circuit by an unrestricted `MCCircuit`
with `mcSize = B.nonlinearGateCount`. -/
theorem b2_to_mc_simulation {n m : ℕ} (B : B2Circuit n m) :
    ∃ C : MCCircuit n m, C.mcSize = B.nonlinearGateCount ∧ ∀ x, C.eval x = B.eval x := by
  sorry

/-- Every wire of any `g`-AND `MCProgram` has ANF degree `≤ g + 1`. -/
theorem mcProgram_wire_mem_polyLe :
    ∀ (g n : ℕ) (P : MCProgram n g) (i : Fin (n + g)),
      (fun x => boolToZ2 (P.evalWires x i)) ∈ PolyLe n (g + 1) := by
  sorry

/-- Gate `t` (`0`-indexed) of any `MCProgram` has ANF degree `≤ t + 2`. -/
theorem mcProgram_gate_mem_polyLe {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
      (fun x => boolToZ2 (P.evalWires x (Fin.natAdd n t))) ∈ PolyLe n (t.1 + 2) := by
  sorry

/-- Every coordinate face `F` of dimension `> d` annihilates every function in `PolyLe N d`. -/
theorem faceSum_eq_zero_of_mem_polyLe {N d : ℕ} (F : CoordFace N) {f : F2Fun N}
    (hf : f ∈ PolyLe N d) (hd : d < F.dim) :
    faceSum F f = 0 := by
  sorry

/-- Master promise-domain degree-filtration lower bound: for any promise `P`, any family of `K`
coordinate faces inside `P` of dimension `≥ D` (`D ≥ 2`), and any unrestricted `MCCircuit`
computing `func` on `P`, the `𝔽₂`-rank of the face-parity rows is at most `C.mcSize - (D - 2)`. -/
theorem mc_ge_of_face_rowSpan_finrank {N m K D : ℕ} (hD : 2 ≤ D)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func)) ≤
      C.mcSize - (D - 2) := by
  sorry

/-- Promise-domain multiplicative-complexity lower bound `D + r - 2 ≤ C.mcSize` whenever the
face-parity rows on `≥ D`-dimensional faces inside `P` have binary rank `≥ r ≥ 1`. -/
theorem mc_ge_add_sub_two_of_face_rank {N m K D r : ℕ} (hD : 2 ≤ D) (hr1 : 1 ≤ r)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hr : r ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func)))
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + r - 2 ≤ C.mcSize := by
  sorry

/-- Full-rank specialization `D + m - 2 ≤ C.mcSize` when the face-parity rows span `Fin m → 𝔽₂`. -/
theorem mc_ge_of_face_full_span {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + m - 2 ≤ C.mcSize := by
  sorry

/-- Full-`B₂` transfer `D + m - 2 ≤ B.nonlinearGateCount` when the face-parity rows span `Fin m → 𝔽₂`. -/
theorem b2_nl_ge_of_face_full_span {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (B : B2Circuit N m) (hB : B.computesOn P func) :
    D + m - 2 ≤ B.nonlinearGateCount := by
  sorry

/-- Exact sharpness of `MC ≥ D + r - 2`: for every `D ≥ 2` and `r ≥ 1`, `sharpTarget D r` is
computed by an `MCCircuit` with `D + r - 2` AND gates and requires at least `D + r - 2` AND gates. -/
theorem sharpness_degree_filtration_exact (D r : ℕ) (hD : 2 ≤ D) (hr : 1 ≤ r) :
    (∃ C : MCCircuit ((D - 1) + r) r, C.mcSize = D + r - 2 ∧ C.computes (sharpTarget D r)) ∧
    (∀ C : MCCircuit ((D - 1) + r) r, C.computes (sharpTarget D r) → D + r - 2 ≤ C.mcSize) := by
  sorry

/-- Literal NIST `P-521` modular multiplication (`MCCircuit`, canonical valid pairs `0 ≤ x, y < 2^521 - 1`):
every unrestricted AND/XOR/1 circuit requires at least `1,052` AND gates. -/
theorem p521_modMul_mc_ge_1052_on_valid (C : MCCircuit (521 + 521) 521)
    (hC : C.computesOn ValidP521Pair p521MulBits) :
    1052 ≤ C.mcSize := by
  sorry

/-- Literal NIST `P-521` modular multiplication (`MCCircuit`, total domain): every unrestricted
AND/XOR/1 circuit requires at least `1,052` AND gates. -/
theorem p521_modMul_mc_ge_1052 (C : MCCircuit (521 + 521) 521)
    (hC : C.computes p521MulBits) :
    1052 ≤ C.mcSize := by
  sorry

/-- Literal NIST `P-521` modular multiplication (full 16-gate `B₂`, canonical valid pairs): every
unrestricted `B₂` circuit requires at least `1,052` nonlinear AND-type gates. -/
theorem p521_modMul_b2_nl_ge_1052_on_valid (B : B2Circuit (521 + 521) 521)
    (hB : B.computesOn ValidP521Pair p521MulBits) :
    1052 ≤ B.nonlinearGateCount := by
  sorry

/-- Literal NIST `P-521` modular multiplication (full 16-gate `B₂`, total domain): every
unrestricted `B₂` circuit requires at least `1,052` nonlinear AND-type gates. -/
theorem p521_modMul_b2_nl_ge_1052 (B : B2Circuit (521 + 521) 521)
    (hB : B.computes p521MulBits) :
    1052 ≤ B.nonlinearGateCount := by
  sorry

/-- Literal Bitcoin `secp256k1` modular multiplication (`MCCircuit`, canonical valid pairs
`0 ≤ x, y < 2^256 - 2^32 - 977`): every unrestricted AND/XOR/1 circuit requires at least `515` AND gates. -/
theorem secp256k1_modMul_mc_ge_515_on_valid (C : MCCircuit (256 + 256) 256)
    (hC : C.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    515 ≤ C.mcSize := by
  sorry

/-- Literal Bitcoin `secp256k1` modular multiplication (`MCCircuit`, total domain): every
unrestricted AND/XOR/1 circuit requires at least `515` AND gates. -/
theorem secp256k1_modMul_mc_ge_515 (C : MCCircuit (256 + 256) 256)
    (hC : C.computes secp256k1MulBits) :
    515 ≤ C.mcSize := by
  sorry

/-- Literal Bitcoin `secp256k1` modular multiplication (full 16-gate `B₂`, canonical valid pairs):
every unrestricted `B₂` circuit requires at least `515` nonlinear AND-type gates. -/
theorem secp256k1_modMul_b2_nl_ge_515_on_valid (B : B2Circuit (256 + 256) 256)
    (hB : B.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    515 ≤ B.nonlinearGateCount := by
  sorry

/-- Literal Bitcoin `secp256k1` modular multiplication (full 16-gate `B₂`, total domain): every
unrestricted `B₂` circuit requires at least `515` nonlinear AND-type gates. -/
theorem secp256k1_modMul_b2_nl_ge_515 (B : B2Circuit (256 + 256) 256)
    (hB : B.computes secp256k1MulBits) :
    515 ≤ B.nonlinearGateCount := by
  sorry

/-- Unified Track 28 master theorem bundling NIST `P-521` (`MC ≥ 1,052`, `B₂ NL ≥ 1,052`),
Bitcoin `secp256k1` (`MC ≥ 515`, `B₂ NL ≥ 515`), and exact degree-filtration sharpness
(`MC = D + r - 2` for all `D ≥ 2, r ≥ 1`). -/
theorem track28_modmul_mc_master :
    (∀ C : MCCircuit (521 + 521) 521, C.computesOn ValidP521Pair p521MulBits → 1052 ≤ C.mcSize) ∧
    (∀ B : B2Circuit (521 + 521) 521, B.computesOn ValidP521Pair p521MulBits → 1052 ≤ B.nonlinearGateCount) ∧
    (∀ C : MCCircuit (256 + 256) 256, C.computesOn ValidSecp256k1Pair secp256k1MulBits → 515 ≤ C.mcSize) ∧
    (∀ B : B2Circuit (256 + 256) 256, B.computesOn ValidSecp256k1Pair secp256k1MulBits → 515 ≤ B.nonlinearGateCount) ∧
    (∀ D r : ℕ, 2 ≤ D → 1 ≤ r →
      (∃ C : MCCircuit ((D - 1) + r) r, C.mcSize = D + r - 2 ∧ C.computes (sharpTarget D r)) ∧
      (∀ C : MCCircuit ((D - 1) + r) r, C.computes (sharpTarget D r) → D + r - 2 ≤ C.mcSize)) := by
  sorry

end ModMulMC
