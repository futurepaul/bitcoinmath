module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Challenge Interface for `beyond-deg-filtration-and-unary-ec-mc`

Self-contained pure-Mathlib4 statement interface declaring all public mathematical definitions
and the 44 headline theorem statements in namespace `BeyondDegUnaryEC`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BeyondDegUnaryEC.SecpCert12

inductive BinTree where
  | leaf (v : Nat) : BinTree
  | node (l r : BinTree) : BinTree

def BinTree.get : BinTree → Nat → Nat → Nat
  | .leaf v, _, _ => v
  | .node l r, d + 1, idx =>
      cond (Nat.beq (Nat.land (Nat.shiftRight idx d) 1) 1) (BinTree.get r d idx) (BinTree.get l d idx)
  | .node l _, 0, _ => BinTree.get l 0 0

def faceMasksTree : BinTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x1ff) (.leaf 0x2ff)) (.node (.leaf 0x37f) (.leaf 0x3bf))) (.node (.node (.leaf 0x3df) (.leaf 0x3ef)) (.node (.leaf 0x3f7) (.leaf 0x3fb)))) (.node (.node (.node (.leaf 0x3fd) (.leaf 0x3fe)) (.node (.leaf 0x3ff) (.leaf 0x4ff))) (.node (.node (.leaf 0x57f) (.leaf 0x5bf)) (.node (.leaf 0x5df) (.leaf 0x5ef))))) (.node (.node (.node (.node (.leaf 0x5f7) (.leaf 0x5fb)) (.node (.leaf 0x5fd) (.leaf 0x5fe))) (.node (.node (.leaf 0x5ff) (.leaf 0x67f)) (.node (.leaf 0x6bf) (.leaf 0x6df)))) (.node (.node (.node (.leaf 0x6ef) (.leaf 0x6f7)) (.node (.leaf 0x6fb) (.leaf 0x6fd))) (.node (.node (.leaf 0x6fe) (.leaf 0x6ff)) (.node (.leaf 0x73f) (.leaf 0x75f)))))) (.node (.node (.node (.node (.node (.leaf 0x76f) (.leaf 0x777)) (.node (.leaf 0x77b) (.leaf 0x77d))) (.node (.node (.leaf 0x77e) (.leaf 0x77f)) (.node (.leaf 0x79f) (.leaf 0x7af)))) (.node (.node (.node (.leaf 0x7b7) (.leaf 0x7bb)) (.node (.leaf 0x7bd) (.leaf 0x7be))) (.node (.node (.leaf 0x7bf) (.leaf 0x7cf)) (.node (.leaf 0x7d7) (.leaf 0x7db))))) (.node (.node (.node (.node (.leaf 0x7dd) (.leaf 0x7de)) (.node (.leaf 0x7df) (.leaf 0x7e7))) (.node (.node (.leaf 0x7eb) (.leaf 0x7ed)) (.node (.leaf 0x7ee) (.leaf 0x7ef)))) (.node (.node (.node (.leaf 0x7f3) (.leaf 0x7f5)) (.node (.leaf 0x7f6) (.leaf 0x7f7))) (.node (.node (.leaf 0x7f9) (.leaf 0x7fa)) (.node (.leaf 0x7fb) (.leaf 0x7fc))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x7fd) (.leaf 0x7fe)) (.node (.leaf 0x7ff) (.leaf 0x8ff))) (.node (.node (.leaf 0x97f) (.leaf 0x9bf)) (.node (.leaf 0x9df) (.leaf 0x9ef)))) (.node (.node (.node (.leaf 0x9f7) (.leaf 0x9fb)) (.node (.leaf 0x9fd) (.leaf 0x9fe))) (.node (.node (.leaf 0x9ff) (.leaf 0xa7f)) (.node (.leaf 0xabf) (.leaf 0xadf))))) (.node (.node (.node (.node (.leaf 0xaef) (.leaf 0xaf7)) (.node (.leaf 0xafb) (.leaf 0xafd))) (.node (.node (.leaf 0xafe) (.leaf 0xaff)) (.node (.leaf 0xb3f) (.leaf 0xb5f)))) (.node (.node (.node (.leaf 0xb6f) (.leaf 0xb77)) (.node (.leaf 0xb7b) (.leaf 0xb7d))) (.node (.node (.leaf 0xb7e) (.leaf 0xb7f)) (.node (.leaf 0xb9f) (.leaf 0xbaf)))))) (.node (.node (.node (.node (.node (.leaf 0xbb7) (.leaf 0xbbb)) (.node (.leaf 0xbbd) (.leaf 0xbbe))) (.node (.node (.leaf 0xbbf) (.leaf 0xbcf)) (.node (.leaf 0xbd7) (.leaf 0xbdb)))) (.node (.node (.node (.leaf 0xbdd) (.leaf 0xbde)) (.node (.leaf 0xbdf) (.leaf 0xbe7))) (.node (.node (.leaf 0xbeb) (.leaf 0xbed)) (.node (.leaf 0xbee) (.leaf 0xbef))))) (.node (.node (.node (.node (.leaf 0xbf3) (.leaf 0xbf5)) (.node (.leaf 0xbf6) (.leaf 0xbf7))) (.node (.node (.leaf 0xbf9) (.leaf 0xbfa)) (.node (.leaf 0xbfb) (.leaf 0xbfc)))) (.node (.node (.node (.leaf 0xbfd) (.leaf 0xbfe)) (.node (.leaf 0xbff) (.leaf 0xc7f))) (.node (.node (.leaf 0xcbf) (.leaf 0xcdf)) (.node (.leaf 0xcef) (.leaf 0xcf7)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0xcfb) (.leaf 0xcfd)) (.node (.leaf 0xcfe) (.leaf 0xcff))) (.node (.node (.leaf 0xd3f) (.leaf 0xd5f)) (.node (.leaf 0xd6f) (.leaf 0xd77)))) (.node (.node (.node (.leaf 0xd7b) (.leaf 0xd7d)) (.node (.leaf 0xd7e) (.leaf 0xd7f))) (.node (.node (.leaf 0xd9f) (.leaf 0xdaf)) (.node (.leaf 0xdb7) (.leaf 0xdbb))))) (.node (.node (.node (.node (.leaf 0xdbd) (.leaf 0xdbe)) (.node (.leaf 0xdbf) (.leaf 0xdcf))) (.node (.node (.leaf 0xdd7) (.leaf 0xddb)) (.node (.leaf 0xddd) (.leaf 0xdde)))) (.node (.node (.node (.leaf 0xddf) (.leaf 0xde7)) (.node (.leaf 0xdeb) (.leaf 0xded))) (.node (.node (.leaf 0xdee) (.leaf 0xdef)) (.node (.leaf 0xdf3) (.leaf 0xdf5)))))) (.node (.node (.node (.node (.node (.leaf 0xdf6) (.leaf 0xdf7)) (.node (.leaf 0xdf9) (.leaf 0xdfa))) (.node (.node (.leaf 0xdfb) (.leaf 0xdfc)) (.node (.leaf 0xdfd) (.leaf 0xdfe)))) (.node (.node (.node (.leaf 0xdff) (.leaf 0xe3f)) (.node (.leaf 0xe5f) (.leaf 0xe6f))) (.node (.node (.leaf 0xe77) (.leaf 0xe7b)) (.node (.leaf 0xe7d) (.leaf 0xe7e))))) (.node (.node (.node (.node (.leaf 0xe7f) (.leaf 0xe9f)) (.node (.leaf 0xeaf) (.leaf 0xeb7))) (.node (.node (.leaf 0xebb) (.leaf 0xebd)) (.node (.leaf 0xebe) (.leaf 0xebf)))) (.node (.node (.node (.leaf 0xecf) (.leaf 0xed7)) (.node (.leaf 0xedb) (.leaf 0xedd))) (.node (.node (.leaf 0xede) (.leaf 0xedf)) (.node (.leaf 0xee7) (.leaf 0xeeb))))))) (.node (.node (.node (.node (.node (.node (.leaf 0xeed) (.leaf 0xeee)) (.node (.leaf 0xeef) (.leaf 0xef3))) (.node (.node (.leaf 0xef5) (.leaf 0xef6)) (.node (.leaf 0xef7) (.leaf 0xef9)))) (.node (.node (.node (.leaf 0xefa) (.leaf 0xefb)) (.node (.leaf 0xefc) (.leaf 0xefd))) (.node (.node (.leaf 0xefe) (.leaf 0xeff)) (.node (.leaf 0xf1f) (.leaf 0xf2f))))) (.node (.node (.node (.node (.leaf 0xf37) (.leaf 0xf3b)) (.node (.leaf 0xf3d) (.leaf 0xf3e))) (.node (.node (.leaf 0xf3f) (.leaf 0xf4f)) (.node (.leaf 0xf57) (.leaf 0xf5b)))) (.node (.node (.node (.leaf 0xf5d) (.leaf 0xf5e)) (.node (.leaf 0xf5f) (.leaf 0xf67))) (.node (.node (.leaf 0xf6b) (.leaf 0xf6d)) (.node (.leaf 0xf6e) (.leaf 0xf6f)))))) (.node (.node (.node (.node (.node (.leaf 0xf73) (.leaf 0xf75)) (.node (.leaf 0xf76) (.leaf 0xf77))) (.node (.node (.leaf 0xf79) (.leaf 0xf7a)) (.node (.leaf 0xf7b) (.leaf 0xf7c)))) (.node (.node (.node (.leaf 0xf7d) (.leaf 0xf7e)) (.node (.leaf 0xf7f) (.leaf 0xf8f))) (.node (.node (.leaf 0xf97) (.leaf 0xf9b)) (.node (.leaf 0xf9d) (.leaf 0xf9e))))) (.node (.node (.node (.node (.leaf 0xf9f) (.leaf 0xfa7)) (.node (.leaf 0xfab) (.leaf 0xfad))) (.node (.node (.leaf 0xfae) (.leaf 0xfaf)) (.node (.leaf 0xfb3) (.leaf 0xfb5)))) (.node (.node (.node (.leaf 0xfb6) (.leaf 0xfb7)) (.node (.leaf 0xfba) (.leaf 0xfbb))) (.node (.node (.leaf 0x3ff) (.leaf 0x5ff)) (.node (.leaf 0x6ff) (.leaf 0x7bf)))))))))
def faceWidthsTree : BinTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))) (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))))) (.node (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))) (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))))) (.node (.node (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))) (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))))) (.node (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))) (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))) (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))))) (.node (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))) (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))))) (.node (.node (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))) (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))))) (.node (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))))) (.node (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff)))) (.node (.node (.node (.leaf 0xff) (.leaf 0xff)) (.node (.leaf 0xff) (.leaf 0xff))) (.node (.node (.leaf 0xfe) (.leaf 0xfe)) (.node (.leaf 0xfe) (.leaf 0xfe)))))))))

def faceMask (i : Nat) : Nat := faceMasksTree.get 8 i
def faceWidth (i : Nat) : Nat := faceWidthsTree.get 8 i

end BeyondDegUnaryEC.SecpCert12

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

/-- Infinite family `(x, u, v) ↦ (⋀_{t < D - 2} x_t) ∧ (u ·_{GF(2^r)} v)` on
`N = (D - 2) + 2r` bits with `r` output bits. -/
noncomputable def beyondSharpTarget (D r : ℕ) (hr : 1 ≤ r)
    (z : Fin ((D - 2) + (r + r)) → Bool) : Fin r → Bool :=
  let b := gf2Basis r hr
  let pref : Bool := (List.finRange (D - 2)).foldl (fun acc t => acc && z ⟨t.1, by omega⟩) true
  let u : GaloisField 2 r := b.equivFun.symm fun i : Fin r => boolToZ2 (z ⟨(D - 2) + i.1, by omega⟩)
  let v : GaloisField 2 r := b.equivFun.symm fun j : Fin r => boolToZ2 (z ⟨(D - 2) + r + j.1, by omega⟩)
  fun k => pref && z2ToBool (b.repr (u * v) k)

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

/-- `NIST P-521` Mersenne modulus `2^521 - 1`. -/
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

/-- Bitcoin `secp256k1` field modulus `2^256 - 2^32 - 977`. -/
def secp256k1P : ℕ := Nat.sub (Nat.sub (Nat.shiftLeft 1 256) (Nat.shiftLeft 1 32)) 977

/-- Canonical valid-pair promise `0 ≤ x, y < 2^256 - 2^32 - 977` for `secp256k1` modular multiplication. -/
def ValidSecp256k1Pair (z : Fin (256 + 256) → Bool) : Prop :=
  ValidModMulPair 256 secp256k1P z

/-- Literal Bitcoin `secp256k1` `256`-bit modular multiplication `(x, y) ↦ (x * y) mod secp256k1P`. -/
def secp256k1MulBits (z : Fin (256 + 256) → Bool) : Fin 256 → Bool :=
  modMulBits 256 secp256k1P z

/-- The 256 axis-aligned coordinate faces on `(256 + 256)` bits for `secp256k1`. -/
def secp256k1Faces12 (i : Fin 256) : CoordFace (256 + 256) :=
  rectFace 256 (SecpCert12.faceWidth i.1) 0 (SecpCert12.faceMask i.1)

/-! ## 3. Discrete Walsh–Riesz Sums, `MAJ ∘ Poly_d`, Elliptic Curves, & Paired-Sine Weights -/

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

/-- Binary Walsh–Riesz exponential sum on `[0, 2^m)`. -/
noncomputable def walshRieszSum {m : ℕ} (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)

/-- Boolean degree `≤ d` predicate on `(Fin m → Bool) → ZMod 2` via `(d + 1)`-st discrete derivative. -/
def HasBoolDegLe {m : ℕ} : ℕ → ((Fin m → Bool) → ZMod 2) → Prop
  | 0, f => ∃ c : ZMod 2, ∀ x, f x = c
  | d + 1, f => ∀ h : Fin m → Bool,
      HasBoolDegLe d (fun x => f (fun i => xor (x i) (h i)) + f x)

/-- Depth-2 majority of `s` arbitrary Boolean polynomials of `𝔽₂`-degree `≤ d` (`MAJ_s ∘ Poly_d`).
Zero-valued inputs (`target x = 0`) are unconstrained. -/
def ComputedByMajOfPolyDeg {m : ℕ} (d s : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    (∀ x, target x ≠ 0 → 0 < target x * ∑ i : Fin s, z2SignR (polys i x))

/-- Anti-aliased sine parity mask `s_q(t) = -sin(2π ((q-1)/2) t / q)` on `ZMod q`. -/
noncomputable def sineMask (q : ℕ) (t : ZMod q) : ℝ :=
  -Real.sin (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ))

/-- Half-frequency `h_q = (q - 1) / 2` in `ZMod q`. -/
def halfFreq (q : ℕ) : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)

/-- Short Weierstrass curve `y² = x³ + a x + b` over any commutative ring `R`. -/
def shortWeierstrass {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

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

/-- Twin-invariant paired-sine agreement weight on `ZMod p`. -/
noncomputable def pairedSineAgree (p : ℕ) (t : ZMod p) : ℝ :=
  sineMask p t * Real.sin (2 * Real.pi * (t.val : ℝ) / (p : ℝ))

/-- Twin-invariant paired-sine minorant on `ZMod p`. -/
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

/-! ## Headline Theorems (44) -/

/-- Every affine combination of the wires of a `g`-AND `MCProgram` agrees modulo `PolyLe N g` with a product of `g + 1` homogeneous `𝔽₂`-linear forms. -/
theorem mcProgram_affine_topDegree_blade :
    ∀ (g N : ℕ) (P : MCProgram N g) (A : MCAffine (N + g)),
      ∃ L : Fin (g + 1) → Fin N → ZMod 2,
        ((fun x => boolToZ2 (A.eval (P.evalWires x))) + linProd L) ∈ PolyLe N g := by
  sorry

/-- For any single-output `MCCircuit` with `mcSize ≤ D - 1` (`1 ≤ D`), there exists a `D × N` matrix over `𝔽₂` whose `D × D` minors equal the `D`-face parity sums and whose `(D + 1)`-face parity sums vanish. -/
theorem mcCircuit_topDegree_blade_det {N D : ℕ} (hD : 1 ≤ D) (C : MCCircuit N 1)
    (hsize : C.mcSize ≤ D - 1) :
    ∃ L : Fin D → Fin N → ZMod 2,
      (∀ (F : CoordFace N) (e : Fin D ≃ F.free),
        faceSum F (fun x => boolToZ2 (C.eval x 0)) = Matrix.det (Matrix.of fun r c : Fin D => L r (e c).1)) ∧
      (∀ (G : CoordFace N), D + 1 ≤ G.dim → faceSum G (fun x => boolToZ2 (C.eval x 0)) = 0) := by
  sorry

/-- Three-term Plücker identity over `𝔽₂` for any `D × N` matrix (`2 ≤ D`). -/
theorem plucker_three_term_zero {N D : ℕ} (hD : 2 ≤ D) (L : Fin D → Fin N → ZMod 2)
    (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N) :
    let minor : Fin 4 → Fin 4 → ZMod 2 := fun p q =>
      Matrix.det (Matrix.of fun r : Fin D => fun c : Fin D =>
        if h : c.1 < D - 2 then L r (a ⟨c.1, h⟩)
        else if c.1 = D - 2 then L r (v p) else L r (v q))
    minor 0 1 * minor 2 3 + minor 0 2 * minor 1 3 + minor 0 3 * minor 1 2 = 0 := by
  sorry

/-- Every complementary `(N - 2) × (N - 2)` minor of an `(N - 2) × N` matrix over `𝔽₂` (`2 ≤ N`) factors as `u i * v j + v i * u j`. -/
theorem hodge_dual_cross_rank_le_two {N : ℕ} (hN : 2 ≤ N) (L : Fin (N - 2) → Fin N → ZMod 2) :
    ∃ u v : Fin N → ZMod 2,
      ∀ (i j : Fin N) (_hij : i ≠ j) (e : Fin (N - 2) ≃ ((Finset.univ.erase i).erase j)),
        Matrix.det (Matrix.of fun r c : Fin (N - 2) => L r (e c).1) = u i * v j + v i * u j := by
  sorry

/-- Promise-domain multiplicative-complexity lower bound `D + m - 1 ≤ C.mcSize` under a full-span `D`-face family and a 3-term Plücker obstruction. -/
theorem mc_ge_add_sub_one_of_plucker_obstruction {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hPlucker : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      (∀ G : CoordFace N, D + 1 ≤ G.dim → (∀ x ∈ facePoints G, P x) →
        ∑ j : Fin m, c j * faceRow G func j = 0) →
      ∃ (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N)
        (Fpair : Fin 4 → Fin 4 → CoordFace N),
        (∀ p q : Fin 4, p < q →
          (∀ x ∈ facePoints (Fpair p q), P x) ∧
          ∃ e : Fin D ≃ (Fpair p q).free,
            ∀ idx : Fin D, (e idx).1 =
              if h : idx.1 < D - 2 then a ⟨idx.1, h⟩
              else if idx.1 = D - 2 then v p else v q) ∧
        let val : Fin 4 → Fin 4 → ZMod 2 := fun p q => ∑ j : Fin m, c j * faceRow (Fpair p q) func j
        val 0 1 * val 2 3 + val 0 2 * val 1 3 + val 0 3 * val 1 2 = 1)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + m - 1 ≤ C.mcSize := by
  sorry

/-- Promise-domain full-`B₂` nonlinear gate lower bound `D + m - 1 ≤ B.nonlinearGateCount` under a full-span `D`-face family and a 3-term Plücker obstruction. -/
theorem b2_nl_ge_add_sub_one_of_plucker_obstruction {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hPlucker : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      (∀ G : CoordFace N, D + 1 ≤ G.dim → (∀ x ∈ facePoints G, P x) →
        ∑ j : Fin m, c j * faceRow G func j = 0) →
      ∃ (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N)
        (Fpair : Fin 4 → Fin 4 → CoordFace N),
        (∀ p q : Fin 4, p < q →
          (∀ x ∈ facePoints (Fpair p q), P x) ∧
          ∃ e : Fin D ≃ (Fpair p q).free,
            ∀ idx : Fin D, (e idx).1 =
              if h : idx.1 < D - 2 then a ⟨idx.1, h⟩
              else if idx.1 = D - 2 then v p else v q) ∧
        let val : Fin 4 → Fin 4 → ZMod 2 := fun p q => ∑ j : Fin m, c j * faceRow (Fpair p q) func j
        val 0 1 * val 2 3 + val 0 2 * val 1 3 + val 0 3 * val 1 2 = 1)
    (B : B2Circuit N m) (hB : B.computesOn P func) :
    D + m - 1 ≤ B.nonlinearGateCount := by
  sorry

/-- Promise-domain multiplicative-complexity lower bound `(N - 2) + m - 1 ≤ C.mcSize` under a full-span `(N - 2)`-face family and a `3 × 3` cross-determinant obstruction. -/
theorem mc_ge_add_sub_one_of_crossDet3_obstruction {N m K : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, N - 2 ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hCross : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∃ (rs cs : Fin 3 → Fin N) (Fmat : Fin 3 → Fin 3 → CoordFace N),
        (∀ a b : Fin 3, rs a ≠ cs b ∧ (Fmat a b).free = (Finset.univ.erase (rs a)).erase (cs b) ∧
          ∀ x ∈ facePoints (Fmat a b), P x) ∧
        det3Z2 (fun a b => ∑ j : Fin m, c j * faceRow (Fmat a b) func j) = 1)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    (N - 2) + m - 1 ≤ C.mcSize := by
  sorry

/-- Promise-domain full-`B₂` nonlinear gate lower bound `(N - 2) + m - 1 ≤ B.nonlinearGateCount` under a full-span `(N - 2)`-face family and a `3 × 3` cross-determinant obstruction. -/
theorem b2_nl_ge_add_sub_one_of_crossDet3_obstruction {N m K : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, N - 2 ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hCross : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∃ (rs cs : Fin 3 → Fin N) (Fmat : Fin 3 → Fin 3 → CoordFace N),
        (∀ a b : Fin 3, rs a ≠ cs b ∧ (Fmat a b).free = (Finset.univ.erase (rs a)).erase (cs b) ∧
          ∀ x ∈ facePoints (Fmat a b), P x) ∧
        det3Z2 (fun a b => ∑ j : Fin m, c j * faceRow (Fmat a b) func j) = 1)
    (B : B2Circuit N m) (hB : B.computesOn P func) :
    (N - 2) + m - 1 ≤ B.nonlinearGateCount := by
  sorry

/-- Infinite family `beyondSharpTarget D r` (`2 ≤ D`, `2 ≤ r`): every output bit lies in `PolyLe ((D - 2) + (r + r)) D`, while every `MCCircuit` and `B2Circuit` computing it uses at least `D + r - 1` nonlinear gates. -/
theorem beyondSharpTarget_mc_ge_add_sub_one (D r : ℕ) (hD : 2 ≤ D) (hr : 2 ≤ r) :
    (∀ k : Fin r, (fun z => boolToZ2 (beyondSharpTarget D r (by omega) z k)) ∈ PolyLe ((D - 2) + (r + r)) D) ∧
    (∀ C : MCCircuit ((D - 2) + (r + r)) r, C.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ C.mcSize) ∧
    (∀ B : B2Circuit ((D - 2) + (r + r)) r, B.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ B.nonlinearGateCount) := by
  sorry

/-- Every `MCCircuit` computing 8-bit modular multiplication modulo `253` on canonical valid pairs `0 ≤ x, y < 253` has `21 ≤ C.mcSize`. -/
theorem modMul_253_mc_ge_21_on_valid (C : MCCircuit (8 + 8) 8)
    (hC : C.computesOn (ValidModMulPair 8 253) (modMulBits 8 253)) :
    21 ≤ C.mcSize := by
  sorry

/-- Every `B2Circuit` computing 8-bit modular multiplication modulo `253` on canonical valid pairs `0 ≤ x, y < 253` has `21 ≤ B.nonlinearGateCount`. -/
theorem modMul_253_b2_nl_ge_21_on_valid (B : B2Circuit (8 + 8) 8)
    (hB : B.computesOn (ValidModMulPair 8 253) (modMulBits 8 253)) :
    21 ≤ B.nonlinearGateCount := by
  sorry

/-- Every `MCCircuit` computing 9-bit modular multiplication modulo `509` on canonical valid pairs `0 ≤ x, y < 509` has `24 ≤ C.mcSize`. -/
theorem modMul_509_mc_ge_24_on_valid (C : MCCircuit (9 + 9) 9)
    (hC : C.computesOn (ValidModMulPair 9 509) (modMulBits 9 509)) :
    24 ≤ C.mcSize := by
  sorry

/-- Every `B2Circuit` computing 9-bit modular multiplication modulo `509` on canonical valid pairs `0 ≤ x, y < 509` has `24 ≤ B.nonlinearGateCount`. -/
theorem modMul_509_b2_nl_ge_24_on_valid (B : B2Circuit (9 + 9) 9)
    (hB : B.computesOn (ValidModMulPair 9 509) (modMulBits 9 509)) :
    24 ≤ B.nonlinearGateCount := by
  sorry

/-- The `521` rotated coordinate faces `p521RotFace15` span `Fin 521 → ZMod 2` under `faceRow · p521MulBits`. -/
theorem p521_k15_faces_full_span :
    Submodule.span (ZMod 2) (Set.range fun s : Fin 521 => faceRow (p521RotFace15 s) p521MulBits) = ⊤ := by
  sorry

/-- Every `MCCircuit` computing `NIST P-521` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^521 - 1` has `1053 ≤ C.mcSize`. -/
theorem p521_modMul_mc_ge_1053_on_valid (C : MCCircuit (521 + 521) 521)
    (hC : C.computesOn ValidP521Pair p521MulBits) :
    1053 ≤ C.mcSize := by
  sorry

/-- Every `MCCircuit` computing `NIST P-521` modular multiplication on all `(521 + 521)`-bit inputs has `1053 ≤ C.mcSize`. -/
theorem p521_modMul_mc_ge_1053 (C : MCCircuit (521 + 521) 521)
    (hC : C.computes p521MulBits) :
    1053 ≤ C.mcSize := by
  sorry

/-- Every `B2Circuit` computing `NIST P-521` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^521 - 1` has `1053 ≤ B.nonlinearGateCount`. -/
theorem p521_modMul_b2_nl_ge_1053_on_valid (B : B2Circuit (521 + 521) 521)
    (hB : B.computesOn ValidP521Pair p521MulBits) :
    1053 ≤ B.nonlinearGateCount := by
  sorry

/-- Every `B2Circuit` computing `NIST P-521` modular multiplication on all `(521 + 521)`-bit inputs has `1053 ≤ B.nonlinearGateCount`. -/
theorem p521_modMul_b2_nl_ge_1053 (B : B2Circuit (521 + 521) 521)
    (hB : B.computes p521MulBits) :
    1053 ≤ B.nonlinearGateCount := by
  sorry

/-- The `256` coordinate faces `secp256k1Faces12` span `Fin 256 → ZMod 2` under `faceRow · secp256k1MulBits`. -/
theorem secp256k1_k12_faces_full_span :
    Submodule.span (ZMod 2) (Set.range fun i : Fin 256 => faceRow (secp256k1Faces12 i) secp256k1MulBits) = ⊤ := by
  sorry

/-- Every `MCCircuit` computing Bitcoin `secp256k1` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^256 - 2^32 - 977` has `518 ≤ C.mcSize`. -/
theorem secp256k1_modMul_mc_ge_518_on_valid (C : MCCircuit (256 + 256) 256)
    (hC : C.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    518 ≤ C.mcSize := by
  sorry

/-- Every `MCCircuit` computing Bitcoin `secp256k1` modular multiplication on all `(256 + 256)`-bit inputs has `518 ≤ C.mcSize`. -/
theorem secp256k1_modMul_mc_ge_518 (C : MCCircuit (256 + 256) 256)
    (hC : C.computes secp256k1MulBits) :
    518 ≤ C.mcSize := by
  sorry

/-- Every `B2Circuit` computing Bitcoin `secp256k1` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^256 - 2^32 - 977` has `518 ≤ B.nonlinearGateCount`. -/
theorem secp256k1_modMul_b2_nl_ge_518_on_valid (B : B2Circuit (256 + 256) 256)
    (hB : B.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    518 ≤ B.nonlinearGateCount := by
  sorry

/-- Every `B2Circuit` computing Bitcoin `secp256k1` modular multiplication on all `(256 + 256)`-bit inputs has `518 ≤ B.nonlinearGateCount`. -/
theorem secp256k1_modMul_b2_nl_ge_518 (B : B2Circuit (256 + 256) 256)
    (hB : B.computes secp256k1MulBits) :
    518 ≤ B.nonlinearGateCount := by
  sorry

/-- Every `MCCircuit` computing a `d`-output Boolean map whose output bits are `𝔽₂`-linearly independent modulo `affSubspace m` satisfies `d ≤ C.mcSize`. -/
theorem mc_ge_d_of_indep_mod_aff {m d : ℕ} (F : (Fin m → Bool) → Fin d → Bool)
    (hFindep : ∀ c : Fin d → ZMod 2,
      linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace m → c = 0)
    (C : MCCircuit m d) (hC : C.computes F) :
    d ≤ C.mcSize := by
  sorry

/-- For every odd prime `p ≥ 3`, `a ≠ 0`, and `b` in `ZMod p`, the quadratic Gauss sum has exact modulus `Real.sqrt p`. -/
theorem norm_sum_stdAddChar_quadratic_eq_sqrt
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (a * x ^ 2 + b * x) : ℂ)‖ = Real.sqrt (p : ℝ) := by
  sorry

/-- Walsh-twisted quadratic exponential-sum bound over `[0, 2^m)` for an odd prime `p > 2^m`. -/
theorem quad_walsh_twist_le
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (h2mp : 2 ^ m < p)
    {L1 : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    {η : ZMod p} (hη : η ≠ 0) (u : Fin m → Bool) :
    ‖∑ x : Fin m → Bool, (z2SignR (bitInner u x) : ℂ) *
        (ZMod.stdAddChar (η * (bitDecode x : ZMod p) ^ 2) : ℂ)‖ ≤
      Real.sqrt (p : ℝ) * L1 := by
  sorry

/-- Walsh-twisted quadratic-preimage exponential-sum and DC bounds over `{t ∈ ZMod p : (t^2).val < 2^m}`. -/
theorem quad_preimage_walsh_twist_le
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (h2mp : 2 ^ m < p)
    {L1 : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    (u : Fin m → Bool) :
    (∀ η : ZMod p, η ≠ 0 →
      ‖∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
          (z2SignR (bitInner u (bitEncode m (t ^ 2).val)) : ℂ) *
            (ZMod.stdAddChar (η * t) : ℂ)‖ ≤ Real.sqrt (p : ℝ) * L1) ∧
    ‖(∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
          (z2SignR (bitInner u (bitEncode m (t ^ 2).val)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤
      Real.sqrt (p : ℝ) * L1 := by
  sorry

/-- Walsh-twisted affine elliptic-curve exponential-sum and DC bounds over `ellipticAffSub p m a b`. -/
theorem elliptic_aff_walsh_twist_le
    {p n m : ℕ} [hp : Fact p.Prime] [NeZero p] (hp5 : 5 ≤ p) (h2mp : 2 ^ m < p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (hcard : (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).card = n - 1)
    (hn_le : n ≤ p + 1) (hhasse : (p + 1 - n) ^ 2 < 4 * p) (hn1 : 1 ≤ n)
    {L1 : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    (u : Fin m → Bool) :
    (∀ η : ZMod p, η ≠ 0 →
      ‖∑ xy ∈ ellipticAffSub p m a b,
          (z2SignR (bitInner u (bitEncode m xy.1.val)) : ℂ) *
            (ZMod.stdAddChar (η * xy.2) : ℂ)‖ ≤ 4 * Real.sqrt (p : ℝ) * L1) ∧
    ‖(∑ xy ∈ ellipticAffSub p m a b,
          (z2SignR (bitInner u (bitEncode m xy.1.val)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤
      3 * Real.sqrt (p : ℝ) * L1 + 2 * Real.sqrt (p : ℝ) := by
  sorry

/-- Nonnegativity, domination inequality, and exact additive-character expansions of `pairedSineAgree` and `pairedSineMinor` on `ZMod p` for odd `p ≥ 5`. -/
theorem paired_sine_minorant {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) (hodd : Odd p) (t : ZMod p) :
    0 ≤ pairedSineMinor p t ∧
    (t ≠ 0 →
      pairedSineMinor p t ≤
        z2SignR (boolToZ2 (decide (p < 2 * (evenTwin t).val))) *
          pairedSineAgree p t) ∧
    ((pairedSineAgree p t : ℝ) : ℂ) =
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((halfFreq p + 1) * t) : ℂ) +
      (-(1 / 4 : ℂ)) * (ZMod.stdAddChar ((halfFreq p - 1) * t) : ℂ) +
      (-(1 / 4 : ℂ)) * (ZMod.stdAddChar ((-(halfFreq p) + 1) * t) : ℂ) +
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((-(halfFreq p) - 1) * t) : ℂ) ∧
    ((pairedSineMinor p t : ℝ) : ℂ) =
      (1 / 4 : ℂ) +
      (-(1 / 16 : ℂ)) * (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ) +
      (-(1 / 16 : ℂ)) * (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ) +
      (-(1 / 8 : ℂ)) * (ZMod.stdAddChar ((2 : ZMod p) * t) : ℂ) +
      (-(1 / 8 : ℂ)) * (ZMod.stdAddChar ((-(2 : ZMod p)) * t) : ℂ) +
      (1 / 16 : ℂ) * (ZMod.stdAddChar ((3 : ZMod p) * t) : ℂ) +
      (1 / 16 : ℂ) * (ZMod.stdAddChar ((-(3 : ZMod p)) * t) : ℂ) := by
  sorry

/-- Master arbitrary-depth `MCCircuit` and promise-masked `MAJ ∘ XOR` inequalities from bounded Walsh-twisted character sums and paired-sine weights. -/
theorem paired_sine_master_mc_and_maj
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) {ι : Type*} [DecidableEq ι]
    (S_idx : Finset ι) (proj : ι → (Fin m → Bool)) (coord : ι → ZMod p)
    {B_nondc B_dc E_band : ℝ} (hBn_nn : 0 ≤ B_nondc) (hBd_nn : 0 ≤ B_dc) (hEb_nn : 0 ≤ E_band)
    (hnondc : ∀ (u : Fin m → Bool) (η : ZMod p), η ≠ 0 →
      ‖∑ i ∈ S_idx, (z2SignR (bitInner u (proj i)) : ℂ) *
        (ZMod.stdAddChar (η * coord i) : ℂ)‖ ≤ B_nondc)
    (hdc : ∀ u : Fin m → Bool,
      ‖(∑ i ∈ S_idx, (z2SignR (bitInner u (proj i)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤ B_dc)
    (target : (Fin m → Bool) → Bool)
    (promise : (Fin m → Bool) → Prop) [∀ x, Decidable (promise x)]
    (hprom : ∀ i ∈ S_idx, coord i ≠ 0 → promise (proj i))
    (S_good : Finset ι) (hsub : S_good ⊆ S_idx)
    (hgood_eq : ∀ i ∈ S_good, coord i ≠ 0 →
      target (proj i) = decide (p < 2 * (evenTwin (coord i)).val))
    (hband_err : ∑ i ∈ S_idx \ S_good, |pairedSineAgree p (coord i)| ≤ E_band)
    (hband_min : ∑ i ∈ S_idx \ S_good, |pairedSineMinor p (coord i)| ≤ E_band) :
    (∀ C : MCCircuit m 1, (∀ i ∈ S_idx, coord i ≠ 0 → C.eval (proj i) ⟨0, Nat.zero_lt_one⟩ = target (proj i)) →
      (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (6 * B_nondc + B_dc + 8 * E_band)) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if promise x then z2SignR (boolToZ2 (target x)) else 0) →
      (1 / 4 : ℝ) * (2 ^ m : ℝ) - ((1 / 4 : ℝ) * B_dc + (1 / 2 : ℝ) * B_nondc) - E_band ≤
        (s : ℝ) * (B_nondc + E_band)) := by
  sorry

/-- Pointwise bound `|Real.sin (2π y / secp256k1_p)| ≤ (2 ^ 220)⁻¹` on the band `secp256k1_p < 2 * y` and `y < 2 ^ 255`. -/
theorem secp_bit255_band_sin_le {y : ℕ} (hlo : secp256k1_p < 2 * y) (hhi : y < 2 ^ 255) :
    |Real.sin (2 * Real.pi * (y : ℝ) / (secp256k1_p : ℝ))| ≤ ((2 : ℝ) ^ 220)⁻¹ := by
  sorry

/-- Arbitrary-depth `MC ≥ 22`, `B₂ NL ≥ 22`, and `MAJ ∘ XOR ≥ 3,900,000` lower bounds for `secpQuadLSB`. -/
theorem secp256k1_quad_lsb_floors :
    (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => z2SignR (boolToZ2 (secpQuadLSB x))) → 3_900_000 ≤ s) := by
  sorry

/-- Arbitrary-depth `MC ≥ 22`, `B₂ NL ≥ 22`, and `MAJ ∘ XOR ≥ 3,900,000` lower bounds for `secpQuadMSB`. -/
theorem secp256k1_quad_msb_floors :
    (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => z2SignR (boolToZ2 (secpQuadMSB x))) → 3_900_000 ≤ s) := by
  sorry

/-- Arbitrary-depth `MC ≥ 47`, `B₂ NL ≥ 47`, and `MAJ ∘ XOR ≥ 180,000,000,000,000` lower bounds for `p521QuadLSB`. -/
theorem p521_quad_lsb_floors :
    (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => z2SignR (boolToZ2 (p521QuadLSB x))) → 180_000_000_000_000 ≤ s) := by
  sorry

/-- Arbitrary-depth `MC ≥ 47`, `B₂ NL ≥ 47`, and `MAJ ∘ XOR ≥ 180,000,000,000,000` lower bounds for `p521QuadMSB`. -/
theorem p521_quad_msb_floors :
    (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => z2SignR (boolToZ2 (p521QuadMSB x))) → 180_000_000_000_000 ≤ s) := by
  sorry

/-- Arbitrary-depth `MC, B₂ NL ≥ 32` lower bounds for `secpQuadLow 32` and canonical full-width `secpQuadFull` on `bitDecode x < secp256k1_p`. -/
theorem secp256k1_quad_low32_and_full_mc_ge_32 :
    (∀ C : MCCircuit 255 32, C.computes (secpQuadLow 32) → 32 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 32, B.computes (secpQuadLow 32) → 32 ≤ B.nonlinearGateCount) ∧
    (∀ C : MCCircuit 256 256,
      (∀ x : Fin 256 → Bool, bitDecode x < secp256k1_p → C.eval x = secpQuadFull x) →
      32 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 256 256,
      (∀ x : Fin 256 → Bool, bitDecode x < secp256k1_p → B.eval x = secpQuadFull x) →
      32 ≤ B.nonlinearGateCount) := by
  sorry

/-- Arbitrary-depth `MC, B₂ NL ≥ 30` lower bounds for the 27-bit low output `secpQuadLow 27`. -/
theorem secp256k1_quad_low27_track25_sharing_ge_30 :
    (∀ C : MCCircuit 255 27, C.computes (secpQuadLow 27) → 30 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 27, B.computes (secpQuadLow 27) → 30 ≤ B.nonlinearGateCount) := by
  sorry

/-- Arbitrary-depth `MC, B₂ NL ≥ 95` lower bounds for `p521QuadLow 95` and canonical full-width `p521QuadFull` on `bitDecode x < p521_p`. -/
theorem p521_quad_low95_and_full_mc_ge_95 :
    (∀ C : MCCircuit 520 95, C.computes (p521QuadLow 95) → 95 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 95, B.computes (p521QuadLow 95) → 95 ≤ B.nonlinearGateCount) ∧
    (∀ C : MCCircuit 521 521,
      (∀ x : Fin 521 → Bool, bitDecode x < p521_p → C.eval x = p521QuadFull x) →
      95 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 521 521,
      (∀ x : Fin 521 → Bool, bitDecode x < p521_p → B.eval x = p521QuadFull x) →
      95 ≤ B.nonlinearGateCount) := by
  sorry

/-- Arbitrary-depth `MC, B₂ NL ≥ 91` lower bounds for the 88-bit low output `p521QuadLow 88`. -/
theorem p521_quad_low88_track25_sharing_ge_91 :
    (∀ C : MCCircuit 520 88, C.computes (p521QuadLow 88) → 91 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 88, B.computes (p521QuadLow 88) → 91 ≤ B.nonlinearGateCount) := by
  sorry

/-- Promise-domain arbitrary-depth `MC, B₂ NL ≥ 21` and promise-masked `MAJ ∘ XOR ≥ 1,900,000` lower bounds for `secpSqrtEvenMSB` and `secpSqrtSmallLSB`. -/
theorem secp256k1_qr_sqrt_floors :
    (∀ C : MCCircuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
        then z2SignR (boolToZ2 (secpSqrtEvenMSB y)) else 0) → 1_900_000 ≤ s) ∧
    (∀ C : MCCircuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
        then z2SignR (boolToZ2 (secpSqrtSmallLSB y)) else 0) → 1_900_000 ≤ s) := by
  sorry

/-- Promise-domain arbitrary-depth `MC, B₂ NL ≥ 46` and promise-masked `MAJ ∘ XOR ≥ 90,000,000,000,000` lower bounds for `p521SqrtEvenMSB` and `p521SqrtSmallLSB`. -/
theorem p521_qr_sqrt_floors :
    (∀ C : MCCircuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
        then z2SignR (boolToZ2 (p521SqrtEvenMSB y)) else 0) → 90_000_000_000_000 ≤ s) ∧
    (∀ C : MCCircuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
        then z2SignR (boolToZ2 (p521SqrtSmallLSB y)) else 0) → 90_000_000_000_000 ≤ s) := by
  sorry

/-- Promise-domain arbitrary-depth `MC, B₂ NL ≥ 19` and promise-masked `MAJ ∘ XOR ≥ 480,000` lower bounds for `secpLiftXEvenMSB` and `secpLiftXSmallLSB`. -/
theorem secp256k1_forward_lift_x_floors :
    (∀ C : MCCircuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
        then z2SignR (boolToZ2 (secpLiftXEvenMSB x)) else 0) → 480_000 ≤ s) ∧
    (∀ C : MCCircuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
        then z2SignR (boolToZ2 (secpLiftXSmallLSB x)) else 0) → 480_000 ≤ s) := by
  sorry

/-- Promise-domain arbitrary-depth `MC, B₂ NL ≥ 44` and promise-masked `MAJ ∘ XOR ≥ 22,000,000,000,000` lower bounds for `p521DecompressEvenMSB` and `p521DecompressSmallLSB`. -/
theorem p521_forward_decompress_floors :
    (∀ C : MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)
        then z2SignR (boolToZ2 (p521DecompressEvenMSB x)) else 0) →
      22_000_000_000_000 ≤ s) ∧
    (∀ C : MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)
        then z2SignR (boolToZ2 (p521DecompressSmallLSB x)) else 0) →
      22_000_000_000_000 ≤ s) := by
  sorry

/-- Zero-hypothesis conjunction bundling the main Front A and Front B circuit lower bounds. -/
theorem track38_master_capstone :
    (∀ (D r : ℕ) (_hD : 2 ≤ D) (hr : 2 ≤ r),
      (∀ k : Fin r, (fun z => boolToZ2 (beyondSharpTarget D r (by omega) z k)) ∈ PolyLe ((D - 2) + (r + r)) D) ∧
      (∀ C : MCCircuit ((D - 2) + (r + r)) r, C.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ C.mcSize) ∧
      (∀ B : B2Circuit ((D - 2) + (r + r)) r, B.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ B.nonlinearGateCount)) ∧
    ((∀ C : MCCircuit (8 + 8) 8, C.computesOn (ValidModMulPair 8 253) (modMulBits 8 253) → 21 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (8 + 8) 8, B.computesOn (ValidModMulPair 8 253) (modMulBits 8 253) → 21 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit (9 + 9) 9, C.computesOn (ValidModMulPair 9 509) (modMulBits 9 509) → 24 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (9 + 9) 9, B.computesOn (ValidModMulPair 9 509) (modMulBits 9 509) → 24 ≤ B.nonlinearGateCount)) ∧
    ((∀ C : MCCircuit (521 + 521) 521, C.computesOn ValidP521Pair p521MulBits → 1053 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (521 + 521) 521, B.computesOn ValidP521Pair p521MulBits → 1053 ≤ B.nonlinearGateCount)) ∧
    ((∀ C : MCCircuit (256 + 256) 256, C.computesOn ValidSecp256k1Pair secp256k1MulBits → 518 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (256 + 256) 256, B.computesOn ValidSecp256k1Pair secp256k1MulBits → 518 ≤ B.nonlinearGateCount)) ∧
    ((∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (fun x => z2SignR (boolToZ2 (secpQuadLSB x))) → 3_900_000 ≤ s) ∧
     (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (fun x => z2SignR (boolToZ2 (secpQuadMSB x))) → 3_900_000 ≤ s) ∧
     (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (fun x => z2SignR (boolToZ2 (p521QuadLSB x))) → 180_000_000_000_000 ≤ s) ∧
     (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (fun x => z2SignR (boolToZ2 (p521QuadMSB x))) → 180_000_000_000_000 ≤ s)) ∧
    ((∀ C : MCCircuit 255 32, C.computes (secpQuadLow 32) → 32 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 32, B.computes (secpQuadLow 32) → 32 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 256 256, (∀ x : Fin 256 → Bool, bitDecode x < secp256k1_p → C.eval x = secpQuadFull x) → 32 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 256 256, (∀ x : Fin 256 → Bool, bitDecode x < secp256k1_p → B.eval x = secpQuadFull x) → 32 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 255 27, C.computes (secpQuadLow 27) → 30 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 27, B.computes (secpQuadLow 27) → 30 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 520 95, C.computes (p521QuadLow 95) → 95 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 95, B.computes (p521QuadLow 95) → 95 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 521 521, (∀ x : Fin 521 → Bool, bitDecode x < p521_p → C.eval x = p521QuadFull x) → 95 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 521 521, (∀ x : Fin 521 → Bool, bitDecode x < p521_p → B.eval x = p521QuadFull x) → 95 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 520 88, C.computes (p521QuadLow 88) → 91 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 88, B.computes (p521QuadLow 88) → 91 ≤ B.nonlinearGateCount)) ∧
    (((∀ C : MCCircuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
          then z2SignR (boolToZ2 (secpSqrtEvenMSB y)) else 0) → 1_900_000 ≤ s) ∧
      (∀ C : MCCircuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
          then z2SignR (boolToZ2 (secpSqrtSmallLSB y)) else 0) → 1_900_000 ≤ s)) ∧
     ((∀ C : MCCircuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
          then z2SignR (boolToZ2 (p521SqrtEvenMSB y)) else 0) → 90_000_000_000_000 ≤ s) ∧
      (∀ C : MCCircuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
          then z2SignR (boolToZ2 (p521SqrtSmallLSB y)) else 0) → 90_000_000_000_000 ≤ s))) ∧
    (((∀ C : MCCircuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
          then z2SignR (boolToZ2 (secpLiftXEvenMSB x)) else 0) → 480_000 ≤ s) ∧
      (∀ C : MCCircuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
          then z2SignR (boolToZ2 (secpLiftXSmallLSB x)) else 0) → 480_000 ≤ s)) ∧
     ((∀ C : MCCircuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)
          then z2SignR (boolToZ2 (p521DecompressEvenMSB x)) else 0) → 22_000_000_000_000 ≤ s) ∧
      (∀ C : MCCircuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)
          then z2SignR (boolToZ2 (p521DecompressSmallLSB x)) else 0) → 22_000_000_000_000 ≤ s))) := by
  sorry

end BeyondDegUnaryEC
