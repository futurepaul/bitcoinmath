module

public import Mathlib.Data.ZMod.Basic

/-!
# Challenge Interface for `truncmul4-mc-8`

Pure-Mathlib4 statement interface for mechanical Comparator verification of the exact
unrestricted and depth-1 Boolean multiplicative complexity of four-term truncated binary
polynomial multiplication (`𝔽₂[t]/(t⁴)`) and length-four binary cyclic convolution
(`𝔽₂[x]/(x⁴ + 1)`):
- `MC(TruncMul₄) = qMC(TruncMul₄) = 8`,
- `MC(CycMul₄) = qMC(CycMul₄) = 8`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruncMul4MC8

open scoped BigOperators

/-- Binary vector of length `n` over `𝔽₂`. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- Boolean function `𝔽₂ⁿ → 𝔽₂`. -/
abbrev BFun (n : ℕ) := Vec n → ZMod 2

/-- Free affine linear combination of `k` Boolean wires over `𝔽₂`. -/
structure MCAffine (k : ℕ) : Type where
  const : ZMod 2
  mask : Fin k → ZMod 2

/-- Evaluate an `MCAffine k` on `v : Fin k → ZMod 2`. -/
def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → ZMod 2) : ZMod 2 :=
  a.const + ∑ i : Fin k, a.mask i * v i

/-- One 2-input `AND` gate whose inputs are arbitrary affine combinations of inputs and previous gates. -/
structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

/-- Arbitrary-depth XOR–AND program with `n` input wires and `g` `AND` gates. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

/-- Unrestricted Boolean XOR–AND circuit computing `m` outputs from `n` inputs with `mcSize` `AND` gates. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

/-- Evaluate all `n + g` wires (inputs followed by `AND` gates) of an `MCProgram n g`. -/
def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Vec n → Fin (n + g) → ZMod 2
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w * line.rhs.eval w)

/-- Evaluate an `MCCircuit n m` on `x : Vec n`. -/
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Vec n) : Fin m → ZMod 2 :=
  fun j => (C.outputs j).eval (C.program.allWires x)

/-- Predicate asserting that `C` computes the vector Boolean map `F : Fin m → BFun n`. -/
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : Fin m → BFun n) : Prop :=
  ∀ x j, C.eval x j = F j x

/-- A depth-1 quadratic program: every `AND` gate multiplies two affine forms of primary inputs only. -/
def IsDepth1Program {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Prop
  | 0, .empty => True
  | g + 1, .gate prev line =>
      IsDepth1Program prev ∧
      (∀ u : Fin g, line.lhs.mask (Fin.natAdd n u) = 0 ∧ line.rhs.mask (Fin.natAdd n u) = 0)

/-- Existence of a depth-1 quadratic XOR–AND circuit of size `k` computing `F`. -/
def HasDepth1QMC {n m : ℕ} (F : Fin m → BFun n) (k : ℕ) : Prop :=
  ∃ C : MCCircuit n m, C.mcSize = k ∧ IsDepth1Program C.program ∧ C.computes F

/-- Multiplication in `𝔽₂[t]/(t⁴)` on inputs `(a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃) ∈ 𝔽₂⁸`. -/
def truncMul4 : Fin 4 → BFun 8
  | 0 => fun x => x 0 * x 4
  | 1 => fun x => x 0 * x 5 + x 1 * x 4
  | 2 => fun x => x 0 * x 6 + x 1 * x 5 + x 2 * x 4
  | 3 => fun x => x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4

/-- Cyclic convolution in `𝔽₂[x]/(x⁴ + 1)` on inputs `(a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃) ∈ 𝔽₂⁸`. -/
def cycMul4 : Fin 4 → BFun 8
  | 0 => fun x => x 0 * x 4 + x 1 * x 7 + x 2 * x 6 + x 3 * x 5
  | 1 => fun x => x 0 * x 5 + x 1 * x 4 + x 2 * x 7 + x 3 * x 6
  | 2 => fun x => x 0 * x 6 + x 1 * x 5 + x 2 * x 4 + x 3 * x 7
  | 3 => fun x => x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4

/-! ## Headline Theorems -/

/-- Unrestricted lower bound `MC(TruncMul₄) ≥ 8`. -/
theorem mc_truncMul4_ge_8 (C : MCCircuit 8 4) (hC : C.computes truncMul4) :
    8 ≤ C.mcSize := by sorry

/-- Matching depth-1 upper bound `qMC(TruncMul₄) ≤ 8` (and hence `MC(TruncMul₄) ≤ 8`). -/
theorem mc_truncMul4_le_8 : HasDepth1QMC truncMul4 8 := by sorry

/-- Depth-1 lower bound `qMC(TruncMul₄) ≥ 8` (no 7-gate depth-1 circuit). -/
theorem not_qmc_truncMul4_7 : ¬ HasDepth1QMC truncMul4 7 := by sorry

/-- Unrestricted lower bound `MC(CycMul₄) ≥ 8`. -/
theorem mc_cycMul4_ge_8 (C : MCCircuit 8 4) (hC : C.computes cycMul4) :
    8 ≤ C.mcSize := by sorry

/-- Matching depth-1 upper bound `qMC(CycMul₄) ≤ 8` (and hence `MC(CycMul₄) ≤ 8`). -/
theorem mc_cycMul4_le_8 : HasDepth1QMC cycMul4 8 := by sorry

/-- Depth-1 lower bound `qMC(CycMul₄) ≥ 8` (no 7-gate depth-1 circuit). -/
theorem not_qmc_cycMul4_7 : ¬ HasDepth1QMC cycMul4 7 := by sorry

end TruncMul4MC8
