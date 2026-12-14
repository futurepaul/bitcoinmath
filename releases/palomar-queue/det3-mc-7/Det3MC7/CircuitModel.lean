module

public import Mathlib.Data.ZMod.Basic

/-!
# Shared Circuit Model and Target Functions for `det3-mc-7`

Exact definitions shared identically with `Challenge.lean`:
- `MCCircuit`: unrestricted arbitrary-depth Boolean XOR–AND circuits over `𝔽₂`,
- `HasDepth1QMC`: depth-1 quadratic circuits (`qMC`),
- `det3` and its canonical hyperplane slices `det3_rk1_a0`, `det3_rk1_a1`,
  `det3_rk2_a0`, `det3_rk2_a1`, `det3_rk3_tr0`,
- `truncMul n`: truncated binary polynomial multiplication in `𝔽₂[t]/(tⁿ)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Det3MC7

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

/-- The `3×3` binary determinant (= permanent over `𝔽₂`), indexed row-major as
`![a, b, c, d, e, f, g, h, i] : Vec 9`. -/
def det3 : BFun 9 := fun x =>
  x 0 * (x 4 * x 8 + x 5 * x 7) +
  x 1 * (x 3 * x 8 + x 5 * x 6) +
  x 2 * (x 3 * x 7 + x 4 * x 6)

/-- Rank-1 hyperplane slice `a = 0` on `Vec 8` (`![b, c, d, e, f, g, h, i]`). -/
def det3_rk1_a0 : BFun 8 := fun x =>
  x 0 * (x 2 * x 7 + x 4 * x 5) + x 1 * (x 2 * x 6 + x 3 * x 5)

/-- Rank-1 hyperplane slice `a = 1` on `Vec 8` (`![b, c, d, e, f, g, h, i]`). -/
def det3_rk1_a1 : BFun 8 := fun x =>
  (x 3 * x 7 + x 4 * x 6) + x 0 * (x 2 * x 7 + x 4 * x 5) + x 1 * (x 2 * x 6 + x 3 * x 5)

/-- Rank-2 hyperplane slice `a + e = 0` (`e = a`) on `Vec 8` (`![a, b, c, d, f, g, h, i]`). -/
def det3_rk2_a0 : BFun 8 := fun x =>
  x 0 * (x 0 * x 7 + x 4 * x 6) + x 1 * (x 3 * x 7 + x 4 * x 5) + x 2 * (x 3 * x 6 + x 0 * x 5)

/-- Rank-2 hyperplane slice `a + e = 1` (`e = a + 1`) on `Vec 8` (`![a, b, c, d, f, g, h, i]`). -/
def det3_rk2_a1 : BFun 8 := fun x =>
  x 0 * ((x 0 + 1) * x 7 + x 4 * x 6) + x 1 * (x 3 * x 7 + x 4 * x 5) +
  x 2 * (x 3 * x 6 + (x 0 + 1) * x 5)

/-- Rank-3 hyperplane slice `a + e + i = 0` (`i = a + e`, traceless `sl₃(𝔽₂)`) on `Vec 8`
(`![a, b, c, d, e, f, g, h]`). -/
def det3_rk3_tr0 : BFun 8 := fun x =>
  x 0 * (x 4 * (x 0 + x 4) + x 5 * x 7) +
  x 1 * (x 3 * (x 0 + x 4) + x 5 * x 6) +
  x 2 * (x 3 * x 7 + x 4 * x 6)

/-- Truncated polynomial multiplication in `𝔽₂[t]/(t^n)` (`2n` inputs `(a₀..a_{n-1}, b₀..b_{n-1})`,
`n` quadratic outputs `c_k = ∑_{i+j=k} a_i b_j`). -/
def truncMul (n : ℕ) : Fin n → BFun (2 * n) := fun k x =>
  ∑ i : Fin n, if h : i.val ≤ k.val then
    x ⟨i.val, by omega⟩ * x ⟨n + (k.val - i.val), by omega⟩
  else 0

end Det3MC7
