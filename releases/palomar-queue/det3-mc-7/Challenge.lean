module

public import Mathlib.Data.ZMod.Basic

/-!
# Challenge Interface for `det3-mc-7`

Pure-Mathlib4 statement interface for mechanical Comparator verification of
unrestricted Boolean multiplicative complexity bounds over `𝔽₂` for:
- the `3×3` binary determinant/permanent `det₃` and its canonical hyperplane slices
  (`7 ≤ MC(det₃) ≤ 8`, `MC(det₃|_{a=0}) = 6`, `MC(det₃|_{a=1}) ≤ 6`,
  `6 ≤ MC(det₃|_{a+e=1}) ≤ 7`, `MC(det₃|_{a+e=0}) ≤ 7`, `6 ≤ MC(det₃|_{tr=0}) ≤ 7`), and
- truncated binary polynomial multiplication `TruncMulₙ` in `𝔽₂[t]/(tⁿ)`
  (`MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2`, `MC(TruncMul₃) ≥ 5`,
  `MC(TruncMul_n) ≥ 2n - 1` for `n ≥ 3`, `9 ≤ MC(TruncMul₅) ≤ 11`, and conditional
  lifts from `MC(TruncMul₄) ≥ 8`).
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

/-! ## Headline Theorems: Target A (`det₃` and Hyperplane Slices) -/

/-- Upper bound `MC(det₃) ≤ 8`. -/
theorem mc_det3_le_8 :
    ∃ C : MCCircuit 9 1, C.mcSize = 8 ∧ C.computes (fun _ => det3) := by sorry

/-- Unrestricted lower bound `MC(det₃) ≥ 7`. -/
theorem mc_det3_ge_7 (C : MCCircuit 9 1) (hC : C.computes (fun _ => det3)) :
    7 ≤ C.mcSize := by sorry

/-- Upper bound `MC(det₃|_{a=0}) ≤ 6`. -/
theorem mc_det3_rk1_a0_le_6 :
    ∃ C : MCCircuit 8 1, C.mcSize = 6 ∧ C.computes (fun _ => det3_rk1_a0) := by sorry

/-- Unrestricted lower bound `MC(det₃|_{a=0}) ≥ 6`. -/
theorem mc_det3_rk1_a0_ge_6 (C : MCCircuit 8 1) (hC : C.computes (fun _ => det3_rk1_a0)) :
    6 ≤ C.mcSize := by sorry

/-- Upper bound `MC(det₃|_{a=1}) ≤ 6`. -/
theorem mc_det3_rk1_a1_le_6 :
    ∃ C : MCCircuit 8 1, C.mcSize = 6 ∧ C.computes (fun _ => det3_rk1_a1) := by sorry

/-- Upper bound `MC(det₃|_{a+e=0}) ≤ 7`. -/
theorem mc_det3_rk2_a0_le_7 :
    ∃ C : MCCircuit 8 1, C.mcSize = 7 ∧ C.computes (fun _ => det3_rk2_a0) := by sorry

/-- Upper bound `MC(det₃|_{a+e=1}) ≤ 7`. -/
theorem mc_det3_rk2_a1_le_7 :
    ∃ C : MCCircuit 8 1, C.mcSize = 7 ∧ C.computes (fun _ => det3_rk2_a1) := by sorry

/-- Unrestricted lower bound `MC(det₃|_{a+e=1}) ≥ 6`. -/
theorem mc_det3_rk2_a1_ge_6 (C : MCCircuit 8 1)
    (hC : C.computes (fun _ => det3_rk2_a1)) : 6 ≤ C.mcSize := by sorry

/-- Upper bound `MC(det₃|_{tr=0}) ≤ 7`. -/
theorem mc_det3_rk3_tr0_le_7 :
    ∃ C : MCCircuit 8 1, C.mcSize = 7 ∧ C.computes (fun _ => det3_rk3_tr0) := by sorry

/-- Unrestricted lower bound `MC(det₃|_{tr=0}) ≥ 6`. -/
theorem mc_det3_rk3_tr0_ge_6 (C : MCCircuit 8 1)
    (hC : C.computes (fun _ => det3_rk3_tr0)) : 6 ≤ C.mcSize := by sorry

/-! ## Headline Theorems: Target B (`TruncMul₅` and Infinite Family `TruncMulₙ`) -/

/-- Depth-1 upper bound `qMC(TruncMul₅) ≤ 11` (and hence `MC(TruncMul₅) ≤ 11`). -/
theorem mc_truncMul5_le_11 : HasDepth1QMC (truncMul 5) 11 := by sorry

/-- Inductive lower-bound step `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2` for all `n ≥ 1`. -/
theorem mc_truncMul_step (n : ℕ) (hn : 1 ≤ n) (B : ℕ)
    (hB : ∀ C : MCCircuit (2 * n) n, C.computes (truncMul n) → B ≤ C.mcSize) :
    ∀ C : MCCircuit (2 * (n + 1)) (n + 1), C.computes (truncMul (n + 1)) → B + 2 ≤ C.mcSize := by
  sorry

/-- Multi-step lift `MC(TruncMul_{k+d}) ≥ B + 2d` from a base lower bound `MC(TruncMul_k) ≥ B` (`k ≥ 1`). -/
theorem mc_truncMul_ge_of_base (k B : ℕ) (hk : 1 ≤ k)
    (hB : ∀ C : MCCircuit (2 * k) k, C.computes (truncMul k) → B ≤ C.mcSize) :
    ∀ (d : ℕ) (C : MCCircuit (2 * (k + d)) (k + d)),
      C.computes (truncMul (k + d)) → B + 2 * d ≤ C.mcSize := by sorry

/-- Conditional lower bound `MC(TruncMul₅) ≥ 10` given `MC(TruncMul₄) ≥ 8`. -/
theorem mc_truncMul5_ge_10_of_truncMul4
    (h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize)
    (C : MCCircuit 10 5) (hC : C.computes (truncMul 5)) : 10 ≤ C.mcSize := by sorry

/-- Conditional infinite-family lower bound `MC(TruncMul_n) ≥ 2n` (`n ≥ 4`) given `MC(TruncMul₄) ≥ 8`. -/
theorem mc_truncMul_ge_two_mul_of_truncMul4
    (h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize)
    (n : ℕ) (hn : 4 ≤ n) (C : MCCircuit (2 * n) n) (hC : C.computes (truncMul n)) :
    2 * n ≤ C.mcSize := by sorry

/-- Unrestricted lower bound `MC(TruncMul₃) ≥ 5`. -/
theorem mc_truncMul3_ge_5 (C : MCCircuit 6 3) (hC : C.computes (truncMul 3)) :
    5 ≤ C.mcSize := by sorry

/-- Unrestricted infinite-family lower bound `MC(TruncMul_n) ≥ 2n - 1` for all `n ≥ 3`. -/
theorem mc_truncMul_ge_two_mul_sub_one (n : ℕ) (hn : 3 ≤ n)
    (C : MCCircuit (2 * n) n) (hC : C.computes (truncMul n)) : 2 * n - 1 ≤ C.mcSize := by sorry

/-- Unrestricted lower bound `MC(TruncMul₅) ≥ 9`. -/
theorem mc_truncMul5_ge_9 (C : MCCircuit 10 5) (hC : C.computes (truncMul 5)) :
    9 ≤ C.mcSize := by sorry

end Det3MC7
