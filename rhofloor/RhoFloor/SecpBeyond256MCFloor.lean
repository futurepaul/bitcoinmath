module

public import RhoFloor.SecpMC257ShardCore
public import RhoFloor.SecpMC257Shard0
public import RhoFloor.SecpMC257Shard1
public import RhoFloor.SecpMC257Shard2
public import RhoFloor.SecpMC257Shard3
public import RhoFloor.SecpMC257Shard4
public import RhoFloor.SecpMC257Shard5
public import RhoFloor.SecpMC257Shard6
public import RhoFloor.SecpMC257Shard7
public import RhoFloor.SecpMC257Shard8
public import RhoFloor.SecpMC257Shard9
public import RhoFloor.SecpMC257Shard10
public import RhoFloor.SecpMC257Shard11
public import RhoFloor.SecpMC257Shard12
public import RhoFloor.SecpMC257Shard13
public import RhoFloor.SecpMC257Shard14
public import RhoFloor.SecpMC257Shard15

/-!
# Wave 26B — Smuggler #3 Triple Crown: Morse `N₄` (`MC(Mul₄) = 9 > 8`), Bitcoin `secp256k1` `k = 20` (`271 / 272 / 271 ≤ MC`), & All Five 384-Bit `secp384k1` Curves (`395 ≤ MC`)

This module pushes unconditional multiplicative-complexity (`MC`) and full-`B₂` nonlinear-gate
barriers strictly past input/output dimension across three distinct algebraic regimes:

1. **Section 1 — Gregory Morse's Exact `N₄` (`MC(Mul₄ : 𝔽₂⁸ → 𝔽₂⁷) = 9 > 8`, `arXiv:2608.30238`):**
   * Explicit 9-gate 2-level Karatsuba `MCCircuit 8 7` (`polyMulF2_4_circuit`,
     `polyMulF2_4_mc_upper`).
   * **Universal Quadratic-Product Rigidity (`quad_prod_rigidity`):** for ALL `d : ℕ` and any
     degree-`≤ 2` Boolean functions `F, H ∈ polySubspace d 2` with `F * H ∈ polySubspace d 2`,
     either `F * H = a * b` for affine `a, b ∈ affineSubspace d` (symplectic rank `≤ 2`) or
     `F * H = α • F + β • H + c • 1`.
   * **Universal 4×4 Pfaffian Obstruction (`pfaff4_eq_zero_of_rank_le_two`):** every rank-`≤ 2`
     product `a * b` annihilates all `4×4` Pfaffians of its alternating bilinear form.
   * **Rational-Place Closure (`n4_rational_closure`):** `f, g ∈ n4RationalSpace` with
     `f * g ∈ n4AmbientSpace` implies `f * g ∈ n4RationalSpace`.
   * **90-Direction Affine Zero-Locus Pfaffian Obstruction (`polyMulF2_4_mc_ge_9`,
     `polyMulF2_4_b2_nonlinear_ge_9`, `polyMulF2_4_mc_exact`):** first unconditional lower bound
     strictly exceeding input dimension `n = 8` on binary polynomial multiplication!

2. **Section 2 — Bitcoin `secp256k1` `k = 20` Sliced-ANF Push (`271 / 272 / 271 ≤ MC`):**
   * Combines `SecpMC257Shard0..7` (`16` `k = 16` slices covering `2²⁰` points, weight `≥ 17`,
     `d = 16`) via `anfCoeffAt_sliced20_eq_sum`:
     - **`secp256k1_cube7_mc_ge_271` & `secp256k1_cube7_b2_nonlinear_ge_271`** (`+15` past `256`!),
     - **`secp256k1_cube7_with_valid_mc_ge_272` & `secp256k1_cube7_with_valid_b2_nonlinear_ge_272`**
       (`+16` past `n = 256`, `+15` past `m = 257`, wired against all 16 certified `Low20` slices!),
   * Combines `SecpMC257Shard8..11` (`16` `k = 16` slices of `(Gx, Gy_aligned20 + u)`) via
     `anfCoeffAt_sliced20_eq_sum`:
     - **`secp256k1_mulModP_mc_ge_271` & `secp256k1_mulModP_b2_nonlinear_ge_271`** (`+15` past `256`!).

3. **Section 3 — All Five 384-Bit `secp384k1` Candidates Strictly Past `384` (`395 ≤ MC`):**
   * Wires `SecpMC257Shard12..14` (`k = 16`, weight `≥ 13`, `d = 12`, `384 + 12 - 1 = 395`) for
     EVERY candidate in `Secp384k1CurveFloor.allSecp384k1Candidates`:
     - **`secp384k1_cubeB_mc_ge_395` & `secp384k1_cubeB_b2_nonlinear_ge_395`**,
     - **`secp384k1_mulModP_mc_ge_395` & `secp384k1_mulModP_b2_nonlinear_ge_395`**.

4. **Section 4 — Unified Wave 26B Master Capstone (`wave26b_smuggler3_triple_crown_master`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.SecpBeyond256MCFloor

open scoped BigOperators Matrix
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.BeyondDegreeMCFloor
open RhoFloor.WalshDivisibilityMCFloor
open RhoFloor.GradedQuotientMCFloor
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.SecpMC257ShardCore
open RhoFloor.SecpMC257Shard0
open RhoFloor.SecpMC257Shard1
open RhoFloor.SecpMC257Shard2
open RhoFloor.SecpMC257Shard3
open RhoFloor.SecpMC257Shard4
open RhoFloor.SecpMC257Shard5
open RhoFloor.SecpMC257Shard6
open RhoFloor.SecpMC257Shard7
open RhoFloor.SecpMC257Shard8
open RhoFloor.SecpMC257Shard9
open RhoFloor.SecpMC257Shard10
open RhoFloor.SecpMC257Shard11
open RhoFloor.SecpMC257Shard12
open RhoFloor.SecpMC257Shard13
open RhoFloor.SecpMC257Shard14

/-! ## Section 1: Gregory Morse's Exact `N₄` (`MC(Mul₄ : 𝔽₂⁸ → 𝔽₂⁷) = 9 > 8`) -/

/-! ### 1.1 Exact 9-Gate 2-Level Karatsuba Upper Bound (`polyMulF2_4_mc_upper`) -/

/-- Explicit 9-gate 2-level Karatsuba `MCCircuit 8 7` computing `polyMulF2 4`. -/
def polyMulF2_4_circuit : MCCircuit 8 7 where
  mcSize := 9
  program :=
    let p0 : MCProgram 8 0 := .empty
    let p1 : MCProgram 8 1 := .gate p0 ⟨MCAffine.var 0, MCAffine.var 4⟩                     -- w8:  a0 b0
    let p2 : MCProgram 8 2 := .gate p1 ⟨MCAffine.var 1, MCAffine.var 5⟩                     -- w9:  a1 b1
    let p3 : MCProgram 8 3 := .gate p2 ⟨affineOfList [0, 1], affineOfList [4, 5]⟩           -- w10: (a0+a1)(b0+b1)
    let p4 : MCProgram 8 4 := .gate p3 ⟨MCAffine.var 2, MCAffine.var 6⟩                     -- w11: a2 b2
    let p5 : MCProgram 8 5 := .gate p4 ⟨MCAffine.var 3, MCAffine.var 7⟩                     -- w12: a3 b3
    let p6 : MCProgram 8 6 := .gate p5 ⟨affineOfList [2, 3], affineOfList [6, 7]⟩           -- w13: (a2+a3)(b2+b3)
    let p7 : MCProgram 8 7 := .gate p6 ⟨affineOfList [0, 2], affineOfList [4, 6]⟩           -- w14: (a0+a2)(b0+b2)
    let p8 : MCProgram 8 8 := .gate p7 ⟨affineOfList [1, 3], affineOfList [5, 7]⟩           -- w15: (a1+a3)(b1+b3)
    .gate p8 ⟨affineOfList [0, 1, 2, 3], affineOfList [4, 5, 6, 7]⟩                         -- w16: (∑ai)(∑bj)
  outputs :=
    ![affineOfList [8],
      affineOfList [8, 9, 10],
      affineOfList [8, 9, 11, 14],
      affineOfList [8, 9, 10, 11, 12, 13, 14, 15, 16],
      affineOfList [9, 11, 12, 15],
      affineOfList [11, 12, 13],
      affineOfList [12]]

private theorem boolToZ2_injective_b256 {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem evalZ2_affineOfList {w : ℕ} (L : List (Fin w)) (v : Fin w → Bool) :
    (affineOfList L).evalZ2 v = ∑ i : Fin w, if i ∈ L then boolToZ2 (v i) else 0 := by
  unfold MCAffine.evalZ2 affineOfList
  dsimp only
  rw [show boolToZ2 false = 0 from rfl, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ L <;> simp [hi, boolToZ2]

/-- **Matching 9-Gate Upper Bound (`polyMulF2_4_mc_upper`):**
`polyMulF2 4` is computed by an explicit 9-gate 2-level Karatsuba `MCCircuit 8 7`. -/
theorem polyMulF2_4_mc_upper :
    ∃ C : MCCircuit 8 7, C.mcSize = 9 ∧ ∀ z r, C.eval z r = polyMulF2 4 z r := by
  refine ⟨polyMulF2_4_circuit, rfl, fun z r => ?_⟩
  apply boolToZ2_injective_b256
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  let a0 := boolToZ2 (z 0); let a1 := boolToZ2 (z 1); let a2 := boolToZ2 (z 2); let a3 := boolToZ2 (z 3)
  let b0 := boolToZ2 (z 4); let b1 := boolToZ2 (z 5); let b2 := boolToZ2 (z 6); let b3 := boolToZ2 (z 7)
  -- Helper: any `affineOfList` reading only input indices `< 8` evaluates directly on `z`.
  have haff_in : ∀ {g : ℕ} (P : MCProgram 8 g) (L : List (Fin (8 + g))),
      (∀ i ∈ L, i.val < 8) →
      boolToZ2 ((affineOfList L).eval (P.allWires z)) =
        ∑ i : Fin 8, if (⟨i.val, by omega⟩ : Fin (8 + g)) ∈ L then boolToZ2 (z i) else 0 := by
    intro g P L hL
    rw [MCAffine.boolToZ2_eval, evalZ2_affineOfList]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (8 + g) => i.val < 8)]
    have hhi : (∑ i ∈ Finset.univ.filter (fun i : Fin (8 + g) => ¬ i.val < 8),
        if i ∈ L then boolToZ2 (P.allWires z i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : ¬ i.val < 8 := (Finset.mem_filter.mp hi).2
      have hnotL : i ∉ L := fun hmem => hnot (hL i hmem)
      simp [hnotL]
    rw [hhi, add_zero]
    refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin 8)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x _ y _ h; exact Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) h)
    · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
    · intro i hi
      have hi8 : i.val < 8 := (Finset.mem_filter.mp hi).2
      have hidx : (⟨i.val, by omega⟩ : Fin (8 + g)) = i := Fin.ext rfl
      rw [hidx]
      split_ifs
      · have hw := MCProgram.allWires_input P z ⟨i.val, hi8⟩
        exact congrArg boolToZ2 hw
      · rfl
  let p0 : MCProgram 8 0 := .empty
  let p1 : MCProgram 8 1 := .gate p0 ⟨MCAffine.var 0, MCAffine.var 4⟩
  let p2 : MCProgram 8 2 := .gate p1 ⟨MCAffine.var 1, MCAffine.var 5⟩
  let p3 : MCProgram 8 3 := .gate p2 ⟨affineOfList [0, 1], affineOfList [4, 5]⟩
  let p4 : MCProgram 8 4 := .gate p3 ⟨MCAffine.var 2, MCAffine.var 6⟩
  let p5 : MCProgram 8 5 := .gate p4 ⟨MCAffine.var 3, MCAffine.var 7⟩
  let p6 : MCProgram 8 6 := .gate p5 ⟨affineOfList [2, 3], affineOfList [6, 7]⟩
  let p7 : MCProgram 8 7 := .gate p6 ⟨affineOfList [0, 2], affineOfList [4, 6]⟩
  let p8 : MCProgram 8 8 := .gate p7 ⟨affineOfList [1, 3], affineOfList [5, 7]⟩
  let p9 : MCProgram 8 9 := .gate p8 ⟨affineOfList [0, 1, 2, 3], affineOfList [4, 5, 6, 7]⟩
  -- Wire values `8..16` of `p9.allWires z` computed linearly once each!
  have hsnoc_lt : ∀ {g : ℕ} (P : MCProgram 8 g) (line : MCGate 8 g) (k : ℕ) (hk : k < 8 + g),
      (MCProgram.gate P line).allWires z ⟨k, by omega⟩ = P.allWires z ⟨k, hk⟩ := fun {g} P line k hk => by
    have hcs : (⟨k, by omega⟩ : Fin (8 + (g + 1))) = (⟨k, hk⟩ : Fin (8 + g)).castSucc := Fin.ext rfl
    simp only [MCProgram.allWires]; rw [hcs, Fin.snoc_castSucc]
  have hsnoc_last : ∀ {g : ℕ} (P : MCProgram 8 g) (line : MCGate 8 g),
      boolToZ2 ((MCProgram.gate P line).allWires z ⟨8 + g, by omega⟩) =
      boolToZ2 (line.lhs.eval (P.allWires z)) * boolToZ2 (line.rhs.eval (P.allWires z)) := fun {g} P line => by
    have hl : (⟨8 + g, by omega⟩ : Fin (8 + (g + 1))) = Fin.last (8 + g) := Fin.ext rfl
    rw [hl]; simp [MCProgram.allWires, boolToZ2_and_sc]
  have hw8 : boolToZ2 (p9.allWires z 8) = a0 * b0 := by
    change boolToZ2 (p9.allWires z ⟨8, by omega⟩) = _
    rw [hsnoc_lt p8 _ 8 (by decide), hsnoc_lt p7 _ 8 (by decide), hsnoc_lt p6 _ 8 (by decide),
      hsnoc_lt p5 _ 8 (by decide), hsnoc_lt p4 _ 8 (by decide), hsnoc_lt p3 _ 8 (by decide),
      hsnoc_lt p2 _ 8 (by decide), hsnoc_lt p1 _ 8 (by decide),
      hsnoc_last p0, MCAffine.eval_var, MCAffine.eval_var]; rfl
  have hw9 : boolToZ2 (p9.allWires z 9) = a1 * b1 := by
    change boolToZ2 (p9.allWires z ⟨9, by omega⟩) = _
    rw [hsnoc_lt p8 _ 9 (by decide), hsnoc_lt p7 _ 9 (by decide), hsnoc_lt p6 _ 9 (by decide),
      hsnoc_lt p5 _ 9 (by decide), hsnoc_lt p4 _ 9 (by decide), hsnoc_lt p3 _ 9 (by decide),
      hsnoc_lt p2 _ 9 (by decide), hsnoc_last p1, MCAffine.eval_var, MCAffine.eval_var]
    change boolToZ2 (p1.allWires z ⟨(1 : Fin 8).val, by omega⟩) * boolToZ2 (p1.allWires z ⟨(5 : Fin 8).val, by omega⟩) = _
    rw [MCProgram.allWires_input p1 z 1, MCProgram.allWires_input p1 z 5]
  have hw10 : boolToZ2 (p9.allWires z 10) = (a0 + a1) * (b0 + b1) := by
    change boolToZ2 (p9.allWires z ⟨10, by omega⟩) = _
    rw [hsnoc_lt p8 _ 10 (by decide), hsnoc_lt p7 _ 10 (by decide), hsnoc_lt p6 _ 10 (by decide),
      hsnoc_lt p5 _ 10 (by decide), hsnoc_lt p4 _ 10 (by decide), hsnoc_lt p3 _ 10 (by decide),
      hsnoc_last p2, haff_in p2 [0, 1] (by decide), haff_in p2 [4, 5] (by decide),
      Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp [a0, a1, b0, b1]
  have hw11 : boolToZ2 (p9.allWires z 11) = a2 * b2 := by
    change boolToZ2 (p9.allWires z ⟨11, by omega⟩) = _
    rw [hsnoc_lt p8 _ 11 (by decide), hsnoc_lt p7 _ 11 (by decide), hsnoc_lt p6 _ 11 (by decide),
      hsnoc_lt p5 _ 11 (by decide), hsnoc_lt p4 _ 11 (by decide), hsnoc_last p3,
      MCAffine.eval_var, MCAffine.eval_var]
    change boolToZ2 (p3.allWires z ⟨(2 : Fin 8).val, by omega⟩) * boolToZ2 (p3.allWires z ⟨(6 : Fin 8).val, by omega⟩) = _
    rw [MCProgram.allWires_input p3 z 2, MCProgram.allWires_input p3 z 6]
  have hw12 : boolToZ2 (p9.allWires z 12) = a3 * b3 := by
    change boolToZ2 (p9.allWires z ⟨12, by omega⟩) = _
    rw [hsnoc_lt p8 _ 12 (by decide), hsnoc_lt p7 _ 12 (by decide), hsnoc_lt p6 _ 12 (by decide),
      hsnoc_lt p5 _ 12 (by decide), hsnoc_last p4, MCAffine.eval_var, MCAffine.eval_var]
    change boolToZ2 (p4.allWires z ⟨(3 : Fin 8).val, by omega⟩) * boolToZ2 (p4.allWires z ⟨(7 : Fin 8).val, by omega⟩) = _
    rw [MCProgram.allWires_input p4 z 3, MCProgram.allWires_input p4 z 7]
  have hw13 : boolToZ2 (p9.allWires z 13) = (a2 + a3) * (b2 + b3) := by
    change boolToZ2 (p9.allWires z ⟨13, by omega⟩) = _
    rw [hsnoc_lt p8 _ 13 (by decide), hsnoc_lt p7 _ 13 (by decide), hsnoc_lt p6 _ 13 (by decide),
      hsnoc_last p5, haff_in p5 [2, 3] (by decide), haff_in p5 [6, 7] (by decide),
      Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp [a2, a3, b2, b3]
  have hw14 : boolToZ2 (p9.allWires z 14) = (a0 + a2) * (b0 + b2) := by
    change boolToZ2 (p9.allWires z ⟨14, by omega⟩) = _
    rw [hsnoc_lt p8 _ 14 (by decide), hsnoc_lt p7 _ 14 (by decide), hsnoc_last p6,
      haff_in p6 [0, 2] (by decide), haff_in p6 [4, 6] (by decide),
      Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp [a0, a2, b0, b2]
  have hw15 : boolToZ2 (p9.allWires z 15) = (a1 + a3) * (b1 + b3) := by
    change boolToZ2 (p9.allWires z ⟨15, by omega⟩) = _
    rw [hsnoc_lt p8 _ 15 (by decide), hsnoc_last p7,
      haff_in p7 [1, 3] (by decide), haff_in p7 [5, 7] (by decide),
      Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp [a1, a3, b1, b3]
  have hw16 : boolToZ2 (p9.allWires z 16) = (a0 + a1 + a2 + a3) * (b0 + b1 + b2 + b3) := by
    change boolToZ2 (p9.allWires z ⟨16, by omega⟩) = _
    rw [hsnoc_last p8, haff_in p8 [0, 1, 2, 3] (by decide), haff_in p8 [4, 5, 6, 7] (by decide),
      Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp [a0, a1, a2, a3, b0, b1, b2, b3, add_assoc]
  -- Evaluate both `polyMulF2_4_circuit.eval z r` and `polyMulF2 4 z r` in `ZMod 2` for each `r : Fin 7`!
  have hout : ∀ (L : List (Fin 17)), (∀ i : Fin 17, i.val < 8 → i ∉ L) →
      boolToZ2 ((affineOfList L).eval (p9.allWires z)) =
      (if (8 : Fin 17) ∈ L then a0 * b0 else 0) +
      (if (9 : Fin 17) ∈ L then a1 * b1 else 0) +
      (if (10 : Fin 17) ∈ L then (a0 + a1) * (b0 + b1) else 0) +
      (if (11 : Fin 17) ∈ L then a2 * b2 else 0) +
      (if (12 : Fin 17) ∈ L then a3 * b3 else 0) +
      (if (13 : Fin 17) ∈ L then (a2 + a3) * (b2 + b3) else 0) +
      (if (14 : Fin 17) ∈ L then (a0 + a2) * (b0 + b2) else 0) +
      (if (15 : Fin 17) ∈ L then (a1 + a3) * (b1 + b3) else 0) +
      (if (16 : Fin 17) ∈ L then (a0 + a1 + a2 + a3) * (b0 + b1 + b2 + b3) else 0) := by
    intro L hL
    have hfr : List.finRange 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by decide
    rw [MCAffine.boolToZ2_eval, evalZ2_affineOfList, Fin.sum_univ_def, hfr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hL 0 (by decide), hL 1 (by decide), hL 2 (by decide), hL 3 (by decide),
      hL 4 (by decide), hL 5 (by decide), hL 6 (by decide), hL 7 (by decide),
      ↓reduceIte, zero_add, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16]
    ring
  unfold MCCircuit.eval polyMulF2
  rw [boolToZ2_z2ToBool]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  fin_cases r
  · change boolToZ2 ((affineOfList [8]).eval (p9.allWires z)) = _
    rw [hout [8] (by decide)]; simp [a0, b0]
  · change boolToZ2 ((affineOfList [8, 9, 10]).eval (p9.allWires z)) = _
    rw [hout [8, 9, 10] (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.isValue]
    norm_num
    have heq : a0 * b0 + a1 * b1 + (a0 + a1) * (b0 + b1) =
        a0 * b1 + a1 * b0 + (2 : ZMod 2) * (a0 * b0 + a1 * b1) := by ring
    rw [heq, h2, zero_mul, add_zero]
  · change boolToZ2 ((affineOfList [8, 9, 11, 14]).eval (p9.allWires z)) = _
    rw [hout [8, 9, 11, 14] (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.isValue]
    norm_num
    have heq : a0 * b0 + a1 * b1 + a2 * b2 + (a0 + a2) * (b0 + b2) =
        a0 * b2 + a1 * b1 + a2 * b0 + (2 : ZMod 2) * (a0 * b0 + a2 * b2) := by ring
    rw [heq, h2, zero_mul, add_zero]
  · change boolToZ2 ((affineOfList [8, 9, 10, 11, 12, 13, 14, 15, 16]).eval (p9.allWires z)) = _
    rw [hout [8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.isValue]
    norm_num
    have heq : a0 * b0 + a1 * b1 + (a0 + a1) * (b0 + b1) + a2 * b2 + a3 * b3 +
        (a2 + a3) * (b2 + b3) + (a0 + a2) * (b0 + b2) + (a1 + a3) * (b1 + b3) +
        (a0 + a1 + a2 + a3) * (b0 + b1 + b2 + b3) =
        a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 +
        (4 : ZMod 2) * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) +
        (2 : ZMod 2) * (a0 * b1 + a1 * b0 + a0 * b2 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b3 + a3 * b2) := by ring
    rw [heq, h2, h4, zero_mul, zero_mul, add_zero, add_zero]
  · change boolToZ2 ((affineOfList [9, 11, 12, 15]).eval (p9.allWires z)) = _
    rw [hout [9, 11, 12, 15] (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.isValue]
    norm_num
    have heq : a1 * b1 + a2 * b2 + a3 * b3 + (a1 + a3) * (b1 + b3) =
        a1 * b3 + a2 * b2 + a3 * b1 + (2 : ZMod 2) * (a1 * b1 + a3 * b3) := by ring
    rw [heq, h2, zero_mul, add_zero]
  · change boolToZ2 ((affineOfList [11, 12, 13]).eval (p9.allWires z)) = _
    rw [hout [11, 12, 13] (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.isValue]
    norm_num
    have heq : a2 * b2 + a3 * b3 + (a2 + a3) * (b2 + b3) =
        a2 * b3 + a3 * b2 + (2 : ZMod 2) * (a2 * b2 + a3 * b3) := by ring
    rw [heq, h2, zero_mul, add_zero]
  · change boolToZ2 ((affineOfList [12]).eval (p9.allWires z)) = _
    rw [hout [12] (by decide)]; simp [a3, b3]

/-! ### 1.2 Universal Quadratic-Product Rigidity (`quad_prod_rigidity`) & 4×4 Pfaffian Lemma -/

private theorem z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem z2_add_self_b256 (a : ZMod 2) : a + a = 0 := by
  rcases z2_cases a with rfl | rfl <;> decide

private theorem z2_mul_self_b256 (a : ZMod 2) : a * a = a := by
  rcases z2_cases a with rfl | rfl <;> decide

private theorem z2_boolToZ2_decide (a : ZMod 2) : boolToZ2 (decide (a = 1)) = a := by
  rcases z2_cases a with rfl | rfl <;> decide

private theorem f2fun_mul_self {d : ℕ} (f : F2Fun d) : f * f = f := by
  funext x; exact z2_mul_self_b256 (f x)

private theorem f2fun_add_self {d : ℕ} (f : F2Fun d) : f + f = 0 := by
  funext x; exact z2_add_self_b256 (f x)

/-- Convert an arbitrary `f : F2Fun d` back into a `Bool`-valued function. -/
def f2ToBool {d : ℕ} (f : F2Fun d) : (Fin d → Bool) → Bool :=
  fun x => decide (f x = 1)

theorem boolFunToZ2_f2ToBool {d : ℕ} (f : F2Fun d) : boolFunToZ2 (f2ToBool f) = f := by
  funext x
  exact z2_boolToZ2_decide (f x)

private def coordFn {d : ℕ} (i : Fin d) : F2Fun d :=
  fun x => boolToZ2 (x i)

private theorem coordFn_mem_affine {d : ℕ} (i : Fin d) : coordFn i ∈ affineSubspace d :=
  coord_mem_affineSubspace d i

private theorem polySubspace_zero_iff {d : ℕ} (f : F2Fun d) :
    f ∈ polySubspace d 0 ↔ ∃ c : ZMod 2, f = fun _ => c := by
  constructor
  · intro hf
    have hle : polySubspace d 0 ≤ Submodule.span (ZMod 2) {(1 : F2Fun d)} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨S, hS, rfl⟩
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      subst hS0
      have h1 : monomialEvalZ2 (∅ : Finset (Fin d)) = (1 : F2Fun d) := by
        funext x; simp [monomialEvalZ2]
      rw [h1]
      exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp (hle hf) with ⟨c, rfl⟩
    exact ⟨c, by funext x; simp⟩
  · rintro ⟨c, rfl⟩
    have h1 : (fun _ : Fin d → Bool => c) = c • monomialEvalZ2 (∅ : Finset (Fin d)) := by
      funext x; simp [monomialEvalZ2]
    rw [h1]
    exact Submodule.smul_mem _ c (monomialEvalZ2_mem_polySubspace (by simp))

private theorem polySubspace_one_eq_affineSubspace (d : ℕ) :
    polySubspace d 1 = affineSubspace d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, rfl⟩
    have hcases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS0
      have heq : monomialEvalZ2 (∅ : Finset (Fin d)) = (1 : F2Fun d) := by
        funext x; simp [monomialEvalZ2]
      rw [heq]; exact one_mem_affineSubspace d
    · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
      have heq : monomialEvalZ2 ({i} : Finset (Fin d)) = fun x => boolToZ2 (x i) := by
        funext x; simp [monomialEvalZ2]
      rw [heq]; exact coord_mem_affineSubspace d i
  · exact affineSubspace_le_polySubspace (by decide)

private theorem polySubspace_mono {d a b : ℕ} (hab : a ≤ b) :
    polySubspace d a ≤ polySubspace d b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, rfl⟩
  exact monomialEvalZ2_mem_polySubspace (hS.trans hab)

private theorem monomialEvalZ2_mul {d : ℕ} (A B : Finset (Fin d)) :
    monomialEvalZ2 A * monomialEvalZ2 B = monomialEvalZ2 (A ∪ B) := by
  funext x
  change monomialEvalZ2 A x * monomialEvalZ2 B x = monomialEvalZ2 (A ∪ B) x
  rw [monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite]
  by_cases hA : A ⊆ boolSupp x <;> by_cases hB : B ⊆ boolSupp x
  · simp [hA, hB, Finset.union_subset hA hB]
  · have hnot : ¬ (A ∪ B ⊆ boolSupp x) := fun h => hB (Finset.subset_union_right.trans h)
    simp [hA, hB, hnot]
  · have hnot : ¬ (A ∪ B ⊆ boolSupp x) := fun h => hA (Finset.subset_union_left.trans h)
    simp [hA, hB, hnot]
  · have hnot : ¬ (A ∪ B ⊆ boolSupp x) := fun h => hA (Finset.subset_union_left.trans h)
    simp [hA, hB, hnot]

private theorem polySubspace_mul_mem {d a b : ℕ} {f g : F2Fun d}
    (hf : f ∈ polySubspace d a) (hg : g ∈ polySubspace d b) :
    f * g ∈ polySubspace d (a + b) := by
  refine Submodule.span_induction (p := fun u _ => u * g ∈ polySubspace d (a + b))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨A, hA, rfl⟩
    refine Submodule.span_induction (p := fun v _ => monomialEvalZ2 A * v ∈ polySubspace d (a + b))
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨B, hB, rfl⟩
      rw [monomialEvalZ2_mul]
      exact monomialEvalZ2_mem_polySubspace ((Finset.card_union_le A B).trans (Nat.add_le_add hA hB))
    · simp
    · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  · simp
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

private theorem polySubspace_mul_mem_eq {d a b c : ℕ} {f g : F2Fun d}
    (hf : f ∈ polySubspace d a) (hg : g ∈ polySubspace d b) (hc : a + b = c) :
    f * g ∈ polySubspace d c := by
  subst hc; exact polySubspace_mul_mem hf hg

private theorem mem_polySubspace_iff_f2Degree_le {d k : ℕ} (f : F2Fun d) :
    f ∈ polySubspace d k ↔ f2Degree (f2ToBool f) ≤ k := by
  constructor
  · intro hf
    rw [f2Degree_le_iff]
    intro S hne
    by_contra hgt
    have hlt : k < S.card := by omega
    have hker : polySubspace d k ≤ LinearMap.ker (anfCoeffAt S) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨A, hA, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ∑ x ∈ f2Cube S, monomialEvalZ2 A x = 0
      rw [f2MonomialCoeff_monomial]
      have hne' : A ≠ S := fun h => by rw [h] at hA; omega
      simp [hne']
    have hz : anfCoeffAt S f = 0 := LinearMap.mem_ker.mp (hker hf)
    rw [← boolFunToZ2_f2ToBool f, anfCoeffAt_boolFunToZ2] at hz
    exact hne hz
  · intro hdeg
    rw [← boolFunToZ2_f2ToBool f]
    exact boolFunToZ2_mem_polySubspace_of_f2Degree_le hdeg

private theorem comp_mem_polySubspace_of_affine {n m k : ℕ}
    (φ : (Fin m → Bool) → (Fin n → Bool))
    (hφ : ∀ i : Fin n, (fun x : Fin m → Bool => boolToZ2 (φ x i)) ∈ affineSubspace m)
    {f : F2Fun n} (hf : f ∈ polySubspace n k) :
    (fun x : Fin m → Bool => f (φ x)) ∈ polySubspace m k := by
  refine Submodule.span_induction
    (p := fun u _ => (fun x : Fin m → Bool => u (φ x)) ∈ polySubspace m k)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    have hprod : ∀ (T : Finset (Fin n)),
        (fun x : Fin m → Bool => monomialEvalZ2 T (φ x)) ∈ polySubspace m T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          have h1 : (fun x : Fin m → Bool => monomialEvalZ2 (∅ : Finset (Fin n)) (φ x)) =
              monomialEvalZ2 (∅ : Finset (Fin m)) := by funext x; simp [monomialEvalZ2]
          rw [h1]; exact monomialEvalZ2_mem_polySubspace le_rfl
      | @insert a s ha ih =>
          have hstep : (fun x : Fin m → Bool => monomialEvalZ2 (insert a s) (φ x)) =
              (fun x => boolToZ2 (φ x a)) * (fun x => monomialEvalZ2 s (φ x)) := by
            funext x; simp [monomialEvalZ2, Finset.prod_insert ha]
          rw [hstep, Finset.card_insert_of_notMem ha, add_comm]
          have ha1 : (fun x => boolToZ2 (φ x a)) ∈ polySubspace m 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact hφ a
          exact polySubspace_mul_mem ha1 ih
    exact polySubspace_mono hS (hprod S)
  · exact Submodule.zero_mem _
  · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; exact Submodule.smul_mem _ r hu

private theorem comp_mem_affineSubspace_of_affine {n m : ℕ}
    (φ : (Fin m → Bool) → (Fin n → Bool))
    (hφ : ∀ i : Fin n, (fun x : Fin m → Bool => boolToZ2 (φ x i)) ∈ affineSubspace m)
    {f : F2Fun n} (hf : f ∈ affineSubspace n) :
    (fun x : Fin m → Bool => f (φ x)) ∈ affineSubspace m := by
  rw [← polySubspace_one_eq_affineSubspace] at hf ⊢
  exact comp_mem_polySubspace_of_affine φ hφ hf

private def Indep {d : ℕ} (i : Fin d) (f : F2Fun d) : Prop :=
  ∀ x : Fin d → Bool, f (Function.update x i true) = f (Function.update x i false)

private def split0 {d : ℕ} (i : Fin d) (f : F2Fun d) : F2Fun d :=
  fun x => f (Function.update x i false)

private def split1 {d : ℕ} (i : Fin d) (f : F2Fun d) : F2Fun d :=
  fun x => f (Function.update x i true) + f (Function.update x i false)

private theorem indep_split0 {d : ℕ} (i : Fin d) (f : F2Fun d) : Indep i (split0 i f) := by
  intro x; simp [split0]

private theorem indep_split1 {d : ℕ} (i : Fin d) (f : F2Fun d) : Indep i (split1 i f) := by
  intro x; simp [split1]

private theorem indep_eq_of_update {d : ℕ} {i : Fin d} {f : F2Fun d} (hi : Indep i f)
    (x : Fin d → Bool) (b : Bool) : f (Function.update x i b) = f x := by
  cases hxi : x i
  · have hfx : Function.update x i false = x := by
      funext k; by_cases hki : k = i <;> simp [Function.update, hki, hxi]
    cases b
    · rw [hfx]
    · rw [hi x, hfx]
  · have htx : Function.update x i true = x := by
      funext k; by_cases hki : k = i <;> simp [Function.update, hki, hxi]
    cases b
    · rw [← hi x, htx]
    · rw [htx]

private theorem split1_eq_zero_iff_indep {d : ℕ} (i : Fin d) (f : F2Fun d) :
    split1 i f = 0 ↔ Indep i f := by
  constructor
  · intro h x
    have hx := congrFun h x
    dsimp [split1] at hx
    have hadd := congrArg (· + f (Function.update x i false)) hx
    simpa [add_assoc, z2_add_self_b256] using hadd
  · intro h
    funext x
    simp [split1, h x, z2_add_self_b256]

private theorem eq_coord_mul_split1_add_split0 {d : ℕ} (i : Fin d) (f : F2Fun d) :
    f = coordFn i * split1 i f + split0 i f := by
  funext x
  change f x = boolToZ2 (x i) * (f (Function.update x i true) + f (Function.update x i false)) +
    f (Function.update x i false)
  cases hxi : x i
  · have hfx : Function.update x i false = x := by
      funext k; by_cases hki : k = i <;> simp [Function.update, hki, hxi]
    simp [boolToZ2, hfx]
  · have htx : Function.update x i true = x := by
      funext k; by_cases hki : k = i <;> simp [Function.update, hki, hxi]
    simp [boolToZ2, htx, add_assoc, z2_add_self_b256]

private theorem split_unique {d : ℕ} (i : Fin d) (g h : F2Fun d)
    (hg : Indep i g) (hh : Indep i h) :
    split1 i (coordFn i * g + h) = g ∧ split0 i (coordFn i * g + h) = h := by
  constructor
  · funext x
    simp only [split1, Pi.add_apply, Pi.mul_apply, coordFn, Function.update_self]
    rw [indep_eq_of_update hg x true, indep_eq_of_update hh x true, indep_eq_of_update hh x false]
    simp [boolToZ2, add_assoc, z2_add_self_b256]
  · funext x
    simp only [split0, Pi.add_apply, Pi.mul_apply, coordFn, Function.update_self]
    rw [indep_eq_of_update hh x false]
    simp [boolToZ2]

private theorem split0_mem_polySubspace {d k : ℕ} (i : Fin d) {f : F2Fun d}
    (hf : f ∈ polySubspace d k) : split0 i f ∈ polySubspace d k := by
  refine comp_mem_polySubspace_of_affine (fun x => Function.update x i false) (fun j => ?_) hf
  by_cases hji : j = i
  · subst hji
    have hz : (fun x : Fin d → Bool => boolToZ2 (Function.update x j false j)) = 0 := by
      funext x; simp [boolToZ2]
    rw [hz]; exact Submodule.zero_mem (affineSubspace d)
  · simpa [Function.update, hji] using coord_mem_affineSubspace d j

private theorem split1_monomialEvalZ2 {d : ℕ} (i : Fin d) (S : Finset (Fin d)) :
    split1 i (monomialEvalZ2 S) =
      if i ∈ S then monomialEvalZ2 (S.erase i) else 0 := by
  funext x
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, split1, monomialEvalZ2]
    have hprod : ∀ b : Bool,
        (∏ j ∈ S, boolToZ2 (Function.update x i b j)) =
        boolToZ2 b * ∏ j ∈ S.erase i, boolToZ2 (x j) := fun b => by
      rw [← Finset.mul_prod_erase S _ hi, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update, hne]
    rw [hprod true, hprod false]
    simp [boolToZ2]
  · simp only [hi, ↓reduceIte, split1, monomialEvalZ2]
    have heq : (∏ j ∈ S, boolToZ2 (Function.update x i true j)) =
        ∏ j ∈ S, boolToZ2 (Function.update x i false j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [Function.update, hne]
    rw [heq, z2_add_self_b256]; rfl

private theorem split1_add {d : ℕ} (i : Fin d) (f g : F2Fun d) :
    split1 i (f + g) = split1 i f + split1 i g := by
  funext x; simp [split1]; ring

private theorem split1_smul {d : ℕ} (i : Fin d) (c : ZMod 2) (f : F2Fun d) :
    split1 i (c • f) = c • split1 i f := by
  funext x; simp [split1, mul_add]

private theorem split1_mem_polySubspace_succ {d k : ℕ} (i : Fin d) {f : F2Fun d}
    (hf : f ∈ polySubspace d (k + 1)) : split1 i f ∈ polySubspace d k := by
  refine Submodule.span_induction (p := fun u _ => split1 i u ∈ polySubspace d k)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    rw [split1_monomialEvalZ2]
    split_ifs with hi
    · exact monomialEvalZ2_mem_polySubspace (by rw [Finset.card_erase_of_mem hi]; omega)
    · exact Submodule.zero_mem _
  · have hz : split1 i (0 : F2Fun d) = 0 := by funext x; simp [split1]
    rw [hz]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [split1_add]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [split1_smul]; exact Submodule.smul_mem _ r hu

private theorem split1_eq_zero_of_polySubspace_zero {d : ℕ} (i : Fin d) {f : F2Fun d}
    (hf : f ∈ polySubspace d 0) : split1 i f = 0 := by
  rcases (polySubspace_zero_iff f).mp hf with ⟨c, rfl⟩
  funext x; simp [split1, z2_add_self_b256]

private theorem split1_indep_other {d : ℕ} {i j : Fin d} {f : F2Fun d} (hij : i ≠ j)
    (hj : Indep j f) : Indep j (split1 i f) := by
  intro x
  simp only [split1]
  rw [Function.update_comm hij.symm, Function.update_comm hij.symm, hj, hj,
    Function.update_comm hij, Function.update_comm hij]

private theorem split0_indep_other {d : ℕ} {i j : Fin d} {f : F2Fun d} (hij : i ≠ j)
    (hj : Indep j f) : Indep j (split0 i f) := by
  intro x
  simp only [split0]
  rw [Function.update_comm hij.symm, hj, Function.update_comm hij]

private theorem indep_add {d : ℕ} {i : Fin d} {f g : F2Fun d} (hf : Indep i f) (hg : Indep i g) :
    Indep i (f + g) := fun x => by simp [hf x, hg x]

private theorem indep_mul {d : ℕ} {i : Fin d} {f g : F2Fun d} (hf : Indep i f) (hg : Indep i g) :
    Indep i (f * g) := fun x => by simp [hf x, hg x]

private theorem indep_smul {d : ℕ} {i : Fin d} (c : ZMod 2) {f : F2Fun d} (hf : Indep i f) :
    Indep i (c • f) := fun x => by simp [hf x]

private theorem indep_const {d : ℕ} (i : Fin d) (c : ZMod 2) :
    Indep i (fun _ : Fin d → Bool => c) := fun _ => rfl

/-- Straighten any nonconstant affine `L ∈ affineSubspace d` independent of coordinates `< m`
into `coordFn m` via an affine bijection pair `(φ, ψ)` fixing all coordinates `< m`. -/
private theorem straighten_affine_from {d : ℕ} (m : Fin d) (L : F2Fun d)
    (hL : L ∈ affineSubspace d) (hLnc : L ∉ polySubspace d 0)
    (hL_ind : ∀ k : Fin d, k < m → Indep k L) :
    ∃ φ ψ : (Fin d → Bool) → (Fin d → Bool),
      (∀ x, φ (ψ x) = x) ∧
      (∀ x, ψ (φ x) = x) ∧
      (∀ i, (fun x => boolToZ2 (φ x i)) ∈ affineSubspace d) ∧
      (∀ i, (fun x => boolToZ2 (ψ x i)) ∈ affineSubspace d) ∧
      (∀ x (k : Fin d), k < m → φ x k = x k) ∧
      (fun x => L (φ x)) = coordFn m := by
  have hex : ∃ p : Fin d, split1 p L = 1 := by
    by_contra hall
    push Not at hall
    have hind : ∀ p : Fin d, Indep p L := fun p => by
      have hp0 : split1 p L ∈ polySubspace d 0 :=
        split1_mem_polySubspace_succ p (by rwa [polySubspace_one_eq_affineSubspace])
      rcases (polySubspace_zero_iff _).mp hp0 with ⟨c, hc⟩
      rcases z2_cases c with rfl | rfl
      · exact (split1_eq_zero_iff_indep p L).mp (by funext x; exact congrFun hc x)
      · exact False.elim (hall p (by funext x; exact congrFun hc x))
    have hconst : L = fun _ => L (fun _ => false) := by
      funext x
      have hupd : ∀ n : ℕ, ∀ (y : Fin d → Bool),
          (∀ i : Fin d, n ≤ i.val → y i = false) → L y = L (fun _ => false) := by
        intro n
        induction n with
        | zero =>
            intro y hy
            have : y = fun _ => false := funext fun i => hy i (Nat.zero_le _)
            rw [this]
        | succ n ih =>
            intro y hy
            by_cases hn : n < d
            · let idx : Fin d := ⟨n, hn⟩
              have h1 := indep_eq_of_update (hind idx) y false
              rw [← h1]
              apply ih (Function.update y idx false)
              intro i hi
              by_cases hin : i.val = n
              · have heq : i = idx := Fin.ext hin
                subst heq; simp
              · have hne : i ≠ idx := fun h => hin (congrArg Fin.val h)
                rw [Function.update_of_ne hne]
                exact hy i (by omega)
            · exact ih y fun i hi => hy i (by omega)
      exact hupd d x fun i hi => absurd i.isLt (not_lt_of_ge hi)
    exact hLnc ((polySubspace_zero_iff L).mpr ⟨L (fun _ => false), hconst⟩)
  rcases hex with ⟨p, hp⟩
  have hpm : ¬ (p < m) := fun hlt => by
    have hz := (split1_eq_zero_iff_indep p L).mpr (hL_ind p hlt)
    rw [hz] at hp
    exact zero_ne_one (congrFun hp (fun _ => false))
  let sw : Equiv.Perm (Fin d) := Equiv.swap m p
  let L₁ : F2Fun d := fun x => L (fun i => x (sw i))
  have hL₁_aff : L₁ ∈ affineSubspace d :=
    comp_mem_affineSubspace_of_affine (fun x i => x (sw i))
      (fun i => coord_mem_affineSubspace d (sw i)) hL
  have hL₁_m : split1 m L₁ = 1 := by
    funext x
    change L (fun i => Function.update x m true (sw i)) +
      L (fun i => Function.update x m false (sw i)) = 1
    have hu : ∀ b : Bool, (fun i => Function.update x m b (sw i)) =
        Function.update (fun i => x (sw i)) p b := fun b => by
      funext i
      by_cases hip : i = p
      · subst hip; simp [sw]
      · have hne : sw i ≠ m := fun h => hip (by
          have := congrArg sw h; simp [sw] at this; exact this)
        simp [Function.update, hip, hne]
    rw [hu true, hu false]
    exact congrFun hp (fun i => x (sw i))
  let R : F2Fun d := split0 m L₁
  have hR_aff : R ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace] at hL₁_aff ⊢
    exact split0_mem_polySubspace m hL₁_aff
  have hR_ind_m : Indep m R := indep_split0 m L₁
  have hL₁_eq : L₁ = coordFn m + R := by
    have h := eq_coord_mul_split1_add_split0 m L₁
    rw [hL₁_m, mul_one] at h
    exact h
  let τ : (Fin d → Bool) → (Fin d → Bool) :=
    fun x => Function.update x m (xor (x m) (f2ToBool R x))
  have hR_τ : ∀ x, R (τ x) = R x := fun x => indep_eq_of_update hR_ind_m x _
  have hτ_inv : ∀ x, τ (τ x) = x := fun x => by
    funext i
    by_cases him : i = m
    · subst him
      have h1 : τ (τ x) i = xor (τ x i) (f2ToBool R (τ x)) := by simp [τ]
      rw [h1, show f2ToBool R (τ x) = f2ToBool R x from by simp [f2ToBool, hR_τ x]]
      simp only [τ, Function.update_self]
      cases x i <;> cases f2ToBool R x <;> rfl
    · simp [τ, him]
  have hτ_aff : ∀ i, (fun x => boolToZ2 (τ x i)) ∈ affineSubspace d := fun i => by
    by_cases him : i = m
    · subst him
      have heq : (fun x => boolToZ2 (τ x i)) = coordFn i + R := by
        funext x
        simp only [τ, Function.update_self, boolToZ2_xor_sc]
        change boolToZ2 (x i) + boolFunToZ2 (f2ToBool R) x = _
        rw [boolFunToZ2_f2ToBool]; rfl
      rw [heq]
      exact Submodule.add_mem _ (coord_mem_affineSubspace d i) hR_aff
    · have heq : (fun x => boolToZ2 (τ x i)) = coordFn i := by
        funext x; simp [τ, him]; rfl
      rw [heq]
      exact coord_mem_affineSubspace d i
  have hL₁_τ : ∀ x, L₁ (τ x) = coordFn m x := fun x => by
    rw [hL₁_eq]
    change boolToZ2 (τ x m) + R (τ x) = boolToZ2 (x m)
    rw [hR_τ]
    simp only [τ, Function.update_self, boolToZ2_xor_sc]
    have hR1 : boolToZ2 (f2ToBool R x) = R x := congrFun (boolFunToZ2_f2ToBool R) x
    rw [hR1, add_assoc, z2_add_self_b256, add_zero]
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x i => τ x (sw i)
  let ψ : (Fin d → Bool) → (Fin d → Bool) := fun x => τ (fun i => x (sw i))
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    funext i
    change τ (τ (fun j => x (sw j))) (sw i) = x i
    rw [hτ_inv]
    simp [sw]
  · intro x
    change τ (fun i => τ x (sw (sw i))) = x
    have hsw : (fun i => τ x (sw (sw i))) = τ x := by funext i; simp [sw]
    rw [hsw, hτ_inv]
  · intro i; exact hτ_aff (sw i)
  · intro i
    exact comp_mem_affineSubspace_of_affine (fun x j => x (sw j))
      (fun j => coord_mem_affineSubspace d (sw j)) (hτ_aff i)
  · intro x k hk
    have hkm : k ≠ m := ne_of_lt hk
    have hkp : k ≠ p := fun h => hpm (h ▸ hk)
    have hswk : sw k = k := Equiv.swap_apply_of_ne_of_ne hkm hkp
    simp [φ, hswk, τ, hkm]
  · funext x; exact hL₁_τ x

private theorem affine_mul_mem_affine {d : ℕ} (G M : F2Fun d)
    (hG : G ∈ affineSubspace d) (hGnc : G ∉ polySubspace d 0)
    (hM : M ∈ affineSubspace d) (hGM : G * M ∈ affineSubspace d) :
    ∃ c : ZMod 2, G * M = c • G := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact False.elim (hGnc ((polySubspace_zero_iff G).mpr ⟨G Fin.elim0, funext fun x => by
      congr 1; funext i; exact Fin.elim0 i⟩))
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨φ, ψ, hφψ, _, hφ_aff, _, _, hGφ⟩ :=
    straighten_affine_from i0 G hG hGnc (fun k hk => absurd hk (Nat.not_lt_zero k.val))
  let M' : F2Fun d := fun x => M (φ x)
  have hM' : M' ∈ affineSubspace d := comp_mem_affineSubspace_of_affine φ hφ_aff hM
  have hGM' : coordFn i0 * M' ∈ affineSubspace d := by
    have heq : coordFn i0 * M' = fun x => (G * M) (φ x) := by
      funext x
      have hg := congrFun hGφ x
      change coordFn i0 x * M (φ x) = G (φ x) * M (φ x)
      rw [hg]
    rw [heq]
    exact comp_mem_affineSubspace_of_affine φ hφ_aff hGM
  have hM'_split : M' = coordFn i0 * split1 i0 M' + split0 i0 M' :=
    eq_coord_mul_split1_add_split0 i0 M'
  have hprod : coordFn i0 * M' = coordFn i0 * (split1 i0 M' + split0 i0 M') + 0 := by
    calc coordFn i0 * M'
        = coordFn i0 * (coordFn i0 * split1 i0 M' + split0 i0 M') := by rw [← hM'_split]
      _ = (coordFn i0 * coordFn i0) * split1 i0 M' + coordFn i0 * split0 i0 M' := by ring
      _ = coordFn i0 * (split1 i0 M' + split0 i0 M') + 0 := by rw [f2fun_mul_self]; ring
  have hind : Indep i0 (split1 i0 M' + split0 i0 M') :=
    indep_add (indep_split1 i0 M') (indep_split0 i0 M')
  have hs1 : split1 i0 (coordFn i0 * M') = split1 i0 M' + split0 i0 M' := by
    rw [hprod]
    exact (split_unique i0 (split1 i0 M' + split0 i0 M') 0 hind (indep_const i0 0)).1
  have hconst : split1 i0 M' + split0 i0 M' ∈ polySubspace d 0 := by
    rw [← hs1]
    exact split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
  rcases (polySubspace_zero_iff _).mp hconst with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  funext x
  have h1 : coordFn i0 (ψ x) * M' (ψ x) = c * coordFn i0 (ψ x) := by
    have hpx := congrFun hprod (ψ x)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, add_zero] at hpx
    have hcx : split1 i0 M' (ψ x) + split0 i0 M' (ψ x) = c := congrFun hc (ψ x)
    rw [hpx, hcx, mul_comm]
  have hGψ : coordFn i0 (ψ x) = G x := by
    have := congrFun hGφ (ψ x)
    rw [hφψ x] at this
    exact this.symm
  have hMψ : M' (ψ x) = M x := by simp [M', hφψ x]
  change G x * M x = c * G x
  rw [← hGψ, ← hMψ, h1]

private theorem quad_mul_affine_mem_affine {d : ℕ} (G M : F2Fun d)
    (hG : G ∈ polySubspace d 2) (hGna : G ∉ affineSubspace d)
    (hM : M ∈ affineSubspace d) (hMne : M ≠ 0) (hGM : G * M ∈ affineSubspace d) :
    ∃ (γ : ZMod 2) (A : F2Fun d),
      A ∈ affineSubspace d ∧ G = (M + 1) * A + (fun _ => γ) ∧ G * M = γ • M := by
  have hMnc : M ∉ polySubspace d 0 := by
    intro hM0
    rcases (polySubspace_zero_iff M).mp hM0 with ⟨c, rfl⟩
    rcases z2_cases c with rfl | rfl
    · exact hMne rfl
    · have h1 : G * (fun _ => (1 : ZMod 2)) = G := by funext x; simp
      rw [h1] at hGM; exact hGna hGM
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact False.elim (hMnc ((polySubspace_zero_iff M).mpr ⟨M Fin.elim0, funext fun x => by
      congr 1; funext i; exact Fin.elim0 i⟩))
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨φ, ψ, hφψ, _, hφ_aff, hψ_aff, _, hMφ⟩ :=
    straighten_affine_from i0 M hM hMnc (fun k hk => absurd hk (Nat.not_lt_zero k.val))
  let G' : F2Fun d := fun x => G (φ x)
  have hG' : G' ∈ polySubspace d 2 := comp_mem_polySubspace_of_affine φ hφ_aff hG
  have hGM' : coordFn i0 * G' ∈ affineSubspace d := by
    have heq : coordFn i0 * G' = fun x => (G * M) (φ x) := by
      funext x
      have hm := congrFun hMφ x
      change coordFn i0 x * G (φ x) = G (φ x) * M (φ x)
      rw [hm, mul_comm]
    rw [heq]
    exact comp_mem_affineSubspace_of_affine φ hφ_aff hGM
  have hG'_split : G' = coordFn i0 * split1 i0 G' + split0 i0 G' :=
    eq_coord_mul_split1_add_split0 i0 G'
  have hprod : coordFn i0 * G' = coordFn i0 * (split1 i0 G' + split0 i0 G') + 0 := by
    calc coordFn i0 * G'
        = coordFn i0 * (coordFn i0 * split1 i0 G' + split0 i0 G') := by rw [← hG'_split]
      _ = (coordFn i0 * coordFn i0) * split1 i0 G' + coordFn i0 * split0 i0 G' := by ring
      _ = coordFn i0 * (split1 i0 G' + split0 i0 G') + 0 := by rw [f2fun_mul_self]; ring
  have hind : Indep i0 (split1 i0 G' + split0 i0 G') :=
    indep_add (indep_split1 i0 G') (indep_split0 i0 G')
  have hs1 : split1 i0 (coordFn i0 * G') = split1 i0 G' + split0 i0 G' := by
    rw [hprod]
    exact (split_unique i0 (split1 i0 G' + split0 i0 G') 0 hind (indep_const i0 0)).1
  have hconst : split1 i0 G' + split0 i0 G' ∈ polySubspace d 0 := by
    rw [← hs1]
    exact split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
  rcases (polySubspace_zero_iff _).mp hconst with ⟨γ, hγ⟩
  have hG1_aff : split1 i0 G' ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    exact split1_mem_polySubspace_succ i0 hG'
  have hG0_eq : split0 i0 G' = split1 i0 G' + (fun _ => γ) := by
    funext x
    have hx := congrFun hγ x
    have hadd := congrArg (split1 i0 G' x + ·) hx
    simpa [← add_assoc, z2_add_self_b256] using hadd
  have hG'_eq : G' = (coordFn i0 + 1) * split1 i0 G' + (fun _ => γ) := by
    funext x
    have h1 := congrFun hG'_split x
    have h2 := congrFun hG0_eq x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply] at h1 h2 ⊢
    rw [h1, h2]; ring
  let A : F2Fun d := fun x => split1 i0 G' (ψ x)
  have hA_aff : A ∈ affineSubspace d := comp_mem_affineSubspace_of_affine ψ hψ_aff hG1_aff
  refine ⟨γ, A, hA_aff, ?_, ?_⟩
  · funext x
    have h1 := congrFun hG'_eq (ψ x)
    have hMψ : coordFn i0 (ψ x) = M x := by
      have := congrFun hMφ (ψ x); rw [hφψ x] at this; exact this.symm
    change G x = (M x + 1) * A x + γ
    have hGx : G x = G' (ψ x) := by simp [G', hφψ x]
    rw [hGx, h1, ← hMψ]; rfl
  · funext x
    have h1 := congrFun hG'_eq (ψ x)
    have hMψ : coordFn i0 (ψ x) = M x := by
      have := congrFun hMφ (ψ x); rw [hφψ x] at this; exact this.symm
    have hGx : G x = G' (ψ x) := by simp [G', hφψ x]
    change G x * M x = γ * M x
    rw [hGx, h1, ← hMψ]
    change ((coordFn i0 (ψ x) + 1) * split1 i0 G' (ψ x) + γ) * coordFn i0 (ψ x) =
      γ * coordFn i0 (ψ x)
    have hsq : (coordFn i0 (ψ x) + 1) * coordFn i0 (ψ x) = 0 := by
      have hmul := z2_mul_self_b256 (coordFn i0 (ψ x))
      have hadd := z2_add_self_b256 (coordFn i0 (ψ x))
      calc (coordFn i0 (ψ x) + 1) * coordFn i0 (ψ x)
          = coordFn i0 (ψ x) * coordFn i0 (ψ x) + coordFn i0 (ψ x) := by ring
        _ = 0 := by rw [hmul, hadd]
    calc ((coordFn i0 (ψ x) + 1) * split1 i0 G' (ψ x) + γ) * coordFn i0 (ψ x)
        = (coordFn i0 (ψ x) + 1) * coordFn i0 (ψ x) * split1 i0 G' (ψ x) + γ * coordFn i0 (ψ x) := by ring
      _ = γ * coordFn i0 (ψ x) := by rw [hsq, zero_mul, zero_add]

private theorem triple_affine_mem_affine_eq_zero {d : ℕ} (U V W : F2Fun d)
    (hU : U ∈ affineSubspace d) (hV : V ∈ affineSubspace d) (hW : W ∈ affineSubspace d)
    (hUV_na : U * V ∉ affineSubspace d) (hUVW : U * V * W ∈ affineSubspace d) :
    U * V * W = 0 := by
  have hUnc : U ∉ polySubspace d 0 := by
    intro h0; rcases (polySubspace_zero_iff U).mp h0 with ⟨c, rfl⟩
    have heq : (fun _ => c) * V = c • V := rfl
    rw [heq] at hUV_na; exact hUV_na (Submodule.smul_mem _ c hV)
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · exact False.elim (hUnc ((polySubspace_zero_iff U).mpr ⟨U Fin.elim0, funext fun x => by
      congr 1; funext i; exact Fin.elim0 i⟩))
  let i0 : Fin d := ⟨0, hd1⟩
  obtain ⟨φ₁, ψ₁, hφψ₁, _, hφ₁_aff, _, _, hUφ₁⟩ :=
    straighten_affine_from i0 U hU hUnc (fun k hk => absurd hk (Nat.not_lt_zero k.val))
  let V₁ : F2Fun d := fun x => V (φ₁ x)
  have hV₁_aff : V₁ ∈ affineSubspace d := comp_mem_affineSubspace_of_affine φ₁ hφ₁_aff hV
  let V' : F2Fun d := split1 i0 V₁ + split0 i0 V₁
  have hV'_aff : V' ∈ affineSubspace d := by
    have hs1 : split1 i0 V₁ ∈ polySubspace d 0 :=
      split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
    have hs0 : split0 i0 V₁ ∈ polySubspace d 1 :=
      split0_mem_polySubspace i0 (by rwa [polySubspace_one_eq_affineSubspace])
    rw [← polySubspace_one_eq_affineSubspace]
    exact Submodule.add_mem _ (polySubspace_mono (by decide) hs1) hs0
  have hV'_ind : Indep i0 V' := indep_add (indep_split1 i0 V₁) (indep_split0 i0 V₁)
  have hUV₁ : (fun x => (U * V) (φ₁ x)) = coordFn i0 * V' := by
    funext x
    change U (φ₁ x) * V₁ x = coordFn i0 x * (split1 i0 V₁ x + split0 i0 V₁ x)
    rw [congrFun hUφ₁ x, congrFun (eq_coord_mul_split1_add_split0 i0 V₁) x]
    change coordFn i0 x * (coordFn i0 x * split1 i0 V₁ x + split0 i0 V₁ x) = _
    have hsq := z2_mul_self_b256 (coordFn i0 x)
    calc coordFn i0 x * (coordFn i0 x * split1 i0 V₁ x + split0 i0 V₁ x)
        = (coordFn i0 x * coordFn i0 x) * split1 i0 V₁ x + coordFn i0 x * split0 i0 V₁ x := by ring
      _ = coordFn i0 x * (split1 i0 V₁ x + split0 i0 V₁ x) := by rw [hsq]; ring
  have hV'_nc : V' ∉ polySubspace d 0 := by
    intro h0; rcases (polySubspace_zero_iff V').mp h0 with ⟨c, hc⟩
    have hUV_aff : U * V ∈ affineSubspace d := by
      have heq : U * V = c • U := by
        funext x
        have h1 := congrFun hUV₁ (ψ₁ x)
        rw [hφψ₁ x] at h1
        simp only [Pi.mul_apply, congrFun hc (ψ₁ x)] at h1
        have hUψ : coordFn i0 (ψ₁ x) = U x := by
          have := congrFun hUφ₁ (ψ₁ x); rw [hφψ₁ x] at this; exact this.symm
        change U x * V x = c * U x
        rw [h1, hUψ, mul_comm]
      rw [heq]; exact Submodule.smul_mem _ c hU
    exact hUV_na hUV_aff
  have hd2 : 1 < d := by
    by_contra hle
    have hd1' : d = 1 := by omega
    subst hd1'
    exact hV'_nc ((polySubspace_zero_iff V').mpr ⟨V' (fun _ => false), funext fun x => by
      have hx : x = Function.update (fun _ => false) i0 (x i0) := by
        funext k; have hk : k = i0 := Fin.ext (by omega); subst hk; simp
      rw [hx, indep_eq_of_update hV'_ind]⟩)
  let i1 : Fin d := ⟨1, hd2⟩
  obtain ⟨φ₂, ψ₂, hφψ₂, _, hφ₂_aff, _, hφ₂_fix, hV'φ₂⟩ :=
    straighten_affine_from i1 V' hV'_aff hV'_nc (fun k hk => by
      have hk0 : k = i0 := Fin.ext (by
        have hlt : k.val < 1 := hk
        change k.val = 0; omega)
      subst hk0; exact hV'_ind)
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x => φ₁ (φ₂ x)
  let ψ : (Fin d → Bool) → (Fin d → Bool) := fun x => ψ₂ (ψ₁ x)
  have hφψ : ∀ x, φ (ψ x) = x := fun x => by simp [φ, ψ, hφψ₂, hφψ₁]
  have hφ_aff : ∀ i, (fun x => boolToZ2 (φ x i)) ∈ affineSubspace d := fun i =>
    comp_mem_affineSubspace_of_affine φ₂ hφ₂_aff (hφ₁_aff i)
  have hUVφ : (fun x => (U * V) (φ x)) = coordFn i0 * coordFn i1 := by
    funext x
    change (U * V) (φ₁ (φ₂ x)) = coordFn i0 x * coordFn i1 x
    rw [congrFun hUV₁ (φ₂ x)]
    change coordFn i0 (φ₂ x) * V' (φ₂ x) = coordFn i0 x * coordFn i1 x
    rw [congrFun hV'φ₂ x]
    have h0lt : i0 < i1 := by simp [i0, i1]
    simp [coordFn, hφ₂_fix x i0 h0lt]
  let W' : F2Fun d := fun x => W (φ x)
  have hP_aff : coordFn i0 * coordFn i1 * W' ∈ affineSubspace d := by
    have heq : coordFn i0 * coordFn i1 * W' = fun x => (U * V * W) (φ x) := by
      funext x
      have huv := congrFun hUVφ x
      simp only [Pi.mul_apply] at huv ⊢
      rw [huv]
    rw [heq]
    exact comp_mem_affineSubspace_of_affine φ hφ_aff hUVW
  have hP_split : split1 i1 (split1 i0 (coordFn i0 * coordFn i1 * W')) = 0 := by
    have h0 : split1 i0 (coordFn i0 * coordFn i1 * W') ∈ polySubspace d 0 :=
      split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
    exact split1_eq_zero_of_polySubspace_zero i1 h0
  have hW'_zero : ∀ x, coordFn i0 x * coordFn i1 x * W' x = 0 := by
    intro x
    by_cases h0 : x i0 = true
    · by_cases h1 : x i1 = true
      · have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; change (0 : ℕ) = 1 at this; omega
        have hderiv := congrFun hP_split x
        simp only [split1, Pi.zero_apply] at hderiv
        have hval : ∀ (b0 b1 : Bool),
            (coordFn i0 * coordFn i1 * W') (Function.update (Function.update x i1 b1) i0 b0) =
            boolToZ2 b0 * boolToZ2 b1 * W' (Function.update (Function.update x i1 b1) i0 b0) :=
          fun b0 b1 => by
            change boolToZ2 (Function.update (Function.update x i1 b1) i0 b0 i0) *
              boolToZ2 (Function.update (Function.update x i1 b1) i0 b0 i1) * _ = _
            rw [Function.update_self, Function.update_of_ne hne.symm, Function.update_self]
        rw [hval true true, hval false true, hval true false, hval false false] at hderiv
        simp [boolToZ2] at hderiv
        have hx_eq : Function.update (Function.update x i1 true) i0 true = x := by
          funext k
          by_cases hk0 : k = i0
          · subst hk0; simp [h0]
          · by_cases hk1 : k = i1
            · subst hk1; simp [hk0, h1]
            · simp [hk0, hk1]
        rw [hx_eq] at hderiv
        simpa [coordFn, h0, h1, boolToZ2] using hderiv
      · simp [coordFn, h1, boolToZ2]
    · simp [coordFn, h0, boolToZ2]
  funext x
  have h1 := hW'_zero (ψ x)
  have huv := congrFun hUVφ (ψ x)
  rw [hφψ x] at huv
  change (U * V) x * W x = 0
  rw [huv]
  simpa [W', hφψ x] using h1

/-- Put any non-affine quadratic `F ∈ polySubspace d 2 \ affineSubspace d` into canonical
Darboux split `F ∘ φ = coordFn 0 * coordFn 1 + G` where `G ∈ polySubspace d 2` is independent of
both `0` and `1` (proving `2 ≤ d` automatically). -/
private theorem straighten_quad_not_aff {d : ℕ} (F : F2Fun d)
    (hF : F ∈ polySubspace d 2) (hFna : F ∉ affineSubspace d) :
    ∃ (hd : 2 ≤ d) (φ ψ : (Fin d → Bool) → (Fin d → Bool)) (G : F2Fun d),
      (∀ x, φ (ψ x) = x) ∧
      (∀ x, ψ (φ x) = x) ∧
      (∀ i, (fun x => boolToZ2 (φ x i)) ∈ affineSubspace d) ∧
      (∀ i, (fun x => boolToZ2 (ψ x i)) ∈ affineSubspace d) ∧
      G ∈ polySubspace d 2 ∧
      Indep ⟨0, by omega⟩ G ∧
      Indep ⟨1, by omega⟩ G ∧
      (fun x => F (φ x)) = coordFn ⟨0, by omega⟩ * coordFn ⟨1, by omega⟩ + G := by
  have hdeg2 : f2Degree (f2ToBool F) ≤ 2 := (mem_polySubspace_iff_f2Degree_le F).mp hF
  have hnot1 : ¬ (f2Degree (f2ToBool F) ≤ 1) := fun h1 => by
    rw [← polySubspace_one_eq_affineSubspace] at hFna
    exact hFna ((mem_polySubspace_iff_f2Degree_le F).mpr h1)
  have hexS : ∃ S : Finset (Fin d), S.card = 2 ∧ f2MonomialCoeff (f2ToBool F) S ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnot1
    rw [f2Degree_le_iff]
    intro S hne
    have hle2 : S.card ≤ 2 := f2Degree_le_iff.mp hdeg2 S hne
    by_contra hgt1
    have h2 : S.card = 2 := by omega
    exact hne (hall S h2)
  rcases hexS with ⟨S, hScard, hSne⟩
  rcases Finset.card_eq_two.mp hScard with ⟨p, q, hpq, rfl⟩
  have hd : 2 ≤ d := by
    have h1 : ({p, q} : Finset (Fin d)).card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_univ _
    simpa [hScard] using h1
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; change (0 : ℕ) = 1 at this; omega
  -- Compute `split1 q (split1 p F) = 1` using ANF expansion of `F`.
  have hsplit_pq : split1 q (split1 p F) = 1 := by
    have hF_exp : F = ∑ A : Finset (Fin d), f2MonomialCoeff (f2ToBool F) A • monomialEvalZ2 A := by
      funext x
      have h1 := f2_anf_expansion (f2ToBool F) x
      rw [← congrFun (boolFunToZ2_f2ToBool F) x]
      simpa [boolFunToZ2, Finset.sum_apply, Pi.smul_apply] using h1
    have hsum_s1 : ∀ (i : Fin d) (T : Finset (Finset (Fin d)))
        (c : Finset (Fin d) → ZMod 2) (fn : Finset (Fin d) → F2Fun d),
        split1 i (∑ A ∈ T, c A • fn A) = ∑ A ∈ T, c A • split1 i (fn A) := fun i T c fn => by
      induction T using Finset.induction_on with
      | empty => funext x; simp [split1]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, split1_add, split1_smul, ih, Finset.sum_insert ha]
    rw [hF_exp, hsum_s1 p, hsum_s1 q]
    have hterm : ∀ A : Finset (Fin d),
        f2MonomialCoeff (f2ToBool F) A • split1 q (split1 p (monomialEvalZ2 A)) =
        if A = {p, q} then f2MonomialCoeff (f2ToBool F) {p, q} • (1 : F2Fun d) else 0 := fun A => by
      by_cases hA0 : f2MonomialCoeff (f2ToBool F) A = 0
      · by_cases hApq : A = {p, q}
        · subst hApq; simp [hA0]
        · simp [hA0, hApq]
      · have hAle : A.card ≤ 2 := f2Degree_le_iff.mp hdeg2 A hA0
        rw [split1_monomialEvalZ2]
        by_cases hpA : p ∈ A
        · simp only [hpA, ↓reduceIte, split1_monomialEvalZ2]
          by_cases hqA : q ∈ A.erase p
          · simp only [hqA, ↓reduceIte]
            have hsub : ({p, q} : Finset (Fin d)) ⊆ A := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hpA
              · exact (Finset.mem_erase.mp hqA).2
            have hAeq : A = {p, q} :=
              (Finset.eq_of_subset_of_card_le hsub (by rw [hScard]; exact hAle)).symm
            subst hAeq
            have he : (({p, q} : Finset (Fin d)).erase p).erase q = ∅ := by
              ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]; tauto
            rw [he]
            have h1 : monomialEvalZ2 (∅ : Finset (Fin d)) = (1 : F2Fun d) := by
              funext x; simp [monomialEvalZ2]
            simp [h1]
          · simp only [hqA, ↓reduceIte, smul_zero]
            have hne : A ≠ {p, q} := fun h => hqA (by rw [h]; simp [hpq.symm])
            simp [hne]
        · simp only [hpA, ↓reduceIte]
          have hs0 : split1 q (0 : F2Fun d) = 0 := by funext x; simp [split1]
          rw [hs0, smul_zero]
          have hne : A ≠ {p, q} := fun h => hpA (by rw [h]; simp)
          simp [hne]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcoeff1 : f2MonomialCoeff (f2ToBool F) {p, q} = 1 := by
      rcases z2_cases (f2MonomialCoeff (f2ToBool F) {p, q}) with h0 | h1
      · exact False.elim (hSne h0)
      · exact h1
    rw [hcoeff1, one_smul]
  -- Build a permutation `π` sending `i0 ↦ p` and `i1 ↦ q`.
  let sw1 : Equiv.Perm (Fin d) := Equiv.swap i0 p
  let q' : Fin d := sw1.symm q
  have hq'0 : q' ≠ i0 := fun h => hpq (by
    have := congrArg sw1 h; simpa [q', sw1] using this.symm)
  let sw2 : Equiv.Perm (Fin d) := Equiv.swap i1 q'
  let π : Equiv.Perm (Fin d) := sw2.trans sw1
  have hπ0 : π i0 = p := by
    have hsw2_0 : sw2 i0 = i0 := Equiv.swap_apply_of_ne_of_ne hi01 hq'0.symm
    simp [π, hsw2_0, sw1]
  have hπ1 : π i1 = q := by
    have hsw2_1 : sw2 i1 = q' := Equiv.swap_apply_left i1 q'
    simp [π, hsw2_1, q']
  let F₁ : F2Fun d := fun x => F (fun k => x (π.symm k))
  have hF₁_mem : F₁ ∈ polySubspace d 2 :=
    comp_mem_polySubspace_of_affine (fun x k => x (π.symm k))
      (fun k => coord_mem_affineSubspace d (π.symm k)) hF
  have hupd_π : ∀ (x : Fin d → Bool) (i : Fin d) (b : Bool),
      (fun k => Function.update x i b (π.symm k)) =
      Function.update (fun k => x (π.symm k)) (π i) b := fun x i b => by
    funext k
    by_cases hk : k = π i
    · subst hk; simp
    · have hne : π.symm k ≠ i := fun h => hk (by rw [← h]; simp)
      simp [Function.update, hk, hne]
  have hF₁_01 : split1 i1 (split1 i0 F₁) = 1 := by
    funext x
    simp only [split1, F₁, hupd_π, hπ0, hπ1]
    exact congrFun hsplit_pq (fun k => x (π.symm k))
  -- Decompose `F₁ = x₀ x₁ + x₀ A + x₁ B + C` with `A, B ∈ affineSubspace d`, `C ∈ polySubspace d 2`,
  -- all independent of `i0` and `i1`.
  let A : F2Fun d := split0 i1 (split1 i0 F₁)
  let B : F2Fun d := split1 i1 (split0 i0 F₁)
  let C : F2Fun d := split0 i1 (split0 i0 F₁)
  have hA_aff : A ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    exact split0_mem_polySubspace i1 (split1_mem_polySubspace_succ i0 hF₁_mem)
  have hB_aff : B ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    exact split1_mem_polySubspace_succ i1 (split0_mem_polySubspace i0 hF₁_mem)
  have hC_mem : C ∈ polySubspace d 2 :=
    split0_mem_polySubspace i1 (split0_mem_polySubspace i0 hF₁_mem)
  have hA_i0 : Indep i0 A := split0_indep_other hi01.symm (indep_split1 i0 F₁)
  have hA_i1 : Indep i1 A := indep_split0 i1 _
  have hB_i0 : Indep i0 B := split1_indep_other hi01.symm (indep_split0 i0 F₁)
  have hB_i1 : Indep i1 B := indep_split1 i1 _
  have hC_i0 : Indep i0 C := split0_indep_other hi01.symm (indep_split0 i0 F₁)
  have hC_i1 : Indep i1 C := indep_split0 i1 _
  have hF₁_eq : F₁ = coordFn i0 * coordFn i1 + coordFn i0 * A + coordFn i1 * B + C := by
    have h1 := eq_coord_mul_split1_add_split0 i0 F₁
    have h2 := eq_coord_mul_split1_add_split0 i1 (split1 i0 F₁)
    have h3 := eq_coord_mul_split1_add_split0 i1 (split0 i0 F₁)
    rw [hF₁_01, mul_one] at h2
    calc F₁ = coordFn i0 * split1 i0 F₁ + split0 i0 F₁ := h1
      _ = coordFn i0 * (coordFn i1 + A) + (coordFn i1 * B + C) := by rw [h2, h3]
      _ = coordFn i0 * coordFn i1 + coordFn i0 * A + coordFn i1 * B + C := by ring
  -- Self-inverse shear `σ`: `x₀ ↦ x₀ + B(x)`, `x₁ ↦ x₁ + A(x)`.
  let σ : (Fin d → Bool) → (Fin d → Bool) :=
    fun x => Function.update (Function.update x i0 (xor (x i0) (f2ToBool B x)))
                             i1 (xor (x i1) (f2ToBool A x))
  have hind_σ : ∀ f : F2Fun d, Indep i0 f → Indep i1 f → ∀ x, f (σ x) = f x :=
    fun f hf0 hf1 x => by
      dsimp only [σ]
      rw [indep_eq_of_update hf1, indep_eq_of_update hf0]
  have hσ_inv : ∀ x, σ (σ x) = x := fun x => by
    funext k
    have hAσ : f2ToBool A (σ x) = f2ToBool A x := by simp [f2ToBool, hind_σ A hA_i0 hA_i1 x]
    have hBσ : f2ToBool B (σ x) = f2ToBool B x := by simp [f2ToBool, hind_σ B hB_i0 hB_i1 x]
    by_cases hk1 : k = i1
    · subst hk1
      have h1 : σ (σ x) i1 = xor (σ x i1) (f2ToBool A (σ x)) := by simp [σ]
      rw [h1, hAσ]
      simp only [σ, Function.update_self]
      cases x i1 <;> cases f2ToBool A x <;> rfl
    · by_cases hk0 : k = i0
      · subst hk0
        have h1 : σ (σ x) i0 = xor (σ x i0) (f2ToBool B (σ x)) := by
          simp [σ, Function.update_of_ne hi01]
        rw [h1, hBσ]
        simp only [σ, Function.update_of_ne hi01, Function.update_self]
        cases x i0 <;> cases f2ToBool B x <;> rfl
      · simp [σ, hk1, hk0]
  have hσ_aff : ∀ k, (fun x => boolToZ2 (σ x k)) ∈ affineSubspace d := fun k => by
    by_cases hk1 : k = i1
    · subst hk1
      have heq : (fun x => boolToZ2 (σ x i1)) = coordFn i1 + A := by
        funext x
        simp only [σ, Function.update_self, boolToZ2_xor_sc]
        change boolToZ2 (x i1) + boolFunToZ2 (f2ToBool A) x = _
        rw [boolFunToZ2_f2ToBool]; rfl
      rw [heq]; exact Submodule.add_mem _ (coord_mem_affineSubspace d i1) hA_aff
    · by_cases hk0 : k = i0
      · subst hk0
        have heq : (fun x => boolToZ2 (σ x i0)) = coordFn i0 + B := by
          funext x
          simp only [σ, Function.update_of_ne hi01, Function.update_self, boolToZ2_xor_sc]
          change boolToZ2 (x i0) + boolFunToZ2 (f2ToBool B) x = _
          rw [boolFunToZ2_f2ToBool]; rfl
        rw [heq]; exact Submodule.add_mem _ (coord_mem_affineSubspace d i0) hB_aff
      · have heq : (fun x => boolToZ2 (σ x k)) = coordFn k := by
          funext x; simp [σ, hk1, hk0]; rfl
        rw [heq]; exact coord_mem_affineSubspace d k
  let G : F2Fun d := C + A * B
  have hG_mem : G ∈ polySubspace d 2 := by
    have hAB : A * B ∈ polySubspace d 2 := by
      have hA1 : A ∈ polySubspace d 1 := by rwa [polySubspace_one_eq_affineSubspace]
      have hB1 : B ∈ polySubspace d 1 := by rwa [polySubspace_one_eq_affineSubspace]
      exact polySubspace_mul_mem hA1 hB1
    exact Submodule.add_mem _ hC_mem hAB
  have hG_i0 : Indep i0 G := indep_add hC_i0 (indep_mul hA_i0 hB_i0)
  have hG_i1 : Indep i1 G := indep_add hC_i1 (indep_mul hA_i1 hB_i1)
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x k => σ x (π.symm k)
  let ψ : (Fin d → Bool) → (Fin d → Bool) := fun x => σ (fun k => x (π k))
  refine ⟨hd, φ, ψ, G, ?_, ?_, ?_, ?_, hG_mem, hG_i0, hG_i1, ?_⟩
  · intro x; funext k
    change σ (σ (fun j => x (π j))) (π.symm k) = x k
    rw [hσ_inv]; simp
  · intro x
    change σ (fun k => σ x (π.symm (π k))) = x
    have h : (fun k => σ x (π.symm (π k))) = σ x := by funext k; simp
    rw [h, hσ_inv]
  · intro k; exact hσ_aff (π.symm k)
  · intro k
    exact comp_mem_affineSubspace_of_affine (fun x j => x (π j))
      (fun j => coord_mem_affineSubspace d (π j)) (hσ_aff k)
  · funext x
    change F₁ (σ x) = coordFn i0 x * coordFn i1 x + (C x + A x * B x)
    rw [hF₁_eq]
    have hσ0 : coordFn i0 (σ x) = coordFn i0 x + B x := by
      simp only [coordFn, σ, Function.update_of_ne hi01, Function.update_self, boolToZ2_xor_sc]
      have := congrFun (boolFunToZ2_f2ToBool B) x
      exact congrArg (boolToZ2 (x i0) + ·) this
    have hσ1 : coordFn i1 (σ x) = coordFn i1 x + A x := by
      simp only [coordFn, σ, Function.update_self, boolToZ2_xor_sc]
      have := congrFun (boolFunToZ2_f2ToBool A) x
      exact congrArg (boolToZ2 (x i1) + ·) this
    change coordFn i0 (σ x) * coordFn i1 (σ x) + coordFn i0 (σ x) * A (σ x) +
      coordFn i1 (σ x) * B (σ x) + C (σ x) = _
    rw [hσ0, hσ1, hind_σ A hA_i0 hA_i1 x, hind_σ B hB_i0 hB_i1 x, hind_σ C hC_i0 hC_i1 x]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hcalc : (coordFn i0 x + B x) * (coordFn i1 x + A x) + (coordFn i0 x + B x) * A x +
        (coordFn i1 x + A x) * B x + C x =
        coordFn i0 x * coordFn i1 x + C x + A x * B x +
        (2 : ZMod 2) * (coordFn i0 x * A x + coordFn i1 x * B x + A x * B x) := by ring
    rw [hcalc, h2, zero_mul, add_zero]; ring

/-- **Universal Quadratic-Product Rigidity (`quad_prod_rigidity`):**
For EVERY dimension `d : ℕ` and ANY quadratic Boolean functions `F, H ∈ polySubspace d 2` whose
pointwise product `F * H` remains quadratic (`F * H ∈ polySubspace d 2`), EITHER:
1. `F * H = a * b` for affine `a, b ∈ affineSubspace d` (symplectic rank `≤ 2`), OR
2. `F * H = α • F + β • H + c • 1` for scalars `α, β, c : ZMod 2`! -/
theorem quad_prod_rigidity {d : ℕ} (F H : F2Fun d)
    (hF : F ∈ polySubspace d 2) (hH : H ∈ polySubspace d 2)
    (hFH : F * H ∈ polySubspace d 2) :
    (∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ F * H = a * b) ∨
    (∃ α β c : ZMod 2, F * H = α • F + β • H + c • (1 : F2Fun d)) := by
  by_cases hFaff : F ∈ affineSubspace d
  · by_cases hF0 : F ∈ polySubspace d 0
    · rcases (polySubspace_zero_iff F).mp hF0 with ⟨c, rfl⟩
      right
      refine ⟨0, c, 0, ?_⟩
      funext x; simp
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact False.elim (hF0 ((polySubspace_zero_iff F).mpr ⟨F Fin.elim0, funext fun x => by
          congr 1; funext i; exact Fin.elim0 i⟩))
      let i0 : Fin d := ⟨0, hd⟩
      obtain ⟨φ, ψ, hφψ, _, hφ_aff, hψ_aff, _, hFφ⟩ :=
        straighten_affine_from i0 F hFaff hF0 (fun k hk => absurd hk (Nat.not_lt_zero k.val))
      let H' : F2Fun d := fun x => H (φ x)
      have hFH' : coordFn i0 * H' ∈ polySubspace d 2 := by
        have heq : coordFn i0 * H' = fun x => (F * H) (φ x) := by
          funext x; change coordFn i0 x * H (φ x) = F (φ x) * H (φ x); rw [congrFun hFφ x]
        rw [heq]; exact comp_mem_polySubspace_of_affine φ hφ_aff hFH
      have hH'_split : H' = coordFn i0 * split1 i0 H' + split0 i0 H' :=
        eq_coord_mul_split1_add_split0 i0 H'
      have hprod : coordFn i0 * H' = coordFn i0 * (split1 i0 H' + split0 i0 H') + 0 := by
        calc coordFn i0 * H'
            = coordFn i0 * (coordFn i0 * split1 i0 H' + split0 i0 H') := by rw [← hH'_split]
          _ = (coordFn i0 * coordFn i0) * split1 i0 H' + coordFn i0 * split0 i0 H' := by ring
          _ = coordFn i0 * (split1 i0 H' + split0 i0 H') + 0 := by rw [f2fun_mul_self]; ring
      have hind : Indep i0 (split1 i0 H' + split0 i0 H') :=
        indep_add (indep_split1 i0 H') (indep_split0 i0 H')
      have hs1 : split1 i0 (coordFn i0 * H') = split1 i0 H' + split0 i0 H' := by
        rw [hprod]
        exact (split_unique i0 (split1 i0 H' + split0 i0 H') 0 hind (indep_const i0 0)).1
      have hB_aff : split1 i0 H' + split0 i0 H' ∈ affineSubspace d := by
        rw [← polySubspace_one_eq_affineSubspace, ← hs1]
        exact split1_mem_polySubspace_succ i0 hFH'
      left
      refine ⟨F, fun x => (split1 i0 H' + split0 i0 H') (ψ x), hFaff,
        comp_mem_affineSubspace_of_affine ψ hψ_aff hB_aff, ?_⟩
      funext x
      have h1 := congrFun hprod (ψ x)
      have hFψ : coordFn i0 (ψ x) = F x := by
        have := congrFun hFφ (ψ x); rw [hφψ x] at this; exact this.symm
      have hHψ : H' (ψ x) = H x := by simp [H', hφψ x]
      change F x * H x = F x * (split1 i0 H' + split0 i0 H') (ψ x)
      rw [← hFψ, ← hHψ]; simpa [add_zero] using h1
  · -- Non-affine `F`: straighten `F` to `F' = x₀ x₁ + G` with `G` independent of `x₀, x₁`.
    obtain ⟨hd, φ, ψ, G, hφψ, _, hφ_aff, hψ_aff, hG_mem, hG_i0, hG_i1, hFφ⟩ :=
      straighten_quad_not_aff F hF hFaff
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let F' : F2Fun d := coordFn i0 * coordFn i1 + G
    let H' : F2Fun d := fun x => H (φ x)
    have hH'_mem : H' ∈ polySubspace d 2 := comp_mem_polySubspace_of_affine φ hφ_aff hH
    have hFH'_mem : F' * H' ∈ polySubspace d 2 := by
      have heq : F' * H' = fun x => (F * H) (φ x) := by
        funext x; change F' x * H (φ x) = F (φ x) * H (φ x); rw [congrFun hFφ x]
      rw [heq]; exact comp_mem_polySubspace_of_affine φ hφ_aff hFH
    -- Split `H'` in `(i0, i1)`: `H' = κ x₀ x₁ + x₀ M₀ + x₁ M₁ + N`.
    have hκ_mem : split1 i1 (split1 i0 H') ∈ polySubspace d 0 :=
      split1_mem_polySubspace_succ i1 (split1_mem_polySubspace_succ i0 hH'_mem)
    rcases (polySubspace_zero_iff _).mp hκ_mem with ⟨κ, hκ⟩
    let M₀ : F2Fun d := split0 i1 (split1 i0 H')
    let M₁ : F2Fun d := split1 i1 (split0 i0 H')
    let N : F2Fun d := split0 i1 (split0 i0 H')
    have hM₀_aff : M₀ ∈ affineSubspace d := by
      rw [← polySubspace_one_eq_affineSubspace]
      exact split0_mem_polySubspace i1 (split1_mem_polySubspace_succ i0 hH'_mem)
    have hM₁_aff : M₁ ∈ affineSubspace d := by
      rw [← polySubspace_one_eq_affineSubspace]
      exact split1_mem_polySubspace_succ i1 (split0_mem_polySubspace i0 hH'_mem)
    have hM₀_i0 : Indep i0 M₀ := split0_indep_other hi01.symm (indep_split1 i0 H')
    have hM₀_i1 : Indep i1 M₀ := indep_split0 i1 _
    have hM₁_i0 : Indep i0 M₁ := split1_indep_other hi01.symm (indep_split0 i0 H')
    have hM₁_i1 : Indep i1 M₁ := indep_split1 i1 _
    have hN_i0 : Indep i0 N := split0_indep_other hi01.symm (indep_split0 i0 H')
    have hN_i1 : Indep i1 N := indep_split0 i1 _
    have hH'_eq : H' = κ • (coordFn i0 * coordFn i1) + coordFn i0 * M₀ + coordFn i1 * M₁ + N := by
      have h1 := eq_coord_mul_split1_add_split0 i0 H'
      have h2 := eq_coord_mul_split1_add_split0 i1 (split1 i0 H')
      have h3 := eq_coord_mul_split1_add_split0 i1 (split0 i0 H')
      rw [hκ] at h2
      funext x
      have hx1 := congrFun h1 x; have hx2 := congrFun h2 x; have hx3 := congrFun h3 x
      simp only [Pi.add_apply, Pi.mul_apply] at hx1 hx2 hx3
      change H' x = κ * (coordFn i0 x * coordFn i1 x) + coordFn i0 x * M₀ x + coordFn i1 x * M₁ x + N x
      rw [hx1, hx2, hx3]; ring
    -- Expand `F' * H'` into its `(x₀ x₁, x₀, x₁, 1)` components!
    let P11 : F2Fun d := (fun _ => κ) + M₀ + M₁ + N + κ • G
    let P10 : F2Fun d := G * M₀
    let P01 : F2Fun d := G * M₁
    let P00 : F2Fun d := G * N
    have hFH'_exp : F' * H' =
        coordFn i0 * (coordFn i1 * P11 + P10) + (coordFn i1 * P01 + P00) := by
      funext x
      rw [hH'_eq]
      change (coordFn i0 x * coordFn i1 x + G x) *
        (κ * (coordFn i0 x * coordFn i1 x) + coordFn i0 x * M₀ x + coordFn i1 x * M₁ x + N x) =
        coordFn i0 x * (coordFn i1 x * (κ + M₀ x + M₁ x + N x + κ * G x) + G x * M₀ x) +
        (coordFn i1 x * (G x * M₁ x) + G x * N x)
      have h0 : coordFn i0 x * coordFn i0 x = coordFn i0 x := z2_mul_self_b256 _
      have h1 : coordFn i1 x * coordFn i1 x = coordFn i1 x := z2_mul_self_b256 _
      calc (coordFn i0 x * coordFn i1 x + G x) *
            (κ * (coordFn i0 x * coordFn i1 x) + coordFn i0 x * M₀ x + coordFn i1 x * M₁ x + N x)
          = κ * ((coordFn i0 x * coordFn i0 x) * (coordFn i1 x * coordFn i1 x)) +
            (coordFn i0 x * coordFn i0 x) * coordFn i1 x * M₀ x +
            coordFn i0 x * (coordFn i1 x * coordFn i1 x) * M₁ x +
            coordFn i0 x * coordFn i1 x * N x +
            κ * (coordFn i0 x * coordFn i1 x) * G x +
            coordFn i0 x * (G x * M₀ x) + coordFn i1 x * (G x * M₁ x) + G x * N x := by ring
        _ = coordFn i0 x * (coordFn i1 x * (κ + M₀ x + M₁ x + N x + κ * G x) + G x * M₀ x) +
            (coordFn i1 x * (G x * M₁ x) + G x * N x) := by rw [h0, h1]; ring
    have hP11_i0 : Indep i0 P11 :=
      indep_add (indep_add (indep_add (indep_add (indep_const i0 κ) hM₀_i0) hM₁_i0) hN_i0) (indep_smul κ hG_i0)
    have hP11_i1 : Indep i1 P11 :=
      indep_add (indep_add (indep_add (indep_add (indep_const i1 κ) hM₀_i1) hM₁_i1) hN_i1) (indep_smul κ hG_i1)
    have hP10_i0 : Indep i0 P10 := indep_mul hG_i0 hM₀_i0
    have hP10_i1 : Indep i1 P10 := indep_mul hG_i1 hM₀_i1
    have hP01_i0 : Indep i0 P01 := indep_mul hG_i0 hM₁_i0
    have hP01_i1 : Indep i1 P01 := indep_mul hG_i1 hM₁_i1
    have hP00_i0 : Indep i0 P00 := indep_mul hG_i0 hN_i0
    have hP00_i1 : Indep i1 P00 := indep_mul hG_i1 hN_i1
    have hcoord1_i0 : Indep i0 (coordFn i1) := fun x => by
      simp [coordFn, Function.update_of_ne hi01.symm]
    have hsp0 := split_unique i0 (coordFn i1 * P11 + P10) (coordFn i1 * P01 + P00)
      (indep_add (indep_mul hcoord1_i0 hP11_i0) hP10_i0)
      (indep_add (indep_mul hcoord1_i0 hP01_i0) hP00_i0)
    rw [← hFH'_exp] at hsp0
    have hsp1a := split_unique i1 P11 P10 hP11_i1 hP10_i1
    rw [← hsp0.1] at hsp1a
    have hsp1b := split_unique i1 P01 P00 hP01_i1 hP00_i1
    rw [← hsp0.2] at hsp1b
    -- Extract the three degree constraints from `F' * H' ∈ polySubspace d 2`!
    have hP11_const : P11 ∈ polySubspace d 0 := by
      rw [← hsp1a.1]
      exact split1_mem_polySubspace_succ i1 (split1_mem_polySubspace_succ i0 hFH'_mem)
    rcases (polySubspace_zero_iff P11).mp hP11_const with ⟨lam, hlam⟩
    have hGM₀_aff : G * M₀ ∈ affineSubspace d := by
      change P10 ∈ affineSubspace d
      rw [← polySubspace_one_eq_affineSubspace, ← hsp1a.2]
      exact split0_mem_polySubspace i1 (split1_mem_polySubspace_succ i0 hFH'_mem)
    have hGM₁_aff : G * M₁ ∈ affineSubspace d := by
      change P01 ∈ affineSubspace d
      rw [← polySubspace_one_eq_affineSubspace, ← hsp1b.1]
      exact split1_mem_polySubspace_succ i1 (split0_mem_polySubspace i0 hFH'_mem)
    -- Master identities for `H'` and `F' * H'`!
    let δ : ZMod 2 := lam + κ
    have hN_eq : N = (fun _ => δ) + M₀ + M₁ + κ • G := by
      funext x
      have hx := congrFun hlam x
      change (κ + M₀ x + M₁ x + N x + κ * G x) = lam at hx
      have hadd := congrArg (· + (κ + M₀ x + M₁ x + κ * G x)) hx
      have h2 : (2 : ZMod 2) = 0 := by decide
      have hsim : (κ + M₀ x + M₁ x + N x + κ * G x) + (κ + M₀ x + M₁ x + κ * G x) = N x := by
        have : (κ + M₀ x + M₁ x + N x + κ * G x) + (κ + M₀ x + M₁ x + κ * G x) =
            N x + (2 : ZMod 2) * (κ + M₀ x + M₁ x + κ * G x) := by ring
        rw [this, h2, zero_mul, add_zero]
      rw [hsim] at hadd
      change N x = (lam + κ) + M₀ x + M₁ x + κ * G x
      rw [hadd]; ring
    have hH'_master : H' = κ • F' + (coordFn i0 + 1) * M₀ + (coordFn i1 + 1) * M₁ + (fun _ => δ) := by
      funext x
      rw [hH'_eq, hN_eq]
      change κ * (coordFn i0 x * coordFn i1 x) + coordFn i0 x * M₀ x + coordFn i1 x * M₁ x +
        (δ + M₀ x + M₁ x + κ * G x) =
        κ * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * M₀ x +
        (coordFn i1 x + 1) * M₁ x + δ
      ring
    have hFH'_master : F' * H' =
        lam • F' + (coordFn i0 + 1) * (G * M₀) + (coordFn i1 + 1) * (G * M₁) := by
      funext x
      rw [hH'_master]
      have hsq : F' x * F' x = F' x := z2_mul_self_b256 _
      have h0 : F' x * (coordFn i0 x + 1) = (coordFn i0 x + 1) * G x := by
        change (coordFn i0 x * coordFn i1 x + G x) * (coordFn i0 x + 1) = (coordFn i0 x + 1) * G x
        have hm := z2_mul_self_b256 (coordFn i0 x)
        have ha := z2_add_self_b256 (coordFn i0 x)
        calc (coordFn i0 x * coordFn i1 x + G x) * (coordFn i0 x + 1)
            = (coordFn i0 x * coordFn i0 x + coordFn i0 x) * coordFn i1 x + (coordFn i0 x + 1) * G x := by ring
          _ = (coordFn i0 x + 1) * G x := by rw [hm, ha, zero_mul, zero_add]
      have h1 : F' x * (coordFn i1 x + 1) = (coordFn i1 x + 1) * G x := by
        change (coordFn i0 x * coordFn i1 x + G x) * (coordFn i1 x + 1) = (coordFn i1 x + 1) * G x
        have hm := z2_mul_self_b256 (coordFn i1 x)
        have ha := z2_add_self_b256 (coordFn i1 x)
        calc (coordFn i0 x * coordFn i1 x + G x) * (coordFn i1 x + 1)
            = coordFn i0 x * (coordFn i1 x * coordFn i1 x + coordFn i1 x) + (coordFn i1 x + 1) * G x := by ring
          _ = (coordFn i1 x + 1) * G x := by rw [hm, ha, mul_zero, zero_add]
      have hlam_eq : κ + δ = lam := by
        dsimp only [δ]
        have h2 : (2 : ZMod 2) = 0 := by decide
        have : κ + (lam + κ) = lam + (2 : ZMod 2) * κ := by ring
        rw [this, h2, zero_mul, add_zero]
      change F' x * (κ * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x + δ) =
        lam * F' x + (coordFn i0 x + 1) * (G x * M₀ x) + (coordFn i1 x + 1) * (G x * M₁ x)
      calc F' x * (κ * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x + δ)
          = κ * (F' x * F' x) + δ * F' x + (F' x * (coordFn i0 x + 1)) * M₀ x +
            (F' x * (coordFn i1 x + 1)) * M₁ x := by ring
        _ = (κ + δ) * F' x + (coordFn i0 x + 1) * (G x * M₀ x) +
            (coordFn i1 x + 1) * (G x * M₁ x) := by rw [hsq, h0, h1]; ring
        _ = lam * F' x + (coordFn i0 x + 1) * (G x * M₀ x) +
            (coordFn i1 x + 1) * (G x * M₁ x) := by rw [hlam_eq]
    -- Helper to pull back either conclusion from `(F', H')` to `(F, H)`.
    have hpull_rk2 : ∀ (a' b' : F2Fun d), a' ∈ affineSubspace d → b' ∈ affineSubspace d →
        F' * H' = a' * b' →
        (∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ F * H = a * b) := by
      intro a' b' ha' hb' heq
      refine ⟨fun x => a' (ψ x), fun x => b' (ψ x),
        comp_mem_affineSubspace_of_affine ψ hψ_aff ha',
        comp_mem_affineSubspace_of_affine ψ hψ_aff hb', ?_⟩
      funext x
      have h1 := congrFun heq (ψ x)
      have hFψ : F' (ψ x) = F x := by
        have := congrFun hFφ (ψ x); rw [hφψ x] at this; exact this.symm
      have hHψ : H' (ψ x) = H x := by simp [H', hφψ x]
      change F x * H x = a' (ψ x) * b' (ψ x)
      rw [← hFψ, ← hHψ]; exact h1
    have hpull_lin : ∀ (α β c : ZMod 2), F' * H' = α • F' + β • H' + c • (1 : F2Fun d) →
        (∃ α β c : ZMod 2, F * H = α • F + β • H + c • (1 : F2Fun d)) := by
      intro α β c heq
      refine ⟨α, β, c, ?_⟩
      funext x
      have h1 := congrFun heq (ψ x)
      have hFψ : F' (ψ x) = F x := by
        have := congrFun hFφ (ψ x); rw [hφψ x] at this; exact this.symm
      have hHψ : H' (ψ x) = H x := by simp [H', hφψ x]
      change F x * H x = α * F x + β * H x + c * 1
      rw [← hFψ, ← hHψ]; exact h1
    have hdone_gamma : ∀ γ : ZMod 2, G * M₀ = γ • M₀ → G * M₁ = γ • M₁ →
        (∃ α β c : ZMod 2, F * H = α • F + β • H + c • (1 : F2Fun d)) := fun γ h0 h1 => by
      rcases z2_cases γ with rfl | rfl
      · apply hpull_lin lam 0 0
        rw [hFH'_master, h0, h1]; funext x; simp
      · apply hpull_lin δ 1 δ
        funext x
        have hfhx := congrFun hFH'_master x
        have hhx := congrFun hH'_master x
        have h0x := congrFun h0 x
        have h1x := congrFun h1 x
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hfhx hhx h0x h1x ⊢
        rw [hfhx, hhx, h0x, h1x]
        dsimp only [δ]
        have h2 : (2 : ZMod 2) = 0 := by decide
        have h1' : (lam + κ) + κ = lam := by
          have : (lam + κ) + κ = lam + (2 : ZMod 2) * κ := by ring
          rw [this, h2, zero_mul, add_zero]
        have h2' : (lam + κ) + (lam + κ) = 0 := z2_add_self_b256 _
        calc lam * F' x + (coordFn i0 x + 1) * (1 * M₀ x) + (coordFn i1 x + 1) * (1 * M₁ x)
            = ((lam + κ) + κ) * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x +
              ((lam + κ) + (lam + κ)) := by rw [h1', h2']; ring
          _ = (lam + κ) * F' x +
              1 * (κ * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x + (lam + κ)) +
              (lam + κ) * 1 := by ring
    -- Split into the three cases on `G`: constant (`deg 0`), nonconstant affine (`deg 1`), quadratic (`deg 2`)!
    by_cases hG0 : G ∈ polySubspace d 0
    · rcases (polySubspace_zero_iff G).mp hG0 with ⟨γ, hγ⟩
      right
      exact hdone_gamma γ (by rw [hγ]; rfl) (by rw [hγ]; rfl)
    · by_cases hGaff : G ∈ affineSubspace d
      · obtain ⟨c0, hc0⟩ := affine_mul_mem_affine G M₀ hGaff hG0 hM₀_aff hGM₀_aff
        obtain ⟨c1, hc1⟩ := affine_mul_mem_affine G M₁ hGaff hG0 hM₁_aff hGM₁_aff
        have h1_aff : (1 : F2Fun d) ∈ affineSubspace d := one_mem_affineSubspace d
        have hx0_aff : coordFn i0 ∈ affineSubspace d := coordFn_mem_affine i0
        have hx1_aff : coordFn i1 ∈ affineSubspace d := coordFn_mem_affine i1
        rcases z2_cases lam with rfl | rfl
        · left
          refine hpull_rk2 (c0 • (coordFn i0 + 1) + c1 • (coordFn i1 + 1)) G
            (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hx0_aff h1_aff))
                                 (Submodule.smul_mem _ _ (Submodule.add_mem _ hx1_aff h1_aff)))
            hGaff ?_
          rw [hFH'_master, hc0, hc1]; funext x; simp; ring
        · rcases z2_cases c0 with rfl | rfl <;> rcases z2_cases c1 with rfl | rfl
          · right
            apply hpull_lin 1 0 0
            rw [hFH'_master, hc0, hc1]; funext x; simp
          · left
            refine hpull_rk2 (coordFn i1) (coordFn i0 + G) hx1_aff
              (Submodule.add_mem _ hx0_aff hGaff) ?_
            rw [hFH'_master, hc0, hc1]; funext x
            change 1 * (coordFn i0 x * coordFn i1 x + G x) +
              (coordFn i0 x + 1) * (0 * G x) + (coordFn i1 x + 1) * (1 * G x) =
              coordFn i1 x * (coordFn i0 x + G x)
            have h2 : (2 : ZMod 2) = 0 := by decide
            have : 1 * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * (0 * G x) +
                (coordFn i1 x + 1) * (1 * G x) =
                coordFn i1 x * (coordFn i0 x + G x) + (2 : ZMod 2) * G x := by ring
            rw [this, h2, zero_mul, add_zero]
          · left
            refine hpull_rk2 (coordFn i0) (coordFn i1 + G) hx0_aff
              (Submodule.add_mem _ hx1_aff hGaff) ?_
            rw [hFH'_master, hc0, hc1]; funext x
            change 1 * (coordFn i0 x * coordFn i1 x + G x) +
              (coordFn i0 x + 1) * (1 * G x) + (coordFn i1 x + 1) * (0 * G x) =
              coordFn i0 x * (coordFn i1 x + G x)
            have h2 : (2 : ZMod 2) = 0 := by decide
            have : 1 * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * (1 * G x) +
                (coordFn i1 x + 1) * (0 * G x) =
                coordFn i0 x * (coordFn i1 x + G x) + (2 : ZMod 2) * G x := by ring
            rw [this, h2, zero_mul, add_zero]
          · left
            refine hpull_rk2 (coordFn i0 + G) (coordFn i1 + G)
              (Submodule.add_mem _ hx0_aff hGaff) (Submodule.add_mem _ hx1_aff hGaff) ?_
            rw [hFH'_master, hc0, hc1]; funext x
            change 1 * (coordFn i0 x * coordFn i1 x + G x) +
              (coordFn i0 x + 1) * (1 * G x) + (coordFn i1 x + 1) * (1 * G x) =
              (coordFn i0 x + G x) * (coordFn i1 x + G x)
            have h2 : (2 : ZMod 2) = 0 := by decide
            have hGsq : G x * G x = G x := z2_mul_self_b256 _
            calc 1 * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * (1 * G x) +
                (coordFn i1 x + 1) * (1 * G x)
              = coordFn i0 x * coordFn i1 x + coordFn i0 x * G x + coordFn i1 x * G x + G x +
                (2 : ZMod 2) * G x := by ring
              _ = coordFn i0 x * coordFn i1 x + coordFn i0 x * G x + coordFn i1 x * G x + G x * G x := by
                rw [h2, zero_mul, add_zero, hGsq]
              _ = (coordFn i0 x + G x) * (coordFn i1 x + G x) := by ring
      · -- Case `deg G = 2`: `G ∉ affineSubspace d`!
        right
        by_cases hM0z : M₀ = 0
        · by_cases hM1z : M₁ = 0
          · exact hdone_gamma 0 (by simp [hM0z]) (by simp [hM1z])
          · obtain ⟨γ₁, _, _, _, hGM1⟩ := quad_mul_affine_mem_affine G M₁ hG_mem hGaff hM₁_aff hM1z hGM₁_aff
            exact hdone_gamma γ₁ (by simp [hM0z]) hGM1
        · obtain ⟨γ₀, A₀, hA₀_aff, hG_fac, hGM0⟩ :=
            quad_mul_affine_mem_affine G M₀ hG_mem hGaff hM₀_aff hM0z hGM₀_aff
          by_cases hM1z : M₁ = 0
          · exact hdone_gamma γ₀ hGM0 (by simp [hM1z])
          · obtain ⟨γ₁, _, _, _, hGM1⟩ :=
              quad_mul_affine_mem_affine G M₁ hG_mem hGaff hM₁_aff hM1z hGM₁_aff
            -- Prove `γ₀ = γ₁` via `triple_affine_mem_affine_eq_zero`!
            have hUV_na : (M₀ + 1) * A₀ ∉ affineSubspace d := fun haff => by
              have hG_a : G ∈ affineSubspace d := by
                rw [hG_fac]
                exact Submodule.add_mem _ haff
                  (by rw [← polySubspace_one_eq_affineSubspace]
                      exact polySubspace_mono (by decide) ((polySubspace_zero_iff _).mpr ⟨γ₀, rfl⟩))
              exact hGaff hG_a
            have hUVW_eq : (M₀ + 1) * A₀ * M₁ = (γ₁ + γ₀) • M₁ := by
              funext x
              have h1 := congrFun hGM1 x
              rw [hG_fac] at h1
              change ((M₀ x + 1) * A₀ x + γ₀) * M₁ x = γ₁ * M₁ x at h1
              have hadd := congrArg (· + γ₀ * M₁ x) h1
              have h2 : (2 : ZMod 2) = 0 := by decide
              have hsim : ((M₀ x + 1) * A₀ x + γ₀) * M₁ x + γ₀ * M₁ x =
                  (M₀ x + 1) * A₀ x * M₁ x := by
                have : ((M₀ x + 1) * A₀ x + γ₀) * M₁ x + γ₀ * M₁ x =
                    (M₀ x + 1) * A₀ x * M₁ x + (2 : ZMod 2) * (γ₀ * M₁ x) := by ring
                rw [this, h2, zero_mul, add_zero]
              rw [hsim] at hadd
              change (M₀ x + 1) * A₀ x * M₁ x = (γ₁ + γ₀) * M₁ x
              rw [hadd]; ring
            have hUVW_aff : (M₀ + 1) * A₀ * M₁ ∈ affineSubspace d := by
              rw [hUVW_eq]; exact Submodule.smul_mem _ _ hM₁_aff
            have hUVW_zero := triple_affine_mem_affine_eq_zero (M₀ + 1) A₀ M₁
              (Submodule.add_mem _ hM₀_aff (one_mem_affineSubspace d)) hA₀_aff hM₁_aff
              hUV_na hUVW_aff
            rw [hUVW_eq] at hUVW_zero
            have hγeq : γ₀ = γ₁ := by
              by_contra hne
              have hsum1 : γ₁ + γ₀ = 1 := by
                rcases z2_cases γ₀ with rfl | rfl <;> rcases z2_cases γ₁ with rfl | rfl
                · exact False.elim (hne rfl)
                · decide
                · decide
                · exact False.elim (hne rfl)
              rw [hsum1, one_smul] at hUVW_zero
              exact hM1z hUVW_zero
            rw [← hγeq] at hGM1
            exact hdone_gamma γ₀ hGM0 hGM1

/-! #### Parallelogram Functional & Universal 4×4 Pfaffian Vanishing (`pfaff4_eq_zero_of_rank_le_two`) -/

/-- Standard basis vector `e_i` in `Fin d → Bool`. -/
def basisVec {d : ℕ} (i : Fin d) : Fin d → Bool :=
  fun k => decide (k = i)

/-- Sum of two basis vectors `e_i + e_j` (`i ≠ j`) in `Fin d → Bool`. -/
def basisVec2 {d : ℕ} (i j : Fin d) : Fin d → Bool :=
  fun k => xor (decide (k = i)) (decide (k = j))

/-- Exact `ZMod 2`-linear 2nd-order parallelogram functional on `F2Fun d`:
`f ↦ f(0) + f(e_i) + f(e_j) + f(e_i + e_j)`. -/
def parallelogramFunctional {d : ℕ} (i j : Fin d) : F2Fun d →ₗ[ZMod 2] ZMod 2 where
  toFun := fun f => f (fun _ => false) + f (basisVec i) + f (basisVec j) + f (basisVec2 i j)
  map_add' := fun f g => by simp only [Pi.add_apply]; ring
  map_smul' := fun r f => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem parallelogramFunctional_eq_zero_of_affine {d : ℕ} (i j : Fin d) {f : F2Fun d}
    (hf : f ∈ affineSubspace d) :
    parallelogramFunctional i j f = 0 := by
  refine Submodule.span_induction (p := fun u _ => parallelogramFunctional i j u = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    refine Fin.cases ?_ ?_ idx
    · change (1 : ZMod 2) + 1 + 1 + 1 = 0; decide
    · intro k
      change boolToZ2 false + boolToZ2 (decide (k = i)) + boolToZ2 (decide (k = j)) +
        boolToZ2 (xor (decide (k = i)) (decide (k = j))) = 0
      cases decide (k = i) <;> cases decide (k = j) <;> decide
  · exact map_zero _
  · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
  · intro r u _ hu; rw [map_smul, hu, smul_zero]

private theorem affine_eval_on_basis {d : ℕ} {a : F2Fun d} (ha : a ∈ affineSubspace d)
    (i j : Fin d) :
    a (basisVec2 i j) = a (fun _ => false) + a (basisVec i) + a (basisVec j) := by
  have h := parallelogramFunctional_eq_zero_of_affine i j ha
  change a (fun _ => false) + a (basisVec i) + a (basisVec j) + a (basisVec2 i j) = 0 at h
  have hadd := congrArg (· + a (basisVec2 i j)) h
  simpa [add_assoc, z2_add_self_b256] using hadd.symm

theorem parallelogramFunctional_aff_mul_aff {d : ℕ} (i j : Fin d) {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) :
    parallelogramFunctional i j (a * b) =
      (a (basisVec i) + a (fun _ => false)) * (b (basisVec j) + b (fun _ => false)) +
      (a (basisVec j) + a (fun _ => false)) * (b (basisVec i) + b (fun _ => false)) := by
  change a (fun _ => false) * b (fun _ => false) + a (basisVec i) * b (basisVec i) +
    a (basisVec j) * b (basisVec j) + a (basisVec2 i j) * b (basisVec2 i j) = _
  rw [affine_eval_on_basis ha i j, affine_eval_on_basis hb i j]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have heq : a (fun _ => false) * b (fun _ => false) + a (basisVec i) * b (basisVec i) +
      a (basisVec j) * b (basisVec j) +
      (a (fun _ => false) + a (basisVec i) + a (basisVec j)) *
        (b (fun _ => false) + b (basisVec i) + b (basisVec j)) =
      (a (basisVec i) + a (fun _ => false)) * (b (basisVec j) + b (fun _ => false)) +
      (a (basisVec j) + a (fun _ => false)) * (b (basisVec i) + b (fun _ => false)) +
      (2 : ZMod 2) * (a (basisVec i) * b (basisVec i) + a (basisVec j) * b (basisVec j)) := by ring
  rw [heq, h2, zero_mul, add_zero]

private theorem pfaff4_rank2_z2 (a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 2) :
    (a0 * b1 + a1 * b0) * (a2 * b3 + a3 * b2) +
    (a0 * b2 + a2 * b0) * (a1 * b3 + a3 * b1) +
    (a0 * b3 + a3 * b0) * (a1 * b2 + a2 * b1) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have heq : (a0 * b1 + a1 * b0) * (a2 * b3 + a3 * b2) +
      (a0 * b2 + a2 * b0) * (a1 * b3 + a3 * b1) +
      (a0 * b3 + a3 * b0) * (a1 * b2 + a2 * b1) =
      (2 : ZMod 2) * (a0 * a1 * b2 * b3 + a0 * a2 * b1 * b3 + a0 * a3 * b1 * b2 +
        a1 * a2 * b0 * b3 + a1 * a3 * b0 * b2 + a2 * a3 * b0 * b1) := by ring
  rw [heq, h2, zero_mul]

/-- **Universal 4×4 Pfaffian Vanishing on Rank-`≤ 2` Products (`pfaff4_eq_zero_of_rank_le_two`):**
For ANY `d : ℕ`, ANY `a, b ∈ affineSubspace d`, and ANY four indices `i, j, k, l : Fin d`,
the `4×4` Pfaffian of the alternating bilinear form `parallelogramFunctional · · (a * b)` vanishes! -/
theorem pfaff4_eq_zero_of_rank_le_two {d : ℕ} {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) (i j k l : Fin d) :
    parallelogramFunctional i j (a * b) * parallelogramFunctional k l (a * b) +
    parallelogramFunctional i k (a * b) * parallelogramFunctional j l (a * b) +
    parallelogramFunctional i l (a * b) * parallelogramFunctional j k (a * b) = 0 := by
  rw [parallelogramFunctional_aff_mul_aff i j ha hb,
      parallelogramFunctional_aff_mul_aff k l ha hb,
      parallelogramFunctional_aff_mul_aff i k ha hb,
      parallelogramFunctional_aff_mul_aff j l ha hb,
      parallelogramFunctional_aff_mul_aff i l ha hb,
      parallelogramFunctional_aff_mul_aff j k ha hb]
  exact pfaff4_rank2_z2 _ _ _ _ _ _ _ _

/-! ### 1.3 Morse `N₄` Ambient/Rational Subspaces & Rational-Place Closure (`n4_rational_closure`) -/

/-- Direct Boolean evaluation of the 7 outputs of `polyMulF2 4` inside `F2Fun 8`. -/
def n4Mul (r : Fin 7) : F2Fun 8 :=
  match r with
  | ⟨0, _⟩ => fun x => boolToZ2 (x 0 && x 4)
  | ⟨1, _⟩ => fun x => boolToZ2 (xor (x 0 && x 5) (x 1 && x 4))
  | ⟨2, _⟩ => fun x => boolToZ2 (xor (xor (x 0 && x 6) (x 1 && x 5)) (x 2 && x 4))
  | ⟨3, _⟩ => fun x => boolToZ2 (xor (xor (xor (x 0 && x 7) (x 1 && x 6)) (x 2 && x 5)) (x 3 && x 4))
  | ⟨4, _⟩ => fun x => boolToZ2 (xor (xor (x 1 && x 7) (x 2 && x 6)) (x 3 && x 5))
  | ⟨5, _⟩ => fun x => boolToZ2 (xor (x 2 && x 7) (x 3 && x 6))
  | ⟨6, _⟩ => fun x => boolToZ2 (x 3 && x 7)

theorem n4Mul_eq_polyMulF2 (r : Fin 7) :
    n4Mul r = boolFunToZ2 (fun x => polyMulF2 4 x r) := by
  funext x
  unfold boolFunToZ2 polyMulF2
  rw [boolToZ2_z2ToBool]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  fin_cases r <;> simp [n4Mul, boolToZ2_xor_sc, boolToZ2_and_sc, add_assoc]

/-- Sum of all 7 outputs of `polyMulF2 4` (evaluation at the rational place `t = 1`). -/
def n4TargetSum : F2Fun 8 :=
  fun x => n4Mul 0 x + n4Mul 1 x + n4Mul 2 x + n4Mul 3 x + n4Mul 4 x + n4Mul 5 x + n4Mul 6 x

/-- The 12-element basis of Morse's rational-place subspace `R₄ ⊆ F2Fun 8`. -/
def n4RationalBasis : Fin 12 → F2Fun 8 :=
  ![(1 : F2Fun 8),
    fun x => boolToZ2 (x 0), fun x => boolToZ2 (x 1), fun x => boolToZ2 (x 2), fun x => boolToZ2 (x 3),
    fun x => boolToZ2 (x 4), fun x => boolToZ2 (x 5), fun x => boolToZ2 (x 6), fun x => boolToZ2 (x 7),
    n4Mul 0, n4Mul 6, n4TargetSum]

/-- The 16-element basis of `n4AmbientSpace = affineSubspace 8 ⊔ span(Mul 4)` inside `F2Fun 8`. -/
def n4AmbientBasis : Fin 16 → F2Fun 8 :=
  ![(1 : F2Fun 8),
    fun x => boolToZ2 (x 0), fun x => boolToZ2 (x 1), fun x => boolToZ2 (x 2), fun x => boolToZ2 (x 3),
    fun x => boolToZ2 (x 4), fun x => boolToZ2 (x 5), fun x => boolToZ2 (x 6), fun x => boolToZ2 (x 7),
    n4Mul 0, n4Mul 1, n4Mul 2, n4Mul 3, n4Mul 4, n4Mul 5, n4Mul 6]

def n4RationalSpace : Submodule (ZMod 2) (F2Fun 8) :=
  Submodule.span (ZMod 2) (Set.range n4RationalBasis)

def n4AmbientSpace : Submodule (ZMod 2) (F2Fun 8) :=
  Submodule.span (ZMod 2) (Set.range n4AmbientBasis)

private theorem affineSubspace_eight_le_n4RationalSpace : affineSubspace 8 ≤ n4RationalSpace := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩
  · exact Submodule.subset_span ⟨4, rfl⟩
  · exact Submodule.subset_span ⟨5, rfl⟩
  · exact Submodule.subset_span ⟨6, rfl⟩
  · exact Submodule.subset_span ⟨7, rfl⟩
  · exact Submodule.subset_span ⟨8, rfl⟩

private theorem n4RationalSpace_le_n4AmbientSpace : n4RationalSpace ≤ n4AmbientSpace := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩
  · exact Submodule.subset_span ⟨4, rfl⟩
  · exact Submodule.subset_span ⟨5, rfl⟩
  · exact Submodule.subset_span ⟨6, rfl⟩
  · exact Submodule.subset_span ⟨7, rfl⟩
  · exact Submodule.subset_span ⟨8, rfl⟩
  · exact Submodule.subset_span ⟨9, rfl⟩
  · exact Submodule.subset_span ⟨15, rfl⟩
  · have hsum : n4TargetSum = ∑ r : Fin 7, n4Mul r := by
      funext x
      simp only [n4TargetSum, Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp [add_assoc]
    change n4TargetSum ∈ n4AmbientSpace
    rw [hsum]
    refine Submodule.sum_mem _ fun r _ => ?_
    fin_cases r
    · exact Submodule.subset_span ⟨9, rfl⟩
    · exact Submodule.subset_span ⟨10, rfl⟩
    · exact Submodule.subset_span ⟨11, rfl⟩
    · exact Submodule.subset_span ⟨12, rfl⟩
    · exact Submodule.subset_span ⟨13, rfl⟩
    · exact Submodule.subset_span ⟨14, rfl⟩
    · exact Submodule.subset_span ⟨15, rfl⟩

private theorem n4Mul_mem_polySubspace2 (r : Fin 7) : n4Mul r ∈ polySubspace 8 2 := by
  have hm : ∀ i j : Fin 8, (fun x : Fin 8 → Bool => boolToZ2 (x i && x j)) ∈ polySubspace 8 2 :=
    fun i j => by
      have heq : (fun x : Fin 8 → Bool => boolToZ2 (x i && x j)) = coordFn i * coordFn j := by
        funext x; exact boolToZ2_and_sc (x i) (x j)
      rw [heq]
      have hi : coordFn i ∈ polySubspace 8 1 := by
        rw [polySubspace_one_eq_affineSubspace]; exact coordFn_mem_affine i
      have hj : coordFn j ∈ polySubspace 8 1 := by
        rw [polySubspace_one_eq_affineSubspace]; exact coordFn_mem_affine j
      exact polySubspace_mul_mem hi hj
  have hadd : ∀ f g : F2Fun 8, f ∈ polySubspace 8 2 → g ∈ polySubspace 8 2 →
      (fun x => f x + g x) ∈ polySubspace 8 2 := fun _ _ hf hg => Submodule.add_mem _ hf hg
  fin_cases r
  · exact hm 0 4
  · simpa only [n4Mul, boolToZ2_xor_sc] using hadd _ _ (hm 0 5) (hm 1 4)
  · simpa only [n4Mul, boolToZ2_xor_sc] using hadd _ _ (hadd _ _ (hm 0 6) (hm 1 5)) (hm 2 4)
  · simpa only [n4Mul, boolToZ2_xor_sc] using hadd _ _ (hadd _ _ (hadd _ _ (hm 0 7) (hm 1 6)) (hm 2 5)) (hm 3 4)
  · simpa only [n4Mul, boolToZ2_xor_sc] using hadd _ _ (hadd _ _ (hm 1 7) (hm 2 6)) (hm 3 5)
  · simpa only [n4Mul, boolToZ2_xor_sc] using hadd _ _ (hm 2 7) (hm 3 6)
  · exact hm 3 7

private theorem n4AmbientSpace_le_polySubspace2 : n4AmbientSpace ≤ polySubspace 8 2 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · exact affineSubspace_le_polySubspace (by decide) (one_mem_affineSubspace 8)
  · exact affineSubspace_le_polySubspace (by decide) (coord_mem_affineSubspace 8 0)
  · exact affineSubspace_le_polySubspace (by decide) (coord_mem_affineSubspace 8 1)
  · exact affineSubspace_le_polySubspace (by decide) (coord_mem_affineSubspace 8 2)
  · exact affineSubspace_le_polySubspace (by decide) (coord_mem_affineSubspace 8 3)
  · exact affineSubspace_le_polySubspace (by decide) (coord_mem_affineSubspace 8 4)
  · exact affineSubspace_le_polySubspace (by decide) (coord_mem_affineSubspace 8 5)
  · exact affineSubspace_le_polySubspace (by decide) (coord_mem_affineSubspace 8 6)
  · exact affineSubspace_le_polySubspace (by decide) (coord_mem_affineSubspace 8 7)
  · exact n4Mul_mem_polySubspace2 0
  · exact n4Mul_mem_polySubspace2 1
  · exact n4Mul_mem_polySubspace2 2
  · exact n4Mul_mem_polySubspace2 3
  · exact n4Mul_mem_polySubspace2 4
  · exact n4Mul_mem_polySubspace2 5
  · exact n4Mul_mem_polySubspace2 6

/-- Exact dual coordinate functionals for `n4AmbientBasis`. -/
def n4AmbientCoord (k : Fin 16) : F2Fun 8 →ₗ[ZMod 2] ZMod 2 :=
  match k with
  | ⟨0, _⟩ => { toFun := fun f => f (fun _ => false), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | ⟨1, _⟩ => { toFun := fun f => f (basisVec 0) + f (fun _ => false), map_add' := fun _ _ => by simp only [Pi.add_apply]; ring, map_smul' := fun _ _ => by simp [mul_add] }
  | ⟨2, _⟩ => { toFun := fun f => f (basisVec 1) + f (fun _ => false), map_add' := fun _ _ => by simp only [Pi.add_apply]; ring, map_smul' := fun _ _ => by simp [mul_add] }
  | ⟨3, _⟩ => { toFun := fun f => f (basisVec 2) + f (fun _ => false), map_add' := fun _ _ => by simp only [Pi.add_apply]; ring, map_smul' := fun _ _ => by simp [mul_add] }
  | ⟨4, _⟩ => { toFun := fun f => f (basisVec 3) + f (fun _ => false), map_add' := fun _ _ => by simp only [Pi.add_apply]; ring, map_smul' := fun _ _ => by simp [mul_add] }
  | ⟨5, _⟩ => { toFun := fun f => f (basisVec 4) + f (fun _ => false), map_add' := fun _ _ => by simp only [Pi.add_apply]; ring, map_smul' := fun _ _ => by simp [mul_add] }
  | ⟨6, _⟩ => { toFun := fun f => f (basisVec 5) + f (fun _ => false), map_add' := fun _ _ => by simp only [Pi.add_apply]; ring, map_smul' := fun _ _ => by simp [mul_add] }
  | ⟨7, _⟩ => { toFun := fun f => f (basisVec 6) + f (fun _ => false), map_add' := fun _ _ => by simp only [Pi.add_apply]; ring, map_smul' := fun _ _ => by simp [mul_add] }
  | ⟨8, _⟩ => { toFun := fun f => f (basisVec 7) + f (fun _ => false), map_add' := fun _ _ => by simp only [Pi.add_apply]; ring, map_smul' := fun _ _ => by simp [mul_add] }
  | ⟨9, _⟩ => parallelogramFunctional 0 4
  | ⟨10, _⟩ => parallelogramFunctional 0 5
  | ⟨11, _⟩ => parallelogramFunctional 0 6
  | ⟨12, _⟩ => parallelogramFunctional 0 7
  | ⟨13, _⟩ => parallelogramFunctional 1 7
  | ⟨14, _⟩ => parallelogramFunctional 2 7
  | ⟨15, _⟩ => parallelogramFunctional 3 7
  | ⟨_ + 16, h⟩ => absurd h (by omega)

private theorem n4AmbientCoord_basis :
    ∀ k j : Fin 16, n4AmbientCoord k (n4AmbientBasis j) = if k = j then 1 else 0 := by
  decide +kernel

private theorem n4AmbientBasis_linearIndependent :
    LinearIndependent (ZMod 2) n4AmbientBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hk := congrArg (n4AmbientCoord k) hc
  rw [map_sum, map_zero] at hk
  simp_rw [map_smul, smul_eq_mul, n4AmbientCoord_basis] at hk
  simpa using hk

private theorem n4AmbientSpace_finrank :
    Module.finrank (ZMod 2) n4AmbientSpace = 16 := by
  unfold n4AmbientSpace
  rw [finrank_span_eq_card n4AmbientBasis_linearIndependent, Fintype.card_fin]

private theorem n4_mul_one_not_mem_rationalSpace : n4Mul 1 ∉ n4RationalSpace := by
  intro hmem
  rcases (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2)).mp hmem with ⟨c, hc⟩
  have h10 : n4AmbientCoord 10 (∑ i : Fin 12, c i • n4RationalBasis i) = c 11 := by
    rw [map_sum]
    have hval : ∀ i : Fin 12, n4AmbientCoord 10 (n4RationalBasis i) = if i = 11 then 1 else 0 := by
      decide +kernel
    simp_rw [map_smul, smul_eq_mul, hval]; simp
  have h11 : n4AmbientCoord 11 (∑ i : Fin 12, c i • n4RationalBasis i) = c 11 := by
    rw [map_sum]
    have hval : ∀ i : Fin 12, n4AmbientCoord 11 (n4RationalBasis i) = if i = 11 then 1 else 0 := by
      decide +kernel
    simp_rw [map_smul, smul_eq_mul, hval]; simp
  have hm10 : n4AmbientCoord 10 (n4Mul 1) = 1 := by decide
  have hm11 : n4AmbientCoord 11 (n4Mul 1) = 0 := by decide
  rw [hc, hm10] at h10
  rw [hc, hm11] at h11
  exact one_ne_zero (h10.trans h11.symm)

/-! #### Explicit Parameterization of `n4RationalSpace` & Fast `n4_rational_closure` -/

/-- Pure quadratic part of `n4RationalSpace` indexed by `qm ∈ 0..7`. -/
def n4QuadPart (qm : ℕ) : F2Fun 8 :=
  (if qm.testBit 0 then n4Mul 0 else 0) +
  (if qm.testBit 1 then n4Mul 6 else 0) +
  (if qm.testBit 2 then n4TargetSum else 0)

/-- Pure linear part on `Fin 8 → Bool` indexed by `l ∈ 0..255`. -/
def n4LinPart (l : ℕ) : F2Fun 8 :=
  fun x => ∑ k : Fin 8, if l.testBit k.val then boolToZ2 (x k) else 0

/-- Concrete parameterization of every element of `n4RationalSpace` by `(qm < 8, l < 256, c < 2)`. -/
def n4RatElem (qm l c : ℕ) : F2Fun 8 :=
  n4QuadPart qm + n4LinPart l + (if c % 2 == 1 then 1 else 0)

private theorem n4QuadPart_mem_rat (qm : ℕ) : n4QuadPart qm ∈ n4RationalSpace := by
  unfold n4QuadPart
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · split_ifs
    · exact Submodule.subset_span ⟨9, rfl⟩
    · exact Submodule.zero_mem _
  · split_ifs
    · exact Submodule.subset_span ⟨10, rfl⟩
    · exact Submodule.zero_mem _
  · split_ifs
    · exact Submodule.subset_span ⟨11, rfl⟩
    · exact Submodule.zero_mem _

private theorem n4LinPart_mem_aff (l : ℕ) : n4LinPart l ∈ affineSubspace 8 := by
  have h : n4LinPart l = ∑ k : Fin 8, (if l.testBit k.val then (1 : ZMod 2) else 0) • coordFn k := by
    funext x
    simp only [n4LinPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordFn]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (coordFn_mem_affine k)

private theorem mem_n4RationalSpace_iff_exists_qlc {f : F2Fun 8} :
    f ∈ n4RationalSpace ↔ ∃ qm l c : ℕ, qm < 8 ∧ l < 256 ∧ c < 2 ∧ f = n4RatElem qm l c := by
  constructor
  · intro hf
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2)).mp hf with ⟨coeff, rfl⟩
    let qm : ℕ := (if coeff 9 = 1 then 1 else 0) + (if coeff 10 = 1 then 2 else 0) +
      (if coeff 11 = 1 then 4 else 0)
    let l : ℕ := ∑ k : Fin 8, if coeff ⟨k.val + 1, by omega⟩ = 1 then 2 ^ k.val else 0
    let c : ℕ := if coeff 0 = 1 then 1 else 0
    have hqm : qm < 8 := by dsimp [qm]; split_ifs <;> omega
    have hl : l < 256 := by
      have heq : l = decodeNat (fun k : Fin 8 => decide (coeff ⟨k.val + 1, by omega⟩ = 1)) := by
        unfold decodeNat; dsimp only [l]
        refine Finset.sum_congr rfl fun k _ => by simp
      rw [heq]; exact decodeNat_lt_two_pow_sc _
    have hc : c < 2 := by dsimp [c]; split_ifs <;> omega
    refine ⟨qm, l, c, hqm, hl, hc, ?_⟩
    have hl_bit : ∀ k : Fin 8, l.testBit k.val = decide (coeff ⟨k.val + 1, by omega⟩ = 1) := by
      intro k
      have heq : l = decodeNat (fun j : Fin 8 => decide (coeff ⟨j.val + 1, by omega⟩ = 1)) := by
        unfold decodeNat; dsimp only [l]
        refine Finset.sum_congr rfl fun j _ => by simp
      have h1 := congrFun (encodeNat_decodeNat_sc (fun j : Fin 8 => decide (coeff ⟨j.val + 1, by omega⟩ = 1))) k
      simpa [encodeNat, heq] using h1
    funext x
    unfold n4RatElem n4QuadPart n4LinPart
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hfr : List.finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
    rw [Fin.sum_univ_def, hfr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [Fin.sum_univ_eight, hl_bit]
    have hq0 : qm.testBit 0 = decide (coeff 9 = 1) := by
      dsimp [qm]
      rcases z2_cases (coeff 9) with h9 | h9 <;> rcases z2_cases (coeff 10) with h10 | h10 <;>
        rcases z2_cases (coeff 11) with h11 | h11 <;> (simp only [h9, h10, h11]; decide)
    have hq1 : qm.testBit 1 = decide (coeff 10 = 1) := by
      dsimp [qm]
      rcases z2_cases (coeff 9) with h9 | h9 <;> rcases z2_cases (coeff 10) with h10 | h10 <;>
        rcases z2_cases (coeff 11) with h11 | h11 <;> (simp only [h9, h10, h11]; decide)
    have hq2 : qm.testBit 2 = decide (coeff 11 = 1) := by
      dsimp [qm]
      rcases z2_cases (coeff 9) with h9 | h9 <;> rcases z2_cases (coeff 10) with h10 | h10 <;>
        rcases z2_cases (coeff 11) with h11 | h11 <;> (simp only [h9, h10, h11]; decide)
    have hc_eq : (if c % 2 == 1 then (1 : ZMod 2) else 0) = coeff 0 := by
      dsimp [c]; rcases z2_cases (coeff 0) with h0 | h0 <;> simp [h0]
    have hmul_c : ∀ (r : ZMod 2) (v : ZMod 2), (if decide (r = 1) = true then v else 0) = r * v := by
      intro r v; rcases z2_cases r with rfl | rfl <;> simp
    have hrb : n4RationalBasis 0 = 1 ∧ n4RationalBasis 1 = (fun x => boolToZ2 (x 0)) ∧
        n4RationalBasis 2 = (fun x => boolToZ2 (x 1)) ∧ n4RationalBasis 3 = (fun x => boolToZ2 (x 2)) ∧
        n4RationalBasis 4 = (fun x => boolToZ2 (x 3)) ∧ n4RationalBasis 5 = (fun x => boolToZ2 (x 4)) ∧
        n4RationalBasis 6 = (fun x => boolToZ2 (x 5)) ∧ n4RationalBasis 7 = (fun x => boolToZ2 (x 6)) ∧
        n4RationalBasis 8 = (fun x => boolToZ2 (x 7)) ∧ n4RationalBasis 9 = n4Mul 0 ∧
        n4RationalBasis 10 = n4Mul 6 ∧ n4RationalBasis 11 = n4TargetSum :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [apply_ite (fun f : F2Fun 8 => f x), Pi.zero_apply, Pi.one_apply, hq0, hq1, hq2,
      hc_eq, hmul_c, hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2.1, hrb.2.2.2.2.1, hrb.2.2.2.2.2.1,
      hrb.2.2.2.2.2.2.1, hrb.2.2.2.2.2.2.2.1, hrb.2.2.2.2.2.2.2.2.1, hrb.2.2.2.2.2.2.2.2.2.1,
      hrb.2.2.2.2.2.2.2.2.2.2.1, hrb.2.2.2.2.2.2.2.2.2.2.2]
    change coeff 0 * 1 + (coeff 1 * boolToZ2 (x 0) + (coeff 2 * boolToZ2 (x 1) +
      (coeff 3 * boolToZ2 (x 2) + (coeff 4 * boolToZ2 (x 3) + (coeff 5 * boolToZ2 (x 4) +
      (coeff 6 * boolToZ2 (x 5) + (coeff 7 * boolToZ2 (x 6) + (coeff 8 * boolToZ2 (x 7) +
      (coeff 9 * n4Mul 0 x + (coeff 10 * n4Mul 6 x + coeff 11 * n4TargetSum x)))))))))) =
      coeff 9 * n4Mul 0 x + coeff 10 * n4Mul 6 x + coeff 11 * n4TargetSum x +
      (coeff 1 * boolToZ2 (x 0) + coeff 2 * boolToZ2 (x 1) + coeff 3 * boolToZ2 (x 2) +
       coeff 4 * boolToZ2 (x 3) + coeff 5 * boolToZ2 (x 4) + coeff 6 * boolToZ2 (x 5) +
       coeff 7 * boolToZ2 (x 6) + coeff 8 * boolToZ2 (x 7)) + coeff 0
    ring
  · rintro ⟨qm, l, c, _, _, _, rfl⟩
    unfold n4RatElem
    refine Submodule.add_mem _ (Submodule.add_mem _ (n4QuadPart_mem_rat qm)
      (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff l))) ?_
    split_ifs
    · exact affineSubspace_eight_le_n4RationalSpace (one_mem_affineSubspace 8)
    · exact Submodule.zero_mem _

/-- Fact A: fast 16-point degree-4 ANF coefficient on 4 distinct coordinates `a, b, c, e : Fin 8`. -/
def cubeSum4 (a b c e : Fin 8) (f : F2Fun 8) : ZMod 2 :=
  ∑ u : Fin 16, f (fun k =>
    (decide (k = a) && u.val.testBit 0) ||
    (decide (k = b) && u.val.testBit 1) ||
    (decide (k = c) && u.val.testBit 2) ||
    (decide (k = e) && u.val.testBit 3))

private theorem cubeSum4_eq_anfCoeffAt (a b c e : Fin 8)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (f : F2Fun 8) :
    cubeSum4 a b c e f = anfCoeffAt ({a, b, c, e} : Finset (Fin 8)) f := by
  unfold cubeSum4 anfCoeffAt
  change ∑ u : Fin 16, _ = ∑ x ∈ f2Cube ({a, b, c, e} : Finset (Fin 8)), f x
  refine Finset.sum_bij
    (fun (u : Fin 16) _ k => (decide (k = a) && u.val.testBit 0) || (decide (k = b) && u.val.testBit 1) ||
      (decide (k = c) && u.val.testBit 2) || (decide (k = e) && u.val.testBit 3)) ?_ ?_ ?_ ?_
  · intro u _
    simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    intro k ⟨hka, hkb, hkc, hke⟩
    simp [hka, hkb, hkc, hke]
  · intro u₁ _ u₂ _ heq
    have hb0 : u₁.val.testBit 0 = u₂.val.testBit 0 := by
      have := congrFun heq a; simpa [hab, hac, hae] using this
    have hb1 : u₁.val.testBit 1 = u₂.val.testBit 1 := by
      have := congrFun heq b; simpa [hab.symm, hbc, hbe] using this
    have hb2 : u₁.val.testBit 2 = u₂.val.testBit 2 := by
      have := congrFun heq c; simpa [hac.symm, hbc.symm, hce] using this
    have hb3 : u₁.val.testBit 3 = u₂.val.testBit 3 := by
      have := congrFun heq e; simpa [hae.symm, hbe.symm, hce.symm] using this
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < 4
    · interval_cases t <;> assumption
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le u₁.isLt (show 16 ≤ 2 ^ t from Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le u₂.isLt (show 16 ≤ 2 ^ t from Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)))]
  · intro x hx
    simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    let uval : ℕ := (if x a then 1 else 0) + (if x b then 2 else 0) +
      (if x c then 4 else 0) + (if x e then 8 else 0)
    have hult : uval < 16 := by dsimp [uval]; cases x a <;> cases x b <;> cases x c <;> cases x e <;> decide
    refine ⟨⟨uval, hult⟩, Finset.mem_univ _, ?_⟩
    have hb0 : uval.testBit 0 = x a := by dsimp [uval]; cases x a <;> cases x b <;> cases x c <;> cases x e <;> decide
    have hb1 : uval.testBit 1 = x b := by dsimp [uval]; cases x a <;> cases x b <;> cases x c <;> cases x e <;> decide
    have hb2 : uval.testBit 2 = x c := by dsimp [uval]; cases x a <;> cases x b <;> cases x c <;> cases x e <;> decide
    have hb3 : uval.testBit 3 = x e := by dsimp [uval]; cases x a <;> cases x b <;> cases x c <;> cases x e <;> decide
    funext k
    by_cases hka : k = a
    · subst hka; simp [hab, hac, hae, hb0]
    · by_cases hkb : k = b
      · subst hkb; simp [hab.symm, hbc, hbe, hb1]
      · by_cases hkc : k = c
        · subst hkc; simp [hac.symm, hbc.symm, hce, hb2]
        · by_cases hke : k = e
          · subst hke; simp [hae.symm, hbe.symm, hce.symm, hb3]
          · have hxk := hx k (by simp [hka, hkb, hkc, hke])
            simp [hka, hkb, hkc, hke, hxk]
  · intro _ _; rfl

private theorem cubeSum4_eq_zero_of_poly3 (a b c e : Fin 8)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    {f : F2Fun 8} (hf : f ∈ polySubspace 8 3) :
    cubeSum4 a b c e f = 0 := by
  rw [cubeSum4_eq_anfCoeffAt a b c e hab hac hae hbc hbe hce f, ← boolFunToZ2_f2ToBool f]
  have hcard : 3 < ({a, b, c, e} : Finset (Fin 8)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hae]),
        Finset.card_insert_of_notMem (by simp [hbc, hbe]),
        Finset.card_insert_of_notMem (by simp [hce]), Finset.card_singleton]
    decide
  exact anfCoeffAt_eq_zero_of_f2Degree_le hcard ((mem_polySubspace_iff_f2Degree_le f).mp hf)

private def n4EvalQuadBool (qm z : ℕ) : Bool :=
  let z0 := z.testBit 0; let z1 := z.testBit 1; let z2 := z.testBit 2; let z3 := z.testBit 3
  let z4 := z.testBit 4; let z5 := z.testBit 5; let z6 := z.testBit 6; let z7 := z.testBit 7
  let q0 := if qm.testBit 0 then z0 && z4 else false
  let q1 := if qm.testBit 1 then z3 && z7 else false
  let q2 := if qm.testBit 2 then (xor (xor z0 z1) (xor z2 z3)) && (xor (xor z4 z5) (xor z6 z7)) else false
  xor (xor q0 q1) q2

private def cubeSum4QuadProdBool (a b c e qf qg : ℕ) : Bool :=
  (List.range 16).foldl (fun acc u =>
    let z := (if u.testBit 0 then 1 <<< a else 0) |||
             (if u.testBit 1 then 1 <<< b else 0) |||
             (if u.testBit 2 then 1 <<< c else 0) |||
             (if u.testBit 3 then 1 <<< e else 0)
    xor acc (n4EvalQuadBool qf z && n4EvalQuadBool qg z)) false

private theorem n4_factA_bool :
    ((List.range 8).all fun qf =>
      (List.range 8).all fun qg =>
        qf == 0 || qg == 0 || qf == qg ||
        cubeSum4QuadProdBool 0 1 4 5 qf qg ||
        cubeSum4QuadProdBool 0 3 4 7 qf qg ||
        cubeSum4QuadProdBool 1 3 4 7 qf qg) = true := by
  decide +kernel

private theorem n4QuadPart_eq_evalBool (qm z : ℕ) :
    n4QuadPart qm (encodeNat 8 z) = boolToZ2 (n4EvalQuadBool qm z) := by
  unfold n4QuadPart n4EvalQuadBool n4TargetSum n4Mul encodeNat
  dsimp only
  simp only [Pi.add_apply, boolToZ2_xor_sc, boolToZ2_and_sc]
  have hb0 : ∀ (p : Bool) (x y : Bool), (if p = true then boolToZ2 x * boolToZ2 y else 0) =
      boolToZ2 (if p = true then x && y else false) := fun p x y => by
    cases p <;> cases x <;> cases y <;> decide
  have hsum7 : ∀ (z0 z1 z2 z3 z4 z5 z6 z7 : Bool),
      boolToZ2 (z0 && z4) + (boolToZ2 (z0 && z5) + boolToZ2 (z1 && z4)) +
      (boolToZ2 (z0 && z6) + boolToZ2 (z1 && z5) + boolToZ2 (z2 && z4)) +
      (boolToZ2 (z0 && z7) + boolToZ2 (z1 && z6) + boolToZ2 (z2 && z5) + boolToZ2 (z3 && z4)) +
      (boolToZ2 (z1 && z7) + boolToZ2 (z2 && z6) + boolToZ2 (z3 && z5)) +
      (boolToZ2 (z2 && z7) + boolToZ2 (z3 && z6)) + boolToZ2 (z3 && z7) =
      boolToZ2 ((xor (xor z0 z1) (xor z2 z3)) && (xor (xor z4 z5) (xor z6 z7))) := by
    intro z0 z1 z2 z3 z4 z5 z6 z7
    simp only [boolToZ2_and_sc, boolToZ2_xor_sc]; ring
  have hq0 : (if qm.testBit 0 = true then boolToZ2 (z.testBit 0) * boolToZ2 (z.testBit 4) else 0) =
      boolToZ2 (if qm.testBit 0 = true then z.testBit 0 && z.testBit 4 else false) :=
    hb0 _ _ _
  have hq1 : (if qm.testBit 1 = true then boolToZ2 (z.testBit 3) * boolToZ2 (z.testBit 7) else 0) =
      boolToZ2 (if qm.testBit 1 = true then z.testBit 3 && z.testBit 7 else false) :=
    hb0 _ _ _
  have hq2 : (if qm.testBit 2 = true then
      boolToZ2 (z.testBit 0) * boolToZ2 (z.testBit 4) +
      (boolToZ2 (z.testBit 0) * boolToZ2 (z.testBit 5) + boolToZ2 (z.testBit 1) * boolToZ2 (z.testBit 4)) +
      (boolToZ2 (z.testBit 0) * boolToZ2 (z.testBit 6) + boolToZ2 (z.testBit 1) * boolToZ2 (z.testBit 5) +
        boolToZ2 (z.testBit 2) * boolToZ2 (z.testBit 4)) +
      (boolToZ2 (z.testBit 0) * boolToZ2 (z.testBit 7) + boolToZ2 (z.testBit 1) * boolToZ2 (z.testBit 6) +
        boolToZ2 (z.testBit 2) * boolToZ2 (z.testBit 5) + boolToZ2 (z.testBit 3) * boolToZ2 (z.testBit 4)) +
      (boolToZ2 (z.testBit 1) * boolToZ2 (z.testBit 7) + boolToZ2 (z.testBit 2) * boolToZ2 (z.testBit 6) +
        boolToZ2 (z.testBit 3) * boolToZ2 (z.testBit 5)) +
      (boolToZ2 (z.testBit 2) * boolToZ2 (z.testBit 7) + boolToZ2 (z.testBit 3) * boolToZ2 (z.testBit 6)) +
      boolToZ2 (z.testBit 3) * boolToZ2 (z.testBit 7) else 0) =
      boolToZ2 (if qm.testBit 2 = true then
        (xor (xor (z.testBit 0) (z.testBit 1)) (xor (z.testBit 2) (z.testBit 3))) &&
        (xor (xor (z.testBit 4) (z.testBit 5)) (xor (z.testBit 6) (z.testBit 7))) else false) := by
    cases qm.testBit 2
    · rfl
    · simp only [↓reduceIte, ← boolToZ2_and_sc]
      exact hsum7 _ _ _ _ _ _ _ _
  simp only [apply_ite (fun f : F2Fun 8 => f (fun i => z.testBit i.val)), Pi.zero_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  rw [hq0, hq1, hq2]

private theorem cubeSum4_quadProd_eq_bool (a b c e : Fin 8)
    (_hab : a ≠ b) (_hac : a ≠ c) (_hae : a ≠ e) (_hbc : b ≠ c) (_hbe : b ≠ e) (_hce : c ≠ e)
    (qf qg : ℕ) :
    cubeSum4 a b c e (n4QuadPart qf * n4QuadPart qg) =
      boolToZ2 (cubeSum4QuadProdBool a.val b.val c.val e.val qf qg) := by
  have hfold : ∀ (l : List ℕ) (acc : Bool),
      boolToZ2 (l.foldl (fun acc' u =>
        let z := (if u.testBit 0 then 1 <<< a.val else 0) |||
                 (if u.testBit 1 then 1 <<< b.val else 0) |||
                 (if u.testBit 2 then 1 <<< c.val else 0) |||
                 (if u.testBit 3 then 1 <<< e.val else 0)
        xor acc' (n4EvalQuadBool qf z && n4EvalQuadBool qg z)) acc) =
      boolToZ2 acc + (l.map fun u =>
        let z := (if u.testBit 0 then 1 <<< a.val else 0) |||
                 (if u.testBit 1 then 1 <<< b.val else 0) |||
                 (if u.testBit 2 then 1 <<< c.val else 0) |||
                 (if u.testBit 3 then 1 <<< e.val else 0)
        boolToZ2 (n4EvalQuadBool qf z && n4EvalQuadBool qg z)).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons u tl ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, boolToZ2_xor_sc]; ring
  unfold cubeSum4QuadProdBool cubeSum4
  rw [hfold, show boolToZ2 false = 0 from rfl, zero_add]
  rw [Fin.sum_univ_def]
  have hrange : List.range 16 = (List.finRange 16).map Fin.val := by decide
  rw [hrange, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  dsimp only [Function.comp_apply]
  let z := (if u.val.testBit 0 then 1 <<< a.val else 0) |||
           (if u.val.testBit 1 then 1 <<< b.val else 0) |||
           (if u.val.testBit 2 then 1 <<< c.val else 0) |||
           (if u.val.testBit 3 then 1 <<< e.val else 0)
  have hvec : (fun k : Fin 8 =>
      (decide (k = a) && u.val.testBit 0) || (decide (k = b) && u.val.testBit 1) ||
      (decide (k = c) && u.val.testBit 2) || (decide (k = e) && u.val.testBit 3)) =
      encodeNat 8 z := by
    funext k
    unfold encodeNat
    dsimp only [z]
    simp only [Nat.testBit_or]
    have hbit : ∀ (x : Fin 8) (p : Bool),
        (if p = true then 1 <<< x.val else 0).testBit k.val = (decide (k = x) && p) := fun x p => by
      cases p
      · simp
      · simp only [↓reduceIte, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.and_true]
        by_cases hkx : k = x
        · subst hkx; simp
        · have hne : x.val ≠ k.val := fun h => hkx (Fin.ext h.symm)
          simp [hkx, hne]
    rw [hbit a, hbit b, hbit c, hbit e]
  rw [hvec]
  change n4QuadPart qf (encodeNat 8 z) * n4QuadPart qg (encodeNat 8 z) = _
  rw [n4QuadPart_eq_evalBool, n4QuadPart_eq_evalBool, boolToZ2_and_sc]

private theorem n4_factA_check (qf qg : ℕ) (hqf : qf < 8) (hqg : qg < 8)
    (hqf0 : qf ≠ 0) (hqg0 : qg ≠ 0) (hne : qf ≠ qg) :
    cubeSum4 0 1 4 5 (n4QuadPart qf * n4QuadPart qg) ≠ 0 ∨
    cubeSum4 0 3 4 7 (n4QuadPart qf * n4QuadPart qg) ≠ 0 ∨
    cubeSum4 1 3 4 7 (n4QuadPart qf * n4QuadPart qg) ≠ 0 := by
  have h1 := List.all_eq_true.mp n4_factA_bool qf (List.mem_range.mpr hqf)
  have h2 := List.all_eq_true.mp h1 qg (List.mem_range.mpr hqg)
  simp only [Bool.or_eq_true, beq_iff_eq, hqf0, hqg0, hne, false_or] at h2
  rw [cubeSum4_quadProd_eq_bool 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      cubeSum4_quadProd_eq_bool 0 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      cubeSum4_quadProd_eq_bool 1 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rcases h2 with (hc1 | hc2) | hc3
  · left; change boolToZ2 (cubeSum4QuadProdBool 0 1 4 5 qf qg) ≠ 0; rw [hc1]; decide
  · right; left; change boolToZ2 (cubeSum4QuadProdBool 0 3 4 7 qf qg) ≠ 0; rw [hc2]; decide
  · right; right; change boolToZ2 (cubeSum4QuadProdBool 1 3 4 7 qf qg) ≠ 0; rw [hc3]; decide

/-- Fact B: edge indicator `(i < j)` of `n4QuadPart qm` on `Fin 8`. -/
def n4QEdge (qm : ℕ) (i j : Fin 8) : Bool :=
  xor (xor (if qm.testBit 0 then decide (i = 0 ∧ j = 4) else false)
           (if qm.testBit 1 then decide (i = 3 ∧ j = 7) else false))
      (if qm.testBit 2 then decide (i.val < 4 ∧ 4 ≤ j.val) else false)

private theorem n4QuadPart_eq_sum_edges (qm : ℕ) (_hqm : qm < 8) :
    n4QuadPart qm = ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2),
      boolToZ2 (n4QEdge qm p.1 p.2) • (coordFn p.1 * coordFn p.2) := by
  have hsplit : ∀ p : Fin 8 × Fin 8,
      boolToZ2 (n4QEdge qm p.1 p.2) • (coordFn p.1 * coordFn p.2) =
      (if qm.testBit 0 ∧ p = (0, 4) then coordFn 0 * coordFn 4 else 0) +
      (if qm.testBit 1 ∧ p = (3, 7) then coordFn 3 * coordFn 7 else 0) +
      (if qm.testBit 2 ∧ p.1.val < 4 ∧ 4 ≤ p.2.val then coordFn p.1 * coordFn p.2 else 0) := fun p => by
    unfold n4QEdge
    simp only [boolToZ2_xor_sc, add_smul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · by_cases h0 : qm.testBit 0 = true
      · by_cases hp : p = (0, 4)
        · subst hp; simp [h0, boolToZ2]
        · have hne : ¬ (p.1 = 0 ∧ p.2 = 4) := fun ⟨a, b⟩ => hp (Prod.ext a b)
          simp [h0, hp, hne, boolToZ2]
      · simp [h0, boolToZ2]
    · by_cases h1 : qm.testBit 1 = true
      · by_cases hp : p = (3, 7)
        · subst hp; simp [h1, boolToZ2]
        · have hne : ¬ (p.1 = 3 ∧ p.2 = 7) := fun ⟨a, b⟩ => hp (Prod.ext a b)
          simp [h1, hp, hne, boolToZ2]
      · simp [h1, boolToZ2]
    · by_cases h2 : qm.testBit 2 = true
      · by_cases hp : p.1.val < 4 ∧ 4 ≤ p.2.val
        · simp [h2, hp, boolToZ2]
        · simp [h2, hp, boolToZ2]
      · simp [h2, boolToZ2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs0 : (∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2),
      if qm.testBit 0 = true ∧ p = (0, 4) then coordFn 0 * coordFn 4 else 0) =
      if qm.testBit 0 = true then n4Mul 0 else 0 := by
    by_cases h0 : qm.testBit 0 = true
    · simp only [h0, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ]
      have hlt : ((0 : Fin 8) < (4 : Fin 8)) := by decide
      simp only [hlt, ↓reduceIte]
      funext x; simp [coordFn, n4Mul, boolToZ2_and_sc]
    · simp [h0]
  have hs1 : (∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2),
      if qm.testBit 1 = true ∧ p = (3, 7) then coordFn 3 * coordFn 7 else 0) =
      if qm.testBit 1 = true then n4Mul 6 else 0 := by
    by_cases h1 : qm.testBit 1 = true
    · simp only [h1, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ]
      have hlt : ((3 : Fin 8) < (7 : Fin 8)) := by decide
      simp only [hlt, ↓reduceIte]
      funext x; simp [coordFn, n4Mul, boolToZ2_and_sc]
    · simp [h1]
  have hs2 : (∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2),
      if qm.testBit 2 = true ∧ p.1.val < 4 ∧ 4 ≤ p.2.val then coordFn p.1 * coordFn p.2 else 0) =
      if qm.testBit 2 = true then n4TargetSum else 0 := by
    by_cases h2 : qm.testBit 2 = true
    · simp only [h2, true_and, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hbij : (∑ p ∈ (Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2)).filter
          (fun p => p.1.val < 4 ∧ 4 ≤ p.2.val), coordFn p.1 * coordFn p.2) =
          ∑ i : Fin 4, ∑ j : Fin 4, coordFn ⟨i.val, by omega⟩ * coordFn ⟨4 + j.val, by omega⟩ := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_bij (fun p hp => (⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩,
          ⟨p.2.val - 4, by have := p.2.isLt; have := (Finset.mem_filter.mp hp).2.2; omega⟩)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := congrArg (fun q : Fin 4 × Fin 4 => q.1.val) heq
          have h2' := congrArg (fun q : Fin 4 × Fin 4 => q.2.val) heq
          have hp1_4 := (Finset.mem_filter.mp hp₁).2.2
          have hp2_4 := (Finset.mem_filter.mp hp₂).2.2
          dsimp only at h1 h2'
          exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
        · intro q _
          refine ⟨(⟨q.1.val, by omega⟩, ⟨4 + q.2.val, by omega⟩), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by change q.1.val < 4 + q.2.val; omega, q.1.isLt, by omega⟩
          · exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
        · intro p hp
          have hp4 := (Finset.mem_filter.mp hp).2.2
          have h2eq : (⟨4 + (p.2.val - 4), by have := p.2.isLt; omega⟩ : Fin 8) = p.2 :=
            Fin.ext (by dsimp; omega)
          simp only [h2eq]
      rw [hbij]
      funext x
      simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.add_apply, Pi.mul_apply, coordFn]
      change (boolToZ2 (x 0) * boolToZ2 (x 4) + boolToZ2 (x 0) * boolToZ2 (x 5) +
              boolToZ2 (x 0) * boolToZ2 (x 6) + boolToZ2 (x 0) * boolToZ2 (x 7)) +
             (boolToZ2 (x 1) * boolToZ2 (x 4) + boolToZ2 (x 1) * boolToZ2 (x 5) +
              boolToZ2 (x 1) * boolToZ2 (x 6) + boolToZ2 (x 1) * boolToZ2 (x 7)) +
             (boolToZ2 (x 2) * boolToZ2 (x 4) + boolToZ2 (x 2) * boolToZ2 (x 5) +
              boolToZ2 (x 2) * boolToZ2 (x 6) + boolToZ2 (x 2) * boolToZ2 (x 7)) +
             (boolToZ2 (x 3) * boolToZ2 (x 4) + boolToZ2 (x 3) * boolToZ2 (x 5) +
              boolToZ2 (x 3) * boolToZ2 (x 6) + boolToZ2 (x 3) * boolToZ2 (x 7)) = _
      simp only [n4TargetSum, n4Mul, boolToZ2_xor_sc, boolToZ2_and_sc]
      ring
    · simp [h2]
  rw [hs0, hs1, hs2]; rfl

/-- Direct degree-3 ANF coefficient of `n4QuadPart qm * n4LinPart l` at `{a, b, c}` (`a < b < c`). -/
def n4Deg3QL (qm l : ℕ) (a b c : Fin 8) : Bool :=
  xor (xor (n4QEdge qm a b && l.testBit c.val)
           (n4QEdge qm a c && l.testBit b.val))
      (n4QEdge qm b c && l.testBit a.val)

private theorem anfCoeffAt_triple_ql (qm l : ℕ) (hqm : qm < 8) (a b c : Fin 8)
    (hab : a < b) (hbc : b < c) :
    anfCoeffAt ({a, b, c} : Finset (Fin 8)) (n4QuadPart qm * n4LinPart l) =
      boolToZ2 (n4Deg3QL qm l a b c) := by
  have hac : a < c := lt_trans hab hbc
  have hlin : n4LinPart l = ∑ k : Fin 8, boolToZ2 (l.testBit k.val) • coordFn k := by
    funext x
    simp only [n4LinPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordFn]
    refine Finset.sum_congr rfl fun k _ => by cases l.testBit k.val <;> simp [boolToZ2]
  rw [n4QuadPart_eq_sum_edges qm hqm, hlin, Finset.sum_mul, map_sum]
  have hmon : ∀ (i j k : Fin 8), i < j →
      anfCoeffAt ({a, b, c} : Finset (Fin 8)) (coordFn i * coordFn j * coordFn k) =
      if (i = a ∧ j = b ∧ k = c) ∨ (i = a ∧ j = c ∧ k = b) ∨ (i = b ∧ j = c ∧ k = a) then 1 else 0 := by
    intro i j k hij
    have hprod : coordFn i * coordFn j * coordFn k = monomialEvalZ2 ({i, j, k} : Finset (Fin 8)) := by
      have hi : coordFn i = monomialEvalZ2 ({i} : Finset (Fin 8)) := by funext x; simp [coordFn, monomialEvalZ2]
      have hj : coordFn j = monomialEvalZ2 ({j} : Finset (Fin 8)) := by funext x; simp [coordFn, monomialEvalZ2]
      have hk : coordFn k = monomialEvalZ2 ({k} : Finset (Fin 8)) := by funext x; simp [coordFn, monomialEvalZ2]
      rw [hi, hj, hk, monomialEvalZ2_mul, monomialEvalZ2_mul]
      congr 1; ext z; simp
    rw [hprod]
    change ∑ x ∈ f2Cube ({a, b, c} : Finset (Fin 8)), monomialEvalZ2 ({i, j, k} : Finset (Fin 8)) x = _
    rw [f2MonomialCoeff_monomial]
    have hiff : ({i, j, k} : Finset (Fin 8)) = {a, b, c} ↔
        (i = a ∧ j = b ∧ k = c) ∨ (i = a ∧ j = c ∧ k = b) ∨ (i = b ∧ j = c ∧ k = a) := by
      constructor
      · intro h
        have hi' : i ∈ ({a, b, c} : Finset (Fin 8)) := h ▸ by simp
        have hj' : j ∈ ({a, b, c} : Finset (Fin 8)) := h ▸ by simp
        have hk' : k ∈ ({a, b, c} : Finset (Fin 8)) := h ▸ by simp
        have ha' : a ∈ ({i, j, k} : Finset (Fin 8)) := h.symm ▸ by simp
        have hb' : b ∈ ({i, j, k} : Finset (Fin 8)) := h.symm ▸ by simp
        have hc' : c ∈ ({i, j, k} : Finset (Fin 8)) := h.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj' hk' ha' hb' hc'
        rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
          rcases hk' with rfl | rfl | rfl <;> omega
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
          first | rfl | (ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    simp [hiff]
  have hinner : ∀ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2),
      anfCoeffAt ({a, b, c} : Finset (Fin 8))
        ((boolToZ2 (n4QEdge qm p.1 p.2) • (coordFn p.1 * coordFn p.2)) *
          ∑ k : Fin 8, boolToZ2 (l.testBit k.val) • coordFn k) =
      if p = (a, b) then boolToZ2 (n4QEdge qm a b && l.testBit c.val)
      else if p = (a, c) then boolToZ2 (n4QEdge qm a c && l.testBit b.val)
      else if p = (b, c) then boolToZ2 (n4QEdge qm b c && l.testBit a.val)
      else 0 := by
    intro p hp
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [Finset.mul_sum, map_sum]
    have hstep : ∀ k : Fin 8,
        anfCoeffAt ({a, b, c} : Finset (Fin 8))
          (boolToZ2 (n4QEdge qm p.1 p.2) • (coordFn p.1 * coordFn p.2) *
            (boolToZ2 (l.testBit k.val) • coordFn k)) =
        (boolToZ2 (n4QEdge qm p.1 p.2) * boolToZ2 (l.testBit k.val)) *
          anfCoeffAt ({a, b, c} : Finset (Fin 8)) (coordFn p.1 * coordFn p.2 * coordFn k) := fun k => by
      have hre : boolToZ2 (n4QEdge qm p.1 p.2) • (coordFn p.1 * coordFn p.2) *
            (boolToZ2 (l.testBit k.val) • coordFn k) =
          (boolToZ2 (n4QEdge qm p.1 p.2) * boolToZ2 (l.testBit k.val)) •
            (coordFn p.1 * coordFn p.2 * coordFn k) := by
        funext x; simp [smul_eq_mul]; ring
      rw [hre, map_smul, smul_eq_mul]
    simp_rw [hstep, hmon p.1 p.2 _ hp_lt]
    by_cases h1 : p = (a, b)
    · subst h1
      simp only [↓reduceIte, ne_of_lt hab, ne_of_lt hbc, false_and, and_false, or_false,
        true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, boolToZ2_and_sc]
    · by_cases h2 : p = (a, c)
      · subst h2
        simp only [h1, ↓reduceIte, (ne_of_lt hbc).symm, ne_of_lt hab, false_and,
          and_false, or_false, false_or, true_and, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, boolToZ2_and_sc]
      · by_cases h3 : p = (b, c)
        · subst h3
          simp only [h1, h2, ↓reduceIte, (ne_of_lt hab).symm, false_and, false_or,
            true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, boolToZ2_and_sc]
        · simp only [h1, h2, h3, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hno : ¬ ((p.1 = a ∧ p.2 = b ∧ k = c) ∨ (p.1 = a ∧ p.2 = c ∧ k = b) ∨
              (p.1 = b ∧ p.2 = c ∧ k = a)) := by
            rintro (⟨h1a, h2b, _⟩ | ⟨h1a, h2c, _⟩ | ⟨h1b, h2c, _⟩)
            · exact h1 (Prod.ext h1a h2b)
            · exact h2 (Prod.ext h1a h2c)
            · exact h3 (Prod.ext h1b h2c)
          simp [hno]
  rw [Finset.sum_congr rfl hinner]
  have hm1 : (a, b) ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2) := by simp [hab]
  have hm2 : (a, c) ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2) := by simp [hac]
  have hm3 : (b, c) ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2) := by simp [hbc]
  have h12 : (a, b) ≠ (a, c) := fun h => (ne_of_lt hbc) (congrArg Prod.snd h)
  have h13 : (a, b) ≠ (b, c) := fun h => (ne_of_lt hab) (congrArg Prod.fst h)
  have h23 : (a, c) ≠ (b, c) := fun h => (ne_of_lt hab) (congrArg Prod.fst h)
  rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, hm2⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, hm3⟩⟩)]
  have hrest : ∑ p ∈ ((Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2)).erase (a, b)).erase (a, c) |>.erase (b, c),
      (if p = (a, b) then boolToZ2 (n4QEdge qm a b && l.testBit c.val)
       else if p = (a, c) then boolToZ2 (n4QEdge qm a c && l.testBit b.val)
       else if p = (b, c) then boolToZ2 (n4QEdge qm b c && l.testBit a.val)
       else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_erase] at hp
    simp [hp.1, hp.2.1, hp.2.2.1]
  rw [hrest, add_zero]
  simp only [↓reduceIte, h12.symm, h13.symm, h23.symm, n4Deg3QL, boolToZ2_xor_sc]
  ring

private def n4FactBAllowed (qm l : ℕ) : Bool :=
  match qm with
  | 1 => l == 0 || l == 1 || l == 16 || l == 17
  | 2 => l == 0 || l == 8 || l == 128 || l == 136
  | 4 => l == 0 || l == 15 || l == 240 || l == 255
  | _ => l == 0

private def n4FactBTriples : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 4), (0, 2, 4), (0, 3, 4), (0, 4, 5), (0, 4, 6), (0, 4, 7),
   (0, 3, 7), (1, 3, 7), (2, 3, 7), (3, 4, 7), (3, 5, 7), (3, 6, 7),
   (1, 2, 4), (1, 3, 4), (0, 1, 5), (1, 4, 5), (1, 4, 6), (1, 4, 7)]

private theorem n4_factB_bool :
    ((List.range 8).all fun qm =>
      qm == 0 || (List.range 256).all fun l =>
        !(n4FactBTriples.all fun t => !n4Deg3QL qm l t.1 t.2.1 t.2.2) || n4FactBAllowed qm l) = true := by
  decide +kernel

private theorem n4_factB_check (qm l : ℕ) (hqm : qm < 8) (hl : l < 256) (hqne : qm ≠ 0)
    (hall : (n4FactBTriples.all fun t => !n4Deg3QL qm l t.1 t.2.1 t.2.2) = true) :
    n4FactBAllowed qm l = true := by
  have h1 := List.all_eq_true.mp n4_factB_bool qm (List.mem_range.mpr hqm)
  simp only [Bool.or_eq_true, beq_iff_eq, hqne, false_or] at h1
  have h2 := List.all_eq_true.mp h1 l (List.mem_range.mpr hl)
  simp [hall] at h2
  exact h2

private theorem n4_factB_triples_lt :
    n4FactBTriples.all (fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by
  decide

private theorem n4QuadPart_1_eq : n4QuadPart 1 = coordFn 0 * coordFn 4 := by
  funext x; unfold n4QuadPart n4Mul coordFn
  simp only [Pi.add_apply, Pi.mul_apply, show (1 : ℕ).testBit 0 = true from rfl,
    show (1 : ℕ).testBit 1 = false from rfl, show (1 : ℕ).testBit 2 = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, add_zero, boolToZ2_and_sc]

private theorem n4QuadPart_2_eq : n4QuadPart 2 = coordFn 3 * coordFn 7 := by
  funext x; unfold n4QuadPart n4Mul coordFn
  simp only [Pi.add_apply, Pi.mul_apply, show (2 : ℕ).testBit 0 = false from rfl,
    show (2 : ℕ).testBit 1 = true from rfl, show (2 : ℕ).testBit 2 = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, zero_add, add_zero, boolToZ2_and_sc]

private theorem n4QuadPart_4_eq :
    n4QuadPart 4 = (coordFn 0 + coordFn 1 + coordFn 2 + coordFn 3) *
                   (coordFn 4 + coordFn 5 + coordFn 6 + coordFn 7) := by
  funext x; unfold n4QuadPart n4TargetSum n4Mul coordFn
  simp only [Pi.add_apply, Pi.mul_apply, boolToZ2_xor_sc, boolToZ2_and_sc]
  have hb0 : (4 : ℕ).testBit 0 = false := by decide
  have hb1 : (4 : ℕ).testBit 1 = false := by decide
  have hb2 : (4 : ℕ).testBit 2 = true := by decide
  simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, zero_add]
  ring

private theorem n4LinPart_eq_mask (l : ℕ) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (h : [l.testBit 0, l.testBit 1, l.testBit 2, l.testBit 3,
          l.testBit 4, l.testBit 5, l.testBit 6, l.testBit 7] = [b0, b1, b2, b3, b4, b5, b6, b7]) :
    n4LinPart l = (if b0 then coordFn 0 else 0) + (if b1 then coordFn 1 else 0) +
      (if b2 then coordFn 2 else 0) + (if b3 then coordFn 3 else 0) +
      (if b4 then coordFn 4 else 0) + (if b5 then coordFn 5 else 0) +
      (if b6 then coordFn 6 else 0) + (if b7 then coordFn 7 else 0) := by
  simp only [List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  funext x; unfold n4LinPart coordFn
  simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl,
    h0, h1, h2, h3, h4, h5, h6, h7,
    Pi.add_apply, apply_ite (fun f : F2Fun 8 => f x), Pi.zero_apply]

private theorem n4LinPart_1_eq : n4LinPart 1 = coordFn 0 := by
  rw [n4LinPart_eq_mask 1 true false false false false false false false (by decide)]; simp

private theorem n4LinPart_16_eq : n4LinPart 16 = coordFn 4 := by
  rw [n4LinPart_eq_mask 16 false false false false true false false false (by decide)]; simp

private theorem n4LinPart_17_eq : n4LinPart 17 = coordFn 0 + coordFn 4 := by
  rw [n4LinPart_eq_mask 17 true false false false true false false false (by decide)]; simp

private theorem n4LinPart_8_eq : n4LinPart 8 = coordFn 3 := by
  rw [n4LinPart_eq_mask 8 false false false true false false false false (by decide)]; simp

private theorem n4LinPart_128_eq : n4LinPart 128 = coordFn 7 := by
  rw [n4LinPart_eq_mask 128 false false false false false false false true (by decide)]; simp

private theorem n4LinPart_136_eq : n4LinPart 136 = coordFn 3 + coordFn 7 := by
  rw [n4LinPart_eq_mask 136 false false false true false false false true (by decide)]; simp

private theorem n4LinPart_15_eq : n4LinPart 15 = coordFn 0 + coordFn 1 + coordFn 2 + coordFn 3 := by
  rw [n4LinPart_eq_mask 15 true true true true false false false false (by decide)]; simp [add_assoc]

private theorem n4LinPart_240_eq : n4LinPart 240 = coordFn 4 + coordFn 5 + coordFn 6 + coordFn 7 := by
  rw [n4LinPart_eq_mask 240 false false false false true true true true (by decide)]; simp [add_assoc]

private theorem n4LinPart_255_eq :
    n4LinPart 255 = (coordFn 0 + coordFn 1 + coordFn 2 + coordFn 3) +
                    (coordFn 4 + coordFn 5 + coordFn 6 + coordFn 7) := by
  rw [n4LinPart_eq_mask 255 true true true true true true true true (by decide)]; simp [add_assoc]

private theorem n4_factB_allowed_mem_rat (qm l : ℕ) (hqm : qm < 8) (hqne : qm ≠ 0)
    (hall : n4FactBAllowed qm l = true) :
    n4QuadPart qm * n4LinPart l ∈ n4RationalSpace := by
  have hzero : n4QuadPart qm * n4LinPart 0 = 0 := by funext x; simp [n4LinPart]
  have hfac : ∀ a b : F2Fun 8, a * b * a = a * b ∧ a * b * b = a * b ∧ a * b * (a + b) = 0 := fun a b => by
    refine ⟨?_, ?_, ?_⟩
    · calc a * b * a = (a * a) * b := by ring
        _ = a * b := by rw [f2fun_mul_self]
    · calc a * b * b = a * (b * b) := by ring
        _ = a * b := by rw [f2fun_mul_self]
    · calc a * b * (a + b) = (a * a) * b + a * (b * b) := by ring
        _ = a * b + a * b := by rw [f2fun_mul_self, f2fun_mul_self]
        _ = 0 := f2fun_add_self _
  have hqm_cases : qm = 1 ∨ qm = 2 ∨ qm = 3 ∨ qm = 4 ∨ qm = 5 ∨ qm = 6 ∨ qm = 7 := by omega
  rcases hqm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [n4FactBAllowed, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ((rfl | rfl) | rfl) | rfl
    · rw [hzero]; exact Submodule.zero_mem _
    · rw [n4QuadPart_1_eq, n4LinPart_1_eq, (hfac _ _).1, ← n4QuadPart_1_eq]; exact n4QuadPart_mem_rat 1
    · rw [n4QuadPart_1_eq, n4LinPart_16_eq, (hfac _ _).2.1, ← n4QuadPart_1_eq]; exact n4QuadPart_mem_rat 1
    · rw [n4QuadPart_1_eq, n4LinPart_17_eq, (hfac _ _).2.2]; exact Submodule.zero_mem _
  · simp only [n4FactBAllowed, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ((rfl | rfl) | rfl) | rfl
    · rw [hzero]; exact Submodule.zero_mem _
    · rw [n4QuadPart_2_eq, n4LinPart_8_eq, (hfac _ _).1, ← n4QuadPart_2_eq]; exact n4QuadPart_mem_rat 2
    · rw [n4QuadPart_2_eq, n4LinPart_128_eq, (hfac _ _).2.1, ← n4QuadPart_2_eq]; exact n4QuadPart_mem_rat 2
    · rw [n4QuadPart_2_eq, n4LinPart_136_eq, (hfac _ _).2.2]; exact Submodule.zero_mem _
  · simp only [n4FactBAllowed, beq_iff_eq] at hall; subst hall
    rw [hzero]; exact Submodule.zero_mem _
  · simp only [n4FactBAllowed, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ((rfl | rfl) | rfl) | rfl
    · rw [hzero]; exact Submodule.zero_mem _
    · rw [n4QuadPart_4_eq, n4LinPart_15_eq, (hfac _ _).1, ← n4QuadPart_4_eq]; exact n4QuadPart_mem_rat 4
    · rw [n4QuadPart_4_eq, n4LinPart_240_eq, (hfac _ _).2.1, ← n4QuadPart_4_eq]; exact n4QuadPart_mem_rat 4
    · rw [n4QuadPart_4_eq, n4LinPart_255_eq, (hfac _ _).2.2]; exact Submodule.zero_mem _
  · simp only [n4FactBAllowed, beq_iff_eq] at hall; subst hall
    rw [hzero]; exact Submodule.zero_mem _
  · simp only [n4FactBAllowed, beq_iff_eq] at hall; subst hall
    rw [hzero]; exact Submodule.zero_mem _
  · simp only [n4FactBAllowed, beq_iff_eq] at hall; subst hall
    rw [hzero]; exact Submodule.zero_mem _

/-- Fact C: rank-1 `4×4` outer product `u_i * z_j` is Hankel iff it is `0`, `x₀y₀`, `x₃y₃`, or `xs*ys`! -/
private theorem n4_factC_bool :
    ((List.range 16).all fun u =>
      (List.range 16).all fun z =>
        !((List.range 4).all fun i1 => (List.range 4).all fun j1 =>
          (List.range 4).all fun i2 => (List.range 4).all fun j2 =>
            !(i1 + j1 == i2 + j2) || ((u.testBit i1 && z.testBit j1) == (u.testBit i2 && z.testBit j2))) ||
        (u == 0 || z == 0 || (u == 1 && z == 1) || (u == 8 && z == 8) || (u == 15 && z == 15))) = true := by
  decide +kernel

private theorem n4_factC_hankel (u z : Fin 16)
    (hh : ∀ i₁ j₁ i₂ j₂ : Fin 4, i₁.val + j₁.val = i₂.val + j₂.val →
      (u.val.testBit i₁.val && z.val.testBit j₁.val) =
      (u.val.testBit i₂.val && z.val.testBit j₂.val)) :
    u.val = 0 ∨ z.val = 0 ∨ (u.val = 1 ∧ z.val = 1) ∨
    (u.val = 8 ∧ z.val = 8) ∨ (u.val = 15 ∧ z.val = 15) := by
  have h1 := List.all_eq_true.mp n4_factC_bool u.val (List.mem_range.mpr u.isLt)
  have h2 := List.all_eq_true.mp h1 z.val (List.mem_range.mpr z.isLt)
  have hall : ((List.range 4).all fun i1 => (List.range 4).all fun j1 =>
      (List.range 4).all fun i2 => (List.range 4).all fun j2 =>
        !(i1 + j1 == i2 + j2) || ((u.val.testBit i1 && z.val.testBit j1) == (u.val.testBit i2 && z.val.testBit j2))) = true := by
    rw [List.all_eq_true]; intro i1 hi1
    rw [List.all_eq_true]; intro j1 hj1
    rw [List.all_eq_true]; intro i2 hi2
    rw [List.all_eq_true]; intro j2 hj2
    by_cases hs : i1 + j1 = i2 + j2
    · simp only [hs, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq]
      exact hh ⟨i1, List.mem_range.mp hi1⟩ ⟨j1, List.mem_range.mp hj1⟩
        ⟨i2, List.mem_range.mp hi2⟩ ⟨j2, List.mem_range.mp hj2⟩ hs
    · simp [hs]
  simp only [hall, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  tauto

private theorem parallelogram_coord_mul (a b p q : Fin 8) :
    parallelogramFunctional a b (coordFn p * coordFn q) =
      (if a = p then (1 : ZMod 2) else 0) * (if b = q then 1 else 0) +
      (if b = p then 1 else 0) * (if a = q then 1 else 0) := by
  rw [parallelogramFunctional_aff_mul_aff a b (coordFn_mem_affine p) (coordFn_mem_affine q)]
  have h : ∀ (u v : Fin 8), coordFn v (basisVec u) + coordFn v (fun _ => false) =
      if u = v then 1 else 0 := fun u v => by
    unfold coordFn basisVec
    by_cases huv : u = v
    · subst huv; simp [boolToZ2]
    · have hvu : v ≠ u := Ne.symm huv; simp [huv, hvu, boolToZ2]
  rw [h a p, h b q, h b p, h a q]

private theorem parallelogram_n4Mul_xx (r : Fin 7) (i j : Fin 4) :
    parallelogramFunctional ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (n4Mul r) = 0 := by
  have ht : ∀ (p q : Fin 8), 4 ≤ q.val →
      parallelogramFunctional ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun x => boolToZ2 (x p && x q)) = 0 := by
    intro p q hq
    have heq : (fun x : Fin 8 → Bool => boolToZ2 (x p && x q)) = coordFn p * coordFn q := by
      funext x; exact boolToZ2_and_sc (x p) (x q)
    rw [heq, parallelogram_coord_mul]
    have h1 : (⟨j.val, by omega⟩ : Fin 8) ≠ q := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨i.val, by omega⟩ : Fin 8) ≠ q := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [h1, h2]
  have hadd : ∀ f g : F2Fun 8,
      parallelogramFunctional ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun x => f x + g x) =
      parallelogramFunctional ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ f +
      parallelogramFunctional ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ g := fun f g => map_add _ f g
  fin_cases r
  · exact ht 0 4 (by decide)
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, ht 0 5 (by decide), ht 1 4 (by decide)]; rfl
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, hadd, ht 0 6 (by decide), ht 1 5 (by decide), ht 2 4 (by decide)]; rfl
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, hadd, hadd, ht 0 7 (by decide), ht 1 6 (by decide), ht 2 5 (by decide), ht 3 4 (by decide)]; rfl
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, hadd, ht 1 7 (by decide), ht 2 6 (by decide), ht 3 5 (by decide)]; rfl
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, ht 2 7 (by decide), ht 3 6 (by decide)]; rfl
  · exact ht 3 7 (by decide)

private theorem parallelogram_n4Mul_yy (r : Fin 7) (i j : Fin 4) :
    parallelogramFunctional ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ (n4Mul r) = 0 := by
  have ht : ∀ (p q : Fin 8), p.val < 4 →
      parallelogramFunctional ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ (fun x => boolToZ2 (x p && x q)) = 0 := by
    intro p q hp
    have heq : (fun x : Fin 8 → Bool => boolToZ2 (x p && x q)) = coordFn p * coordFn q := by
      funext x; exact boolToZ2_and_sc (x p) (x q)
    rw [heq, parallelogram_coord_mul]
    have h1 : (⟨4 + i.val, by omega⟩ : Fin 8) ≠ p := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨4 + j.val, by omega⟩ : Fin 8) ≠ p := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [h1, h2]
  have hadd : ∀ f g : F2Fun 8,
      parallelogramFunctional ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ (fun x => f x + g x) =
      parallelogramFunctional ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ f +
      parallelogramFunctional ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ g := fun f g => map_add _ f g
  fin_cases r
  · exact ht 0 4 (by decide)
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, ht 0 5 (by decide), ht 1 4 (by decide)]; rfl
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, hadd, ht 0 6 (by decide), ht 1 5 (by decide), ht 2 4 (by decide)]; rfl
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, hadd, hadd, ht 0 7 (by decide), ht 1 6 (by decide), ht 2 5 (by decide), ht 3 4 (by decide)]; rfl
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, hadd, ht 1 7 (by decide), ht 2 6 (by decide), ht 3 5 (by decide)]; rfl
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, ht 2 7 (by decide), ht 3 6 (by decide)]; rfl
  · exact ht 3 7 (by decide)

private theorem parallelogram_n4Mul_xy (r : Fin 7) (i j : Fin 4) :
    parallelogramFunctional ⟨i.val, by omega⟩ ⟨4 + j.val, by omega⟩ (n4Mul r) =
      if i.val + j.val = r.val then 1 else 0 := by
  have ht : ∀ (p q : Fin 4),
      parallelogramFunctional ⟨i.val, by omega⟩ ⟨4 + j.val, by omega⟩
        (fun x : Fin 8 → Bool => boolToZ2 (x ⟨p.val, by omega⟩ && x ⟨4 + q.val, by omega⟩)) =
      if i = p ∧ j = q then 1 else 0 := fun p q => by
    have heq : (fun x : Fin 8 → Bool => boolToZ2 (x ⟨p.val, by omega⟩ && x ⟨4 + q.val, by omega⟩)) =
        coordFn ⟨p.val, by omega⟩ * coordFn ⟨4 + q.val, by omega⟩ := by
      funext x; exact boolToZ2_and_sc _ _
    rw [heq, parallelogram_coord_mul]
    have hne1 : (⟨4 + j.val, by omega⟩ : Fin 8) ≠ ⟨p.val, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨i.val, by omega⟩ : Fin 8) ≠ ⟨4 + q.val, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne1, hne2, ↓reduceIte, mul_zero, add_zero]
    by_cases hi : i = p <;> by_cases hj : j = q
    · subst hi; subst hj; simp
    · subst hi
      have hne : (⟨4 + j.val, by omega⟩ : Fin 8) ≠ ⟨4 + q.val, by omega⟩ := fun h =>
        hj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [hj, hne]
    · subst hj
      have hne : (⟨i.val, by omega⟩ : Fin 8) ≠ ⟨p.val, by omega⟩ := fun h =>
        hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [hi, hne]
    · have hne : (⟨i.val, by omega⟩ : Fin 8) ≠ ⟨p.val, by omega⟩ := fun h =>
        hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [hi, hne]
  have hadd : ∀ f g : F2Fun 8,
      parallelogramFunctional ⟨i.val, by omega⟩ ⟨4 + j.val, by omega⟩ (fun x => f x + g x) =
      parallelogramFunctional ⟨i.val, by omega⟩ ⟨4 + j.val, by omega⟩ f +
      parallelogramFunctional ⟨i.val, by omega⟩ ⟨4 + j.val, by omega⟩ g := fun f g => map_add _ f g
  fin_cases r
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(0 : Fin 4).val, by omega⟩ && x ⟨4 + (0 : Fin 4).val, by omega⟩)) = _
    rw [ht 0 0]; fin_cases i <;> fin_cases j <;> decide
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd]
    change parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(0 : Fin 4).val, by omega⟩ && x ⟨4 + (1 : Fin 4).val, by omega⟩)) +
           parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(1 : Fin 4).val, by omega⟩ && x ⟨4 + (0 : Fin 4).val, by omega⟩)) = _
    rw [ht 0 1, ht 1 0]; fin_cases i <;> fin_cases j <;> decide
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, hadd]
    change parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(0 : Fin 4).val, by omega⟩ && x ⟨4 + (2 : Fin 4).val, by omega⟩)) +
           parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(1 : Fin 4).val, by omega⟩ && x ⟨4 + (1 : Fin 4).val, by omega⟩)) +
           parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(2 : Fin 4).val, by omega⟩ && x ⟨4 + (0 : Fin 4).val, by omega⟩)) = _
    rw [ht 0 2, ht 1 1, ht 2 0]; fin_cases i <;> fin_cases j <;> decide
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, hadd, hadd]
    change parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(0 : Fin 4).val, by omega⟩ && x ⟨4 + (3 : Fin 4).val, by omega⟩)) +
           parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(1 : Fin 4).val, by omega⟩ && x ⟨4 + (2 : Fin 4).val, by omega⟩)) +
           parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(2 : Fin 4).val, by omega⟩ && x ⟨4 + (1 : Fin 4).val, by omega⟩)) +
           parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(3 : Fin 4).val, by omega⟩ && x ⟨4 + (0 : Fin 4).val, by omega⟩)) = _
    rw [ht 0 3, ht 1 2, ht 2 1, ht 3 0]; fin_cases i <;> fin_cases j <;> decide
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd, hadd]
    change parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(1 : Fin 4).val, by omega⟩ && x ⟨4 + (3 : Fin 4).val, by omega⟩)) +
           parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(2 : Fin 4).val, by omega⟩ && x ⟨4 + (2 : Fin 4).val, by omega⟩)) +
           parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(3 : Fin 4).val, by omega⟩ && x ⟨4 + (1 : Fin 4).val, by omega⟩)) = _
    rw [ht 1 3, ht 2 2, ht 3 1]; fin_cases i <;> fin_cases j <;> decide
  · simp only [n4Mul, boolToZ2_xor_sc]; rw [hadd]
    change parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(2 : Fin 4).val, by omega⟩ && x ⟨4 + (3 : Fin 4).val, by omega⟩)) +
           parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(3 : Fin 4).val, by omega⟩ && x ⟨4 + (2 : Fin 4).val, by omega⟩)) = _
    rw [ht 2 3, ht 3 2]; fin_cases i <;> fin_cases j <;> decide
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x ⟨(3 : Fin 4).val, by omega⟩ && x ⟨4 + (3 : Fin 4).val, by omega⟩)) = _
    rw [ht 3 3]; fin_cases i <;> fin_cases j <;> decide

private theorem n4AmbientSpace_par_xx {f : F2Fun 8} (hf : f ∈ n4AmbientSpace) (i j : Fin 4) :
    parallelogramFunctional ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ f = 0 := by
  refine Submodule.span_induction (p := fun u _ => parallelogramFunctional ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ u = 0)
    ?_ (map_zero _) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha => by rw [map_smul, ha, smul_zero]) hf
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (one_mem_affineSubspace 8)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 0)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 1)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 2)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 3)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 4)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 5)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 6)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 7)
  · exact parallelogram_n4Mul_xx 0 i j
  · exact parallelogram_n4Mul_xx 1 i j
  · exact parallelogram_n4Mul_xx 2 i j
  · exact parallelogram_n4Mul_xx 3 i j
  · exact parallelogram_n4Mul_xx 4 i j
  · exact parallelogram_n4Mul_xx 5 i j
  · exact parallelogram_n4Mul_xx 6 i j

private theorem n4AmbientSpace_par_yy {f : F2Fun 8} (hf : f ∈ n4AmbientSpace) (i j : Fin 4) :
    parallelogramFunctional ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ f = 0 := by
  refine Submodule.span_induction (p := fun u _ => parallelogramFunctional ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ u = 0)
    ?_ (map_zero _) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha => by rw [map_smul, ha, smul_zero]) hf
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (one_mem_affineSubspace 8)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 0)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 1)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 2)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 3)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 4)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 5)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 6)
  · exact parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 7)
  · exact parallelogram_n4Mul_yy 0 i j
  · exact parallelogram_n4Mul_yy 1 i j
  · exact parallelogram_n4Mul_yy 2 i j
  · exact parallelogram_n4Mul_yy 3 i j
  · exact parallelogram_n4Mul_yy 4 i j
  · exact parallelogram_n4Mul_yy 5 i j
  · exact parallelogram_n4Mul_yy 6 i j

private theorem n4AmbientSpace_par_hank {f : F2Fun 8} (hf : f ∈ n4AmbientSpace)
    (i₁ j₁ i₂ j₂ : Fin 4) (hsum : i₁.val + j₁.val = i₂.val + j₂.val) :
    parallelogramFunctional ⟨i₁.val, by omega⟩ ⟨4 + j₁.val, by omega⟩ f =
    parallelogramFunctional ⟨i₂.val, by omega⟩ ⟨4 + j₂.val, by omega⟩ f := by
  refine Submodule.span_induction (p := fun u _ =>
      parallelogramFunctional ⟨i₁.val, by omega⟩ ⟨4 + j₁.val, by omega⟩ u =
      parallelogramFunctional ⟨i₂.val, by omega⟩ ⟨4 + j₂.val, by omega⟩ u)
    ?_ (by simp) (fun _ _ _ _ ha hb => by rw [map_add, map_add, ha, hb])
    (fun _ _ _ ha => by rw [map_smul, map_smul, ha]) hf
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · change parallelogramFunctional _ _ 1 = parallelogramFunctional _ _ 1
    rw [parallelogramFunctional_eq_zero_of_affine _ _ (one_mem_affineSubspace 8),
        parallelogramFunctional_eq_zero_of_affine _ _ (one_mem_affineSubspace 8)]
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x 0)) = parallelogramFunctional _ _ (fun x => boolToZ2 (x 0))
    rw [parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 0),
        parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 0)]
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x 1)) = parallelogramFunctional _ _ (fun x => boolToZ2 (x 1))
    rw [parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 1),
        parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 1)]
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x 2)) = parallelogramFunctional _ _ (fun x => boolToZ2 (x 2))
    rw [parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 2),
        parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 2)]
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x 3)) = parallelogramFunctional _ _ (fun x => boolToZ2 (x 3))
    rw [parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 3),
        parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 3)]
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x 4)) = parallelogramFunctional _ _ (fun x => boolToZ2 (x 4))
    rw [parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 4),
        parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 4)]
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x 5)) = parallelogramFunctional _ _ (fun x => boolToZ2 (x 5))
    rw [parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 5),
        parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 5)]
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x 6)) = parallelogramFunctional _ _ (fun x => boolToZ2 (x 6))
    rw [parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 6),
        parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 6)]
  · change parallelogramFunctional _ _ (fun x => boolToZ2 (x 7)) = parallelogramFunctional _ _ (fun x => boolToZ2 (x 7))
    rw [parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 7),
        parallelogramFunctional_eq_zero_of_affine _ _ (coord_mem_affineSubspace 8 7)]
  · change parallelogramFunctional _ _ (n4Mul 0) = parallelogramFunctional _ _ (n4Mul 0)
    rw [parallelogram_n4Mul_xy, parallelogram_n4Mul_xy, hsum]
  · change parallelogramFunctional _ _ (n4Mul 1) = parallelogramFunctional _ _ (n4Mul 1)
    rw [parallelogram_n4Mul_xy, parallelogram_n4Mul_xy, hsum]
  · change parallelogramFunctional _ _ (n4Mul 2) = parallelogramFunctional _ _ (n4Mul 2)
    rw [parallelogram_n4Mul_xy, parallelogram_n4Mul_xy, hsum]
  · change parallelogramFunctional _ _ (n4Mul 3) = parallelogramFunctional _ _ (n4Mul 3)
    rw [parallelogram_n4Mul_xy, parallelogram_n4Mul_xy, hsum]
  · change parallelogramFunctional _ _ (n4Mul 4) = parallelogramFunctional _ _ (n4Mul 4)
    rw [parallelogram_n4Mul_xy, parallelogram_n4Mul_xy, hsum]
  · change parallelogramFunctional _ _ (n4Mul 5) = parallelogramFunctional _ _ (n4Mul 5)
    rw [parallelogram_n4Mul_xy, parallelogram_n4Mul_xy, hsum]
  · change parallelogramFunctional _ _ (n4Mul 6) = parallelogramFunctional _ _ (n4Mul 6)
    rw [parallelogram_n4Mul_xy, parallelogram_n4Mul_xy, hsum]

private theorem n4_lin_mul_lin_closure (lf lg : ℕ) (hlf : lf < 256) (hlg : lg < 256)
    (hmem : n4LinPart lf * n4LinPart lg ∈ n4AmbientSpace) :
    n4LinPart lf * n4LinPart lg ∈ n4RationalSpace := by
  have hxx : ∀ f ∈ n4AmbientSpace, ∀ i j : Fin 4,
      parallelogramFunctional ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ f = 0 :=
    fun _ hf i j => n4AmbientSpace_par_xx hf i j
  have hyy : ∀ f ∈ n4AmbientSpace, ∀ i j : Fin 4,
      parallelogramFunctional ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ f = 0 :=
    fun _ hf i j => n4AmbientSpace_par_yy hf i j
  have hhank : ∀ f ∈ n4AmbientSpace, ∀ i₁ j₁ i₂ j₂ : Fin 4, i₁.val + j₁.val = i₂.val + j₂.val →
      parallelogramFunctional ⟨i₁.val, by omega⟩ ⟨4 + j₁.val, by omega⟩ f =
      parallelogramFunctional ⟨i₂.val, by omega⟩ ⟨4 + j₂.val, by omega⟩ f :=
    fun _ hf i₁ j₁ i₂ j₂ hs => n4AmbientSpace_par_hank hf i₁ j₁ i₂ j₂ hs
  -- Compute `parallelogramFunctional a b (n4LinPart lf * n4LinPart lg)`!
  have hlin_eval : ∀ (l : ℕ) (k : Fin 8), n4LinPart l (basisVec k) + n4LinPart l (fun _ => false) =
      boolToZ2 (l.testBit k.val) := fun l k => by
    unfold n4LinPart
    have hz : (∑ j : Fin 8, if l.testBit j.val = true then boolToZ2 false else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by split_ifs <;> rfl
    rw [hz, add_zero]
    have hterm : ∀ j : Fin 8, (if l.testBit j.val = true then boolToZ2 (basisVec k j) else 0) =
        if j = k then boolToZ2 (l.testBit k.val) else 0 := fun j => by
      by_cases hjk : j = k
      · subst hjk; simp only [basisVec, ↓reduceIte]; cases l.testBit j.val <;> rfl
      · simp [basisVec, hjk, boolToZ2]
    simp_rw [hterm]; simp
  have hpar : ∀ a b : Fin 8,
      parallelogramFunctional a b (n4LinPart lf * n4LinPart lg) =
        boolToZ2 (lf.testBit a.val) * boolToZ2 (lg.testBit b.val) +
        boolToZ2 (lf.testBit b.val) * boolToZ2 (lg.testBit a.val) := fun a b => by
    rw [parallelogramFunctional_aff_mul_aff a b (n4LinPart_mem_aff lf) (n4LinPart_mem_aff lg),
      hlin_eval lf a, hlin_eval lg b, hlin_eval lf b, hlin_eval lg a]
  -- Split `lf = (ux, uy)` and `lg = (wx, wy)` into low 4 bits and high 4 bits!
  let ux := lf % 16; let uy := lf / 16
  let wx := lg % 16; let wy := lg / 16
  have hux_lt : ux < 16 := Nat.mod_lt _ (by decide)
  have huy_lt : uy < 16 := by omega
  have hwx_lt : wx < 16 := Nat.mod_lt _ (by decide)
  have hwy_lt : wy < 16 := by omega
  have hbit_lo : ∀ (n : ℕ) (i : Fin 4), n.testBit i.val = (n % 16).testBit i.val := fun n i => by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]; simp [i.isLt]
  have hbit_hi : ∀ (n : ℕ) (i : Fin 4), n.testBit (4 + i.val) = (n / 16).testBit i.val := fun n i => by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_div_two_pow, add_comm]
  -- Linear dependence of `(ux, wx)` from `hxx` and `(uy, wy)` from `hyy`:
  have hdep_x : ux = 0 ∨ wx = 0 ∨ ux = wx := by
    have h0 : ∀ i j : Fin 4,
        boolToZ2 (ux.testBit i.val) * boolToZ2 (wx.testBit j.val) +
        boolToZ2 (ux.testBit j.val) * boolToZ2 (wx.testBit i.val) = 0 := fun i j => by
      have h := hxx _ hmem i j
      rw [hpar, hbit_lo lf i, hbit_lo lg j, hbit_lo lf j, hbit_lo lg i] at h
      exact h
    by_cases h1 : ux = 0
    · exact Or.inl h1
    · by_cases h2 : wx = 0
      · exact Or.inr (Or.inl h2)
      · right; right
        -- Pick a bit `i` where `ux` is 1, and a bit `j` where `wx` is 1.
        have hi_ex : ∃ i : Fin 4, ux.testBit i.val = true := by
          by_contra hall; push Not at hall
          apply h1; apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < 4
          · simpa using hall ⟨t, ht⟩
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hux_lt (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega))),
                Nat.zero_testBit]
        have hj_ex : ∃ j : Fin 4, wx.testBit j.val = true := by
          by_contra hall; push Not at hall
          apply h2; apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < 4
          · simpa using hall ⟨t, ht⟩
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hwx_lt (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega))),
                Nat.zero_testBit]
        rcases hi_ex with ⟨i, hi⟩; rcases hj_ex with ⟨j, hj⟩
        have hwij : wx.testBit i.val = true := by
          have h := h0 i j; rw [hi, hj] at h
          cases hwi : wx.testBit i.val
          · cases huj : ux.testBit j.val <;> simp [hwi, huj, boolToZ2] at h
            -- If `ux.testBit j = false` and `wx.testBit i = false`, `1*1 + 0*0 = 1 ≠ 0`!
          · rfl
        apply Nat.eq_of_testBit_eq; intro t
        by_cases ht : t < 4
        · have h := h0 i ⟨t, ht⟩
          rw [hi, hwij] at h
          cases hut : ux.testBit t <;> cases hwt : wx.testBit t <;> simp [hut, hwt, boolToZ2] at h ⊢
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hux_lt (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hwx_lt (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)))]
  have hdep_y : uy = 0 ∨ wy = 0 ∨ uy = wy := by
    have h0 : ∀ i j : Fin 4,
        boolToZ2 (uy.testBit i.val) * boolToZ2 (wy.testBit j.val) +
        boolToZ2 (uy.testBit j.val) * boolToZ2 (wy.testBit i.val) = 0 := fun i j => by
      have h := hyy _ hmem i j
      rw [hpar, hbit_hi lf i, hbit_hi lg j, hbit_hi lf j, hbit_hi lg i] at h
      exact h
    by_cases h1 : uy = 0
    · exact Or.inl h1
    · by_cases h2 : wy = 0
      · exact Or.inr (Or.inl h2)
      · right; right
        have hi_ex : ∃ i : Fin 4, uy.testBit i.val = true := by
          by_contra hall; push Not at hall
          apply h1; apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < 4
          · simpa using hall ⟨t, ht⟩
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le huy_lt (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega))),
                Nat.zero_testBit]
        have hj_ex : ∃ j : Fin 4, wy.testBit j.val = true := by
          by_contra hall; push Not at hall
          apply h2; apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < 4
          · simpa using hall ⟨t, ht⟩
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hwy_lt (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega))),
                Nat.zero_testBit]
        rcases hi_ex with ⟨i, hi⟩; rcases hj_ex with ⟨j, hj⟩
        have hwij : wy.testBit i.val = true := by
          have h := h0 i j; rw [hi, hj] at h
          cases hwi : wy.testBit i.val
          · cases huj : uy.testBit j.val <;> simp [hwi, huj, boolToZ2] at h
          · rfl
        apply Nat.eq_of_testBit_eq; intro t
        by_cases ht : t < 4
        · have h := h0 i ⟨t, ht⟩
          rw [hi, hwij] at h
          cases hut : uy.testBit t <;> cases hwt : wy.testBit t <;> simp [hut, hwt, boolToZ2] at h ⊢
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le huy_lt (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hwy_lt (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)))]
  -- Helper: any pure-x times pure-y product `(n4LinPart a * n4LinPart (16 * b))` satisfying Hankel lies in `n4RationalSpace`!
  have hpure : ∀ (a b : ℕ), a < 16 → b < 16 →
      (∀ i₁ j₁ i₂ j₂ : Fin 4, i₁.val + j₁.val = i₂.val + j₂.val →
        boolToZ2 (a.testBit i₁.val) * boolToZ2 (b.testBit j₁.val) =
        boolToZ2 (a.testBit i₂.val) * boolToZ2 (b.testBit j₂.val)) →
      n4LinPart a * n4LinPart (16 * b) ∈ n4RationalSpace := fun a b ha hb hhk => by
    have hhk_bool : ∀ i₁ j₁ i₂ j₂ : Fin 4, i₁.val + j₁.val = i₂.val + j₂.val →
        (a.testBit i₁.val && b.testBit j₁.val) = (a.testBit i₂.val && b.testBit j₂.val) := by
      intro i₁ j₁ i₂ j₂ hs
      have h := hhk i₁ j₁ i₂ j₂ hs
      rw [← boolToZ2_and_sc, ← boolToZ2_and_sc] at h
      cases h1 : (a.testBit i₁.val && b.testBit j₁.val) <;>
        cases h2 : (a.testBit i₂.val && b.testBit j₂.val) <;> simp [h1, h2, boolToZ2] at h ⊢
    rcases n4_factC_hankel ⟨a, ha⟩ ⟨b, hb⟩ hhk_bool with ha0 | hb0 | ⟨ha1, hb1⟩ | ⟨ha8, hb8⟩ | ⟨ha15, hb15⟩
    · dsimp only at ha0
      have : n4LinPart a = 0 := by rw [ha0]; funext x; simp [n4LinPart]
      rw [this, zero_mul]; exact Submodule.zero_mem _
    · dsimp only at hb0
      have : n4LinPart (16 * b) = 0 := by rw [hb0]; funext x; simp [n4LinPart]
      rw [this, mul_zero]; exact Submodule.zero_mem _
    · dsimp only at ha1 hb1
      rw [ha1, hb1, n4LinPart_1_eq, n4LinPart_16_eq, ← n4QuadPart_1_eq]; exact n4QuadPart_mem_rat 1
    · dsimp only at ha8 hb8
      rw [ha8, hb8, n4LinPart_8_eq, n4LinPart_128_eq, ← n4QuadPart_2_eq]; exact n4QuadPart_mem_rat 2
    · dsimp only at ha15 hb15
      rw [ha15, hb15, n4LinPart_15_eq, n4LinPart_240_eq, ← n4QuadPart_4_eq]; exact n4QuadPart_mem_rat 4
  -- Split `n4LinPart n = n4LinPart (n % 16) + n4LinPart (16 * (n / 16))`.
  have hsplit_lin : ∀ n : ℕ, n4LinPart n = n4LinPart (n % 16) + n4LinPart (16 * (n / 16)) := fun n => by
    funext x; unfold n4LinPart
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < 4
    · have h1 := hbit_lo n ⟨k.val, hk⟩
      have h2 : (16 * (n / 16)).testBit k.val = false := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [show ¬ (4 ≤ k.val) by omega]
      rw [h1, h2]; simp
    · have h1 : (n % 16).testBit k.val = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt n (by decide))
          (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)))
      have h2 : (16 * (n / 16)).testBit k.val = n.testBit k.val := by
        have hk4 : k.val = 4 + (k.val - 4) := by omega
        rw [hk4, hbit_hi n ⟨k.val - 4, by omega⟩, show (16 : ℕ) = 2 ^ 4 by decide, mul_comm,
          ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp
      rw [h1, h2]; simp
  have hsq_rat : ∀ a : ℕ, n4LinPart a * n4LinPart a ∈ n4RationalSpace := fun a => by
    rw [f2fun_mul_self]; exact affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff a)
  have hzero_lin : n4LinPart 0 = 0 := by funext x; simp [n4LinPart]
  have hhk_xy : ∀ i₁ j₁ i₂ j₂ : Fin 4, i₁.val + j₁.val = i₂.val + j₂.val →
      boolToZ2 (ux.testBit i₁.val) * boolToZ2 (wy.testBit j₁.val) +
      boolToZ2 (wx.testBit i₁.val) * boolToZ2 (uy.testBit j₁.val) =
      boolToZ2 (ux.testBit i₂.val) * boolToZ2 (wy.testBit j₂.val) +
      boolToZ2 (wx.testBit i₂.val) * boolToZ2 (uy.testBit j₂.val) := fun i₁ j₁ i₂ j₂ hs => by
    have h := hhank _ hmem i₁ j₁ i₂ j₂ hs
    rw [hpar, hpar, hbit_lo lf i₁, hbit_hi lg j₁, hbit_hi lf j₁, hbit_lo lg i₁,
      hbit_lo lf i₂, hbit_hi lg j₂, hbit_hi lf j₂, hbit_lo lg i₂] at h
    simpa [mul_comm] using h
  rw [hsplit_lin lf, hsplit_lin lg]
  change (n4LinPart ux + n4LinPart (16 * uy)) * (n4LinPart wx + n4LinPart (16 * wy)) ∈ n4RationalSpace
  rcases hdep_x with hux0 | hwx0 | huxwx <;> rcases hdep_y with huy0 | hwy0 | huywy
  · simp [hux0, huy0, hzero_lin]
  · simp only [hux0, hwy0, hzero_lin, zero_add, add_zero, mul_comm (n4LinPart (16 * uy))]
    refine hpure wx uy hwx_lt huy_lt fun i₁ j₁ i₂ j₂ hs => ?_
    simpa [hux0, hwy0, boolToZ2] using hhk_xy i₁ j₁ i₂ j₂ hs
  · rw [hux0, huywy, hzero_lin, zero_add, mul_add]
    refine Submodule.add_mem _ ?_ (hsq_rat (16 * wy))
    rw [mul_comm]
    refine hpure wx wy hwx_lt hwy_lt fun i₁ j₁ i₂ j₂ hs => ?_
    simpa [hux0, huywy, boolToZ2] using hhk_xy i₁ j₁ i₂ j₂ hs
  · simp only [hwx0, huy0, hzero_lin, zero_add, add_zero]
    refine hpure ux wy hux_lt hwy_lt fun i₁ j₁ i₂ j₂ hs => ?_
    simpa [hwx0, huy0, boolToZ2] using hhk_xy i₁ j₁ i₂ j₂ hs
  · simp [hwx0, hwy0, hzero_lin]
  · rw [hwx0, huywy, hzero_lin, zero_add, add_mul]
    refine Submodule.add_mem _ ?_ (hsq_rat (16 * wy))
    refine hpure ux wy hux_lt hwy_lt fun i₁ j₁ i₂ j₂ hs => ?_
    simpa [hwx0, huywy, boolToZ2] using hhk_xy i₁ j₁ i₂ j₂ hs
  · rw [huxwx, huy0, hzero_lin, add_zero, mul_add]
    refine Submodule.add_mem _ (hsq_rat wx) ?_
    refine hpure wx wy hwx_lt hwy_lt fun i₁ j₁ i₂ j₂ hs => ?_
    simpa [huxwx, huy0, boolToZ2] using hhk_xy i₁ j₁ i₂ j₂ hs
  · rw [huxwx, hwy0, hzero_lin, add_zero, add_mul]
    refine Submodule.add_mem _ (hsq_rat wx) ?_
    rw [mul_comm]
    refine hpure wx uy hwx_lt huy_lt fun i₁ j₁ i₂ j₂ hs => ?_
    simpa [huxwx, hwy0, boolToZ2] using hhk_xy i₁ j₁ i₂ j₂ hs
  · rw [huxwx, huywy, f2fun_mul_self]
    exact Submodule.add_mem _ (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff wx))
      (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff (16 * wy)))

private theorem n4_quad_mul_lin_closure (q l lf lg : ℕ) (hq : q < 8) (hqne : q ≠ 0) (hl : l < 256)
    (hsum_amb : n4QuadPart q * n4LinPart l + n4LinPart lf * n4LinPart lg ∈ n4AmbientSpace) :
    n4QuadPart q * n4LinPart l ∈ n4RationalSpace := by
  have hsum_p2 : n4QuadPart q * n4LinPart l + n4LinPart lf * n4LinPart lg ∈ polySubspace 8 2 :=
    n4AmbientSpace_le_polySubspace2 hsum_amb
  have hll_p2 : n4LinPart lf * n4LinPart lg ∈ polySubspace 8 2 :=
    polySubspace_mul_mem_eq
      (by rw [polySubspace_one_eq_affineSubspace]; exact n4LinPart_mem_aff lf)
      (by rw [polySubspace_one_eq_affineSubspace]; exact n4LinPart_mem_aff lg) (by decide)
  have hql_p2 : n4QuadPart q * n4LinPart l ∈ polySubspace 8 2 := by
    have heq : n4QuadPart q * n4LinPart l =
        (n4QuadPart q * n4LinPart l + n4LinPart lf * n4LinPart lg) + n4LinPart lf * n4LinPart lg := by
      rw [add_assoc, f2fun_add_self, add_zero]
    rw [heq]; exact Submodule.add_mem _ hsum_p2 hll_p2
  have hall : (n4FactBTriples.all fun t => !n4Deg3QL q l t.1 t.2.1 t.2.2) = true := by
    rw [List.all_eq_true]
    intro t ht
    rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, rfl⟩
    have hlt := list_all_getElem_decide_sc n4_factB_triples_lt idx hidx
    have hcard : 2 < ({n4FactBTriples[idx].1, n4FactBTriples[idx].2.1, n4FactBTriples[idx].2.2} : Finset (Fin 8)).card := by
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hlt.1, ne_of_lt (lt_trans hlt.1 hlt.2)]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt hlt.2]), Finset.card_singleton]
      decide
    have h0 : anfCoeffAt ({n4FactBTriples[idx].1, n4FactBTriples[idx].2.1, n4FactBTriples[idx].2.2} : Finset (Fin 8))
        (n4QuadPart q * n4LinPart l) = 0 := by
      rw [← boolFunToZ2_f2ToBool (n4QuadPart q * n4LinPart l)]
      exact anfCoeffAt_eq_zero_of_f2Degree_le hcard ((mem_polySubspace_iff_f2Degree_le _).mp hql_p2)
    rw [anfCoeffAt_triple_ql q l hq _ _ _ hlt.1 hlt.2] at h0
    cases hb : n4Deg3QL q l n4FactBTriples[idx].1 n4FactBTriples[idx].2.1 n4FactBTriples[idx].2.2
    · rfl
    · rw [hb] at h0; cases h0
  exact n4_factB_allowed_mem_rat q l hq hqne (n4_factB_check q l hq hl hqne hall)

private theorem f2fun_expand_00 (Lf Lg Cf Cg : F2Fun 8) :
    (0 + Lf + Cf) * (0 + Lg + Cg) = Lf * Lg + (Lf * Cg + Cf * Lg + Cf * Cg) := by
  ring

private theorem f2fun_expand_0q (Qg Lf Lg Cf Cg : F2Fun 8) :
    (0 + Lf + Cf) * (Qg + Lg + Cg) = (Qg * Lf + Lf * Lg) + (Qg * Cf + Lf * Cg + Cf * Lg + Cf * Cg) := by
  ring

private theorem f2fun_expand_q0 (Qf Lf Lg Cf Cg : F2Fun 8) :
    (Qf + Lf + Cf) * (0 + Lg + Cg) = (Qf * Lg + Lf * Lg) + (Qf * Cg + Lf * Cg + Cf * Lg + Cf * Cg) := by
  ring

private theorem f2fun_expand_qq (Q Lf Lg Cf Cg : F2Fun 8) :
    (Q + Lf + Cf) * (Q + Lg + Cg) =
      (Q * (Lf + Lg) + Lf * Lg) + (Q + Q * Cf + Q * Cg + Lf * Cg + Cf * Lg + Cf * Cg) := by
  calc (Q + Lf + Cf) * (Q + Lg + Cg)
      = (Q * Q) + Q * (Lf + Lg) + Lf * Lg + Q * Cf + Q * Cg + Lf * Cg + Cf * Lg + Cf * Cg := by ring
    _ = (Q * (Lf + Lg) + Lf * Lg) + (Q + Q * Cf + Q * Cg + Lf * Cg + Cf * Lg + Cf * Cg) := by
      rw [f2fun_mul_self]; ring

private theorem f2fun_expand_q1q2 (Qf Qg Lf Lg Cf Cg : F2Fun 8) :
    Qf * Qg = (Qf + Lf + Cf) * (Qg + Lg + Cg) + (Qf * (Lg + Cg) + (Lf + Cf) * Qg + (Lf + Cf) * (Lg + Cg)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  funext x
  simp only [Pi.add_apply, Pi.mul_apply]
  have h : (Qf x + Lf x + Cf x) * (Qg x + Lg x + Cg x) +
      (Qf x * (Lg x + Cg x) + (Lf x + Cf x) * Qg x + (Lf x + Cf x) * (Lg x + Cg x)) =
      Qf x * Qg x + (2 : ZMod 2) * (Qf x * (Lg x + Cg x) + (Lf x + Cf x) * Qg x + (Lf x + Cf x) * (Lg x + Cg x)) := by ring
  rw [h, h2, zero_mul, add_zero]

/-- **Rational-Place Product Closure (`n4_rational_closure`):**
For ANY `f, g ∈ n4RationalSpace`, if `f * g ∈ n4AmbientSpace`, then `f * g ∈ n4RationalSpace`! -/
theorem n4_rational_closure {f g : F2Fun 8}
    (hf : f ∈ n4RationalSpace) (hg : g ∈ n4RationalSpace) (hfg : f * g ∈ n4AmbientSpace) :
    f * g ∈ n4RationalSpace := by
  obtain ⟨qf, lf, cf, hqf, hlf, _, rfl⟩ := mem_n4RationalSpace_iff_exists_qlc.mp hf
  obtain ⟨qg, lg, cg, hqg, hlg, _, rfl⟩ := mem_n4RationalSpace_iff_exists_qlc.mp hg
  let Cf : F2Fun 8 := if cf % 2 == 1 then 1 else 0
  let Cg : F2Fun 8 := if cg % 2 == 1 then 1 else 0
  have hCf_aff : Cf ∈ affineSubspace 8 := by
    dsimp [Cf]; split_ifs
    · exact one_mem_affineSubspace 8
    · exact Submodule.zero_mem _
  have hCg_aff : Cg ∈ affineSubspace 8 := by
    dsimp [Cg]; split_ifs
    · exact one_mem_affineSubspace 8
    · exact Submodule.zero_mem _
  have hLf_aff : n4LinPart lf + Cf ∈ affineSubspace 8 := Submodule.add_mem _ (n4LinPart_mem_aff lf) hCf_aff
  have hLg_aff : n4LinPart lg + Cg ∈ affineSubspace 8 := Submodule.add_mem _ (n4LinPart_mem_aff lg) hCg_aff
  have hQf_p2 : n4QuadPart qf ∈ polySubspace 8 2 := n4AmbientSpace_le_polySubspace2 (n4RationalSpace_le_n4AmbientSpace (n4QuadPart_mem_rat qf))
  have hQg_p2 : n4QuadPart qg ∈ polySubspace 8 2 := n4AmbientSpace_le_polySubspace2 (n4RationalSpace_le_n4AmbientSpace (n4QuadPart_mem_rat qg))
  have hLf_p1 : n4LinPart lf + Cf ∈ polySubspace 8 1 := by rwa [polySubspace_one_eq_affineSubspace]
  have hLg_p1 : n4LinPart lg + Cg ∈ polySubspace 8 1 := by rwa [polySubspace_one_eq_affineSubspace]
  have hmul_aff_c : ∀ (u : F2Fun 8) (c : ℕ), u ∈ n4RationalSpace →
      u * (if c % 2 == 1 then (1 : F2Fun 8) else 0) ∈ n4RationalSpace := fun u c hu => by
    split_ifs
    · simpa using hu
    · simp
  have hlin_xor : n4LinPart lf + n4LinPart lg = n4LinPart (lf ^^^ lg) := by
    funext x; unfold n4LinPart
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.testBit_xor]
    cases lf.testBit k.val <;> cases lg.testBit k.val <;> simp [z2_add_self_b256]
  have hxor_lt : lf ^^^ lg < 256 := Nat.xor_lt_two_pow (n := 8) hlf hlg
  have hq0 : n4QuadPart 0 = 0 := by funext x; simp [n4QuadPart]
  by_cases hqf0 : qf = 0
  · subst hqf0
    by_cases hqg0 : qg = 0
    · subst hqg0
      have hexp : n4RatElem 0 lf cf * n4RatElem 0 lg cg =
          n4LinPart lf * n4LinPart lg + (n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg) := by
        change (n4QuadPart 0 + n4LinPart lf + Cf) * (n4QuadPart 0 + n4LinPart lg + Cg) = _
        rw [hq0]; exact f2fun_expand_00 _ _ _ _
      have htail : n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg ∈ n4RationalSpace :=
        Submodule.add_mem _ (Submodule.add_mem _
          (hmul_aff_c _ cg (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff lf)))
          (by rw [mul_comm]; exact hmul_aff_c _ cf (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff lg))))
          (hmul_aff_c _ cg (affineSubspace_eight_le_n4RationalSpace hCf_aff))
      have hll_amb : n4LinPart lf * n4LinPart lg ∈ n4AmbientSpace := by
        have h1 : n4LinPart lf * n4LinPart lg =
            n4RatElem 0 lf cf * n4RatElem 0 lg cg + (n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg) := by
          rw [hexp, add_assoc, f2fun_add_self, add_zero]
        rw [h1]; exact Submodule.add_mem _ hfg (n4RationalSpace_le_n4AmbientSpace htail)
      rw [hexp]
      exact Submodule.add_mem _ (n4_lin_mul_lin_closure lf lg hlf hlg hll_amb) htail
    · have hexp : n4RatElem 0 lf cf * n4RatElem qg lg cg =
          (n4QuadPart qg * n4LinPart lf + n4LinPart lf * n4LinPart lg) +
          (n4QuadPart qg * Cf + n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg) := by
        change (n4QuadPart 0 + n4LinPart lf + Cf) * (n4QuadPart qg + n4LinPart lg + Cg) = _
        rw [hq0]; exact f2fun_expand_0q _ _ _ _ _
      have htail : n4QuadPart qg * Cf + n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg ∈ n4RationalSpace :=
        Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (hmul_aff_c _ cf (n4QuadPart_mem_rat qg))
          (hmul_aff_c _ cg (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff lf))))
          (by rw [mul_comm]; exact hmul_aff_c _ cf (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff lg))))
          (hmul_aff_c _ cg (affineSubspace_eight_le_n4RationalSpace hCf_aff))
      have hcore_amb : n4QuadPart qg * n4LinPart lf + n4LinPart lf * n4LinPart lg ∈ n4AmbientSpace := by
        have h1 : n4QuadPart qg * n4LinPart lf + n4LinPart lf * n4LinPart lg =
            n4RatElem 0 lf cf * n4RatElem qg lg cg +
            (n4QuadPart qg * Cf + n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg) := by
          rw [hexp, add_assoc, f2fun_add_self, add_zero]
        rw [h1]; exact Submodule.add_mem _ hfg (n4RationalSpace_le_n4AmbientSpace htail)
      have hql_rat := n4_quad_mul_lin_closure qg lf lf lg hqg hqg0 hlf hcore_amb
      have hll_amb : n4LinPart lf * n4LinPart lg ∈ n4AmbientSpace := by
        have h1 : n4LinPart lf * n4LinPart lg =
            (n4QuadPart qg * n4LinPart lf + n4LinPart lf * n4LinPart lg) + n4QuadPart qg * n4LinPart lf := by
          rw [add_comm (n4QuadPart qg * n4LinPart lf), add_assoc, f2fun_add_self, add_zero]
        rw [h1]; exact Submodule.add_mem _ hcore_amb (n4RationalSpace_le_n4AmbientSpace hql_rat)
      rw [hexp]
      exact Submodule.add_mem _ (Submodule.add_mem _ hql_rat (n4_lin_mul_lin_closure lf lg hlf hlg hll_amb)) htail
  · by_cases hqg0 : qg = 0
    · subst hqg0
      have hexp : n4RatElem qf lf cf * n4RatElem 0 lg cg =
          (n4QuadPart qf * n4LinPart lg + n4LinPart lf * n4LinPart lg) +
          (n4QuadPart qf * Cg + n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg) := by
        change (n4QuadPart qf + n4LinPart lf + Cf) * (n4QuadPart 0 + n4LinPart lg + Cg) = _
        rw [hq0]; exact f2fun_expand_q0 _ _ _ _ _
      have htail : n4QuadPart qf * Cg + n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg ∈ n4RationalSpace :=
        Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (hmul_aff_c _ cg (n4QuadPart_mem_rat qf))
          (hmul_aff_c _ cg (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff lf))))
          (by rw [mul_comm]; exact hmul_aff_c _ cf (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff lg))))
          (hmul_aff_c _ cg (affineSubspace_eight_le_n4RationalSpace hCf_aff))
      have hcore_amb : n4QuadPart qf * n4LinPart lg + n4LinPart lf * n4LinPart lg ∈ n4AmbientSpace := by
        have h1 : n4QuadPart qf * n4LinPart lg + n4LinPart lf * n4LinPart lg =
            n4RatElem qf lf cf * n4RatElem 0 lg cg +
            (n4QuadPart qf * Cg + n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg) := by
          rw [hexp, add_assoc, f2fun_add_self, add_zero]
        rw [h1]; exact Submodule.add_mem _ hfg (n4RationalSpace_le_n4AmbientSpace htail)
      have hql_rat := n4_quad_mul_lin_closure qf lg lf lg hqf hqf0 hlg hcore_amb
      have hll_amb : n4LinPart lf * n4LinPart lg ∈ n4AmbientSpace := by
        have h1 : n4LinPart lf * n4LinPart lg =
            (n4QuadPart qf * n4LinPart lg + n4LinPart lf * n4LinPart lg) + n4QuadPart qf * n4LinPart lg := by
          rw [add_comm (n4QuadPart qf * n4LinPart lg), add_assoc, f2fun_add_self, add_zero]
        rw [h1]; exact Submodule.add_mem _ hcore_amb (n4RationalSpace_le_n4AmbientSpace hql_rat)
      rw [hexp]
      exact Submodule.add_mem _ (Submodule.add_mem _ hql_rat (n4_lin_mul_lin_closure lf lg hlf hlg hll_amb)) htail
    · by_cases hqeq : qf = qg
      · subst hqeq
        have hexp : n4RatElem qf lf cf * n4RatElem qf lg cg =
            (n4QuadPart qf * n4LinPart (lf ^^^ lg) + n4LinPart lf * n4LinPart lg) +
            (n4QuadPart qf + n4QuadPart qf * Cf + n4QuadPart qf * Cg +
             n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg) := by
          change (n4QuadPart qf + n4LinPart lf + Cf) * (n4QuadPart qf + n4LinPart lg + Cg) = _
          rw [← hlin_xor]; exact f2fun_expand_qq _ _ _ _ _
        have htail : n4QuadPart qf + n4QuadPart qf * Cf + n4QuadPart qf * Cg +
            n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg ∈ n4RationalSpace :=
          Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (n4QuadPart_mem_rat qf)
            (hmul_aff_c _ cf (n4QuadPart_mem_rat qf)))
            (hmul_aff_c _ cg (n4QuadPart_mem_rat qf)))
            (hmul_aff_c _ cg (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff lf))))
            (by rw [mul_comm]; exact hmul_aff_c _ cf (affineSubspace_eight_le_n4RationalSpace (n4LinPart_mem_aff lg))))
            (hmul_aff_c _ cg (affineSubspace_eight_le_n4RationalSpace hCf_aff))
        have hcore_amb : n4QuadPart qf * n4LinPart (lf ^^^ lg) + n4LinPart lf * n4LinPart lg ∈ n4AmbientSpace := by
          have h1 : n4QuadPart qf * n4LinPart (lf ^^^ lg) + n4LinPart lf * n4LinPart lg =
              n4RatElem qf lf cf * n4RatElem qf lg cg +
              (n4QuadPart qf + n4QuadPart qf * Cf + n4QuadPart qf * Cg +
               n4LinPart lf * Cg + Cf * n4LinPart lg + Cf * Cg) := by
            rw [hexp, add_assoc, f2fun_add_self, add_zero]
          rw [h1]; exact Submodule.add_mem _ hfg (n4RationalSpace_le_n4AmbientSpace htail)
        have hql_rat := n4_quad_mul_lin_closure qf (lf ^^^ lg) lf lg hqf hqf0 hxor_lt hcore_amb
        have hll_amb : n4LinPart lf * n4LinPart lg ∈ n4AmbientSpace := by
          have h1 : n4LinPart lf * n4LinPart lg =
              (n4QuadPart qf * n4LinPart (lf ^^^ lg) + n4LinPart lf * n4LinPart lg) +
              n4QuadPart qf * n4LinPart (lf ^^^ lg) := by
            rw [add_comm (n4QuadPart qf * n4LinPart (lf ^^^ lg)), add_assoc, f2fun_add_self, add_zero]
          rw [h1]; exact Submodule.add_mem _ hcore_amb (n4RationalSpace_le_n4AmbientSpace hql_rat)
        rw [hexp]
        exact Submodule.add_mem _ (Submodule.add_mem _ hql_rat (n4_lin_mul_lin_closure lf lg hlf hlg hll_amb)) htail
      · exfalso
        have hqq_p3 : n4QuadPart qf * n4QuadPart qg ∈ polySubspace 8 3 := by
          have hr1 : n4QuadPart qf * (n4LinPart lg + Cg) ∈ polySubspace 8 3 :=
            polySubspace_mul_mem_eq hQf_p2 hLg_p1 (by decide)
          have hr2 : (n4LinPart lf + Cf) * n4QuadPart qg ∈ polySubspace 8 3 := by
            rw [mul_comm]; exact polySubspace_mul_mem_eq hQg_p2 hLf_p1 (by decide)
          have hr3 : (n4LinPart lf + Cf) * (n4LinPart lg + Cg) ∈ polySubspace 8 3 :=
            polySubspace_mono (by decide) (polySubspace_mul_mem_eq (c := 2) hLf_p1 hLg_p1 (by decide))
          have hrest : n4QuadPart qf * (n4LinPart lg + Cg) + (n4LinPart lf + Cf) * n4QuadPart qg +
              (n4LinPart lf + Cf) * (n4LinPart lg + Cg) ∈ polySubspace 8 3 :=
            Submodule.add_mem (polySubspace 8 3) (Submodule.add_mem (polySubspace 8 3) hr1 hr2) hr3
          have hfg_p3 : n4RatElem qf lf cf * n4RatElem qg lg cg ∈ polySubspace 8 3 :=
            polySubspace_mono (by decide) (n4AmbientSpace_le_polySubspace2 hfg)
          have heq : n4QuadPart qf * n4QuadPart qg =
              n4RatElem qf lf cf * n4RatElem qg lg cg +
              (n4QuadPart qf * (n4LinPart lg + Cg) + (n4LinPart lf + Cf) * n4QuadPart qg +
               (n4LinPart lf + Cf) * (n4LinPart lg + Cg)) :=
            f2fun_expand_q1q2 _ _ _ _ _ _
          rw [heq]; exact Submodule.add_mem (polySubspace 8 3) hfg_p3 hrest
        have h1 := cubeSum4_eq_zero_of_poly3 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hqq_p3
        have h2 := cubeSum4_eq_zero_of_poly3 0 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hqq_p3
        have h3 := cubeSum4_eq_zero_of_poly3 1 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hqq_p3
        rcases n4_factA_check qf qg hqf hqg hqf0 hqg0 hqeq with hc1 | hc2 | hc3
        · exact hc1 h1
        · exact hc2 h2
        · exact hc3 h3

/-! ### 1.4 90-Direction Affine Zero-Locus Pfaffian Certificate & `MC(Mul₄) = 9 > 8` -/

-- (The 90 directions `n4Dirs`, 112 lookup chunks `n4LookupChunks`, and kernel-verified certs
--  `n4Dirs_all_valid`, `n4DirQMask_all_valid`, `n4Lookup_all_zero` are imported from `SecpMC257Shard15`.)

/-- Affine subspace parameterization `t ↦ b ⊕ ⨁_{i : t_i = 1} vs[i]` inside `ℕ`. -/
def affVec8 (d b : ℕ) (vs : List ℕ) (t : Fin d → Bool) : ℕ :=
  (List.finRange d).foldl (fun acc i => if t i then acc ^^^ vs.getD i.val 0 else acc) b

/-- Affine map `(Fin d → Bool) → (Fin 8 → Bool)` associated to `(b, vs)`. -/
def affMap8 (d b : ℕ) (vs : List ℕ) (t : Fin d → Bool) : Fin 8 → Bool :=
  encodeNat 8 (affVec8 d b vs t)

private theorem affVec8_testBit_aux {d : ℕ} :
    ∀ (l : List (Fin d)) (acc : ℕ) (vs : List ℕ) (t : Fin d → Bool) (k : ℕ),
      boolToZ2 ((l.foldl (fun a i => if t i then a ^^^ vs.getD i.val 0 else a) acc).testBit k) =
      boolToZ2 (acc.testBit k) +
      (l.map fun i => if t i then boolToZ2 ((vs.getD i.val 0).testBit k) else 0).sum
  | [], acc, _, _, k => by simp
  | i :: rest, acc, vs, t, k => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [affVec8_testBit_aux rest]
      cases t i
      · simp
      · simp only [↓reduceIte, Nat.testBit_xor, boolToZ2_xor_sc]; ring

private theorem affMap8_affine (d b : ℕ) (vs : List ℕ) (k : Fin 8) :
    (fun t : Fin d → Bool => boolToZ2 (affMap8 d b vs t k)) ∈ affineSubspace d := by
  have heq : (fun t : Fin d → Bool => boolToZ2 (affMap8 d b vs t k)) =
      boolToZ2 (b.testBit k.val) • (1 : F2Fun d) +
      ∑ i : Fin d, boolToZ2 ((vs.getD i.val 0).testBit k.val) • coordFn i := by
    funext t
    unfold affMap8 encodeNat affVec8
    rw [affVec8_testBit_aux (List.finRange d) b vs t k.val]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Finset.sum_apply, coordFn]
    congr 1
    rw [Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    cases t i <;> simp [boolToZ2]
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem_affineSubspace d))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coordFn_mem_affine i))

private theorem affVec8_zero (d b : ℕ) (vs : List ℕ) :
    affVec8 d b vs (fun _ => false) = b := by
  unfold affVec8
  have h : ∀ (l : List (Fin d)) (acc : ℕ),
      l.foldl (fun a i => if (false : Bool) then a ^^^ vs.getD i.val 0 else a) acc = acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons _ tl ih => intro acc; exact ih acc
  exact h (List.finRange d) b

private theorem affVec8_basis (d b : ℕ) (vs : List ℕ) (i : Fin d) :
    affVec8 d b vs (basisVec i) = b ^^^ vs.getD i.val 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have h1 := affVec8_testBit_aux (List.finRange d) b vs (basisVec i) k
  have hsum : ((List.finRange d).map fun j => if basisVec i j then boolToZ2 ((vs.getD j.val 0).testBit k) else 0).sum =
      boolToZ2 ((vs.getD i.val 0).testBit k) := by
    rw [← Fin.sum_univ_def]
    have ht : ∀ j : Fin d, (if basisVec i j = true then boolToZ2 ((vs.getD j.val 0).testBit k) else 0) =
        if j = i then boolToZ2 ((vs.getD i.val 0).testBit k) else 0 := fun j => by
      by_cases h : j = i
      · subst h; simp [basisVec]
      · simp [basisVec, h]
    simp_rw [ht]; simp
  rw [hsum, ← boolToZ2_xor_sc, ← Nat.testBit_xor] at h1
  change boolToZ2 ((affVec8 d b vs (basisVec i)).testBit k) = _ at h1
  have hinj : ∀ x y : Bool, boolToZ2 x = boolToZ2 y → x = y := by decide
  exact hinj _ _ h1

private theorem affVec8_basis2 (d b : ℕ) (vs : List ℕ) (i j : Fin d) (hij : i ≠ j) :
    affVec8 d b vs (basisVec2 i j) = b ^^^ vs.getD i.val 0 ^^^ vs.getD j.val 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have h1 := affVec8_testBit_aux (List.finRange d) b vs (basisVec2 i j) k
  have hsum : ((List.finRange d).map fun t => if basisVec2 i j t then boolToZ2 ((vs.getD t.val 0).testBit k) else 0).sum =
      boolToZ2 ((vs.getD i.val 0).testBit k) + boolToZ2 ((vs.getD j.val 0).testBit k) := by
    rw [← Fin.sum_univ_def]
    have ht : ∀ t : Fin d, (if basisVec2 i j t = true then boolToZ2 ((vs.getD t.val 0).testBit k) else 0) =
        (if t = i then boolToZ2 ((vs.getD i.val 0).testBit k) else 0) +
        (if t = j then boolToZ2 ((vs.getD j.val 0).testBit k) else 0) := fun t => by
      by_cases hti : t = i
      · subst hti; simp [basisVec2, hij]
      · by_cases htj : t = j
        · subst htj; simp [basisVec2, hti]
        · simp [basisVec2, hti, htj]
    simp_rw [ht, Finset.sum_add_distrib]; simp
  rw [hsum, ← add_assoc, ← boolToZ2_xor_sc, ← boolToZ2_xor_sc, ← Nat.testBit_xor, ← Nat.testBit_xor] at h1
  change boolToZ2 ((affVec8 d b vs (basisVec2 i j)).testBit k) = _ at h1
  have hinj : ∀ x y : Bool, boolToZ2 x = boolToZ2 y → x = y := by decide
  exact hinj _ _ h1

private theorem n4EvalRatBool_sound (qm l c z : ℕ) :
    boolToZ2 (n4EvalRatBool qm l c z) = n4RatElem qm l c (encodeNat 8 z) := by
  unfold n4EvalRatBool n4RatElem n4QuadPart n4LinPart n4TargetSum n4Mul encodeNat
  dsimp only
  simp only [Pi.add_apply, apply_ite (fun f : F2Fun 8 => f (fun i => z.testBit i.val)),
    Pi.zero_apply, Pi.one_apply, boolToZ2_xor_sc, boolToZ2_and_sc, Fin.sum_univ_eight,
    Nat.testBit_and, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  have hb0 : ∀ (p : Bool) (x y : Bool), boolToZ2 (if p = true then x && y else false) =
      if p = true then boolToZ2 x * boolToZ2 y else 0 := fun p x y => by
    cases p <;> cases x <;> cases y <;> decide
  have hlin : ∀ (t : ℕ), boolToZ2 (l.testBit t) * boolToZ2 (z.testBit t) =
      if l.testBit t = true then boolToZ2 (z.testBit t) else 0 := fun t => by
    cases l.testBit t <;> simp [boolToZ2]
  have hc0 : boolToZ2 (c % 2 == 1) = if (c % 2 == 1) = true then 1 else 0 := by
    cases c % 2 == 1 <;> rfl
  have hq2 : boolToZ2 (if qm.testBit 2 = true then
      (xor (xor (z.testBit 0) (z.testBit 1)) (xor (z.testBit 2) (z.testBit 3))) &&
      (xor (xor (z.testBit 4) (z.testBit 5)) (xor (z.testBit 6) (z.testBit 7))) else false) =
      if qm.testBit 2 = true then
        boolToZ2 (z.testBit 0) * boolToZ2 (z.testBit 4) +
        (boolToZ2 (z.testBit 0) * boolToZ2 (z.testBit 5) + boolToZ2 (z.testBit 1) * boolToZ2 (z.testBit 4)) +
        (boolToZ2 (z.testBit 0) * boolToZ2 (z.testBit 6) + boolToZ2 (z.testBit 1) * boolToZ2 (z.testBit 5) +
          boolToZ2 (z.testBit 2) * boolToZ2 (z.testBit 4)) +
        (boolToZ2 (z.testBit 0) * boolToZ2 (z.testBit 7) + boolToZ2 (z.testBit 1) * boolToZ2 (z.testBit 6) +
          boolToZ2 (z.testBit 2) * boolToZ2 (z.testBit 5) + boolToZ2 (z.testBit 3) * boolToZ2 (z.testBit 4)) +
        (boolToZ2 (z.testBit 1) * boolToZ2 (z.testBit 7) + boolToZ2 (z.testBit 2) * boolToZ2 (z.testBit 6) +
          boolToZ2 (z.testBit 3) * boolToZ2 (z.testBit 5)) +
        (boolToZ2 (z.testBit 2) * boolToZ2 (z.testBit 7) + boolToZ2 (z.testBit 3) * boolToZ2 (z.testBit 6)) +
        boolToZ2 (z.testBit 3) * boolToZ2 (z.testBit 7)
      else 0 := by
    cases qm.testBit 2
    · rfl
    · simp only [↓reduceIte, boolToZ2_and_sc, boolToZ2_xor_sc]; ring
  rw [hc0, hb0, hb0, hq2]
  simp only [hlin]
  ring

private theorem parallelogram_n4Mul_affMap8 (d b : ℕ) (vs : List ℕ) (r : Fin 7) (i j : Fin d) (hij : i < j) :
    parallelogramFunctional i j (fun t => n4Mul r (affMap8 d b vs t)) =
      boolToZ2 (n4Bilin r.val (vs.getD i.val 0) (vs.getD j.val 0)) := by
  simp only [parallelogramFunctional, LinearMap.coe_mk, AddHom.coe_mk, affMap8,
    affVec8_zero, affVec8_basis, affVec8_basis2 d b vs i j (ne_of_lt hij)]
  have hcore : ∀ (b' u v : ℕ) (p q : ℕ),
      boolToZ2 (b'.testBit p && b'.testBit q) +
      boolToZ2 ((b' ^^^ u).testBit p && (b' ^^^ u).testBit q) +
      boolToZ2 ((b' ^^^ v).testBit p && (b' ^^^ v).testBit q) +
      boolToZ2 ((b' ^^^ u ^^^ v).testBit p && (b' ^^^ u ^^^ v).testBit q) =
      boolToZ2 (xor (u.testBit p && v.testBit q) (v.testBit p && u.testBit q)) := fun b' u v p q => by
    simp only [Nat.testBit_xor, boolToZ2_and_sc, boolToZ2_xor_sc]
    let hbp := boolToZ2 (b'.testBit p); let hbq := boolToZ2 (b'.testBit q)
    let hup := boolToZ2 (u.testBit p); let huq := boolToZ2 (u.testBit q)
    let hvp := boolToZ2 (v.testBit p); let hvq := boolToZ2 (v.testBit q)
    have h2 : (2 : ZMod 2) = 0 := by decide
    have h4 : (4 : ZMod 2) = 0 := by decide
    have heq : hbp * hbq + (hbp + hup) * (hbq + huq) + (hbp + hvp) * (hbq + hvq) +
        (hbp + hup + hvp) * (hbq + huq + hvq) =
        (hup * hvq + hvp * huq) + (4 : ZMod 2) * (hbp * hbq) +
        (2 : ZMod 2) * (hbp * huq + hbp * hvq + hup * hbq + hup * huq + hvp * hbq + hvp * hvq) := by ring
    change hbp * hbq + (hbp + hup) * (hbq + huq) + (hbp + hvp) * (hbq + hvq) +
        (hbp + hup + hvp) * (hbq + huq + hvq) = hup * hvq + hvp * huq
    rw [heq, h2, h4, zero_mul, zero_mul, add_zero, add_zero]
  fin_cases r
  · simp only [n4Mul, n4Bilin, encodeNat, Fin.val_zero, show (4 : Fin 8).val = 4 from rfl]
    exact hcore b (vs.getD i.val 0) (vs.getD j.val 0) 0 4
  · simp only [n4Mul, n4Bilin, encodeNat, boolToZ2_xor_sc, Fin.val_zero, Fin.val_one,
      show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl]
    have h05 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 0 5
    have h14 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 1 4
    simp only [boolToZ2_xor_sc] at h05 h14
    linear_combination h05 + h14
  · simp only [n4Mul, n4Bilin, encodeNat, boolToZ2_xor_sc, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl]
    have h06 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 0 6
    have h15 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 1 5
    have h24 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 2 4
    simp only [boolToZ2_xor_sc] at h06 h15 h24
    linear_combination h06 + h15 + h24
  · simp only [n4Mul, n4Bilin, encodeNat, boolToZ2_xor_sc, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
      show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl]
    have h07 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 0 7
    have h16 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 1 6
    have h25 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 2 5
    have h34 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 3 4
    simp only [boolToZ2_xor_sc] at h07 h16 h25 h34
    linear_combination h07 + h16 + h25 + h34
  · simp only [n4Mul, n4Bilin, encodeNat, boolToZ2_xor_sc, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (5 : Fin 8).val = 5 from rfl,
      show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl]
    have h17 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 1 7
    have h26 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 2 6
    have h35 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 3 5
    simp only [boolToZ2_xor_sc] at h17 h26 h35
    linear_combination h17 + h26 + h35
  · simp only [n4Mul, n4Bilin, encodeNat, boolToZ2_xor_sc, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl]
    have h27 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 2 7
    have h36 := hcore b (vs.getD i.val 0) (vs.getD j.val 0) 3 6
    simp only [boolToZ2_xor_sc] at h27 h36
    linear_combination h27 + h36
  · simp only [n4Mul, n4Bilin, encodeNat, show (3 : Fin 8).val = 3 from rfl, show (7 : Fin 8).val = 7 from rfl]
    exact hcore b (vs.getD i.val 0) (vs.getD j.val 0) 3 7

private theorem parallelogram_n4RatElem_affMap8 (d b qm l c : ℕ) (vs : List ℕ)
    (i j : Fin d) (hij : i < j) :
    parallelogramFunctional i j (fun t => n4RatElem qm l c (affMap8 d b vs t)) =
      boolToZ2 (n4QBilin qm (vs.getD i.val 0) (vs.getD j.val 0)) := by
  have hlin_zero : parallelogramFunctional i j (fun t => n4LinPart l (affMap8 d b vs t)) = 0 :=
    parallelogramFunctional_eq_zero_of_affine i j
      (comp_mem_affineSubspace_of_affine (affMap8 d b vs) (affMap8_affine d b vs) (n4LinPart_mem_aff l))
  have hc_zero : parallelogramFunctional i j (fun t => (if c % 2 == 1 then (1 : F2Fun 8) else 0) (affMap8 d b vs t)) = 0 := by
    split_ifs
    · exact parallelogramFunctional_eq_zero_of_affine i j (one_mem_affineSubspace d)
    · exact map_zero _
  have hq : (fun t => n4RatElem qm l c (affMap8 d b vs t)) =
      (fun t => n4QuadPart qm (affMap8 d b vs t)) +
      (fun t => n4LinPart l (affMap8 d b vs t)) +
      (fun t => (if c % 2 == 1 then (1 : F2Fun 8) else 0) (affMap8 d b vs t)) := rfl
  rw [hq, map_add, map_add, hlin_zero, hc_zero, add_zero, add_zero]
  have hqexp : (fun t => n4QuadPart qm (affMap8 d b vs t)) =
      (if qm.testBit 0 then (fun t => n4Mul 0 (affMap8 d b vs t)) else 0) +
      (if qm.testBit 1 then (fun t => n4Mul 6 (affMap8 d b vs t)) else 0) +
      (if qm.testBit 2 then (fun t => n4TargetSum (affMap8 d b vs t)) else 0) := by
    funext t; unfold n4QuadPart; simp only [Pi.add_apply]; split_ifs <;> rfl
  rw [hqexp, map_add, map_add]
  have h0 : parallelogramFunctional i j (if qm.testBit 0 = true then (fun t => n4Mul 0 (affMap8 d b vs t)) else 0) =
      if qm.testBit 0 = true then boolToZ2 (n4Bilin 0 (vs.getD i.val 0) (vs.getD j.val 0)) else 0 := by
    split_ifs
    · exact parallelogram_n4Mul_affMap8 d b vs 0 i j hij
    · exact map_zero _
  have h1 : parallelogramFunctional i j (if qm.testBit 1 = true then (fun t => n4Mul 6 (affMap8 d b vs t)) else 0) =
      if qm.testBit 1 = true then boolToZ2 (n4Bilin 6 (vs.getD i.val 0) (vs.getD j.val 0)) else 0 := by
    split_ifs
    · exact parallelogram_n4Mul_affMap8 d b vs 6 i j hij
    · exact map_zero _
  have hts : parallelogramFunctional i j (fun t => n4TargetSum (affMap8 d b vs t)) =
      ∑ r : Fin 7, boolToZ2 (n4Bilin r.val (vs.getD i.val 0) (vs.getD j.val 0)) := by
    have hs : (fun t => n4TargetSum (affMap8 d b vs t)) = ∑ r : Fin 7, (fun t => n4Mul r (affMap8 d b vs t)) := by
      funext t; simp only [n4TargetSum, Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [add_assoc]
    rw [hs, map_sum]
    refine Finset.sum_congr rfl fun r _ => parallelogram_n4Mul_affMap8 d b vs r i j hij
  have h2 : parallelogramFunctional i j (if qm.testBit 2 = true then (fun t => n4TargetSum (affMap8 d b vs t)) else 0) =
      if qm.testBit 2 = true then
        ∑ r : Fin 7, boolToZ2 (n4Bilin r.val (vs.getD i.val 0) (vs.getD j.val 0)) else 0 := by
    split_ifs
    · exact hts
    · exact map_zero _
  rw [h0, h1, h2]
  have hts_eq : (∑ r : Fin 7, boolToZ2 (n4Bilin r.val (vs.getD i.val 0) (vs.getD j.val 0))) =
      boolToZ2 (xor ((xor (xor ((vs.getD i.val 0).testBit 0) ((vs.getD i.val 0).testBit 1))
                          (xor ((vs.getD i.val 0).testBit 2) ((vs.getD i.val 0).testBit 3))) &&
                     (xor (xor ((vs.getD j.val 0).testBit 4) ((vs.getD j.val 0).testBit 5))
                          (xor ((vs.getD j.val 0).testBit 6) ((vs.getD j.val 0).testBit 7))))
                    ((xor (xor ((vs.getD j.val 0).testBit 0) ((vs.getD j.val 0).testBit 1))
                          (xor ((vs.getD j.val 0).testBit 2) ((vs.getD j.val 0).testBit 3))) &&
                     (xor (xor ((vs.getD i.val 0).testBit 4) ((vs.getD i.val 0).testBit 5))
                          (xor ((vs.getD i.val 0).testBit 6) ((vs.getD i.val 0).testBit 7))))) := by
    have hfr : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
    rw [Fin.sum_univ_def, hfr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
      show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl,
      n4Bilin, boolToZ2_xor_sc, boolToZ2_and_sc]
    ring
  rw [hts_eq]
  unfold n4QBilin n4Bilin
  cases qm.testBit 0 <;> cases qm.testBit 1 <;> cases qm.testBit 2 <;>
    simp only [↓reduceIte, Bool.false_eq_true, boolToZ2_xor_sc, add_zero, zero_add,
      show boolToZ2 false = 0 from rfl]

/-- A degree-`≤ 2` function on `Fin d → Bool` vanishes identically iff it vanishes at `0`,
at every basis vector `e_i`, and on every parallelogram `(i < j)`. -/
private theorem eq_zero_of_poly2_of_eval_zero {d : ℕ} {P : F2Fun d}
    (hP : P ∈ polySubspace d 2)
    (h0 : P (fun _ => false) = 0)
    (h1 : ∀ i : Fin d, P (basisVec i) = 0)
    (h2 : ∀ i j : Fin d, i < j → parallelogramFunctional i j P = 0) :
    P = 0 := by
  have hdeg := (mem_polySubspace_iff_f2Degree_le P).mp hP
  have hcoeff : ∀ S : Finset (Fin d), f2MonomialCoeff (f2ToBool P) S = 0 := fun S => by
    by_cases hgt : 2 < S.card
    · by_contra hne
      have hle := f2Degree_le_iff.mp hdeg S hne
      omega
    · have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases hcases with hc0 | hc1 | hc2
      · have hS : S = ∅ := Finset.card_eq_zero.mp hc0
        subst hS
        have hcube : f2Cube (∅ : Finset (Fin d)) = {fun _ => false} := by
          ext x; simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, not_false_eq_true, forall_const, Finset.mem_singleton]
          exact ⟨fun hx => funext hx, fun hx i => by rw [hx]⟩
        unfold f2MonomialCoeff; rw [hcube, Finset.sum_singleton]
        change boolFunToZ2 (f2ToBool P) (fun _ => false) = 0
        rw [boolFunToZ2_f2ToBool, h0]
      · rcases Finset.card_eq_one.mp hc1 with ⟨i, rfl⟩
        have hcube : f2Cube ({i} : Finset (Fin d)) = {fun _ => false, basisVec i} := by
          ext x; simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Finset.mem_insert]
          constructor
          · intro hx
            cases hxi : x i
            · left; funext k; by_cases hk : k = i
              · subst hk; exact hxi
              · exact hx k hk
            · right; funext k; by_cases hk : k = i
              · subst hk; simp [basisVec, hxi]
              · simp [basisVec, hk, hx k hk]
          · rintro (rfl | rfl) k hk
            · rfl
            · simp [basisVec, hk]
        have hne : (fun _ : Fin d => false) ≠ basisVec i := fun h => by
          have := congrFun h i; simp [basisVec] at this
        unfold f2MonomialCoeff
        rw [hcube, Finset.sum_pair hne]
        change boolFunToZ2 (f2ToBool P) (fun _ => false) + boolFunToZ2 (f2ToBool P) (basisVec i) = 0
        rw [boolFunToZ2_f2ToBool, h0, h1 i, add_zero]
      · have hpair_lt : ∀ a b : Fin d, a < b → f2MonomialCoeff (f2ToBool P) {a, b} = 0 := fun a b hlt => by
          have hab : a ≠ b := ne_of_lt hlt
          have hcube : f2Cube ({a, b} : Finset (Fin d)) =
              {fun _ => false, basisVec a, basisVec b, basisVec2 a b} := by
            ext x; simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · intro hx
              cases hxa : x a <;> cases hxb : x b
              · left; funext k; by_cases hka : k = a
                · subst hka; exact hxa
                · by_cases hkb : k = b
                  · subst hkb; exact hxb
                  · exact hx k ⟨hka, hkb⟩
              · right; right; left; funext k; by_cases hka : k = a
                · subst hka; simp [basisVec, hab, hxa]
                · by_cases hkb : k = b
                  · subst hkb; simp [basisVec, hxb]
                  · simp [basisVec, hkb, hx k ⟨hka, hkb⟩]
              · right; left; funext k; by_cases hka : k = a
                · subst hka; simp [basisVec, hxa]
                · by_cases hkb : k = b
                  · subst hkb; simp [basisVec, hab.symm, hxb]
                  · simp [basisVec, hka, hx k ⟨hka, hkb⟩]
              · right; right; right; funext k; by_cases hka : k = a
                · subst hka; simp [basisVec2, hab, hxa]
                · by_cases hkb : k = b
                  · subst hkb; simp [basisVec2, hab.symm, hxb]
                  · simp [basisVec2, hka, hkb, hx k ⟨hka, hkb⟩]
            · rintro (rfl | rfl | rfl | rfl) k ⟨hka, hkb⟩
              · rfl
              · simp [basisVec, hka]
              · simp [basisVec, hkb]
              · simp [basisVec2, hka, hkb]
          have hd1 : (fun _ : Fin d => false) ∉ ({basisVec a, basisVec b, basisVec2 a b} : Finset _) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => by have := congrFun h a; simp [basisVec] at this,
                    fun h => by have := congrFun h b; simp [basisVec] at this,
                    fun h => by have := congrFun h a; simp [basisVec2, hab] at this⟩
          have hd2 : basisVec a ∉ ({basisVec b, basisVec2 a b} : Finset _) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => by have := congrFun h a; simp [basisVec, hab] at this,
                    fun h => by have := congrFun h b; simp [basisVec, basisVec2, hab.symm] at this⟩
          have hd3 : basisVec b ≠ basisVec2 a b := fun h => by
            have := congrFun h a; simp [basisVec, basisVec2, hab] at this
          unfold f2MonomialCoeff
          rw [hcube, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
          change boolFunToZ2 (f2ToBool P) (fun _ => false) +
            (boolFunToZ2 (f2ToBool P) (basisVec a) +
             (boolFunToZ2 (f2ToBool P) (basisVec b) + boolFunToZ2 (f2ToBool P) (basisVec2 a b))) = 0
          rw [boolFunToZ2_f2ToBool]
          have hp := h2 a b hlt
          simp only [parallelogramFunctional, LinearMap.coe_mk, AddHom.coe_mk] at hp
          simpa [add_assoc] using hp
        rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt'
        · exact hpair_lt a b hlt
        · rw [Finset.pair_comm]; exact hpair_lt b a hgt'
  funext x
  have hexp := f2_anf_expansion (f2ToBool P) x
  have h1 : boolFunToZ2 (f2ToBool P) x = P x := congrFun (boolFunToZ2_f2ToBool P) x
  rw [← h1]
  unfold boolFunToZ2
  rw [hexp]
  exact Finset.sum_eq_zero fun S _ => by rw [hcoeff S, zero_mul]

/-- The Pfaffian-obstruction linear functional `Ψ : F2Fun d →ₗ[ZMod 2] ZMod 2` for a direction
mask `psi`. -/
def psiFunc (d psi : ℕ) : F2Fun d →ₗ[ZMod 2] ZMod 2 :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
    if psi.testBit (n4PairIdx d p.1.val p.2.val) then parallelogramFunctional p.1 p.2 else 0

private theorem psiFunc_kills_affine (d psi : ℕ) {f : F2Fun d} (hf : f ∈ affineSubspace d) :
    psiFunc d psi f = 0 := by
  unfold psiFunc
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs
  · exact parallelogramFunctional_eq_zero_of_affine p.1 p.2 hf
  · rfl

private theorem n4PairIdx_lt_21 (d i j : ℕ) (hd : d ≤ 7) (hij : i < j) (hjd : j < d) :
    n4PairIdx d i j < 21 := by
  unfold n4PairIdx
  have h1 : i < 7 := by omega
  have h2 : j < 7 := by omega
  interval_cases d <;> interval_cases i <;> interval_cases j <;> omega

private theorem n4PairIdx_inj_bool :
    ((List.range 8).all fun d =>
      (List.range d).all fun i1 =>
        (List.range d).all fun j1 =>
          !(i1 < j1) ||
          (List.range d).all fun i2 =>
            (List.range d).all fun j2 =>
              !(i2 < j2) || !(n4PairIdx d i1 j1 == n4PairIdx d i2 j2) || (i1 == i2 && j1 == j2)) = true := by
  decide

private theorem n4PairIdx_inj (d : ℕ) (hd : d ≤ 7) {i₁ j₁ i₂ j₂ : ℕ}
    (h1 : i₁ < j₁) (hj1 : j₁ < d) (h2 : i₂ < j₂) (hj2 : j₂ < d)
    (heq : n4PairIdx d i₁ j₁ = n4PairIdx d i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hd8 : d < 8 := by omega
  have ha := List.all_eq_true.mp n4PairIdx_inj_bool d (List.mem_range.mpr hd8)
  have hb := List.all_eq_true.mp ha i₁ (List.mem_range.mpr (lt_trans h1 hj1))
  have hc := List.all_eq_true.mp hb j₁ (List.mem_range.mpr hj1)
  simp only [h1, decide_true, Bool.not_true, Bool.false_or] at hc
  have he := List.all_eq_true.mp hc i₂ (List.mem_range.mpr (lt_trans h2 hj2))
  have hf := List.all_eq_true.mp he j₂ (List.mem_range.mpr hj2)
  simp only [h2, decide_true, Bool.not_true, Bool.false_or, heq, beq_self_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hf
  exact hf

private theorem n4DirCW_testBit (d : ℕ) (hd : d ≤ 7) (vs : List ℕ) (r : ℕ) (i j : ℕ)
    (hij : i < j) (hjd : j < d) :
    (n4DirCW d vs r).testBit (n4PairIdx d i j) = n4Bilin r (vs.getD i 0) (vs.getD j 0) := by
  -- Prove by explicit fold invariant over outer and inner loops.
  have hinner : ∀ (l : List ℕ) (acc i0 : ℕ) (t : ℕ),
      (l.foldl (fun a j0 =>
        if i0 < j0 && n4Bilin r (vs.getD i0 0) (vs.getD j0 0) then
          a ||| (1 <<< n4PairIdx d i0 j0)
        else a) acc).testBit t =
      (acc.testBit t || l.any fun j0 => i0 < j0 && n4Bilin r (vs.getD i0 0) (vs.getD j0 0) &&
        decide (t = n4PairIdx d i0 j0)) := by
    intro l
    induction l with
    | nil => intro acc i0 t; simp
    | cons j0 tl ih =>
        intro acc i0 t
        simp only [List.foldl_cons, List.any_cons]
        rw [ih]
        by_cases hc : (i0 < j0 && n4Bilin r (vs.getD i0 0) (vs.getD j0 0)) = true
        · simp only [hc, ↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
            Nat.testBit_two_pow]
          have hsym : decide (n4PairIdx d i0 j0 = t) = decide (t = n4PairIdx d i0 j0) := by
            by_cases h : t = n4PairIdx d i0 j0 <;> simp [h, Ne.symm]
          rw [hsym, Bool.or_assoc]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
  have houter : ∀ (l : List ℕ) (acc : ℕ) (t : ℕ),
      (l.foldl (fun a i0 =>
        (List.range d).foldl (fun a2 j0 =>
          if i0 < j0 && n4Bilin r (vs.getD i0 0) (vs.getD j0 0) then
            a2 ||| (1 <<< n4PairIdx d i0 j0)
          else a2) a) acc).testBit t =
      (acc.testBit t || l.any fun i0 =>
        (List.range d).any fun j0 =>
          i0 < j0 && n4Bilin r (vs.getD i0 0) (vs.getD j0 0) && decide (t = n4PairIdx d i0 j0)) := by
    intro l
    induction l with
    | nil => intro acc t; simp
    | cons i0 tl ih =>
        intro acc t
        simp only [List.foldl_cons, List.any_cons]
        rw [ih, hinner, Bool.or_assoc]
  unfold n4DirCW
  rw [houter, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i0, hi0, j0, hj0, ⟨hij0, hbil⟩, hidx⟩
    obtain ⟨rfl, rfl⟩ := n4PairIdx_inj d hd hij hjd hij0 hj0 hidx
    exact hbil
  · intro hbil
    exact ⟨i, lt_trans hij hjd, j, hjd, ⟨hij, hbil⟩, rfl⟩

private theorem n4DirCW_lt_two_pow_21 (d : ℕ) (hd : d ≤ 7) (vs : List ℕ) (r : ℕ) :
    n4DirCW d vs r < 2 ^ 21 := by
  have hinner : ∀ (l : List ℕ) (acc i0 : ℕ), acc < 2 ^ 21 → i0 < d → (∀ j0 ∈ l, j0 < d) →
      l.foldl (fun a j0 =>
        if i0 < j0 && n4Bilin r (vs.getD i0 0) (vs.getD j0 0) then
          a ||| (1 <<< n4PairIdx d i0 j0)
        else a) acc < 2 ^ 21 := by
    intro l
    induction l with
    | nil => intro acc _ h _ _; exact h
    | cons j0 tl ih =>
        intro acc i0 hacc hi0 hlt
        simp only [List.foldl_cons]
        apply ih _ i0 _ hi0 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hidx := n4PairIdx_lt_21 d i0 j0 hd hc.1 (hlt j0 (List.mem_cons_self ..))
          refine Nat.or_lt_two_pow hacc ?_
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by decide) hidx
        · exact hacc
  have houter : ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ 21 → (∀ i0 ∈ l, i0 < d) →
      l.foldl (fun a i0 =>
        (List.range d).foldl (fun a2 j0 =>
          if i0 < j0 && n4Bilin r (vs.getD i0 0) (vs.getD j0 0) then
            a2 ||| (1 <<< n4PairIdx d i0 j0)
          else a2) a) acc < 2 ^ 21 := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons i0 tl ih =>
        intro acc hacc hlt
        simp only [List.foldl_cons]
        exact ih _ (hinner (List.range d) acc i0 hacc (hlt i0 (List.mem_cons_self ..))
          (fun j0 hj0 => List.mem_range.mp hj0)) (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
  exact houter (List.range d) 0 (by decide) (fun i0 hi0 => List.mem_range.mp hi0)

private theorem parity21_eq_sum (x : ℕ) :
    boolToZ2 (parity21 x) = ∑ t : Fin 21, boolToZ2 (x.testBit t.val) := by
  have hpop : ∀ k : ℕ, ((natPopcount k x : ℕ) : ZMod 2) = ∑ t : Fin k, boolToZ2 (x.testBit t.val) := by
    intro k
    induction k with
    | zero => simp [natPopcount]
    | succ k ih =>
        rw [natPopcount, Fin.sum_univ_castSucc, Nat.cast_add, ih]
        congr 1
        simp only [Fin.val_last]
        cases x.testBit k <;> decide
  have hpar : boolToZ2 (parity21 x) = ((natPopcount 21 x : ℕ) : ZMod 2) := by
    unfold parity21
    rcases Nat.mod_two_eq_zero_or_one (natPopcount 21 x) with h0 | h1
    · rw [h0]; simp only [beq_iff_eq, zero_ne_one, ↓reduceIte, boolToZ2]
      have hdvd : 2 ∣ natPopcount 21 x := Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    · rw [h1]; simp only [beq_self_eq_true, boolToZ2]
      have hrem : natPopcount 21 x = 2 * (natPopcount 21 x / 2) + 1 := by omega
      rw [hrem, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]
      rfl
  rw [hpar, hpop 21]

private theorem psiFunc_eq_parity21 (d psi w : ℕ) (hd : d ≤ 7) (_hw_lt : w < 2 ^ 21)
    (f : F2Fun d)
    (hpar : ∀ i j : Fin d, i < j →
      parallelogramFunctional i j f = boolToZ2 (w.testBit (n4PairIdx d i.val j.val)))
    (hsupp : ∀ t : Fin 21, w.testBit t.val = true →
      ∃ i j : Fin d, i < j ∧ n4PairIdx d i.val j.val = t.val) :
    psiFunc d psi f = boolToZ2 (parity21 (psi &&& w)) := by
  rw [parity21_eq_sum]
  unfold psiFunc
  rw [LinearMap.sum_apply]
  let S_pair : Finset (Fin d × Fin d) := Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)
  let S_idx : Finset (Fin 21) :=
    Finset.univ.filter (fun t : Fin 21 => ∃ i j : Fin d, i < j ∧ n4PairIdx d i.val j.val = t.val)
  have hsum1 :
      (∑ p ∈ S_pair, (if psi.testBit (n4PairIdx d p.1.val p.2.val) = true then parallelogramFunctional p.1 p.2 else 0) f) =
      ∑ t ∈ S_idx, boolToZ2 ((psi &&& w).testBit t.val) := by
    refine Finset.sum_bij
      (fun p hp => (⟨n4PairIdx d p.1.val p.2.val,
        n4PairIdx_lt_21 d p.1.val p.2.val hd (Finset.mem_filter.mp hp).2 p.2.isLt⟩ : Fin 21))
      ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hv := congrArg Fin.val heq
      dsimp only at hv
      obtain ⟨hi, hj⟩ := n4PairIdx_inj d hd h1 p₁.2.isLt h2 p₂.2.isLt hv
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    · intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨i, j, hij, hidx⟩
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, Fin.ext hidx⟩
    · intro p hp
      have hij := (Finset.mem_filter.mp hp).2
      dsimp only
      rw [Nat.testBit_and]
      split_ifs with hbit
      · rw [hpar p.1 p.2 hij, hbit, Bool.true_and]
      · simp [hbit, boolToZ2]
  rw [hsum1]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : Fin 21 => ∃ i j : Fin d, i < j ∧ n4PairIdx d i.val j.val = t.val)]
  have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin 21 => ¬ ∃ i j : Fin d, i < j ∧ n4PairIdx d i.val j.val = t.val),
      boolToZ2 ((psi &&& w).testBit t.val) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hnot := (Finset.mem_filter.mp ht).2
    have hwf : w.testBit t.val = false := by
      cases h : w.testBit t.val
      · rfl
      · exact False.elim (hnot (hsupp t h))
    simp [Nat.testBit_and, hwf, boolToZ2]
  rw [hzero, add_zero]

private theorem n4AmbientBasis_lt9 (k : Fin 16) (hk : ¬ 9 ≤ k.val) :
    n4AmbientBasis k ∈ affineSubspace 8 := by
  fin_cases k <;>
    first
    | exact one_mem_affineSubspace 8
    | exact coord_mem_affineSubspace 8 _
    | exact absurd (by decide) hk

private theorem n4AmbientBasis_ge9 (k : Fin 16) (hk : 9 ≤ k.val) :
    n4AmbientBasis k = n4Mul ⟨k.val - 9, by omega⟩ := by
  fin_cases k <;> first | rfl | exact absurd hk (by decide)

private theorem n4_contradiction_on_subspace
    (C : MCCircuit 8 7) (_hC : ∀ z r, C.eval z r = polyMulF2 4 z r)
    (_hsize : C.mcSize = 8)
    (hmul_mem : ∀ r : Fin 7, n4Mul r ∈ mcProgramWireSpace C.program)
    (g_s : F2Fun 8)
    (hwire_eq : mcProgramWireSpace C.program = n4AmbientSpace ⊔ Submodule.span (ZMod 2) {g_s})
    (qm l c : ℕ) (hqm : qm < 7) (hl : l < 256) (hc : c < 2)
    (hnc : ¬ (qm = 0 ∧ l = 0))
    (hkill_gs : ∀ (d b : ℕ) (vs : List ℕ),
      (fun t : Fin d → Bool => n4RatElem qm l c (affMap8 d b vs t)) = 0 →
      (fun t : Fin d → Bool => g_s (affMap8 d b vs t)) ∈
        n4AmbientSpace.map
          ({ toFun := fun f t => f (affMap8 d b vs t),
             map_add' := fun _ _ => rfl,
             map_smul' := fun _ _ => rfl } : F2Fun 8 →ₗ[ZMod 2] F2Fun d)) :
    False := by
  -- Extract lookup entry `(di, b)` and direction entry `(d, vs, psi, witR)` from the kernel-verified tables!
  have hslot_ok : n4CheckLookupSlot qm l c = true := by
    have h1 := List.all_eq_true.mp n4Lookup_all_zero qm (List.mem_range.mpr hqm)
    have h2 := List.all_eq_true.mp h1 l (List.mem_range.mpr hl)
    rw [Bool.and_eq_true] at h2
    have hc_cases : c = 0 ∨ c = 1 := by omega
    rcases hc_cases with rfl | rfl
    · exact h2.1
    · exact h2.2
  have hnot00 : (qm == 0 && l == 0) = false := by
    cases h1 : (qm == 0) <;> cases h2 : (l == 0) <;> simp at h1 h2 ⊢
    exact hnc ⟨h1, h2⟩
  unfold n4CheckLookupSlot at hslot_ok
  simp only [hnot00, Bool.false_eq_true, ↓reduceIte] at hslot_ok
  set val := n4Lookup qm l c
  set di := val >>> 8
  set b := val &&& 255
  have hdi_lt : di < n4Dirs.length := by
    by_contra hge
    simp [hge] at hslot_ok
  simp only [hdi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hslot_ok
  have hqmask_bit : (n4DirQMask.getD di 0).testBit qm = true := by
    by_contra hfalse
    have hf : (n4DirQMask.getD di 0).testBit qm = false := by
      cases h : (n4DirQMask.getD di 0).testBit qm <;> simp_all
    rw [hf] at hslot_ok; simp at hslot_ok
  simp only [hqmask_bit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hslot_ok
  have hdirs_all := (Bool.and_eq_true _ _).mp n4Dirs_all_valid
  have hdirs_len : n4Dirs.length = 90 := beq_iff_eq.mp hdirs_all.1
  have hdir_ok : n4CheckDirFast (n4Dirs.getD di (0, [], 0, 0)) = true := by
    have hget : n4Dirs.getD di (0, [], 0, 0) = n4Dirs[di] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdi_lt]
    rw [hget]
    exact List.all_eq_true.mp hdirs_all.2 _ (List.getElem_mem hdi_lt)
  have hvs_lt256 : (n4Dirs.getD di (0, [], 0, 0)).2.1.all (fun v => decide (v < 256)) = true := by
    have hget : n4Dirs.getD di (0, [], 0, 0) = n4Dirs[di] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdi_lt]
    rw [hget]
    exact List.all_eq_true.mp n4Dirs_vs_lt_256 _ (List.getElem_mem hdi_lt)
  have hqmask_ok := List.all_eq_true.mp n4DirQMask_all_valid di (List.mem_range.mpr (by omega))
  rcases hdir_eq : n4Dirs.getD di (0, [], 0, 0) with ⟨d, vs, psi, witR⟩
  rw [hdir_eq] at hslot_ok hdir_ok hqmask_ok hvs_lt256
  dsimp only at hqmask_ok hvs_lt256
  unfold n4CheckDirFast at hdir_ok
  dsimp only at hdir_ok
  have hbounds : 5 ≤ d ∧ d ≤ 7 ∧ vs.length = d ∧ witR < 7 := by
    by_contra hbad
    have hb : (decide (5 ≤ d) && decide (d ≤ 7) && (vs.length == d) && decide (witR < 7)) = false := by
      cases h1 : decide (5 ≤ d)
      · rfl
      · cases h2 : decide (d ≤ 7)
        · rfl
        · cases h3 : (vs.length == d)
          · rfl
          · cases h4 : decide (witR < 7)
            · rfl
            · exact False.elim (hbad ⟨of_decide_eq_true h1, of_decide_eq_true h2,
                beq_iff_eq.mp h3, of_decide_eq_true h4⟩)
    rw [hb] at hdir_ok; simp at hdir_ok
  rcases hbounds with ⟨hd5, hd7, hvs_len, hwitR⟩
  have hb_true : (decide (5 ≤ d) && decide (d ≤ 7) && (vs.length == d) && decide (witR < 7)) = true := by
    simp [hd5, hd7, hvs_len, hwitR]
  simp only [hb_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdir_ok
  set cw := (List.range 7).map (fun r => n4DirCW d vs r)
  have hdir_split :
      fastPar21 (psi &&& n4DirCW d vs witR) = true ∧
      n4CheckMasksAux d psi (n4DirCW d vs 0) (n4DirCW d vs 1) (n4DirCW d vs 2)
        (n4DirCW d vs 3) (n4DirCW d vs 4) (n4DirCW d vs 5) (n4DirCW d vs 6) 7 0 = true := by
    interval_cases witR <;> (
      change (if (!fastPar21 (psi &&& n4DirCW d vs _)) = true then false else
        n4CheckMasksAux d psi (n4DirCW d vs 0) (n4DirCW d vs 1) (n4DirCW d vs 2)
          (n4DirCW d vs 3) (n4DirCW d vs 4) (n4DirCW d vs 5) (n4DirCW d vs 6) 7 0) = true at hdir_ok
      cases hfp : fastPar21 (psi &&& n4DirCW d vs _)
      · rw [hfp] at hdir_ok; simp at hdir_ok
      · rw [hfp] at hdir_ok
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdir_ok
        exact ⟨rfl, hdir_ok⟩)
  have hwit_fast : fastPar21 (psi &&& n4DirCW d vs witR) = true := hdir_split.1
  have hdir_aux : n4CheckMasksAux d psi (n4DirCW d vs 0) (n4DirCW d vs 1) (n4DirCW d vs 2)
      (n4DirCW d vs 3) (n4DirCW d vs 4) (n4DirCW d vs 5) (n4DirCW d vs 6) 7 0 = true := hdir_split.2
  have hwit_par : parity21 (psi &&& cw.getD witR 0) = true := by
    have hget_w : cw.getD witR 0 = n4DirCW d vs witR := by
      simp [cw, List.getD_eq_getElem?_getD, hwitR]
    rw [hget_w, ← fastPar21_eq_parity21 _ (Nat.and_lt_two_pow psi (n4DirCW_lt_two_pow_21 d hd7 vs witR))]
    exact hwit_fast
  have hdir_masks : ∀ mask : ℕ, mask < 128 → n4CheckW d psi (n4MaskXor mask cw) = true := by
    intro mask hm
    have hcw_i : ∀ r : ℕ, r < 7 → cw.getD r 0 = n4DirCW d vs r := fun r hr => by
      simp [cw, List.getD_eq_getElem?_getD, hr]
    have h1 := n4CheckMasksAux_sound d psi (n4DirCW d vs 0) (n4DirCW d vs 1) (n4DirCW d vs 2)
      (n4DirCW d vs 3) (n4DirCW d vs 4) (n4DirCW d vs 5) (n4DirCW d vs 6) hdir_aux mask hm
    unfold n4MaskXor
    rw [hcw_i 0 (by decide), hcw_i 1 (by decide), hcw_i 2 (by decide), hcw_i 3 (by decide),
        hcw_i 4 (by decide), hcw_i 5 (by decide), hcw_i 6 (by decide)]
    exact h1
  -- Step 1: Prove `n4RatElem qm l c ∘ affMap8 d b vs = 0` using `eq_zero_of_poly2_of_eval_zero`!
  let resMap : F2Fun 8 →ₗ[ZMod 2] F2Fun d :=
    { toFun := fun f t => f (affMap8 d b vs t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hrat_zero : resMap (n4RatElem qm l c) = 0 := by
    have hrat_p2 : resMap (n4RatElem qm l c) ∈ polySubspace d 2 :=
      comp_mem_polySubspace_of_affine (affMap8 d b vs) (affMap8_affine d b vs)
        (n4AmbientSpace_le_polySubspace2 (n4RationalSpace_le_n4AmbientSpace
          (mem_n4RationalSpace_iff_exists_qlc.mpr ⟨qm, l, c, by omega, hl, hc, rfl⟩)))
    have hb_lt256 : b < 256 := Nat.and_lt_two_pow (n := 8) val (by decide)
    have hb0_fast : n4EvalRatFast qm l c b = false := by
      cases h : n4EvalRatFast qm l c b
      · rfl
      · simp [h] at hslot_ok
    have hb0 : n4EvalRatBool qm l c b = false := by
      rw [← n4EvalRatFast_eq qm l c b (by omega) hl hb_lt256]; exact hb0_fast
    simp only [hb0_fast, Bool.false_eq_true, ↓reduceIte] at hslot_ok
    refine eq_zero_of_poly2_of_eval_zero hrat_p2 ?_ ?_ ?_
    · change n4RatElem qm l c (affMap8 d b vs (fun _ => false)) = 0
      rw [affMap8, affVec8_zero, ← n4EvalRatBool_sound, hb0]; rfl
    · intro i
      have hi_mem : vs.getD i.val 0 ∈ vs := by
        have hi_lt : i.val < vs.length := by omega
        have hget : vs.getD i.val 0 = vs[i.val] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
        rw [hget]; exact List.getElem_mem hi_lt
      have hvi_lt : vs.getD i.val 0 < 256 :=
        of_decide_eq_true (List.all_eq_true.mp hvs_lt256 _ hi_mem)
      have hi_ok := List.all_eq_true.mp hslot_ok _ hi_mem
      have hbi : n4EvalRatBool qm l c (b ^^^ vs.getD i.val 0) = false := by
        rw [← n4EvalRatFast_eq qm l c (b ^^^ vs.getD i.val 0) (by omega) hl
          (Nat.xor_lt_two_pow (n := 8) hb_lt256 hvi_lt)]
        simpa using hi_ok
      change n4RatElem qm l c (affMap8 d b vs (basisVec i)) = 0
      rw [affMap8, affVec8_basis, ← n4EvalRatBool_sound, hbi]; rfl
    · intro i j hij
      have hq_pair := List.all_eq_true.mp hqmask_ok qm (List.mem_range.mpr hqm)
      simp only [hqmask_bit, Bool.not_true, Bool.false_or] at hq_pair
      have hi_ok := List.all_eq_true.mp hq_pair i.val (List.mem_range.mpr i.isLt)
      have hj_ok := List.all_eq_true.mp hi_ok j.val (List.mem_range.mpr j.isLt)
      have hij_val : i.val < j.val := hij
      simp only [hij_val, ↓reduceIte, Bool.not_eq_true'] at hj_ok
      change parallelogramFunctional i j (fun t => n4RatElem qm l c (affMap8 d b vs t)) = 0
      rw [parallelogram_n4RatElem_affMap8 d b qm l c vs i j hij, hj_ok]; rfl
  -- Step 2: Therefore EVERY wire function (and every gate) restricts into `n4AmbientSpace.map resMap`!
  have hgs_in : resMap g_s ∈ n4AmbientSpace.map resMap := hkill_gs d b vs hrat_zero
  have hwire_in : ∀ f ∈ mcProgramWireSpace C.program, resMap f ∈ n4AmbientSpace.map resMap := by
    intro f hf
    rw [hwire_eq] at hf
    rcases Submodule.mem_sup.mp hf with ⟨a, ha, g, hg, rfl⟩
    rcases Submodule.mem_span_singleton.mp hg with ⟨r, rfl⟩
    rw [map_add, map_smul]
    exact Submodule.add_mem _ (Submodule.mem_map_of_mem ha) (Submodule.smul_mem _ r hgs_in)
  have hamb_p2 : n4AmbientSpace.map resMap ≤ polySubspace d 2 := by
    rintro _ ⟨f, hf, rfl⟩
    exact comp_mem_polySubspace_of_affine (affMap8 d b vs) (affMap8_affine d b vs)
      (n4AmbientSpace_le_polySubspace2 hf)
  -- Step 3: Key lemma — any `F ∈ n4AmbientSpace.map resMap` that factors as `a * b'` (`a, b' ∈ affineSubspace d`)
  -- satisfies `psiFunc d psi F = 0`!
  have hpsi_rk2 : ∀ F ∈ n4AmbientSpace.map resMap,
      (∃ a b' : F2Fun d, a ∈ affineSubspace d ∧ b' ∈ affineSubspace d ∧ F = a * b') →
      psiFunc d psi F = 0 := by
    rintro F ⟨f0, hf0, rfl⟩ ⟨a, b', ha, hb', hab_eq⟩
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2)).mp hf0 with ⟨coeff, rfl⟩
    let mask : ℕ := ∑ r : Fin 7, if coeff ⟨9 + r.val, by omega⟩ = 1 then 2 ^ r.val else 0
    have hmask_lt : mask < 128 := by
      have heq : mask = decodeNat (fun r : Fin 7 => decide (coeff ⟨9 + r.val, by omega⟩ = 1)) := by
        unfold decodeNat; dsimp only [mask]
        refine Finset.sum_congr rfl fun r _ => by simp
      rw [heq]; exact decodeNat_lt_two_pow_sc _
    have hmask_bit : ∀ r : Fin 7, mask.testBit r.val = decide (coeff ⟨9 + r.val, by omega⟩ = 1) := fun r => by
      have heq : mask = decodeNat (fun j : Fin 7 => decide (coeff ⟨9 + j.val, by omega⟩ = 1)) := by
        unfold decodeNat; dsimp only [mask]
        refine Finset.sum_congr rfl fun j _ => by simp
      have h1 := congrFun (encodeNat_decodeNat_sc (fun j : Fin 7 => decide (coeff ⟨9 + j.val, by omega⟩ = 1))) r
      simpa [encodeNat, heq] using h1
    let w := n4MaskXor mask cw
    have hcw_get : ∀ (r : ℕ), r < 7 → cw.getD r 0 = n4DirCW d vs r := fun r hr => by
      simp [cw, List.getD_eq_getElem?_getD, hr]
    have hw_lt : w < 2 ^ 21 := by
      unfold w n4MaskXor
      have hc0 : (if mask.testBit 0 then cw.getD 0 0 else 0) < 2 ^ 21 := by
        split_ifs
        · rw [hcw_get 0 (by decide)]; exact n4DirCW_lt_two_pow_21 d hd7 vs 0
        · decide
      have hc1 : (if mask.testBit 1 then cw.getD 1 0 else 0) < 2 ^ 21 := by
        split_ifs
        · rw [hcw_get 1 (by decide)]; exact n4DirCW_lt_two_pow_21 d hd7 vs 1
        · decide
      have hc2 : (if mask.testBit 2 then cw.getD 2 0 else 0) < 2 ^ 21 := by
        split_ifs
        · rw [hcw_get 2 (by decide)]; exact n4DirCW_lt_two_pow_21 d hd7 vs 2
        · decide
      have hc3 : (if mask.testBit 3 then cw.getD 3 0 else 0) < 2 ^ 21 := by
        split_ifs
        · rw [hcw_get 3 (by decide)]; exact n4DirCW_lt_two_pow_21 d hd7 vs 3
        · decide
      have hc4 : (if mask.testBit 4 then cw.getD 4 0 else 0) < 2 ^ 21 := by
        split_ifs
        · rw [hcw_get 4 (by decide)]; exact n4DirCW_lt_two_pow_21 d hd7 vs 4
        · decide
      have hc5 : (if mask.testBit 5 then cw.getD 5 0 else 0) < 2 ^ 21 := by
        split_ifs
        · rw [hcw_get 5 (by decide)]; exact n4DirCW_lt_two_pow_21 d hd7 vs 5
        · decide
      have hc6 : (if mask.testBit 6 then cw.getD 6 0 else 0) < 2 ^ 21 := by
        split_ifs
        · rw [hcw_get 6 (by decide)]; exact n4DirCW_lt_two_pow_21 d hd7 vs 6
        · decide
      exact Nat.xor_lt_two_pow
        (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hc0 hc1) (Nat.xor_lt_two_pow hc2 hc3))
        (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hc4 hc5) hc6)
    have hcw_supp : ∀ (r : Fin 7) (t : Fin 21), (n4DirCW d vs r.val).testBit t.val = true →
        ∃ i j : Fin d, i < j ∧ n4PairIdx d i.val j.val = t.val := fun r t ht => by
      -- Follow the exact bit characterization of `n4DirCW`!
      have hinner : ∀ (l : List ℕ) (acc i0 : ℕ),
          (l.foldl (fun a j0 =>
            if i0 < j0 && n4Bilin r.val (vs.getD i0 0) (vs.getD j0 0) then
              a ||| (1 <<< n4PairIdx d i0 j0)
            else a) acc).testBit t.val =
          (acc.testBit t.val || l.any fun j0 => i0 < j0 && n4Bilin r.val (vs.getD i0 0) (vs.getD j0 0) &&
            decide (t.val = n4PairIdx d i0 j0)) := by
        intro l; induction l with
        | nil => intro acc i0; simp
        | cons j0 tl ih =>
            intro acc i0; simp only [List.foldl_cons, List.any_cons]; rw [ih]
            by_cases hc' : (i0 < j0 && n4Bilin r.val (vs.getD i0 0) (vs.getD j0 0)) = true
            · simp only [hc', ↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
                Nat.testBit_two_pow]
              have hsym : decide (n4PairIdx d i0 j0 = t.val) = decide (t.val = n4PairIdx d i0 j0) := by
                by_cases h : t.val = n4PairIdx d i0 j0 <;> simp [h, Ne.symm]
              rw [hsym, Bool.or_assoc]
            · simp only [hc', Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
      have houter : ∀ (l : List ℕ) (acc : ℕ),
          (l.foldl (fun a i0 =>
            (List.range d).foldl (fun a2 j0 =>
              if i0 < j0 && n4Bilin r.val (vs.getD i0 0) (vs.getD j0 0) then
                a2 ||| (1 <<< n4PairIdx d i0 j0)
              else a2) a) acc).testBit t.val =
          (acc.testBit t.val || l.any fun i0 =>
            (List.range d).any fun j0 =>
              i0 < j0 && n4Bilin r.val (vs.getD i0 0) (vs.getD j0 0) && decide (t.val = n4PairIdx d i0 j0)) := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons i0 tl ih =>
            intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih, hinner, Bool.or_assoc]
      unfold n4DirCW at ht
      rw [houter, Nat.zero_testBit, Bool.false_or, List.any_eq_true] at ht
      rcases ht with ⟨i0, hi0, hinner_ex⟩
      rw [List.any_eq_true] at hinner_ex
      rcases hinner_ex with ⟨j0, hj0, hcond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨⟨i0, List.mem_range.mp hi0⟩, ⟨j0, List.mem_range.mp hj0⟩, hcond.1.1, hcond.2.symm⟩
    have hw_supp : ∀ t : Fin 21, w.testBit t.val = true →
        ∃ i j : Fin d, i < j ∧ n4PairIdx d i.val j.val = t.val := fun t ht => by
      unfold w n4MaskXor at ht
      simp only [Nat.testBit_xor] at ht
      have hite_bit : ∀ (r : ℕ), r < 7 → ((if mask.testBit r then cw.getD r 0 else 0).testBit t.val) =
          (mask.testBit r && (n4DirCW d vs r).testBit t.val) := fun r hr => by
        cases mask.testBit r
        · simp
        · simp only [↓reduceIte, Bool.true_and, hcw_get r hr]
      rw [hite_bit 0 (by decide), hite_bit 1 (by decide), hite_bit 2 (by decide), hite_bit 3 (by decide),
          hite_bit 4 (by decide), hite_bit 5 (by decide), hite_bit 6 (by decide)] at ht
      by_contra hnot
      have h0 : ∀ (r : ℕ), r < 7 → (n4DirCW d vs r).testBit t.val = false := fun r hr => by
        cases h : (n4DirCW d vs r).testBit t.val
        · rfl
        · exact False.elim (hnot (hcw_supp ⟨r, hr⟩ t h))
      simp [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide),
            h0 4 (by decide), h0 5 (by decide), h0 6 (by decide)] at ht
    have hpar_w : ∀ i j : Fin d, i < j →
        parallelogramFunctional i j (resMap (∑ k : Fin 16, coeff k • n4AmbientBasis k)) =
          boolToZ2 (w.testBit (n4PairIdx d i.val j.val)) := fun i j hij => by
      rw [map_sum, map_sum]
      have hterm : ∀ k : Fin 16,
          parallelogramFunctional i j (resMap (coeff k • n4AmbientBasis k)) =
            if h9 : 9 ≤ k.val then
              coeff k * boolToZ2 (n4Bilin (k.val - 9) (vs.getD i.val 0) (vs.getD j.val 0))
            else 0 := fun k => by
        rw [map_smul, map_smul, smul_eq_mul]
        by_cases hk : 9 ≤ k.val
        · simp only [hk, ↓reduceDIte]
          rw [n4AmbientBasis_ge9 k hk]
          change coeff k * parallelogramFunctional i j (fun t => n4Mul ⟨k.val - 9, by omega⟩ (affMap8 d b vs t)) = _
          rw [parallelogram_n4Mul_affMap8 d b vs ⟨k.val - 9, by omega⟩ i j hij]
        · simp only [hk, ↓reduceDIte]
          have haff : resMap (n4AmbientBasis k) ∈ affineSubspace d :=
            comp_mem_affineSubspace_of_affine (affMap8 d b vs) (affMap8_affine d b vs)
              (n4AmbientBasis_lt9 k hk)
          rw [parallelogramFunctional_eq_zero_of_affine i j haff, mul_zero]
      simp_rw [hterm]
      have hfr16 : List.finRange 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
      rw [Fin.sum_univ_def, hfr16]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      unfold w n4MaskXor
      simp only [Nat.testBit_xor, boolToZ2_xor_sc]
      have hterm_r : ∀ (r : ℕ) (hr : r < 7),
          boolToZ2 ((if mask.testBit r then cw.getD r 0 else 0).testBit (n4PairIdx d i.val j.val)) =
          coeff ⟨9 + r, by omega⟩ * boolToZ2 (n4Bilin r (vs.getD i.val 0) (vs.getD j.val 0)) := fun r hr => by
        rw [hmask_bit ⟨r, hr⟩]
        rcases z2_cases (coeff ⟨9 + r, by omega⟩) with h0 | h1
        · rw [h0]; simp [boolToZ2]
        · rw [h1]; simp only [decide_true, ↓reduceIte, one_mul, hcw_get r hr,
            n4DirCW_testBit d hd7 vs r i.val j.val hij j.isLt]
      rw [hterm_r 0 (by decide), hterm_r 1 (by decide), hterm_r 2 (by decide), hterm_r 3 (by decide),
          hterm_r 4 (by decide), hterm_r 5 (by decide), hterm_r 6 (by decide)]
      change (if h9 : 9 ≤ (0 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (1 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (2 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (3 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (4 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (5 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (6 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (7 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (8 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (9 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (10 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (11 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (12 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (13 : Fin 16).val then _ else 0) +
        ((if h9 : 9 ≤ (14 : Fin 16).val then _ else 0) +
        (if h9 : 9 ≤ (15 : Fin 16).val then _ else 0))))))))))))))) = _
      simp only [show ¬ (9 ≤ (0 : Fin 16).val) by decide, show ¬ (9 ≤ (1 : Fin 16).val) by decide,
        show ¬ (9 ≤ (2 : Fin 16).val) by decide, show ¬ (9 ≤ (3 : Fin 16).val) by decide,
        show ¬ (9 ≤ (4 : Fin 16).val) by decide, show ¬ (9 ≤ (5 : Fin 16).val) by decide,
        show ¬ (9 ≤ (6 : Fin 16).val) by decide, show ¬ (9 ≤ (7 : Fin 16).val) by decide,
        show ¬ (9 ≤ (8 : Fin 16).val) by decide,
        show (9 ≤ (9 : Fin 16).val) by decide, show (9 ≤ (10 : Fin 16).val) by decide,
        show (9 ≤ (11 : Fin 16).val) by decide, show (9 ≤ (12 : Fin 16).val) by decide,
        show (9 ≤ (13 : Fin 16).val) by decide, show (9 ≤ (14 : Fin 16).val) by decide,
        show (9 ≤ (15 : Fin 16).val) by decide, ↓reduceDIte, zero_add]
      change coeff 9 * boolToZ2 (n4Bilin 0 (vs.getD i.val 0) (vs.getD j.val 0)) +
        (coeff 10 * boolToZ2 (n4Bilin 1 (vs.getD i.val 0) (vs.getD j.val 0)) +
        (coeff 11 * boolToZ2 (n4Bilin 2 (vs.getD i.val 0) (vs.getD j.val 0)) +
        (coeff 12 * boolToZ2 (n4Bilin 3 (vs.getD i.val 0) (vs.getD j.val 0)) +
        (coeff 13 * boolToZ2 (n4Bilin 4 (vs.getD i.val 0) (vs.getD j.val 0)) +
        (coeff 14 * boolToZ2 (n4Bilin 5 (vs.getD i.val 0) (vs.getD j.val 0)) +
        coeff 15 * boolToZ2 (n4Bilin 6 (vs.getD i.val 0) (vs.getD j.val 0))))))) =
        ((coeff 9 * boolToZ2 (n4Bilin 0 (vs.getD i.val 0) (vs.getD j.val 0)) +
          coeff 10 * boolToZ2 (n4Bilin 1 (vs.getD i.val 0) (vs.getD j.val 0))) +
         (coeff 11 * boolToZ2 (n4Bilin 2 (vs.getD i.val 0) (vs.getD j.val 0)) +
          coeff 12 * boolToZ2 (n4Bilin 3 (vs.getD i.val 0) (vs.getD j.val 0)))) +
        ((coeff 13 * boolToZ2 (n4Bilin 4 (vs.getD i.val 0) (vs.getD j.val 0)) +
          coeff 14 * boolToZ2 (n4Bilin 5 (vs.getD i.val 0) (vs.getD j.val 0))) +
         coeff 15 * boolToZ2 (n4Bilin 6 (vs.getD i.val 0) (vs.getD j.val 0)))
      ring
    -- Every 4×4 Pfaffian of `w` vanishes by `pfaff4_eq_zero_of_rank_le_two`, hence `n4IsRkLe2 d w = true`!
    have hrk2 : n4IsRkLe2 d w = true := by
      unfold n4IsRkLe2
      rw [List.all_eq_true]
      rintro ⟨a0, b0, c0, e0, pab, pce, pac, pbe, pae, pbc⟩ hqmem
      have hd_mem : d ∈ ([5, 6, 7] : List ℕ) := by
        have : d = 5 ∨ d = 6 ∨ d = 7 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      have hqv := List.all_eq_true.mp (List.all_eq_true.mp n4Quads_valid d hd_mem) _ hqmem
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqv
      rcases hqv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hce⟩, he'⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have ha' : a0 < d := by omega
      have hb'' : b0 < d := by omega
      have hc' : c0 < d := by omega
      have hpf := pfaff4_eq_zero_of_rank_le_two ha hb' ⟨a0, ha'⟩ ⟨b0, hb''⟩ ⟨c0, hc'⟩ ⟨e0, he'⟩
      rw [← hab_eq,
        hpar_w ⟨a0, ha'⟩ ⟨b0, hb''⟩ (Fin.mk_lt_mk.mpr hab),
        hpar_w ⟨c0, hc'⟩ ⟨e0, he'⟩ (Fin.mk_lt_mk.mpr hce),
        hpar_w ⟨a0, ha'⟩ ⟨c0, hc'⟩ (Fin.mk_lt_mk.mpr (Nat.lt_trans hab hbc)),
        hpar_w ⟨b0, hb''⟩ ⟨e0, he'⟩ (Fin.mk_lt_mk.mpr (Nat.lt_trans hbc hce)),
        hpar_w ⟨a0, ha'⟩ ⟨e0, he'⟩ (Fin.mk_lt_mk.mpr (Nat.lt_trans (Nat.lt_trans hab hbc) hce)),
        hpar_w ⟨b0, hb''⟩ ⟨c0, hc'⟩ (Fin.mk_lt_mk.mpr hbc)] at hpf
      rw [← boolToZ2_and_sc, ← boolToZ2_and_sc, ← boolToZ2_and_sc,
        ← boolToZ2_xor_sc, ← boolToZ2_xor_sc] at hpf
      cases hval : (xor (xor (w.testBit (n4PairIdx d a0 b0) && w.testBit (n4PairIdx d c0 e0))
                             (w.testBit (n4PairIdx d a0 c0) && w.testBit (n4PairIdx d b0 e0)))
                        (w.testBit (n4PairIdx d a0 e0) && w.testBit (n4PairIdx d b0 c0)))
      · dsimp only; rw [hval]; rfl
      · rw [hval] at hpf; cases hpf
    -- By `hdir_masks` at `mask`, `parity21 (psi &&& w) = false`, so `psiFunc d psi = 0`!
    have hmask_ok := hdir_masks mask hmask_lt
    have hpar_false : parity21 (psi &&& w) = false := by
      cases hp : parity21 (psi &&& w)
      · rfl
      · have hfp : fastPar21 (psi &&& w) = true := by
          rw [fastPar21_eq_parity21 _ (Nat.and_lt_two_pow psi hw_lt)]; exact hp
        unfold n4CheckW at hmask_ok
        change (if fastPar21 (psi &&& w) = true then !n4IsRkLe2 d w else true) = true at hmask_ok
        simp [hfp, hrk2] at hmask_ok
    rw [psiFunc_eq_parity21 d psi w hd7 hw_lt _ hpar_w hw_supp, hpar_false]; rfl
  -- Step 4: Strong induction over all 8 gates of `C` proving `psiFunc d psi (resMap (g_t)) = 0`!
  have hgates_zero : ∀ t : Fin C.mcSize, psiFunc d psi (resMap (mcProgramGateFuns C.program t)) = 0 := by
    have hall : ∀ m : ℕ, ∀ hm : m < C.mcSize,
        psiFunc d psi (resMap (mcProgramGateFuns C.program ⟨m, hm⟩)) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
          intro hm
          obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier C.program ⟨m, hm⟩
          have hsub_in : ∀ w ∈ affineSubspace 8 ⊔ Submodule.span (ZMod 2)
              (Set.image (mcProgramGateFuns C.program) {t : Fin C.mcSize | t.val < m}),
              resMap w ∈ polySubspace d 2 ∧ psiFunc d psi (resMap w) = 0 := by
            intro w hw
            rcases Submodule.mem_sup.mp hw with ⟨a, ha, g, hg, rfl⟩
            have ha_aff : resMap a ∈ affineSubspace d :=
              comp_mem_affineSubspace_of_affine (affMap8 d b vs) (affMap8_affine d b vs) ha
            have ha_p2 : resMap a ∈ polySubspace d 2 := affineSubspace_le_polySubspace (by decide) ha_aff
            have ha_psi : psiFunc d psi (resMap a) = 0 := psiFunc_kills_affine d psi ha_aff
            have hg_both : resMap g ∈ polySubspace d 2 ∧ psiFunc d psi (resMap g) = 0 := by
              refine Submodule.span_induction
                (p := fun z _ => resMap z ∈ polySubspace d 2 ∧ psiFunc d psi (resMap z) = 0)
                ?_ (by simp) (fun x y _ _ hx hy => by
                  rw [map_add, map_add]; exact ⟨Submodule.add_mem _ hx.1 hy.1, by rw [hx.2, hy.2, add_zero]⟩)
                (fun r x _ hx => by
                  rw [map_smul, map_smul]; exact ⟨Submodule.smul_mem _ r hx.1, by rw [hx.2, smul_zero]⟩) hg
              rintro _ ⟨t, ht, rfl⟩
              have ht_mem : mcProgramGateFuns C.program t ∈ mcProgramWireSpace C.program :=
                Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩)
              exact ⟨hamb_p2 (hwire_in _ ht_mem), ih t.val ht t.isLt⟩
            rw [map_add, map_add]
            exact ⟨Submodule.add_mem _ ha_p2 hg_both.1, by rw [ha_psi, hg_both.2, add_zero]⟩
          obtain ⟨hu_p2, hu_psi⟩ := hsub_in u hu
          obtain ⟨hv_p2, hv_psi⟩ := hsub_in v hv
          have hgt_in : resMap (mcProgramGateFuns C.program ⟨m, hm⟩) ∈ n4AmbientSpace.map resMap :=
            hwire_in _ (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩))
          have hgt_eq : resMap (mcProgramGateFuns C.program ⟨m, hm⟩) = resMap u * resMap v := by
            rw [hprod]; rfl
          have huv_p2 : resMap u * resMap v ∈ polySubspace d 2 := by
            rw [← hgt_eq]; exact hamb_p2 hgt_in
          rw [hgt_eq]
          rcases quad_prod_rigidity (resMap u) (resMap v) hu_p2 hv_p2 huv_p2 with hrk2 | ⟨α, β, c0, hlin⟩
          · exact hpsi_rk2 _ (hgt_eq ▸ hgt_in) hrk2
          · rw [hlin, map_add, map_add, map_smul, map_smul, map_smul, hu_psi, hv_psi,
              psiFunc_kills_affine d psi (one_mem_affineSubspace d)]
            simp
    exact fun t => hall t.val t.isLt
  -- Step 5: Hence `psiFunc d psi (resMap f) = 0` for ALL `f ∈ mcProgramWireSpace C.program`,
  -- contradicting `psiFunc d psi (resMap (n4Mul witR)) = 1`!
  have hwire_psi : ∀ f ∈ mcProgramWireSpace C.program, psiFunc d psi (resMap f) = 0 := by
    intro f hf
    rcases Submodule.mem_sup.mp hf with ⟨a, ha, g, hg, rfl⟩
    have ha_aff : resMap a ∈ affineSubspace d :=
      comp_mem_affineSubspace_of_affine (affMap8 d b vs) (affMap8_affine d b vs) ha
    rw [map_add, map_add, psiFunc_kills_affine d psi ha_aff, zero_add]
    refine Submodule.span_induction (p := fun z _ => psiFunc d psi (resMap z) = 0)
      ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [map_smul, map_smul, hx, smul_zero]) hg
    rintro _ ⟨t, rfl⟩
    exact hgates_zero t
  have h0 := hwire_psi (n4Mul ⟨witR, hwitR⟩) (hmul_mem ⟨witR, hwitR⟩)
  have hcw_wit : cw.getD witR 0 = n4DirCW d vs witR := by
    simp [cw, List.getD_eq_getElem?_getD, hwitR]
  have hcw_supp_wit : ∀ t : Fin 21, (n4DirCW d vs witR).testBit t.val = true →
      ∃ i j : Fin d, i < j ∧ n4PairIdx d i.val j.val = t.val := fun t ht => by
    have hinner : ∀ (l : List ℕ) (acc i0 : ℕ),
        (l.foldl (fun a j0 =>
          if i0 < j0 && n4Bilin witR (vs.getD i0 0) (vs.getD j0 0) then
            a ||| (1 <<< n4PairIdx d i0 j0)
          else a) acc).testBit t.val =
        (acc.testBit t.val || l.any fun j0 => i0 < j0 && n4Bilin witR (vs.getD i0 0) (vs.getD j0 0) &&
          decide (t.val = n4PairIdx d i0 j0)) := by
      intro l; induction l with
      | nil => intro acc i0; simp
      | cons j0 tl ih =>
          intro acc i0; simp only [List.foldl_cons, List.any_cons]; rw [ih]
          by_cases hc' : (i0 < j0 && n4Bilin witR (vs.getD i0 0) (vs.getD j0 0)) = true
          · simp only [hc', ↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
              Nat.testBit_two_pow]
            have hsym : decide (n4PairIdx d i0 j0 = t.val) = decide (t.val = n4PairIdx d i0 j0) := by
              by_cases h : t.val = n4PairIdx d i0 j0 <;> simp [h, Ne.symm]
            rw [hsym, Bool.or_assoc]
          · simp only [hc', Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
    have houter : ∀ (l : List ℕ) (acc : ℕ),
        (l.foldl (fun a i0 =>
          (List.range d).foldl (fun a2 j0 =>
            if i0 < j0 && n4Bilin witR (vs.getD i0 0) (vs.getD j0 0) then
              a2 ||| (1 <<< n4PairIdx d i0 j0)
            else a2) a) acc).testBit t.val =
        (acc.testBit t.val || l.any fun i0 =>
          (List.range d).any fun j0 =>
            i0 < j0 && n4Bilin witR (vs.getD i0 0) (vs.getD j0 0) && decide (t.val = n4PairIdx d i0 j0)) := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons i0 tl ih =>
          intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih, hinner, Bool.or_assoc]
    unfold n4DirCW at ht
    rw [houter, Nat.zero_testBit, Bool.false_or, List.any_eq_true] at ht
    rcases ht with ⟨i0, hi0, hinner_ex⟩
    rw [List.any_eq_true] at hinner_ex
    rcases hinner_ex with ⟨j0, hj0, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨⟨i0, List.mem_range.mp hi0⟩, ⟨j0, List.mem_range.mp hj0⟩, hcond.1.1, hcond.2.symm⟩
  have h1 : psiFunc d psi (resMap (n4Mul ⟨witR, hwitR⟩)) = 1 := by
    rw [psiFunc_eq_parity21 d psi (n4DirCW d vs witR) hd7 (n4DirCW_lt_two_pow_21 d hd7 vs witR)
      (resMap (n4Mul ⟨witR, hwitR⟩))
      (fun i j hij => by
        rw [n4DirCW_testBit d hd7 vs witR i.val j.val hij j.isLt]
        exact parallelogram_n4Mul_affMap8 d b vs ⟨witR, hwitR⟩ i j hij)
      hcw_supp_wit]
    rw [← hcw_wit, hwit_par]; rfl
  exact one_ne_zero (h1.symm.trans h0)

private theorem finrank_span_range_le_b256 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ m := by
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
  have hrange : Submodule.span (ZMod 2) (Set.range v) = LinearMap.range ψ := by
    ext x
    rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
    rfl
  rw [hrange]
  calc Module.finrank (ZMod 2) (LinearMap.range ψ)
      ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := LinearMap.finrank_range_le ψ
    _ = m := by simp

private theorem module_finite_span_range_b256 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    Module.Finite (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) := by
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
  have hrange : Submodule.span (ZMod 2) (Set.range v) = LinearMap.range ψ := by
    ext x
    rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
    rfl
  rw [hrange]
  exact Module.Finite.range ψ

/-- **Gregory Morse's Exact `N₄` Lower Bound (`arXiv:2608.30238`) Directly on `MCCircuit 8 7`
(`9 ≤ C.mcSize`, Strictly Exceeding Input Dimension `n = 8`!):**
Every unrestricted `MCCircuit 8 7` computing 4×4 binary polynomial multiplication `polyMulF2 4`
requires at least **`9` `AND` gates**! -/
theorem polyMulF2_4_mc_ge_9 (C : MCCircuit 8 7)
    (hC : ∀ z r, C.eval z r = polyMulF2 4 z r) :
    9 ≤ C.mcSize := by
  have h7 : 7 ≤ C.mcSize := polyMulF2_mc_ge_two_mul_sub_one 4 (by decide) C hC
  by_contra hlt
  have hmul_mem : ∀ r : Fin 7, n4Mul r ∈ mcProgramWireSpace C.program := fun r => by
    rw [n4Mul_eq_polyMulF2 r]
    have heq : boolFunToZ2 (fun x => polyMulF2 4 x r) = boolFunToZ2 (fun x => C.eval x r) := by
      funext x; simp [boolFunToZ2, hC x r]
    rw [heq]
    exact mcCircuit_outputs_mem_wireSpace C r
  have hamb_le : n4AmbientSpace ≤ mcProgramWireSpace C.program := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact Submodule.mem_sup_left (one_mem_affineSubspace 8)
    · exact Submodule.mem_sup_left (coord_mem_affineSubspace 8 0)
    · exact Submodule.mem_sup_left (coord_mem_affineSubspace 8 1)
    · exact Submodule.mem_sup_left (coord_mem_affineSubspace 8 2)
    · exact Submodule.mem_sup_left (coord_mem_affineSubspace 8 3)
    · exact Submodule.mem_sup_left (coord_mem_affineSubspace 8 4)
    · exact Submodule.mem_sup_left (coord_mem_affineSubspace 8 5)
    · exact Submodule.mem_sup_left (coord_mem_affineSubspace 8 6)
    · exact Submodule.mem_sup_left (coord_mem_affineSubspace 8 7)
    · exact hmul_mem 0
    · exact hmul_mem 1
    · exact hmul_mem 2
    · exact hmul_mem 3
    · exact hmul_mem 4
    · exact hmul_mem 5
    · exact hmul_mem 6
  have _ : Module.Finite (ZMod 2) (affineSubspace 8) := module_finite_span_range_b256 (affineBasis 8)
  have _ : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns C.program))) :=
    module_finite_span_range_b256 (mcProgramGateFuns C.program)
  have _ : Module.Finite (ZMod 2) (mcProgramWireSpace C.program) := by
    unfold mcProgramWireSpace; infer_instance
  -- Helper: it is IMPOSSIBLE for all gates of `C` to lie in `n4AmbientSpace`!
  have hnot_all_amb : ¬ (∀ j : Fin C.mcSize, mcProgramGateFuns C.program j ∈ n4AmbientSpace) := by
    intro hall_amb
    have hgates : ∀ j : Fin C.mcSize, mcProgramGateFuns C.program j ∈ n4RationalSpace := by
      have hall : ∀ m : ℕ, ∀ hm : m < C.mcSize,
          mcProgramGateFuns C.program ⟨m, hm⟩ ∈ n4RationalSpace := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
            intro hm
            obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier C.program ⟨m, hm⟩
            have hsub :
                affineSubspace 8 ⊔ Submodule.span (ZMod 2)
                  (Set.image (mcProgramGateFuns C.program) {t : Fin C.mcSize | t.val < m}) ≤
                n4RationalSpace := by
              apply sup_le affineSubspace_eight_le_n4RationalSpace
              apply Submodule.span_le.mpr
              rintro _ ⟨t, ht, rfl⟩
              exact ih t.val ht t.isLt
            have hga := hall_amb ⟨m, hm⟩
            rw [hprod] at hga ⊢
            exact n4_rational_closure (hsub hu) (hsub hv) hga
      exact fun j => hall j.val j.isLt
    have hwire_rat : mcProgramWireSpace C.program ≤ n4RationalSpace := by
      apply sup_le affineSubspace_eight_le_n4RationalSpace
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hgates j
    exact n4_mul_one_not_mem_rationalSpace (hwire_rat (hmul_mem 1))
  have hcases : C.mcSize = 7 ∨ C.mcSize = 8 := by omega
  rcases hcases with h7' | h8'
  · -- `C.mcSize = 7`: `finrank wireSpace ≤ 9 + 7 = 16 = finrank n4AmbientSpace`, so all gates lie in `n4AmbientSpace`!
    have hwire_dim : Module.finrank (ZMod 2) (mcProgramWireSpace C.program) ≤ 16 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (affineSubspace 8) (Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns C.program)))
      have ha := affineSubspace_finrank_le 8
      have hg := finrank_span_range_le_b256 (mcProgramGateFuns C.program)
      unfold mcProgramWireSpace; omega
    have hfinal_eq : mcProgramWireSpace C.program = n4AmbientSpace := by
      symm
      exact Submodule.eq_of_le_of_finrank_le hamb_le (by rw [n4AmbientSpace_finrank]; exact hwire_dim)
    exact hnot_all_amb fun j => by
      rw [← hfinal_eq]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  · -- `C.mcSize = 8`: find the LEAST gate `s` outside `n4AmbientSpace`!
    have hex : ∃ m : ℕ, ∃ hm : m < C.mcSize, mcProgramGateFuns C.program ⟨m, hm⟩ ∉ n4AmbientSpace := by
      by_contra hnone
      push Not at hnone
      exact hnot_all_amb fun j => hnone j.val j.isLt
    classical
    let s : ℕ := Nat.find hex
    obtain ⟨hs_lt, hs_not_amb⟩ := Nat.find_spec hex
    have hprev_amb : ∀ m : ℕ, m < s → ∀ hm : m < C.mcSize,
        mcProgramGateFuns C.program ⟨m, hm⟩ ∈ n4AmbientSpace := fun m hm_s hm => by
      by_contra hnot
      exact Nat.find_min hex hm_s ⟨hm, hnot⟩
    -- All gates strictly before `s` lie in `n4RationalSpace`!
    have hprev_rat : ∀ m : ℕ, m < s → ∀ hm : m < C.mcSize,
        mcProgramGateFuns C.program ⟨m, hm⟩ ∈ n4RationalSpace := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
          intro hm_s hm
          obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier C.program ⟨m, hm⟩
          have hsub :
              affineSubspace 8 ⊔ Submodule.span (ZMod 2)
                (Set.image (mcProgramGateFuns C.program) {t : Fin C.mcSize | t.val < m}) ≤
              n4RationalSpace := by
            apply sup_le affineSubspace_eight_le_n4RationalSpace
            apply Submodule.span_le.mpr
            rintro _ ⟨t, ht, rfl⟩
            exact ih t.val ht (lt_trans ht hm_s) t.isLt
          have hga := hprev_amb m hm_s hm
          rw [hprod] at hga ⊢
          exact n4_rational_closure (hsub hu) (hsub hv) hga
    -- Hence `g_s = u * v` with `u, v ∈ n4RationalSpace` and `u * v ∉ n4AmbientSpace`!
    let g_s : F2Fun 8 := mcProgramGateFuns C.program ⟨s, hs_lt⟩
    obtain ⟨u, v, hu, hv, hgs_eq⟩ := mcProgram_gate_is_prod_earlier C.program ⟨s, hs_lt⟩
    have hsub_s :
        affineSubspace 8 ⊔ Submodule.span (ZMod 2)
          (Set.image (mcProgramGateFuns C.program) {t : Fin C.mcSize | t.val < s}) ≤
        n4RationalSpace := by
      apply sup_le affineSubspace_eight_le_n4RationalSpace
      apply Submodule.span_le.mpr
      rintro _ ⟨t, ht, rfl⟩
      exact hprev_rat t.val ht t.isLt
    have hu_rat : u ∈ n4RationalSpace := hsub_s hu
    have hv_rat : v ∈ n4RationalSpace := hsub_s hv
    -- Dimension squeeze: `16 < finrank (n4AmbientSpace ⊔ span{g_s}) ≤ finrank wireSpace ≤ 17`!
    have hsup_le : n4AmbientSpace ⊔ Submodule.span (ZMod 2) {g_s} ≤ mcProgramWireSpace C.program :=
      sup_le hamb_le (Submodule.span_singleton_le_iff_mem _ _ |>.mpr
        (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨s, hs_lt⟩, rfl⟩)))
    have hlt_sub : n4AmbientSpace < n4AmbientSpace ⊔ Submodule.span (ZMod 2) {g_s} := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have hmem : g_s ∈ n4AmbientSpace := by
        rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      exact hs_not_amb hmem
    have hfin_lt : Module.finrank (ZMod 2) n4AmbientSpace <
        Module.finrank (ZMod 2) ↥(n4AmbientSpace ⊔ Submodule.span (ZMod 2) {g_s}) :=
      Submodule.finrank_lt_finrank_of_lt hlt_sub
    have hwire_dim : Module.finrank (ZMod 2) (mcProgramWireSpace C.program) ≤ 17 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (affineSubspace 8) (Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns C.program)))
      have ha := affineSubspace_finrank_le 8
      have hg := finrank_span_range_le_b256 (mcProgramGateFuns C.program)
      unfold mcProgramWireSpace; omega
    have hwire_eq : mcProgramWireSpace C.program = n4AmbientSpace ⊔ Submodule.span (ZMod 2) {g_s} := by
      symm
      exact Submodule.eq_of_le_of_finrank_le hsup_le (by rw [n4AmbientSpace_finrank] at hfin_lt; omega)
    -- Parameterize `u` and `v` in `n4RationalSpace` and pick the defect killer `w = n4RatElem qw lw cw` (`qw < 7`)!
    obtain ⟨qu, lu, cu, hqu, hlu, hcu, hu_eq⟩ := mem_n4RationalSpace_iff_exists_qlc.mp hu_rat
    obtain ⟨qv, lv, cv, hqv, hlv, hcv, hv_eq⟩ := mem_n4RationalSpace_iff_exists_qlc.mp hv_rat
    have hnot_const : ∀ (q l c : ℕ), q = 0 → l = 0 →
        n4RatElem q l c = 0 ∨ n4RatElem q l c = 1 := fun q l c hq0 hl0 => by
      subst hq0; subst hl0
      unfold n4RatElem n4QuadPart n4LinPart
      simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
      split_ifs
      · right; funext x; simp
      · left; funext x; simp
    have hu_nc : ¬ (qu = 0 ∧ lu = 0) := by
      rintro ⟨hq0, hl0⟩
      rcases hnot_const qu lu cu hq0 hl0 with hu0 | hu1
      · apply hs_not_amb
        rw [hgs_eq, hu_eq, hu0, zero_mul]; exact Submodule.zero_mem _
      · apply hs_not_amb
        rw [hgs_eq, hu_eq, hu1, one_mul]; exact n4RationalSpace_le_n4AmbientSpace hv_rat
    have hv_nc : ¬ (qv = 0 ∧ lv = 0) := by
      rintro ⟨hq0, hl0⟩
      rcases hnot_const qv lv cv hq0 hl0 with hv0 | hv1
      · apply hs_not_amb
        rw [hgs_eq, hv_eq, hv0, mul_zero]; exact Submodule.zero_mem _
      · apply hs_not_amb
        rw [hgs_eq, hv_eq, hv1, mul_one]; exact n4RationalSpace_le_n4AmbientSpace hu_rat
    by_cases hqu7 : qu < 7
    · exact n4_contradiction_on_subspace C hC h8' hmul_mem g_s hwire_eq qu lu cu hqu7 hlu hcu hu_nc
        (fun d b vs hzero => by
          have hgs0 : (fun t : Fin d → Bool => g_s (affMap8 d b vs t)) = 0 := by
            funext t
            change mcProgramGateFuns C.program ⟨s, hs_lt⟩ (affMap8 d b vs t) = 0
            rw [hgs_eq, hu_eq]
            change n4RatElem qu lu cu (affMap8 d b vs t) * v (affMap8 d b vs t) = 0
            rw [congrFun hzero t]; simp
          rw [hgs0]; exact Submodule.zero_mem _)
    · by_cases hqv7 : qv < 7
      · exact n4_contradiction_on_subspace C hC h8' hmul_mem g_s hwire_eq qv lv cv hqv7 hlv hcv hv_nc
          (fun d b vs hzero => by
            have hgs0 : (fun t : Fin d → Bool => g_s (affMap8 d b vs t)) = 0 := by
              funext t
              change mcProgramGateFuns C.program ⟨s, hs_lt⟩ (affMap8 d b vs t) = 0
              rw [hgs_eq, hv_eq]
              change u (affMap8 d b vs t) * n4RatElem qv lv cv (affMap8 d b vs t) = 0
              rw [congrFun hzero t]; simp
            rw [hgs0]; exact Submodule.zero_mem _)
      · -- Both `qu = 7` and `qv = 7`! Then `w = u + v = n4RatElem 0 (lu ^^^ lv) (cu ^^^ cv)` has `lu ^^^ lv ≠ 0`!
        have hqu_eq : qu = 7 := by omega
        have hqv_eq : qv = 7 := by omega
        have huv_add : u + v = n4RatElem 0 (lu ^^^ lv) (cu ^^^ cv) := by
          rw [hu_eq, hv_eq, hqu_eq, hqv_eq]
          funext x
          unfold n4RatElem n4QuadPart n4LinPart
          have hlin : (∑ k : Fin 8, if lu.testBit k.val then boolToZ2 (x k) else 0) +
              (∑ k : Fin 8, if lv.testBit k.val then boolToZ2 (x k) else 0) =
              ∑ k : Fin 8, if (lu ^^^ lv).testBit k.val then boolToZ2 (x k) else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Nat.testBit_xor]
            cases lu.testBit k.val <;> cases lv.testBit k.val <;> simp [z2_add_self_b256]
          have hc_eq : (if cu % 2 == 1 then (1 : ZMod 2) else 0) +
              (if cv % 2 == 1 then (1 : ZMod 2) else 0) =
              if (cu ^^^ cv) % 2 == 1 then (1 : ZMod 2) else 0 := by
            have hcu' : cu = 0 ∨ cu = 1 := by omega
            have hcv' : cv = 0 ∨ cv = 1 := by omega
            rcases hcu' with rfl | rfl <;> rcases hcv' with rfl | rfl <;> decide
          simp only [Pi.add_apply, apply_ite (fun f : F2Fun 8 => f x), Pi.zero_apply, Pi.one_apply,
            show (7 : ℕ).testBit 0 = true from rfl, show (7 : ℕ).testBit 1 = true from rfl,
            show (7 : ℕ).testBit 2 = true from rfl, Nat.zero_testBit, Bool.false_eq_true,
            ↓reduceIte, add_zero, zero_add]
          have h2 : (2 : ZMod 2) = 0 := by decide
          calc (n4Mul 0 x + n4Mul 6 x + n4TargetSum x +
                ∑ k : Fin 8, if lu.testBit k.val then boolToZ2 (x k) else 0) +
                (if cu % 2 == 1 then 1 else 0) +
               ((n4Mul 0 x + n4Mul 6 x + n4TargetSum x +
                ∑ k : Fin 8, if lv.testBit k.val then boolToZ2 (x k) else 0) +
                (if cv % 2 == 1 then 1 else 0))
              = (2 : ZMod 2) * (n4Mul 0 x + n4Mul 6 x + n4TargetSum x) +
                ((∑ k : Fin 8, if lu.testBit k.val then boolToZ2 (x k) else 0) +
                 (∑ k : Fin 8, if lv.testBit k.val then boolToZ2 (x k) else 0)) +
                ((if cu % 2 == 1 then 1 else 0) + (if cv % 2 == 1 then 1 else 0)) := by ring
            _ = _ := by rw [h2, zero_mul, zero_add, hlin, hc_eq]
        have hxor_ne : lu ^^^ lv ≠ 0 := by
          intro hxz
          rcases hnot_const 0 (lu ^^^ lv) (cu ^^^ cv) rfl hxz with h0 | h1
          · rw [h0] at huv_add
            have hveq : v = u := by
              have := congrArg (u + ·) huv_add
              simpa [← add_assoc, f2fun_add_self] using this
            apply hs_not_amb
            rw [hgs_eq, hveq, f2fun_mul_self]
            exact n4RationalSpace_le_n4AmbientSpace hu_rat
          · rw [h1] at huv_add
            have hveq : v = u + 1 := by
              have := congrArg (u + ·) huv_add
              simpa [← add_assoc, f2fun_add_self] using this
            apply hs_not_amb
            rw [hgs_eq, hveq, mul_add, f2fun_mul_self, mul_one, f2fun_add_self]
            exact Submodule.zero_mem _
        exact n4_contradiction_on_subspace C hC h8' hmul_mem g_s hwire_eq
          0 (lu ^^^ lv) (cu ^^^ cv) (by decide) (Nat.xor_lt_two_pow (n := 8) hlu hlv)
          (Nat.xor_lt_two_pow (n := 1) hcu hcv) (fun h => hxor_ne h.2)
          (fun d b vs hzero => by
            have hgs_u : (fun t : Fin d → Bool => g_s (affMap8 d b vs t)) =
                (fun t : Fin d → Bool => u (affMap8 d b vs t)) := by
              funext t
              have huvt : u (affMap8 d b vs t) + v (affMap8 d b vs t) = 0 := by
                have := congrFun hzero t
                rw [← huv_add] at this
                exact this
              have hvt : v (affMap8 d b vs t) = u (affMap8 d b vs t) := by
                have := congrArg (u (affMap8 d b vs t) + ·) huvt
                simpa [← add_assoc, z2_add_self_b256] using this
              change mcProgramGateFuns C.program ⟨s, hs_lt⟩ (affMap8 d b vs t) = u (affMap8 d b vs t)
              rw [hgs_eq]
              change u (affMap8 d b vs t) * v (affMap8 d b vs t) = u (affMap8 d b vs t)
              rw [hvt, z2_mul_self_b256]
            rw [hgs_u]
            exact ⟨u, n4RationalSpace_le_n4AmbientSpace hu_rat, rfl⟩)

/-- **Full-`B₂` Nonlinear-Gate Corollary of Morse's `N₄` Theorem (`9 ≤ C.nonlinearGateCount`):**
Every unrestricted full-16-gate `B2Circuit 8 7` computing `polyMulF2 4` requires at least **`9`
nonlinear gates**! -/
theorem polyMulF2_4_b2_nonlinear_ge_9 (C : B2Circuit 8 7)
    (hC : ∀ z r, C.eval z r = polyMulF2 4 z r) :
    9 ≤ C.nonlinearGateCount := by
  let M : MCCircuit 8 7 := b2Circuit_to_mcCircuit C
  have hM : ∀ z r, M.eval z r = polyMulF2 4 z r := fun z r =>
    (congrFun (b2Circuit_to_mcCircuit_eval C z) r).trans (hC z r)
  have h := polyMulF2_4_mc_ge_9 M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-- **Exact Multiplicative Complexity of 4×4 Binary Polynomial Multiplication (`MC(Mul₄) = 9 > 8`):**
First unconditional `MC > n` (strictly exceeding input dimension `n = 8`) exact characterization on
binary polynomial multiplication! -/
theorem polyMulF2_4_mc_exact :
    (∀ C : MCCircuit 8 7, (∀ z r, C.eval z r = polyMulF2 4 z r) → 9 ≤ C.mcSize) ∧
    (∃ C : MCCircuit 8 7, C.mcSize = 9 ∧ ∀ z r, C.eval z r = polyMulF2 4 z r) :=
  ⟨polyMulF2_4_mc_ge_9, polyMulF2_4_mc_upper⟩

/-! ## Section 2: Bitcoin `secp256k1` `k = 20` Sliced-ANF Push (`271 / 272 / 271 ≤ MC`) -/

def cube20Cols : List ℕ := [
  0xcb94f97d0198adc712541449a0ee02aa1f45f73fb303bedc1221f5712bb90f1d,
  0x23490bf5869591643759abf93aec3737a8b3168d2cf7cd54173ab39db1f38acb,
  0xc1f93e44f61876f50bdf0dd128e183b1c9234f1fced16a0b766a8ba52fbb4b10,
  0x35469db0d772f07e978558264e8e056b41b22f3cc2dd8663435dea62e428b17d,
  0x3fb180e56f8ee46fde67f849431596c8fce51b679bbf435679269987e8f62884,
  0x813b426fd353c4d6d187725385e7e98e58fc36626b673b2fc5c87c3a37ad86c1,
  0x77cf37b1d11dabef179a44a341e16a7afe083c555513555b90076226a7ac8318,
  0xe9f7eb60e543de62f4390456c6b5c9c67c6cb3854a283bc25256e94db752cb80,
  0x889032c245510c26c704de484efd229a781ba7bd8d8a93e0c4d9905bfcd1c4f2,
  0xb7aec86eaeb1c5ae72e8f71626eed7007d3f2f1e506e4ddb0a1b3abcb32bde32,
  0x1b4ff6e70e048bf201647764db595fde738ac82136f6dd670683e4ab755afb46,
  0x8da93714c12ea6d1b302b8379ec5c39501c78fcf0b951ef13da29be88ac88499,
  0x7d6b5464447c6f9aac2f55348ca7c5e274676efc9dab3a2e372fdaf069a0720,
  0xc40160e9e71f27c9fc658111d6926c904b8988a55ab4cc10355e77974189ef38,
  0x8de16d93cb5ed67ca6a78d75134840c20576aeaafd98e6aae106d44832a32d07,
  0x976af5f816c1c7e197566836303934f14913957eb0386dc2e76de99008eb7f24,
  0x911f2299d6b0cc52db8b234277ba584835084bea1aa507f5b7626d3624a61c2,
  0xe723d747555640e268718eea39f803be43f470553d9020109792c42a5ab6314,
  0xc0276513fcec19f7f7d27daa21066369a2e781db5d254b7093cd9215513978ad,
  0xb02040aeb23907e0acc24567f79fe3be8928fc141ee784f06a71bf683e19ff26,
  0x508d9fd044894e472fc59b085733f2f426452fcac6fe52eeb4a0d4fca26614f9,
  0x4be77a9d7983363c151a6a78045a52d8b71c029d35d5890b15e39377ce7b83f1,
  0x35943344b94b1898ba6b25568ddfbe19f9ca7396b2a974bac3d6be356fde12b1,
  0xc8af041c84f65f4a897defaafdb1251861c4c398587650c110800e62f5950877,
  0xbf98c92bc74720e8e3efc8cd0393fcb34220c03d6ded1bb7f48a0957879a8ffc,
  0xecff17a097c975ff3120c28e0949333ffb502ce75c7514b325d25a08b5362b30,
  0x280da6e8b060a52ddf083a84f699dc2d836ebc9e0456547c1fbbb0e7e87f01d9,
  0x2b53d4fc1c4fd1e687a28c93300dd892088911e6e6b150798247692557b6e396,
  0x98cea4bb4b96a7de47f730c83ba45fe7d094c1fd9068721c2bb51b48bba4fd68,
  0xa939de4bc33f2fa401eebda88b9a3817b3491056435569df46dfba7f383a4dcd,
  0x82398184fa5ee4f58c4b127bce5d5f9a22e3c1cef910d9a70a873d1a27dea44d,
  0x8cc5956955c79a5fbc3f95e8efc170c8e6a83a219291c2977bec1dc0c02b3d75,
  0xe37f8c837d58b988b9b7ed0cb59d1dc6f4ade511fa59313f1d74283ba5b13337,
  0x2f354267a7b77bd0956b9e913c309772df90f9b3c02215ef0a14a394136b227c,
  0xb1459798bc413cb14df2cd3ee1078b2e443cc218c8ce99201b7f0d3fd9e91e88,
  0x8ff80934b31edd4b5bdf4dea9eb4d4d04137da230aa894570d09a13b950cdc56,
  0x3aa32e88f2048d5db2e7ab9653bc7e5008defaf3f9be2ae676fb792a229b38d0,
  0xe32e8304cbdfcb765a70b8aad24d0db7130311e58e69ef20bbba32e09046cd96,
  0x72fa29f8adfbef0d581fc9c31bb6b27906f475a48bcc61832c55f6ce6510f127,
  0x210b58d3c0a567c9bc5b602027b1e833407dc340085443631c9a8be74f5150d6,
  0xb9de4c65308331ac8db06d15e89b8bea9d8e8eec443c77a0a96ee6a7c77d2961,
  0x10e787ed9109c12ee522252f18720229c27bb30bedcc01d7251cec18bb684981,
  0x9af009b3b763254903a2bf15c5e55b6ad922f333150cbdbb8d2b0927d61bda2f,
  0x58268662ccd10c3bd5da8f5014912002d2678e37a34ae012cd9282d10a2806b4,
  0xda4d207d8f5aa06b0e9d95267577dcc38f7aeac634c926c9e02ae6b659ed63b3,
  0xf9c258c5a1e887d68580babb567ca2ff6b88d22519e10a05e10995d15607cb08,
  0xe9e9be75a6d13624170e199a670e1143786f3ca3108abc48ff5184d2ffc00353,
  0x59fc7587a7e50bd47cb4f845d8bc18ad0df25d8fa1069989d28a0e83614886d1,
  0x264f9944dcef2cbba1f907384922d5f282b1ad8de1fd1c2fa919360d28ed3850,
  0x17fc73eb93d42188fb811ce5f3dbfe75f5d945fd2f95bababf4faa470e117960,
  0x5757b1e17db0ad087c4f1ca7608b2eb16ccd807865545fb53bf7c55249c57aca,
  0x9129efbe4441c8639c84728cc0a4ee2c947a236d05f5d9746f009e7ed85d3bd9,
  0xdf104dd0364145025b2a9f3444bcdf13c291b246d09f2a3e01ac7ebe4ddb7e2b,
  0xd63795cb003e1411a3ac52610a1aabb0dbfb19c06dff3e77ef6bee432bd189ce,
  0xdf84071144fbde38f5d4febcc8ac43f488e64dfd8a763ea7daf531a465477723,
  0x3e00cfae090431771266fc6b4607faaeffaa3bde963509761baf6f8faaad44bb,
  0x8d807b8f35092caa4b186d65b56e77327083f3776a90519512c88e80d9c9580e,
  0xe8fffd07e246719e4d0a37cda0f317344f7e8a5cff75498f860ea599da159d27,
  0xbd061800c27ae84be6c6a46ee3d9d0e9c886d4d31bd94452ad089eaaf91bf09c,
  0x6c16a9e7731452892fa204735f5a35176ee7c639312960afee4c0eec15f1d64d,
  0x5b53063253e197f996f287f806e9763afdf91d82a590b06932e4c9f90b918a2,
  0x48e7c55036a6f77cae65b30a6dc1e4a282b98eb8ab6ff36e548db6868b63f4b0,
  0x8285934f7b98a5050298ae7e00991b153de57a6c991446c0034e800ff91d2646,
  0x7f6dd109210718d8135f97f1c518a7babf4330dd4e68b6332c1675a987497418,
  0x1347610c419076f4308b5f670096afe598274f9f75069a9774ff059dc7503d11,
  0xb7f180278d00b741dbf701d20f608653fe95b6e099b5a418ad204f4fe878d736,
  0x3b905d8c97e226180a3c5a315d0917dccc28165d4629383376ab039f8d19d926,
  0xcadec8a843fa432da17c9aa9a30883d9cc0b96131c6ce1d3027ae51c50c6b8b8,
  0xa040881c62fdca85849911e1ea8f80104a46745610233d1a577d1b1eb0cc0c07,
  0x1b1020f4e791a3fce2e2b0a60a8fef509cace8863f21b52bf9d7c5c50308b2af,
  0x62dd59dcb2e4be54274fc255f50eb31719ef6949f0d2ab60ad35dd8b217fe060,
  0x42997a9441fc45752c95bb2247cab65fa37da64318d847bd1d646691432b3571,
  0x78f9f69c02b903a4d8ebee3454e6f81a7b10355da39f6cc19f1c0d869a789f85,
  0x2f75c8a541f8878c4ae17aa74e770a9377714fab2b4f19f4986715f5e66a183,
  0xa4ea7e7c286786debd84e1c3ea9416b519f4fb17b14984fea704972c654028e9,
  0x337207fabde573dc67a1a0f5357c71ec7005150a754a9cb2a25c65da184cee01,
  0xb2a915699f7481ce464151355e5e24d202a2e98263739a97a6e1f28ac3572dac,
  0x765ccc7398df58dd63d40268bb638582486b318502c4b2f0934439c03ea60d8,
  0xbcdcbff551515928db048ec4bb431da82561c0a853709e9cacd9027ca53c5538,
  0x1686b50109cc3ea8af309afbe8d96b05ae3835d1680deec0d5a31c52269f71c9,
  0xc735c9a69ac26ee42fa2527395cd94580053da8b42f489079ade3ab8d50bd2f0,
  0x2eac2dd15ea1a8aba2bb4a8ac7456d50236d980be40f514536992f1dd1ca6d9a,
  0x9eb45c7bf3774453689102ccda6090574b531b8d452756a79486748ada5276d7,
  0x43597984562901536a2d42f5c5d42c04e4cdf4cbbe05e081de2acc2f85f5decf,
  0x7f5111c3a21705f8a20849a14aacf7e478e2b5373e7d4ade0bd52ce10ed0a3bb,
  0x85241ba558238937049f71d66e14b01d4f1d37ffebf0d9d967fd8aeb874c0386,
  0xd9768e22fcd4ec9c316b7c7a4d1d7fcfe8b4303ecad15b9fe72d01ba6b03d1dc,
  0xe6389914d676dc6d2dd06ea2b6eb1f17d1d9faf02cf3ce7faaf2496671550f1e,
  0x39683ab55eeaa03a07db4ec0b81e32d95820a6e1b07807d63c05ade81613bad,
  0x2da52944624361fc587aca78d720cc788f937e3ace7724ca926f6c9c6d1c909a,
  0x969e30093ea03e32b9d8c24c1a360c94ef65394bc4c6bc9425a2d7c341b9273a,
  0xfe6eaad5d6a4806ccf18d97d51f650569acd698775728bb08219571ceecd28fe,
  0x2fe1f15a007edc47863a506b457313f98cece0447433cfbea2cd7346033c3e29,
  0x9e8097a3d4066f8112d7802db16fe0f3b5ead86c6b50348259a7c40d653912bd,
  0xeb3bab84b97597a682f2b018f547c025c1da6b03e90022cf79fc10e7f683563e,
  0xcdc0e6546347d6fad0904fb6a3772d87a27f8ac236c63a78f47d97ce3d6cf0e5,
  0xff22b6e6089b41e7904a665887354dcd75f65efe3911554c976f91e7d8fad62,
  0x6d9cf2ace7ee3d446492c28ad4cef7e6e2dd1f6d8f3135bd31660b8f1a8c96b,
  0xda53d6cf636cfb68aee623b639768bbb0af1d562d4521b256a503185d86e9e3e,
  0xf9d8b5995762f2c3f0f3c0408fbf0697290f75daae6c81c8843f7f7ad80c9a9d,
  0x97438ed0a05e3f3f279812210e70d57e4c3e3ceea4abca7b1c29a5efb5a74f70,
  0xae5a2654c18005741d52f5014e9762759ea5801dc15bfb73c2f6a6242dc4e530,
  0x5cbe9e4bd1229d6ec7bbee8e0adde3199da6a727b5bcaba3ba50ad96dac508bd,
  0xe324597d31548c4b46adcbd0c94d5ce4e9881b2c3a6af5a57f9a3ad966a06c2e,
  0xb3a920607dbdc439ae0e6d7f741ec9f7b7de924cdf2bd218f65b4778bca9badd,
  0xfb9fa361e57b5e5357fcf816f0fc2d09c65b70a841d7e16eac82d1b4a6cacf93,
  0x4cbc31d4b1bcfdb1be1ee33b83d2828e8c420318875d249fe8bb5648a5015f8,
  0x37bc10d2093c5b01c5704968d443ddf7a79eb61a549189d68fef0223551f6b4a,
  0xcf31f54f473996f88b95d6fcb30a2f44239464c5147a33b8d06fdfac7dfccdc,
  0x5af1ad587ecc9fa7bdef1021fda8c81119943a9db8683dccdf8af322e336ba47,
  0xe59ba83156a78c82fd18210cb52046270176440c4af9d0efda59d768227da499,
  0x57341f8e5515ddcb635e10151a0807297b000682149e8bb5dadb1c496278ec0d,
  0xde69b0af48fa5d020d53269bc578bbd16ab85994e09f225fe3f9650156743e66,
  0x9acdd2ca9a339df291c19d2bf7d9211819ee8411cad6395be7e89908e72d6cdd,
  0x25580ec7968264f836adb4e40aa3c42b4686133a2c2a6bd78c20cbd50e01c5d8,
  0xb1fbacbb1e41e7e42c6b395011ca7089874538303bab43ca95422e8bffb11526,
  0xe2a6039ba003738517df8881d2bffce3017deed19175c64a8480c7a2c9839a76,
  0xca8bf39b9af7e8f06f16b469bca5d982363016cf983bf2c6ae66ef3908a18045,
  0xaf51bebe65f5195052c813a20b740aac9b2b0b865ea78b509703c07920cd19ae,
  0xed0b2021d8b186b8c837485cce71a38bb155f6dc1692942a86a439820be80953,
  0x67bdeefc1de2a0fc403cfb6ac0cb3e26bf96beef9f52d8a5848c5bc146b2daa9,
  0x50fd904a25ddb3b9d0a07c744d8b109dc4e39bcb2ba1c5d0304fb19ba8da351d,
  0x22573c8171d2c20bfc6e3a060a3ebc14bc1b9fe448983076e66eb94b143f3a32,
  0x4a5ae433f4a3e2864562223f465e04ccef6cb2992d275f084edc43c8e0871bb2,
  0xa83e6a3e20ba29ec40b068e98d1b9e59df32de150d4095f0848b31f8549ddb53,
  0x72a96bb975cb8cb9ce73f9c16a67e1a14e4d19a06fee11cb8df990b5349c7a29,
  0xaea345f0dc49e9cdd4d6afc846c2925d99fb6cc213e7f9ec68cd7d4c95f81ca8,
  0xbf82ae322f67262aaf6374b638fd68abbb07a7818caa45a0b919fbf5825c31d3,
  0xdd730d47608b1258201a2ffd34f9a643c2a959fb90b8a0e8846286229a8c80e6,
  0xed1869426714b76265fa92bb8ba19cf4d8113e4b0c8653bd978f605c84967777,
  0xc6b3c03564582a2dc1e01b220d71d3616ce64a4d0b40ed826b067feee27d7155,
  0x489b77455c9eb02f20a4da8761bdf1efa976e766ee15c363db0ce51aa5563afa,
  0x15e674bf35f02646cf7673e9d8d09e21a3a168c8b8781480ff434caa0b29f9cd,
  0x66663d9de268ebb6d39273bfa3967939ffaeb4f29cc0561feea41451bc5de71e,
  0xaf42c8e3cca7cba6816a2d749a55579ced8e64be616e24d453a7a1a5d175078b,
  0x786bdfc8cf17ecef38aec82fd271f9943ed7519e8aa5689d60d70d2be9b436b8,
  0x7f0f0d35f2c042160c12955309af616cfa6f6b87769ba8959a4fe0ab1acac73,
  0x63144ffcf43ec60b34c778c106f50473d0f0ee53cf6826b9d48a4ce74ab37c91,
  0x4fb5e2776d3c95653eb7a1da1d3b7ebf13586a5892544dd847d40d4b3c847787,
  0x8aefa073376154e5558669f0f78a335695d90e240958d1d0646b82501732b7ef,
  0x953b87c69b1145e107c8420688c520f613bd968c765bf74b433a21e4a4bc45a6,
  0x9ecccf67eef468bc15e6d17c53722f63bfddfe7c84121eb6308b8e9023873369,
  0xa0b7ca36835c03d4ea02c2ae9adad9caed58d0e1d9632fe80bb7ec2c0a4318b,
  0x8291c4fb2c7e510358a2db2452a7b70050d80559fc2a5cbbd93d2d99fb409398,
  0xbf63f60f6903da649a6844bd210f938725fbc0ca01c38bf83270a850afbe1502,
  0xbf032f30e1f26e6c498c23bacec485bfc67a0e4f683081e4aaf5078dc6c206ab,
  0xb61f4afa7c835864535348f26a2dd79b4b672e54d49fc6ef5b92f0a0be38fbe8,
  0xe02395918e4e5ec791faa7082edef21c84c4bb7169bb294c3e52cf0a615ecefa,
  0x26e0c7c1ae07a15e4cab209c2d3ff9f074c1b14515fb9e5b9ff2e75f958b4a2a,
  0xf09953213c7ee33eea716db5a8ea9d8bc638c603f3c402f8a2ab8f10684d134f,
  0x159d0f7ff692331474c3a0be7b7e35f538cc0cd8b645380b1442f7dc7da67930,
  0x188b9049d5697947c8a9063b8d9114a92f822ebf395d349068b92efb6b21f411,
  0x77af64e1808ec3ddbadd063e21deeb52489832a191e7c6390909129ffb32660a,
  0x99fea34422ca08700a3e35ba5134d7e215cd3563afd0d01cd51f58459ff21ac5,
  0x8843271d063ed7d1d58e7044d490ba97d0e58eb25b60dddb5d96787991bb3f59,
  0x30f827264a2ed29c1e90a5e08bcec8b124797e30f4741fed025b320c0154065b,
  0xc575dcdcf03fc04193f2e26143e690545b385c143d35d8fc739544f6f50a94f4,
  0x6a27d94222302a61e370335361c72316e331473ddb5b66aecde7ad613adb3d95,
  0x7f2fda04656a566036ed1b44ee4d945af16788c4733287b8c19a3ce33ffc0e86,
  0x94ef1e4f658ba258b58ef2457afb7ff7ec49704cd313f29a581f653310db0b2a,
  0xf1c673e7eab435f39f4ae543e3810320c38b24113b7509d128f4e2f05041451f,
  0x8f305f9825925a0f905639214d3414f3a6738eab0b742d1f22ed6962580ed136,
  0x890903829b0bd3cb9fc1b8965ef4d1ed623183b1b113f69e75adebcb208272eb,
  0x68b353a2629caf1b51c1a072d9a2803d81043e630e389a83d71b4a23d941bcf8,
  0xa4de2210b3e4f3e560acfef66bf42e41a5a19229a2132fd0105b75b9f2ae596a,
  0xbad2dfe65f6157043d9f66ae8537a80e88a7499a0f1de4ba836b7a5d9bdd5948,
  0x269b0399f339fbe59456525f1c51d633f4ce5be44816f32cfd55eae3ce989080,
  0x9545d0c02e703af7a210dfcdcb364a9476b3ee095bc272f66b1ab35c0001b2ce,
  0xf8cd2e17f1b61758109162e0ab23f782a4955be727df9ae28e59e3bf22043f0,
  0x6cf4f12637e715477387d242fe8af761785ac252ffa89e20d0881495bee49521,
  0x407f114cec578d0aeda7b76acc102001074ccc39538e9873a71742bf458f22f5,
  0x160ae04cca41c9f754c8a3cc3d14c776c0344bae8c002c0f074d594bab7d6185,
  0x7f763b598017a4127925bb265df3eb0ebcecaedb83ebf0e00b397ebb08d6b470,
  0x1a4c29ae7d2a0d09ad464ed843d56fb446b9b9b5924b8b406439b70bb0a79e08,
  0x607fa5851f95c881fa755791efa5d0f8d42574121f818717e187bb68d9c6eeb3,
  0x256ba8577ffd7e75fef70d0d2a99336a64270a8b9d0de29dcc2f835152222817,
  0xc8ff3873b512ae6f7de6adb1daec247211499ce13e9ca0ee350f0e1d3b864d7c,
  0xa8dae5bd1c892045f6d7eea3ad074bd647dd4de28e3e48445e48802107f38ccf,
  0x8ec6eb29e4c2ddd1a6ef33e7221f90ef3a4f56197bd968133eb2be5f3171e273,
  0xa93278ec1a2206a36d5da541a44cb344afcd56351f0c4f1a5877210e23298243,
  0x6e1f8f9934bb89276e44a1be8f097c9bb9dffd77b3088bf8559d4733021d09c,
  0x56d7b5f45a8ca198a863827fd39828f0b6d3835e57ffc8cd6e91d7957470a534,
  0x40010b49c67c591b60f3a104870f8e6e736b98e246f1bb1852ea9454cafc7cf9,
  0xfed503e35e1a7385fa25bd079a3e318f3ff63951c6a2589d4668b668eced5f11,
  0xa3d24b336738096727dfcc643abd0297aae2d211426e1fa8029ce5904d311c23,
  0x29926b560370181f76bf77a76153d97d0dbb71b9d0acdeb141deaf24083bf9ec,
  0xe71f33e59595591c50f42895ea905f0e7653b38a19ed662719a88722e0d81fce,
  0x62dab43d82161ee9b2d4002fab047de8126c4b92755fdfc925c8550bfbfecb80,
  0x515987df70ad6548e42df8a170010d3003398314354a0615c34c4ae3a81b1dfb,
  0x276a42ce426311dc2ccb6553179c238552c118d33d7a8c6753cc5f94f0c31c40,
  0x692fe7a274470d593eee2d6c5510d240fe7082951e9c1d7cb1323dc4f8a257e7,
  0xcfdaaa589c2a54299de58852d14fe85195237859e2a9880aadeea3f71c0cac4d,
  0x744c7fddce6eaf26d25359c95768581d1db442a083c50e9beb086b443a2627f2,
  0x42a145fad763fbd044eceb2117f8e34820121cfefa72783c09607e8a60d836a4,
  0x4c9d33d7c9a72fa1a4c6f1146e8ef2ec676f03b6084517c117dd897f1df40579,
  0x253c256047e5ca4c98726c3e25439d9dd92315a033069d45979e989c4086c4e3,
  0xd2a2dbbd352de95ee924a007c6087f11308f2e2bf23d2e06cf061c8b9a4dccab,
  0x35374a7ed1aab30dd929aa337abb2358d6f2d117fd7068a5788750d08b59b35a,
  0x913358ee97808836fcd455b8e62ff0ad86429a20878e813e45561629490c2396,
  0x4d980813309d6bcaf60856594c66befd489c0a6a4d02e6ef908c349b6dc9a49a,
  0x25fadcfa8ad685fb57824e21d436e39799ee65aa13243ef85b52c55622bae284,
  0x597a279698003ab7e5563f2c680c2bc668ef356297bd7258052199d5b86f8fb,
  0x4892ea78e721f5862dec9eca5c1b7c6772f1287bf54e7027d076a9a89dbf11a6,
  0x8cb9282a6a1a40bb96b7d443e1800fb50034b67ceb4695c0289af5696605b5ce,
  0xb14a9277f9d342a9530153eb35a7000897e8e27cc22d5937aaf427d04953de49,
  0x282fe742e151c0013e70c27f7c55ab531340c839b99f82b36ba75eb4a25c0130,
  0x3078103400d60e4ff7fea73edc1ef0424487c525e3a86d9480912cb6808cbeb7,
  0xcfe4a7f1888d218837916c0254f8ec4589da90906203ad6e27ee24850a5aa06,
  0x65723f5bd8b3ad51f57f9c203067ad6a4928afe885dae74b0a7e3a16488633d6,
  0xf80c3321808f6172dd5ebb666976de6f319117eea9359dd87b01df7d26770a3,
  0xc975b4550cc030532b3dae9b6c1f9775dbf8b480a25166a221eb66b7de370f12,
  0x72965cc406eaabbfe7ae8bc3e39a7272cdd353540db19c20442cf79052f2162f,
  0x5fe1e32f1b2fe0430765bd17712e0a379b0bb170e9a5856a0db44e412c18f475,
  0x99097b60215873dda8277ae7c9c0e39a013ca82ec11f88b2da6ab8b6b1d48503,
  0x3d44fe2e534bbb7da96f2c81c9e21d26bd8c81041c251f3ce2072dd111a01285,
  0x26b0128ae577bde59f0366fd7f2e725106b8157ed44f23900b28c87ea995f6c2,
  0x928a270df4ec6610654e9de7657c6d303f4de85d9c8dd361acd68d2dbccd83f6,
  0x285b40e78e19335eae757f9c81d69cb4b2251387acba4fafafb73d2ff1418da7,
  0x24d9046f47b6201c7ce2658dab9abed2e87e82d96891567b5a882790fbf7f8b5,
  0xe20038c53b5d9545d317021ef0071c9b059ca113dbdb0f1f35006a055ed12ef0,
  0x236bb02e29541a37d2eab5662b4809cc89f1069b278ebaf725900c3a82bd367a,
  0x5424c1487c099a5e70157fce15fdadabdb63fdbf9e92a48d44a4771cb8f349ca,
  0x32f51901f3853c4e83201a3eedd5c3b8cb4d6145ed2323f83dae0040c171d4d0,
  0x9a2d677d547f87e8336950acad44517e0698f8d499e4475b82ba88f58bc2d0dd,
  0x2689160f8f107b53f139ed15752c87c5e3976ba95d3042281051b470277284d7,
  0xb7c1d9a53978d52593611acac9bfdda23b0053d9e218c03d0b9a028fb82caa02,
  0xd3be0a0f9d6f3f50257632fca013b5bccaf594ad21721620c80f619e90f375d9,
  0x2a588acc3b12d6b73571f26343f07a9db29c2cd4de1e28951c2f99c486ec0e95,
  0x29eed60c744a073b33687a92599ae454a7f5dae46370c342d7df6c343b06647e,
  0xeabdc3f4542fe324b4fd086dfec56360ecda58d71d8679e21987954415a7d8a0,
  0xe3872d1b4f69e877f2e3f2e705b76cc623bef735167965eebd7b0167e92c4e8e,
  0x8e6b0c0500959310aaa1026bc9bf9495155a6632ee62ed78148e5b4b4ccbbf8b,
  0x73e545174be9967439d05b2863f76dfde951d106fac25bca5b2ebddbdfabe28d,
  0xb5d7e7316faac6cef69b73879eaacb7a2d0ee946f50dc98f2506b9492580b611,
  0xfc98dc509ea1f1b3ebf3d788b969449025f2e6953facb541c834be46bd9b8631,
  0xe736317786ae88ec27c5565613173f477a1b43e30b6cf08cb3efa62f0602e314,
  0xccb63f88166f0d88ad52c806d960966dfac5554a13766237cb7d0c5f94f99a98,
  0xc43f081d1f443bff4271dc2bf1a9cf5ece10aadbafd29a6657ed526ae9299cd5,
  0x9bb8a71dd12eabbd7a701d259bdf6abda26042c16463a1743f3083b4c7d2b98a,
  0xed6f4342885569dcc1787d23a7f9da26addfc0d2e72810ca8cbe65b55ede797b,
  0xcf7a8e9f3b0d9a461e8c964b76ac6a2ea8c01aa6cef9a42fa0076ee1cfc6939b,
  0x920ed5301e421eb2d033b86242d36e750b110b20af532945c8ee59cca2a81233,
  0xc8317c9867b751cda858f0c94d06a7ba37d6dbdc3de0251b22f76a95bacceaf7,
  0x8b70e6d897a10c6dcbfb05faf96534bea52632521e2920640d7bf56c1a30c5a,
  0x29d2efff90d3df6f1bf09d1a52f76ce935f1dd055e090b340400a8ca4d8c6b79,
  0xc057e556e14691ad38965345c703c1b500b501139f20f5f8bd1e71c9f2789c5,
  0xb71ee90c4799695acb1721f8da0aa1874320f91bac987236f040c64b24cf51cf,
  0x5457dc7335118072522fe4039bbdb2de34402115f8a22cff10e66be4d6402197,
  0x433178e5de4a87926783c41b8ec60a282b16752a1bda0b6cc9a56a7050eb213,
  0x9606d5639e24f6170c952f91e0eb17446fb252cc28d94a5d01242f0a4e9220cb,
  0xf98225ed641a0576050f0790f7d3995ef09015086175cd6302dbebb4b33014cf,
  0x61f599b85332874e99631d212681a7a649a589c3aba792cc313c27c83ceb61bf,
  0xa7abdc77fb1160906be8f6c60e0f09b69caec94d2187ff7a68aaf156a0dc677e,
  0x694a3c205a71c87266c9a20b91dc2b46867d962f85d35185214e7ba9e7d4b186,
  0x66502354dded6a6ab39a505eba4dba118ce7e0fee2e292e590b0849984a2fcbe,
  0xfe6583e2f1e09320f7e7c73fd43ee0e43ef91b28cde556a0bdf16e4ec8fa3c32
]

def mul20Cols : List ℕ := [
  0x737b51d3a7acd0d67ea87de81b0a05d03be8f94ac06592442ce71769c709cf9a,
  0x5680b7ca555a7b746c9a932855b9c05864878e991450181e9b7ee2ad93d06814,
  0xa61c77e87a6a91ce069641131422d1abcffbf0a88f51cfcf270e03768d9c1af2,
  0xbb18a7685575422f52542ffb036b46aa06e252ffec4230ee9324bb88a529982e,
  0x234ec8655c69462d52d2b1e4919d77193cc1a6da70b9be68d6920131bbdc5e8d,
  0x1c1e860e46d0e2086ff78b057ab6dd98575acbda9a6f0743558709dab28bdf7a,
  0x72723323d6ff68b6c52c4aabfd1276e60a867eb8992cf0b45d8e2cfc1346fbb,
  0x3ad8ffc368d4bd0fb79e0585012b9d06115a10d3678a4e06a345b78b940e418f,
  0x5261374ef6ad7bd1646c2d97295f9be0598a2e3d5346a268755eccc2d4d8a37d,
  0xdca82da76e041947c8e3d3952d2ee8704428bd6e32a4f6b019841dd0f2d9a7cc,
  0x1fc84f07c194630b5a26166ab1acccee7d573d8b08a19144e5117b7fe15a1111,
  0x9b9b9d21b4b791d7fd66058282356ab3309ce7e59f7ba8fe3ed47311225e4148,
  0x94f8f3f57fadf6490c7aaed46087dca460c2885c4b8dd6ba0416941135497b27,
  0xcb2d757d8e38678b20680317664626a71ba0571a8fa1102c5c200cea16dd279f,
  0xe6a16853f11238ec20a89a4c75ddb70b83d1d311f24bc486cebc609372db259a,
  0x105ed8a45d994a6f5d75fae2ba110c2b42f263c65b92651b18007fa11ff5aaf9,
  0x7636f0accd7d01bbe2254b869ea58d293cd68b93c31ceee7899feec3418a0d9c,
  0x4552c5f64593bf25ebd4ad439ad19e9a870ea44c7dcc9ce53335a61dc9d84a8b,
  0xbee9a435ed6fb375328603abcdf8f78913c38c25c3046382e9ff9509afdcdc29,
  0x192b9a48afdb537f5a5c50d72a43f47ec41eb40e12b67ec9c4cb1499ce990ed,
  0x8029e8d13863e61333b029536594b6549824a8675b9707fdfe244b408f05608a,
  0x279728983d7b9049a17bb2d078b16a354b357faad31aab4cfd6bc6e36370e46a,
  0x57b137e651c61e3bdf00ad31690a6fea62b1f4aff28300ad671b7450935cac8b,
  0xcdb9098153ff5fc8f692fd68089539628c5439c7beee755c3b650338842b392d,
  0x43693a4907acd134fa7e327ceb246db6d30c55aaee99be415100d388304ebf21,
  0xa42b16711a7a65b367488a1042756ddfd5a1f92973145d4c77cbc3cf44c44c63,
  0x2be18b84f85dc30102543154c9350a26f98992f50b955c3be40391f753c0c236,
  0x5b46c84c8af82028403dc55f3f99fec416ec33afee811dfc10b69ec1b214fef2,
  0x9c67595cbfb2d7b25cf9a5f36747349fd712aa06e13f6b65312610d3137e4425,
  0xa47b130ddf6aa3f04876235a626047e56fb3417a973dd70c7bad3325782919a9,
  0x8e45562e84531cdf61d5e499282b0506e5ec6153384e9508e271dc72f1339501,
  0x3f8049a30315589fb8331daec87c686d2ce0adc27a6b9859082399edd35d8d87,
  0x506f41f361615baae8c2be01a1f9b3b93de804957bfe46fcde53378e8d09c981,
  0x7d0fa1e70416ec3fb84121bc4e0bebf9f347d711f219ab59b059efd1cf183ef1,
  0x72e80270a354da84ae82ed99720b830e9d229162d62c2f500705607ae8f8ea0f,
  0xb933d73ac573308e85aa15328cf4b8aa873498ab3a9b318c3dbd6f4f4631b03a,
  0x2ccd3b9385631acb58e535bf34105253c6b3ffbb02328731725a6195c5f352e5,
  0x3b5c62de5fa8849285cd7a44fe66bf0f980f57a3a5f1fc2ab32c7f1af08e66f7,
  0x3e1f1ebdbd00e9b9872ccd333edc2184799bef2f797b288978cdc69d2f1fe5e,
  0x3dc2f70391e1e0350b80f7a067b9b1bd10c93bc6f1b166d081fb5ae090d191d8,
  0xf9c31f1cde752bed50aa4b5cee9d60adb96d40d3e24c7d9d00cae2da5448451e,
  0x8b7ce18c3732cc21f7e648059cf15fe8fee03b07be1ee9f086b230ee5d02b059,
  0xfe71417485870eaaa503bfa082e18083c4d624a93f0d2ac4ed4c6c36642f6958,
  0x3c9ca724fe3aec9ffc051bc77ec8479bf67a105d9111f6696e455009fd54955c,
  0xe849ba75eda3f26fff9fa8e0016836da32194fae0e5d5889a3192d9b94fa801d,
  0xbffd99badd7cb39e8a866a87198696a8a94dd1bbc56a799fa289d9f7edc6732e,
  0xa74edbb1ddeb94945a485b787b64ed271f683dc78bbcac7a24c4dd411a430dbe,
  0x816313db22ca76dc9cdbcf13ac5be68fd219590bc4f790793ca0b95fbc3f5aec,
  0x6cdd97a646f328d63bdccd0cea1e8efb6521122e8b4279f55b0e5fed618f010d,
  0xde92d2df2d756580f6c7ce92ebccf79661e28cc2ae9715c29b75b516b59a9ef8,
  0x6784c0b1ab025584d596c70d3931251051167560772ae479442097f6d27ef6da,
  0x18ad161afc532dc7f635ebe8738440b171db2ae966f8d653eec5dc03a61cc06d,
  0xb8301bef1e6d4f510175c445a81e8f7b2c3bb15bbd5242430a9c1d5baa901658,
  0xd955b4c5cb2686a0ebd8dfad80db8b6c278a67c4485f98d5559d9d4a6fc6fbb3,
  0x8fb7b31800a3aabb2e989b5030a343643d812a13b3e47720f2d7d06ef20a4970,
  0xf817e218e57f8a2ae96cad466bc46f8757940abee62af37dc2b8ced799699776,
  0x22b34ded5faf6f1dcd665fdad6bae52fe037f899458b3652098dd80bf148a2e5,
  0x8ee5879edd1e9ec91b3636edad7fc13b2497ab1af8275ee546b6e7b0f8648a9d,
  0xaa5eebd51bf9b308155f573647178c7bf72d40fd9dadcf23dd1bd6b5eb09861f,
  0xf97209ec7229f9fbfd4859a9055f60ad42b4b6ba2759379ce67e2238d900ccd1,
  0x654f3e1e9af89d7197674877952ef53a8a5e0d6a586c9b18df944158e9ca74c1,
  0xf9045f76b35a3d57cce7d527c6eb200968d51aee39873d0776a46518679d6f7d,
  0xa48753586e2136ffa5267b9227a8f4148be08298d1248fba1e351e908e67a7ef,
  0x53101eea1d9199543f84a897ee80fe71e5ed1664fbc96c30ad435a13a362dd08,
  0x667bebc5017c33c8285c56963a5f46b7c36f522f94fe8d7e4f6dd3250ce1095a,
  0x21c7ddfdc73641ac676ec38388de170e36848c1410a24bcc61e6feee41d5a5c,
  0x33c9af4b7674320c6aaecc7c89b63e7e897b9af44051f34cddd0b5482a43ff57,
  0xfe94e54208bd948410e4c3db6159c293e78bbc3297205150454f07817bd8669c,
  0x20788669c5772bb8048e5a3b0b8f65b842b85b051dd198241f0a1a757b667ebc,
  0xe36ab5e8e3806a36abab3d61e81a12318c030414c9a7194c5bf94f870fc21f8e,
  0xf80d687e0d05124cb751c271d08de309220823b33af2f0290a7358a4e61b21cf,
  0x24bfe913fcc888b2cda1e8c5e8ff06e16c665bddbc3e47925966b836de5c1ddf,
  0xab7c0e1dff8b53f7dc7ff373d6ec45ff48c2c1cbc4fa571387c065803386fe41,
  0x7d51a2c83eb1fb187610e686d0e920b4c3456a3d8044164a726f0ca0d84a48fb,
  0xccfd7783373bf566371f8e08e121e11e1f637c4f999a4418c0b3b22f98341407,
  0x16f52a6cac3ad0ab1ebcddf24262fba560c6d2635a4f68ba70e46ddc9a391959,
  0xd97fa1ec86a8c8b492cce722dd87ea39ad0f2842f494e2cd76b42a4832ff06ea,
  0xe16f68d2fc758621b5e372e9b34eb46c89bb650ca4fafc71e0bc41c63e5309b,
  0xbb9e022a954fbd9b3eb358ea4518275859576c7f002a01a3d3b14afebc4a173e,
  0xf9c6e6306390f3808238c567bc6b693c6c6a92cd8a8fe09260ee6eaa14df45bb,
  0x3dd9f4a67efacc51ba750e8f2426783597feb2118922d2eace524d4b4868fbd1,
  0x3e6544f9b41f3fe75a22948ca33d13ff8b5b2bbd9e23d10fe687699ede4d00fa,
  0x7c7c19f30938078aa8a1e0c90e29796d41f4f823c410e6bd561f80f0518a7359,
  0xf2d86e0afd96258e14198a81ce11413af44461c6ca9751a7b5633699d72b2ef9,
  0x360c1b6ea0d15ae00a88040dba0db273c6f409086d421c97d82e4f4f08483631,
  0xbb6dd958b02c8769fe0a37c0cdc7f38fe798b666ff2478dd28a340b4a4ee190c,
  0x1809772c802231cdecf3de655c67ee1985a5c4a0e6ca99d2478831ed4b19c49c,
  0xd7999a69835fcb6acbe754a57f76a89d02bb293a5539974e0777669c95001fa3,
  0xe8763fd133f0dea5f18c48bccc20e5dde36f6d6d11785ac9e1fa30bcd0c616fa,
  0x202edf49994ca705cac985deff3b22861e193302f0951c171c8ebfa7fb76363f,
  0xdb9f6c4865c4e91651a82fcebcb28a930446e312110eacd8561f120a3d0c0f02,
  0xacd0ead853d81daa558adb434361b253ef5341066960a9a25a26de42c091a003,
  0x2a88fa7318abff8b7540ffc926492a44c9c3c4d19e342c748b11ac9455a16844,
  0xf527c51743717bfc8a9e6510941bba60c41ac139d4f966b9893977f6f45e0efd,
  0x46b671b3da7a802b9485d203ad7f49610f06194f0f6afd1c9aa9cb8ab254fe48,
  0x80770a0a29399624d4e0083975c069044a80705b298147a3642f661f6116ebdc,
  0xea9acf933b3476cef74e32487cbe7521d0f2630ea56f166f7be5c0d1c5728b93,
  0x3b796a6f0b40ca7f8d0eab8373b31d4bc9b8fa9e83411bd3e6d8aa8cb54db2b1,
  0xde079b3c8537551fe7dfab4936f0201be43ef9e699bf19418719980e8aafe67e,
  0x73d5d2d7ed015b5f2108032082433d4d512ac3117a904e4e96af22e2bc87c400,
  0x11c635b53116ad9fbc482f07198296d06a886c0fbd027cb84facc5557662a0eb,
  0x2fabff5e6ebdc2c238204a6529496067a69c23fe438739e05a47d53a72052e12,
  0x6c4a1c88baa2129500a7642c007bba2a8c0ee40e6953c3181a6caecb3b42aad0,
  0x926edad870ea97b3604263b4117cf5e0bf3b849560158eb25170c3618b82f742,
  0x6319553fd0c5f728794676bcca5bb59c6859402524b1c5dcaf69c3a2126bd4b7,
  0x9c576f24f2af65b51c6999c8bf9453b0989b168845e06ae10ca9c5554de66072,
  0x2445376860ecd7ce43cc9dcc8b88e3255aedef8a1d8f3da999775580cf329306,
  0xfb327fb2f6300fffbce67f093d9f329c8760459dbbd27b2194533e6910062122,
  0x5e265a883fc04da9f30d6e87dcc23dad708820726bbab24ac65fd03c3ea86ee2,
  0x33261b99d517c144f7075c9aa4d7bddf8165d289626107ef67d24d59d41ff232,
  0x7f53f8f5b8a0eb81ee2aa890284fb06159fb68dc7d4eeb6d2060d4d2d8697a27,
  0xad50fc3416e7e2ad5664dcbb479e6344d1ed94f291776b9f767f9910cdb256d3,
  0x15178396463ea3871d1eef420aa9698c27b4ecb564b9738bded1fd33ab56d5ec,
  0x23071e53243450a099c1d253e108a34b098cd28116efd7587d0c74e04bc7d60b,
  0xd7da41772ba7e38e30f377136366be26faae19210b71f3fbd8f2a66df4a57e26,
  0x4f6e16a018c7a1dc23c74fa55d2bcf7753890a5d85b0e3e8ff7c3ffeed8c68b0,
  0x502172a5824630da24a8e7f2bdcb3bb36bf0137fdea2c08ff1edecac01cb4369,
  0x3e0bb668b33670624839981436a70644ca5ce335d685b08dc678bec0ca00b32f,
  0x65b271f6189e55c5b00b1e995f34f036214de55198b635655ee08eb10a9afe4,
  0xf992bac49027796365a5f06281c0ecb21dc3fd9b50cab509e49a06f5cb6e466a,
  0x1099663e367ce74b72776afbaeeb4b87cbd2f11802f069b4d3af0380ae4c26c,
  0x4c22e6e2e2aa28c5f374f541fc54bc146798ae59df9c6e9548a4fbd14c8c0d1c,
  0xe8d9883f2e55785c8c6f2936f9d1def0f98fdee282510e92beac4d4f59dd67d4,
  0x91a0e261c8301af1905e1315f5643c2d21883935b677dedfed1076050063672b,
  0x5eeca30d593c922032870631599a59c68e6df4ac81c6e9adacc287769a9c2932,
  0x51fd8312826c0413104a9100d63137d3f7323f0000baff548e2d2d0b7a897296,
  0xfe6f4aa9745e432a4ad6220b9283ace18b5b345cce9e22b4f20b5f63febe7379,
  0x7018e5a7618fcd794779c63c4386e59619529e1c99b28791ef8f537effc8cb12,
  0xfe0c720a3e1b74be9c9f1ebd0bff68f72b52574b90fcd2490c457c4eb3e6d11c,
  0x2fcfd8f6c19e623f63ee4b9458c79818fdb46365057d2ae05a01300b7ee15bc8,
  0x7dae5f2aad8ac65e22799acf384c09e95b30f2b8815ee8095a2cc699c8fad486,
  0x3e709a2a8a2812774a489b885765fb7a33059b1174c9a72a3f5d83300183f073,
  0xa2c11d2b682bf98a04181fa9015048005cc28d8b588acd293a94d98d0fd1f292,
  0x1972db3ded585fb91ed626eefa22b54289804593a04b40780321051000a9ad03,
  0x55141cfb21f7ea32ed88268b3cf5cd5ddc20ff5a6eda331c23ae0ae908bc747e,
  0xa5ff3404847d659f257a8812e3434468397ad187ee4436c247826fb529de9cb2,
  0xecf97ae5bb18201821bc1698039f69a3dd89f0af80a2a53051d5e87f105a713b,
  0x3cdd95884982071f4f83d9b6cfe6b4e28638f1f914a2d4bf49819640f0c333b4,
  0x5299192d7da2f385b83fa4a2dad776b2352efcd903f23debc4ef322631666aa,
  0x3aa1dc37dd1ac091255147ee2b01b187b0c75fa50706aa2a47885d2134b96f81,
  0xde60bacfe929e64cd8fe189d60841d6cd269d5922fec44be42c4504646ce9595,
  0xc31cfac54f84a2acabe6004ccfc15a84a4ea802eb03b8fc9b80eebc608af738b,
  0x12ffdccba53b3850ba0576c7f5d34e6d204e56bb2c4b4d82b5537c9009af84a,
  0x51e4a15be2d6a536ac1cec4794782bf671ae1c419d4407c4005e75ad9c45acbd,
  0x1b2ab3e79b337a72ad7890312465a39a477cb9bea8bb0ba76e57101dd88e9db3,
  0x17564087c57dc97b3a7dcda99f4ba461f2110f2821bd24e09b40d62d1f624d36,
  0xa0b28c815ae3508fcf7b710a20f16da4cfa4c7c7fa2a454f6c98b2f5bcf79720,
  0xb3198db9a8a667fd4eb90d85583e7a84830d390952c3dd84b3224bcf29479ad2,
  0x34c392ceb7218fcdb397a3050d7e436d9149bf949e49a467e294ea41292c8e4b,
  0x4f87b2b8389d8b953c7f6745283a6fded1e1f43bbf0e9cefff88cd5dab443cb0,
  0x20f70fa49a147d37570b547e57c0e0dcf8630c4e1fb09b9d495945c07f7993e0,
  0x7a5c37813ac9e0043c2f4f79627aa84aab64a0b6df38abba5f65af7b101d07c,
  0xc44b919f807c5116d5c95400c98726cefe1c6d65479e026a5bdf9152789bb2d5,
  0xdea17d85cf072c2d16049161ddd700a5edafba63f00fa86ada25a96e49acf36c,
  0x8da232628c004c66a2d675f60544fc0ee5eef0db665af3865c0eaf0e4b9d8baf,
  0x8be7791863514d58bc09a723be2c52cada9f83a2cd0fc46d2b58e1f19ea2c361,
  0x4c4efd628680f4245e35a1d36c7733ea976c43e7fee564740a3d7da88e2e65af,
  0xe044b8fdbd63003bb8c4c0ca4d785e905c3565fd801af4f10eb83faf290783c0,
  0x801a673cdda65eb8d575db05cce730a4919043243a8c8f276c63c6f8fbc9a22e,
  0xd33d599d725d56e630dae26ceb6fbf97ee795f0bae88910a919663b8d96daa41,
  0x2fd258102ab4c7bcd760df16bb6335900203eab578c9b4cdda9f271c282113c7,
  0x258127f29bd93fa22b812050b32fcb020d57e6b65f71a88938c2f2e8ddd23988,
  0x28b25124e0ddc6e1d6f0054b1b53b3f58ab22ef7bbe21976dde12261fe7ef793,
  0x43af5cffe8ddbe0857c3e3dd477e7eac8f51483bb4a21ae4f5ea5e09794939bc,
  0x6b07a2bc7aae8e8fb4815e98da7ff795462aa3261b3398615cd9a9ee122329c4,
  0x373bf32b117718fe7bb7c933629da6d679c74e3f0ce936b2bd4073dc5c1dc62a,
  0xc0be0dfd1e5c989a86070767ba1ee996f4f630ca64f31a03c38ac7e4438d88be,
  0xe34724680b7395e3256b933d9c4f721b6872d24f04685fa68a84707e5825f544,
  0x62b78efb3bdac2e1b728f19af551e57f66a66c3968c2174e87eeecddb79599c5,
  0x198be5302b03b6c3bdb5af687298167ff1c5ce605c8717d2d21d46c18d45796b,
  0x17826892ff957a0a8a80a7dc856d63c780e8cc4fc9f15c4b35f4683a808f4c00,
  0x4c16f4a72c238118dfc6c5fcb551a4148986c359ca3f93b4e39b0b98385ca447,
  0xcef3a436fa358a203fd4ebf53fc64841e451953a8f3e0610fd11f6406e67ddd6,
  0x432f682dd4f446b3d35249828d76f73615f29c170b611fd1d23453c3b3ea6669,
  0xa8990d7c952e5045e315dca5a94a0e1c3b7568c477978adea39c41c79b281055,
  0x254d076ef770cf57abcdcca146b80b7ca385a0f614dd68ac6002b5a3ec40d4ed,
  0x3eae0ebd96b1bc1bec06888cc8451e4270172d6479cc77bb4371e5bdd1fd6c1f,
  0x2786aaa865f3fe451cd39ae76888f07266972c15ae98ec0d097cea5c1e08f12f,
  0xac07f44e521a2e56b3dd97778abe8595fb9c843dd63f62a3f4f71c3b97f800d,
  0x1aa88cb83c87c6a8d5db1fe92367318c37222afd3e94a370748c48136177ea87,
  0xcd7f3b0fc46a2f4554f0da1896931356279f65da10dd2c68867e8c3c3b418dd,
  0x6b13d40fab108dbbb7068ef4c82eb9169dce462eaac0cee4fc28e1f6fa6a8cad,
  0x70f740c49472d287da84365a1cc7d5b32f4a178e77458a988cd7f7ec84202ee4,
  0x1e5dbc76872c1686602d069ad96ed30dc855227c393460ed3a3704654879336f,
  0xdf38b74b2721df99bb084fda83532feb7ef22761cd61695d07ea8f88846537fe,
  0x612f9fdedff70ebee1bd0caef11d7636e72be23838572c542becf54b87f70cca,
  0x45a92f1a3d1955f1f5ffc557c515c773b803200b1bd269f0e1423c4c291925af,
  0x5b10bd5bf0e46be035ed08bea9c0876b915ddf913bf5822476692692262217ba,
  0x8183e589f452acb010b594db241ceb9d4b0eda0f3a044d45eba851bc9e36ac7d,
  0xed2d3e0df77a80bf311f62ef687a126362a3a086b0acf012e5bf41e9fefe3f1e,
  0x57154aca79e4f77d51f98dd9962c2b946e7bf4750272d1bbe78a06f273740835,
  0xbd0ed4c8dc76b2c1fb157b7b4b7b2c404e24aad28f531597a4a15d290412e8f1,
  0xfcda2965066520e8aa44848973bb92e2c207a1df16bbc1943a31d8e43273aee3,
  0xda5225d09d129d07442d353e58344e0d48bbdfe4505ef1f859b57cfa4d3b7064,
  0x9a49577371c92b4aae28b69678f6ed29fbbbee68d5c7d0b8994cd08b3db1f32f,
  0x4c2890ea420dd3bd7051dfe807a20e1c75c184930d8f0d13ed9ee2a6b7dad7c5,
  0xbc9172fe89c1e56e9b735cd4b1002aea431eb13b207590dbe9296f63890b251f,
  0x52e423ad70f33a1444316610107b201f9a8e653e8477fe10e574e07e75039379,
  0xda3262bbf0c16638160fa44c68b43216e06b829242896a103b34b69b336e8942,
  0x8f1bf7607d12a817f3ee0c899fd629323fbea1f31999a038f73b676aa2d749dd,
  0x52e552ac13c1a6972fdfcb52488ee234a5138e4daf5adaffe73203e9dc2a4c6b,
  0xbfd39f5136dbdfb1b8f6ad249cbc2fb0ef1cc89a3068a29c160dcb0cd1918f10,
  0x1c9cfa894cc97eff0acd59a93a2c15ef8c7c8cbab0b7d11ab53d1136c44889c9,
  0xc4eaaf2591029c12d2a1e180efcdf445c3397cc4c1d7fa3278fbf8f48f2f3b67,
  0x36cfaa8f3f52fa3dc2b00bfaca419d3610c39d12c15de4deeb4c1a24d673a9fb,
  0x2c6c06c3c2dc5de14f4a931ba0129ab9e775ef172292f2603644fb87cdf91e9d,
  0x81e013a3d2aeea4ba9a13d3572e11a3b8ce9183c54ccc70c533aceb214002608,
  0xe2b6eefdd782c6694593b2b8ac6da488f7dc27b45a3753421414af14a039be6f,
  0xa9f00e5c6867d131521c970d6fde58c5c9fc454084ecb3aff4044dadc95a428b,
  0x23a51593970cbcc02a8aa168f9a704c5539163548a262abcc4fda76db1eaa749,
  0x5460a66497459885f3f8d425531540289fd79d812f06ad219029be88223b1fbc,
  0x5608cf0581059435d8b3e36c75dbc5d764a6a03c55c63396707038c1f52881c5,
  0x5778199a5e3c6c11ae8f4e0e30a0ff281c560ad0402a31d4afce6c3b2be6f73a,
  0xee3df53652a113ab8a70149c3f9dc0fe9895da373b1f3cf32ebc6c183a542e04,
  0x9adff18a41403df96daef88c1332ab99bc29bd371aa5bb2a57a614945c0b2e4d,
  0x26e7a783f2fc1980121b3f6392765e8d6a25174e9bb50c10ce8422ece6cceabc,
  0x8e28b311f3fceb210cfc961a10b35385857174ab335195ffae8b0c90d8cd6644,
  0xa34fd1ca9d21e66425a63c5379d41ae6a249a8e6d2eccc5aed747f8cd1b51497,
  0xc3f4aef760c0a5a80131bab6d01882757abc8955352a7f7959066191b586bff7,
  0x34b9fcf610c1dfb352eafddf2ada92a6e103589677f082c0d0fba69e7507a573,
  0x9beb000f19420403d8d7086feb5aeccab3a390989f64a204087a541496a52c4f,
  0x46e22842816840aee94800d00778a7c3ab6f09579b654fb78c005aeda9d74ce1,
  0x343787fa2e02eca4d28c6884e5e18f0796a8c27a85c226d8bfaf69ef06176936,
  0xbb31f3b8fe1b6b8a8ba17f29d4c1e60992561d3a7d17eabb7871cade78daf75b,
  0xa8c1bd7f5f47d8dfcfe9d4797a8aa66b3894a47bf2e6199b48db0b93ec9d19cf,
  0x2393b2796f12d0010e57447e75c6686273cb2b1c078a517f2064d317e5549406,
  0x992fdd7683ddfc7059604e83fc7a007bf9bf0aa289a2119c6514e8106eae1704,
  0xc21b638f006d833463d4c39890b0539c87aff839996af9ff8dc35dbb07850011,
  0x13163f030e04346d3a8b180e01b97f528431fd44bfe293288ab74a4b72677864,
  0x64b5e412965f30dae2342617d9d5a1f53dc48e769dc5e5e6888b91be4f7b2928,
  0x85e6fb13c6f1d66fc12eeece5c5f48ecf3702021f02f744b504a4ac0f49d99d4,
  0xa8775f9ce7a5a4308a080eab08c7b0e79a8df84154cec126400aac8b49311cf8,
  0xb28cbb7beca49f16e23ed931061d902fbb889f99871f3b2c6d156b07806996f4,
  0x17edda1e4c6e9f6dd9d998ac012827d5bb0533cbe3b999012c65bdd49a45ac8d,
  0x5bc239638efb3e67680076481385ea9c34d542e785902666a80b86524d33d76,
  0x3d13526fdb44aa9a8077c182ec1a4a8c4b2a659bfcd0592657dfe2af4447db77,
  0x393b5c0f5cedc6e624de55e8c4cc641825fef5b78cb2eecc48c22abf302b89f2,
  0xbedae43a33c1983261d6c8942a34123109dc2c8c29643a9cdb3e6fbc8f7b35a9,
  0x2090e9bc64ecf4127704b17041f727e8e96663abd3852cbf6b01582534ff3637,
  0x9a4ec1a85e8022dfbb6c682cfadb9593a644ce7aed1e6d4c129300547bdf308c,
  0xbf31682fa21e7035125456e58639fe6b462db5b63a86586a64a453e78feba46a,
  0xd71c551051e44eaf1fe1df98a96ee9cdb085ea761e0df4800d067ba3ebd9e2f,
  0x864732a53f3945ebe62bc74f4686ac0a9e665921d11112eaaef6d69c8a1584c6,
  0x8bac228672a400c5f597307853aeb7fb026509aa4e1ad0c6cebc2459242796e,
  0xc7bfe82df4c2dfcdf6fd826c797f23dd5718155ca94d4c8dd6f83905cfa0e4a5,
  0xb4b7ff7f8e574281069ba762504086559005704a6c7ff11c1be07800be444bb4,
  0x723d16d287a40bb9dd6d46a74374a6edc1e02f46fcaeae5267ef70a561db9cce,
  0x85b028667e4eeab7f05f2f6576c8bc5d80d9bfc126161dc9639cbe958cbb48de,
  0x4b5ac165b3165c7b60f08b05bd5e94ee0e0d449f8d98f86affe8991972f59103,
  0x65552ad09b41a5b451d9413d7f23647f19986976c4afcdbd617a2b077634989f,
  0xad4a4cdca32f3dbe569f8c33fda17ea8101f20036322573224d72f30be5fa396,
  0x56511635c031fe5feaa208d33ab35aca92d8e0fc7506618771d6694508192fe4,
  0xe8898fe5f228a68f4a76f93ebf54e995ee5cf2758ddf87fa39ceab77da35d738,
  0x5864a1aeb707375eadd0736ce2f356aba34593c39264ea63ffed849ac08c3b2c,
  0x8dbf480b9080eaeb07299e27cd3936ba2e80be342b7a686edfbd35b6c9f488e0,
  0x38e65181deaba88980978b1f352aa8a9c0d703f06a877f9d0b37f267efc4cc4d
]

private theorem cube20Cols_len : cube20Cols.length = 256 := by decide
private theorem mul20Cols_len : mul20Cols.length = 256 := by decide

private theorem gxAligned20_lt : gxAligned20 < 2 ^ 256 := by decide
private theorem gxAligned20_low : ∀ j : Fin 20, gxAligned20.testBit j.val = false := by decide
private theorem gyAligned20_lt : gyAligned20 < 2 ^ 256 := by decide
private theorem gyAligned20_low : ∀ j : Fin 20, gyAligned20.testBit j.val = false := by decide
private theorem gx_lt_two_pow_256_b256 : Secp256k1.Gx < 2 ^ 256 := by decide

/-- Combined 16-slice XOR rows for `secp256k1` `k = 20` `cube7` (assembled from `SecpMC257Shard0..7`). -/
def cube20Rows : List ℕ :=
  xorLists (xorLists (xorLists cube20Part0 cube20Part1) (xorLists cube20Part2 cube20Part3))
           (xorLists (xorLists cube20Part4 cube20Part5) (xorLists cube20Part6 cube20Part7))

private theorem cube20Rows_len : cube20Rows.length = 256 := by decide
private theorem cube20Rows_lt : cube20Rows.all (fun r => decide (r < 2 ^ 256)) = true := by decide

private theorem cube20_outer_ok : outerProd256 cube20Cols cube20Rows = targetId256 := by
  decide +kernel

private theorem cube20Rows_testBit_eq (i : Fin 256) (c : Fin 256) :
    boolToZ2 ((cube20Rows[i.val]'(by rw [cube20Rows_len]; exact i.isLt)).testBit c.val) =
      ∑ s : Fin 16,
        anfCoeffAt (maskToFinset 16 (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt)))
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (cubePNat Secp256k1.p 7 (gxAligned20 + s.val * 65536 + decodeNat y16)).testBit c.val) := by
  have hlen : ∀ (xs : List ℕ), xs.length = 256 →
      ∀ (ys : List ℕ), ys.length = 256 → (xorLists xs ys).length = 256 := fun xs hx ys hy => by
    rw [xorLists_length xs ys (by rw [hx, hy]), hx]
  have hp_len : cube20Part0.length = 256 ∧ cube20Part1.length = 256 ∧ cube20Part2.length = 256 ∧
      cube20Part3.length = 256 ∧ cube20Part4.length = 256 ∧ cube20Part5.length = 256 ∧
      cube20Part6.length = 256 ∧ cube20Part7.length = 256 := by decide
  have hget : (cube20Rows[i.val]'(by rw [cube20Rows_len]; exact i.isLt)) =
      (((cube20Part0[i.val]'(by omega) ^^^ cube20Part1[i.val]'(by omega)) ^^^
        (cube20Part2[i.val]'(by omega) ^^^ cube20Part3[i.val]'(by omega))) ^^^
       ((cube20Part4[i.val]'(by omega) ^^^ cube20Part5[i.val]'(by omega)) ^^^
        (cube20Part6[i.val]'(by omega) ^^^ cube20Part7[i.val]'(by omega)))) := by
    have h01 := xorLists_getElem cube20Part0 cube20Part1 (by omega) i.val (by omega)
    have h23 := xorLists_getElem cube20Part2 cube20Part3 (by omega) i.val (by omega)
    have h45 := xorLists_getElem cube20Part4 cube20Part5 (by omega) i.val (by omega)
    have h67 := xorLists_getElem cube20Part6 cube20Part7 (by omega) i.val (by omega)
    have h03 := xorLists_getElem (xorLists cube20Part0 cube20Part1) (xorLists cube20Part2 cube20Part3)
      (by rw [hlen _ hp_len.1 _ hp_len.2.1, hlen _ hp_len.2.2.1 _ hp_len.2.2.2.1]) i.val
      (by rw [hlen _ hp_len.1 _ hp_len.2.1]; exact i.isLt)
    have h47 := xorLists_getElem (xorLists cube20Part4 cube20Part5) (xorLists cube20Part6 cube20Part7)
      (by rw [hlen _ hp_len.2.2.2.2.1 _ hp_len.2.2.2.2.2.1,
              hlen _ hp_len.2.2.2.2.2.2.1 _ hp_len.2.2.2.2.2.2.2]) i.val
      (by rw [hlen _ hp_len.2.2.2.2.1 _ hp_len.2.2.2.2.2.1]; exact i.isLt)
    have h07 := xorLists_getElem
      (xorLists (xorLists cube20Part0 cube20Part1) (xorLists cube20Part2 cube20Part3))
      (xorLists (xorLists cube20Part4 cube20Part5) (xorLists cube20Part6 cube20Part7))
      (by rw [hlen _ (hlen _ hp_len.1 _ hp_len.2.1) _ (hlen _ hp_len.2.2.1 _ hp_len.2.2.2.1),
              hlen _ (hlen _ hp_len.2.2.2.2.1 _ hp_len.2.2.2.2.2.1) _
                (hlen _ hp_len.2.2.2.2.2.2.1 _ hp_len.2.2.2.2.2.2.2)]) i.val
      (by rw [hlen _ (hlen _ hp_len.1 _ hp_len.2.1) _ (hlen _ hp_len.2.2.1 _ hp_len.2.2.2.1)]; exact i.isLt)
    exact h07.trans (by rw [h03, h47, h01, h23, h45, h67])
  rw [hget]
  simp only [Nat.testBit_xor, boolToZ2_xor_sc]
  let g : ℕ → ZMod 2 := fun s =>
    anfCoeffAt (maskToFinset 16 (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt)))
      (boolFunToZ2 fun y16 : Fin 16 → Bool =>
        (cubePNat Secp256k1.p 7 (gxAligned20 + s * 65536 + decodeNat y16)).testBit c.val)
  have hpart : ∀ (q off : ℕ) (hoff : off = q * 131072) (xs : List ℕ) (hxl : xs.length = 256),
      xor2Cube256Slices (gxAligned20 + off) cube20Masks = xs →
      boolToZ2 ((xs[i.val]'(by rw [hxl]; exact i.isLt)).testBit c.val) = g (2 * q) + g (2 * q + 1) := by
    intro q off hoff xs hxl heq
    have h1 := xor2Cube256Slices_getElem_testBit (gxAligned20 + off) cube20Masks
      cube20Masks_sorted cube20Masks_lt i.val (by rw [cube20Masks_len]; exact i.isLt) c.val c.isLt
    have hget_eq : (xor2Cube256Slices (gxAligned20 + off) cube20Masks)[i.val]'(by
        rw [xor2Cube256Slices_length, cube20Masks_len]; exact i.isLt) =
        xs[i.val]'(by rw [hxl]; exact i.isLt) := by
      congr 1
    rw [hget_eq] at h1
    rw [h1, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply congrArg (anfCoeffAt (maskToFinset 16 (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt))))
      funext y16; unfold boolFunToZ2; dsimp only
      apply congrArg boolToZ2; apply congrArg (fun x : ℕ => x.testBit c.val)
      apply congrArg (cubePNat Secp256k1.p 7); omega
    · apply congrArg (anfCoeffAt (maskToFinset 16 (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt))))
      funext y16; unfold boolFunToZ2; dsimp only
      apply congrArg boolToZ2; apply congrArg (fun x : ℕ => x.testBit c.val)
      apply congrArg (cubePNat Secp256k1.p 7); omega
  rw [hpart 0 0 rfl cube20Part0 hp_len.1 cube20Part0_eq,
      hpart 1 131072 rfl cube20Part1 hp_len.2.1 cube20Part1_eq,
      hpart 2 262144 rfl cube20Part2 hp_len.2.2.1 cube20Part2_eq,
      hpart 3 393216 rfl cube20Part3 hp_len.2.2.2.1 cube20Part3_eq,
      hpart 4 524288 rfl cube20Part4 hp_len.2.2.2.2.1 cube20Part4_eq,
      hpart 5 655360 rfl cube20Part5 hp_len.2.2.2.2.2.1 cube20Part5_eq,
      hpart 6 786432 rfl cube20Part6 hp_len.2.2.2.2.2.2.1 cube20Part6_eq,
      hpart 7 917504 rfl cube20Part7 hp_len.2.2.2.2.2.2.2 cube20Part7_eq]
  have hsum16 : ∀ f : ℕ → ZMod 2,
      (((f (2 * 0) + f (2 * 0 + 1)) + (f (2 * 1) + f (2 * 1 + 1))) +
       ((f (2 * 2) + f (2 * 2 + 1)) + (f (2 * 3) + f (2 * 3 + 1)))) +
      (((f (2 * 4) + f (2 * 4 + 1)) + (f (2 * 5) + f (2 * 5 + 1))) +
       ((f (2 * 6) + f (2 * 6 + 1)) + (f (2 * 7) + f (2 * 7 + 1)))) =
      ∑ s : Fin 16, f s.val := fun f => by
    have hfr16 : List.finRange 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
    rw [Fin.sum_univ_def, hfr16]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change (((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + f 7))) +
           (((f 8 + f 9) + (f 10 + f 11)) + ((f 12 + f 13) + (f 14 + f 15))) =
           f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
             (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + f 15))))))))))))))
    ring
  exact hsum16 g

private noncomputable def cube20Func (r : Fin 256) : F2Fun 256 →ₗ[ZMod 2] ZMod 2 :=
  ∑ i : Fin 256,
    boolToZ2 ((cube20Cols[i.val]'(by rw [cube20Cols_len]; exact i.isLt)).testBit r.val) •
      subcubeAnfFunc (encodeNat 256 gxAligned20) (lowBitsEmb 256 20 (by decide))
        (maskToFinset 20 (15 * 2 ^ 16 + (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt))))

private theorem cube20Func_kills_deg16 (r : Fin 256) (g : (Fin 256 → Bool) → Bool)
    (hdeg : f2Degree g ≤ 16) :
    cube20Func r (boolFunToZ2 g) = 0 := by
  unfold cube20Func
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmi_lt : (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt)) < 2 ^ 16 :=
    list_all_getElem_decide_sc cube20Masks_lt i.val (by rw [cube20Masks_len]; exact i.isLt)
  have hwt16 : 12 < natPopcount 16 (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt)) :=
    list_all_getElem_decide_sc cube20Masks_wt i.val (by rw [cube20Masks_len]; exact i.isLt)
  have hwt20 : 16 < (maskToFinset 20 (15 * 2 ^ 16 + (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt)))).card := by
    rw [card_maskToFinset, natPopcount_add_f0000 _ hmi_lt]
    omega
  rw [LinearMap.smul_apply, subcubeAnfFunc_eq_zero_of_f2Degree_le _ _ hwt20 hdeg, smul_zero]

private theorem cube20Func_biorth (r c : Fin 256) :
    cube20Func r (boolFunToZ2 fun x => secpCube7Bits x c) = if r = c then 1 else 0 := by
  unfold cube20Func
  rw [LinearMap.sum_apply]
  have hterm : ∀ i : Fin 256,
      subcubeAnfFunc (encodeNat 256 gxAligned20) (lowBitsEmb 256 20 (by decide))
        (maskToFinset 20 (15 * 2 ^ 16 + (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt))))
        (boolFunToZ2 fun x => secpCube7Bits x c) =
      boolToZ2 ((cube20Rows[i.val]'(by rw [cube20Rows_len]; exact i.isLt)).testBit c.val) := fun i => by
    have hmi_lt : (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt)) < 2 ^ 16 :=
      list_all_getElem_decide_sc cube20Masks_lt i.val (by rw [cube20Masks_len]; exact i.isLt)
    have hsub : (fun y : Fin 20 → Bool =>
        boolFunToZ2 (fun x => secpCube7Bits x c)
          (subcubeEmbed (encodeNat 256 gxAligned20) (lowBitsEmb 256 20 (by decide)) y)) =
        boolFunToZ2 (fun y : Fin 20 → Bool =>
          (cubePNat Secp256k1.p 7 (gxAligned20 + decodeNat y)).testBit c.val) := by
      funext y; unfold boolFunToZ2 secpCube7Bits secpCube7Nat cubePNat; dsimp only
      rw [decodeNat_subcubeEmbed_lowBits 256 20 (by decide) gxAligned20 gxAligned20_lt gxAligned20_low y,
        show (gxAligned20 + decodeNat y) * (gxAligned20 + decodeNat y) * (gxAligned20 + decodeNat y) =
          (gxAligned20 + decodeNat y) ^ 3 by ring]
    rw [subcubeAnfFunc_apply, hsub,
      anfCoeffAt_sliced20_eq_sum (fun u => (cubePNat Secp256k1.p 7 (gxAligned20 + u)).testBit c.val) _ hmi_lt,
      cube20Rows_testBit_eq i c]
    refine Finset.sum_congr rfl fun s _ => ?_
    apply congrArg (anfCoeffAt (maskToFinset 16 (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt))))
    funext y16; unfold boolFunToZ2; dsimp only
    apply congrArg boolToZ2; apply congrArg (fun x : ℕ => x.testBit c.val)
    apply congrArg (cubePNat Secp256k1.p 7); omega
  have hsum : (∑ i : Fin 256,
      (boolToZ2 ((cube20Cols[i.val]'(by rw [cube20Cols_len]; exact i.isLt)).testBit r.val) •
        subcubeAnfFunc (encodeNat 256 gxAligned20) (lowBitsEmb 256 20 (by decide))
          (maskToFinset 20 (15 * 2 ^ 16 + (cube20Masks[i.val]'(by rw [cube20Masks_len]; exact i.isLt)))))
        (boolFunToZ2 fun x => secpCube7Bits x c)) =
      ∑ i : Fin cube20Rows.length,
        boolToZ2 ((cube20Cols[i.val]'(by rw [cube20Cols_len, ← cube20Rows_len]; exact i.isLt)).testBit r.val) *
        boolToZ2 (cube20Rows[i.val].testBit c.val) := by
    refine Finset.sum_bij (fun i _ => (⟨i.val, by rw [cube20Rows_len]; exact i.isLt⟩ : Fin cube20Rows.length))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin cube20Rows.length → ℕ) h))
      (fun j _ => ⟨⟨j.val, by rw [← cube20Rows_len]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by simp only [LinearMap.smul_apply, smul_eq_mul, hterm i])
  rw [hsum]
  have hrows_lt : ∀ row ∈ cube20Rows, row < 2 ^ 256 := fun row hrow => by
    rcases List.mem_iff_getElem.mp hrow with ⟨i, hi, rfl⟩
    exact list_all_getElem_decide_sc cube20Rows_lt i hi
  have hres := outerProd256_targetId_sound cube20Cols cube20Rows
    (by rw [cube20Cols_len, cube20Rows_len]) hrows_lt cube20_outer_ok r.val c.val r.isLt c.isLt
  rw [hres]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : c.val ≠ r.val := fun h => hrc (Fin.ext h.symm)
    simp [hrc, hne]

/-- **Bitcoin `secp256k1` `x ↦ (x³ + 7) mod p` (`256 → 256`, `k = 20`): `271 ≤ C.mcSize`!**
Upgrades Wave 25D's `267` to **`271`** (`+15` strictly past `n = m = 256`!) using 16 certified
`k = 16` slices covering `2²⁰` points (`d = 16`, `256 + 16 - 1 = 271`). -/
theorem secp256k1_cube7_mc_ge_271 (C : MCCircuit 256 256)
    (hC : ∀ x j, C.eval x j = secpCube7Bits x j) :
    271 ≤ C.mcSize :=
  multiOutput_mc_ge_of_graded_biorthogonal (r := 256) (d := 16) (by decide) (by decide)
    cube20Func cube20Func_kills_deg16 secpCube7Bits id cube20Func_biorth C hC

/-- Full-`B₂` nonlinear-gate corollary on `secp256k1` `secpCube7Bits`: **`271 ≤ C.nonlinearGateCount`**! -/
theorem secp256k1_cube7_b2_nonlinear_ge_271 (C : B2Circuit 256 256)
    (hC : ∀ x j, C.eval x j = secpCube7Bits x j) :
    271 ≤ C.nonlinearGateCount :=
  multiOutput_b2_nonlinear_ge_of_graded_biorthogonal (r := 256) (d := 16) (by decide) (by decide)
    cube20Func cube20Func_kills_deg16 secpCube7Bits id cube20Func_biorth C hC

/-! ### 2.2 Augmented Bitcoin `secp256k1` `(secpCube7Bits, isValidSecpXBool)` (`256 → 257`): **`272 ≤ MC`**! -/

private theorem low20SumZero :
    (((low20Part0 ^^^ low20Part1) ^^^ (low20Part2 ^^^ low20Part3)) ^^^
     ((low20Part4 ^^^ low20Part5) ^^^ (low20Part6 ^^^ low20Part7))) = 0 := by
  decide

private theorem low20Masks_len : low20Masks.length = 21 := by decide

private noncomputable def low20ValidFunc : F2Fun 256 →ₗ[ZMod 2] ZMod 2 :=
  ∑ i : Fin low20Masks.length,
    subcubeAnfFunc (encodeNat 256 0) (lowBitsEmb 256 20 (by decide))
      (maskToFinset 20 (15 * 2 ^ 16 + low20Masks[i.val]'i.isLt))

private theorem low20ValidFunc_kills_deg16 (g : (Fin 256 → Bool) → Bool) (hdeg : f2Degree g ≤ 16) :
    low20ValidFunc (boolFunToZ2 g) = 0 := by
  unfold low20ValidFunc
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmi_lt : low20Masks[i.val]'i.isLt < 2 ^ 16 := list_all_getElem_decide_sc low20Masks_lt i.val i.isLt
  have hwt16 : 12 < natPopcount 16 (low20Masks[i.val]'i.isLt) :=
    list_all_getElem_decide_sc low20Masks_wt i.val i.isLt
  have hwt20 : 16 < (maskToFinset 20 (15 * 2 ^ 16 + low20Masks[i.val]'i.isLt)).card := by
    rw [card_maskToFinset, natPopcount_add_f0000 _ hmi_lt]; omega
  exact subcubeAnfFunc_eq_zero_of_f2Degree_le _ _ hwt20 hdeg

private theorem low20ValidFunc_kills_cube7 (c : Fin 256) :
    low20ValidFunc (boolFunToZ2 fun x => secpCube7Bits x c) = 0 := by
  unfold low20ValidFunc
  rw [LinearMap.sum_apply]
  by_cases hc : c.val < 60
  · have hstep : ∀ i : Fin low20Masks.length,
        subcubeAnfFunc (encodeNat 256 0) (lowBitsEmb 256 20 (by decide))
          (maskToFinset 20 (15 * 2 ^ 16 + low20Masks[i.val]'i.isLt)) (boolFunToZ2 fun x => secpCube7Bits x c) =
        ∑ s : Fin 16,
          anfCoeffAt (maskToFinset 16 (low20Masks[i.val]'i.isLt))
            (boolFunToZ2 fun y16 : Fin 16 → Bool =>
              (lowCube60Nat (s.val * 65536 + decodeNat y16)).testBit c.val) := fun i => by
      have hmi_lt : low20Masks[i.val]'i.isLt < 2 ^ 16 := list_all_getElem_decide_sc low20Masks_lt i.val i.isLt
      have hsub : (fun y : Fin 20 → Bool =>
          boolFunToZ2 (fun x => secpCube7Bits x c)
            (subcubeEmbed (encodeNat 256 0) (lowBitsEmb 256 20 (by decide)) y)) =
          boolFunToZ2 (fun y : Fin 20 → Bool => (lowCube60Nat (decodeNat y)).testBit c.val) := by
        funext y; unfold boolFunToZ2 secpCube7Bits; dsimp only
        rw [decodeNat_subcubeEmbed_lowBits 256 20 (by decide) 0 (by decide)
          (fun j => Nat.zero_testBit j.val) y, zero_add,
          secpCube7Nat_eq_lowCube60Nat (decodeNat_lt_two_pow_sc y)]
      rw [subcubeAnfFunc_apply, hsub,
        anfCoeffAt_sliced20_eq_sum (fun u => (lowCube60Nat u).testBit c.val) _ hmi_lt]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    let g : ℕ → ZMod 2 := fun s =>
      ∑ i : Fin low20Masks.length,
        anfCoeffAt (maskToFinset 16 (low20Masks[i.val]'i.isLt))
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (lowCube60Nat (s * 65536 + decodeNat y16)).testBit c.val)
    have hpart : ∀ (q off : ℕ) (hq : q < 8) (hoff : off = q * 131072) (v : ℕ),
        xor2Low60Slices off low20Masks = v →
        boolToZ2 (v.testBit c.val) = g (2 * q) + g (2 * q + 1) := by
      intro q off hq hoff v hv
      rw [← hv, xor2Low60Slices_testBit off (by omega) low20Masks
        low20Masks_sorted low20Masks_lt c.val hc, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        apply congrArg (anfCoeffAt (maskToFinset 16 (low20Masks[i.val]'i.isLt)))
        funext y16; unfold boolFunToZ2; dsimp only
        apply congrArg boolToZ2; apply congrArg (fun x : ℕ => x.testBit c.val)
        apply congrArg lowCube60Nat; omega
      · refine Finset.sum_congr rfl fun i _ => ?_
        apply congrArg (anfCoeffAt (maskToFinset 16 (low20Masks[i.val]'i.isLt)))
        funext y16; unfold boolFunToZ2; dsimp only
        apply congrArg boolToZ2; apply congrArg (fun x : ℕ => x.testBit c.val)
        apply congrArg lowCube60Nat; omega
    have hz : boolToZ2 ((((low20Part0 ^^^ low20Part1) ^^^ (low20Part2 ^^^ low20Part3)) ^^^
        ((low20Part4 ^^^ low20Part5) ^^^ (low20Part6 ^^^ low20Part7))).testBit c.val) = 0 := by
      rw [low20SumZero, Nat.zero_testBit]; rfl
    simp only [Nat.testBit_xor, boolToZ2_xor_sc,
      hpart 0 0 (by decide) rfl low20Part0 low20Part0_eq,
      hpart 1 131072 (by decide) rfl low20Part1 low20Part1_eq,
      hpart 2 262144 (by decide) rfl low20Part2 low20Part2_eq,
      hpart 3 393216 (by decide) rfl low20Part3 low20Part3_eq,
      hpart 4 524288 (by decide) rfl low20Part4 low20Part4_eq,
      hpart 5 655360 (by decide) rfl low20Part5 low20Part5_eq,
      hpart 6 786432 (by decide) rfl low20Part6 low20Part6_eq,
      hpart 7 917504 (by decide) rfl low20Part7 low20Part7_eq] at hz
    have hsum16 : ∀ f : ℕ → ZMod 2,
        ∑ s : Fin 16, f s.val =
        (((f (2 * 0) + f (2 * 0 + 1)) + (f (2 * 1) + f (2 * 1 + 1))) +
         ((f (2 * 2) + f (2 * 2 + 1)) + (f (2 * 3) + f (2 * 3 + 1)))) +
        (((f (2 * 4) + f (2 * 4 + 1)) + (f (2 * 5) + f (2 * 5 + 1))) +
         ((f (2 * 6) + f (2 * 6 + 1)) + (f (2 * 7) + f (2 * 7 + 1)))) := fun f => by
      have hfr16 : List.finRange 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
      rw [Fin.sum_univ_def, hfr16]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
               (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + f 15)))))))))))))) =
             (((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + f 7))) +
             (((f 8 + f 9) + (f 10 + f 11)) + ((f 12 + f 13) + (f 14 + f 15)))
      ring
    exact (hsum16 g).trans hz
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hzero : (fun y : Fin 20 → Bool =>
        boolFunToZ2 (fun x => secpCube7Bits x c)
          (subcubeEmbed (encodeNat 256 0) (lowBitsEmb 256 20 (by decide)) y)) = (0 : F2Fun 20) := by
      funext y; unfold boolFunToZ2 secpCube7Bits; dsimp only
      rw [decodeNat_subcubeEmbed_lowBits 256 20 (by decide) 0 (by decide)
        (fun j => Nat.zero_testBit j.val) y, zero_add,
        secpCube7Nat_eq_lowCube60Nat (decodeNat_lt_two_pow_sc y),
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (lowCube60Nat_lt_two_pow_60 (decodeNat_lt_two_pow_sc y))
            (Nat.pow_le_pow_right (n := 2) (i := 60) (by decide) (by omega)))]
      rfl
    rw [subcubeAnfFunc_apply, hzero, map_zero]

private theorem low20ValidFunc_valid_eq_one_aux (M : ℕ)
    (hmob : IsMobiusPacked 1 16 (fun u => if ttLow20Xor.testBit u then 1 else 0) M)
    (hone : xorBitsAt M low20Masks false = true) :
    low20ValidFunc (boolFunToZ2 isValidSecpXBool) = 1 := by
  unfold low20ValidFunc
  rw [LinearMap.sum_apply]
  have hterm : ∀ i : Fin low20Masks.length,
      subcubeAnfFunc (encodeNat 256 0) (lowBitsEmb 256 20 (by decide))
        (maskToFinset 20 (15 * 2 ^ 16 + low20Masks[i.val]'i.isLt)) (boolFunToZ2 isValidSecpXBool) =
      boolToZ2 (M.testBit (low20Masks[i.val]'i.isLt)) := fun i => by
    have hmi_lt : low20Masks[i.val]'i.isLt < 2 ^ 16 := list_all_getElem_decide_sc low20Masks_lt i.val i.isLt
    have hsub : (fun y : Fin 20 → Bool =>
        boolFunToZ2 isValidSecpXBool
          (subcubeEmbed (encodeNat 256 0) (lowBitsEmb 256 20 (by decide)) y)) =
        boolFunToZ2 (fun y : Fin 20 → Bool => isValidSecpXBool (encodeNat 256 (decodeNat y))) := by
      funext y; unfold boolFunToZ2; dsimp only
      rw [subcubeEmbed_lowBits_zero_eq_encodeNat 256 20 (by decide) y]
    rw [subcubeAnfFunc_apply, hsub,
      anfCoeffAt_sliced20_eq_sum (fun u => isValidSecpXBool (encodeNat 256 u)) _ hmi_lt,
      ← map_sum]
    have hsum_fn :
        (∑ s : Fin 16, boolFunToZ2 fun y16 : Fin 16 → Bool =>
          isValidSecpXBool (encodeNat 256 (s.val * 65536 + decodeNat y16))) =
        boolFunToZ2 (fun y16 : Fin 16 → Bool =>
          (if ttLow20Xor.testBit (decodeNat y16) then 1 else 0).testBit 0) := by
      funext y16
      simp only [Finset.sum_apply, boolFunToZ2]
      rw [← ttLow20Xor_testBit_eq (decodeNat y16) (decodeNat_lt_two_pow_sc y16)]
      cases ttLow20Xor.testBit (decodeNat y16) <;> rfl
    rw [hsum_fn]
    have h1 := isMobiusPacked_eq_anfCoeffAt hmob (low20Masks[i.val]'i.isLt) 0 hmi_lt (by decide)
    simpa only [one_mul, add_zero] using h1.symm
  simp_rw [hterm]
  have hxor := xorBitsAt_eq M low20Masks false
  rw [hone] at hxor
  have hz : boolToZ2 false = 0 := rfl
  have ho : boolToZ2 true = 1 := rfl
  rw [hz, ho, zero_add] at hxor
  exact hxor.symm

private theorem low20ValidFunc_valid_eq_one :
    low20ValidFunc (boolFunToZ2 isValidSecpXBool) = 1 :=
  low20ValidFunc_valid_eq_one_aux
    (mobiusBitLoop 16 16 (ttLow20Xor &&& ((1 <<< (1 <<< 16)) - 1)))
    (mobiusBitLoop_isMobiusPacked 16 ttLow20Xor) low20_valid_one

private noncomputable def cube20WithValidFunc (r : Fin 257) : F2Fun 256 →ₗ[ZMod 2] ZMod 2 :=
  if h : r.val < 256 then
    cube20Func ⟨r.val, h⟩ +
      (cube20Func ⟨r.val, h⟩ (boolFunToZ2 isValidSecpXBool)) • low20ValidFunc
  else
    low20ValidFunc

private theorem cube20WithValidFunc_kills_deg16 (r : Fin 257) (g : (Fin 256 → Bool) → Bool)
    (hdeg : f2Degree g ≤ 16) :
    cube20WithValidFunc r (boolFunToZ2 g) = 0 := by
  unfold cube20WithValidFunc
  split_ifs with h
  · rw [LinearMap.add_apply, LinearMap.smul_apply,
      cube20Func_kills_deg16 ⟨r.val, h⟩ g hdeg, low20ValidFunc_kills_deg16 g hdeg,
      smul_zero, add_zero]
  · exact low20ValidFunc_kills_deg16 g hdeg

private theorem cube20WithValidFunc_biorth (r c : Fin 257) :
    cube20WithValidFunc r (boolFunToZ2 fun x => secpCube7WithValidBits x c) =
      if r = c then 1 else 0 := by
  unfold cube20WithValidFunc
  by_cases hc : c.val < 256
  · have hfn : boolFunToZ2 (fun x => secpCube7WithValidBits x c) =
        boolFunToZ2 (fun x => secpCube7Bits x ⟨c.val, hc⟩) := by
      funext x; unfold boolFunToZ2 secpCube7WithValidBits; simp [hc]
    rw [hfn]
    by_cases hr : r.val < 256
    · simp only [hr, ↓reduceDIte, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        low20ValidFunc_kills_cube7, mul_zero, add_zero, cube20Func_biorth]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : (⟨r.val, hr⟩ : Fin 256) ≠ ⟨c.val, hc⟩ := fun h =>
          hrc (Fin.ext (congrArg (Fin.val : Fin 256 → ℕ) h))
        simp [hrc, hne]
    · simp only [hr, ↓reduceDIte, low20ValidFunc_kills_cube7]
      have hne : r ≠ c := fun h => hr (by rw [h]; exact hc)
      simp [hne]
  · have hfn : boolFunToZ2 (fun x => secpCube7WithValidBits x c) =
        boolFunToZ2 isValidSecpXBool := by
      funext x; unfold boolFunToZ2 secpCube7WithValidBits; simp [hc]
    rw [hfn]
    by_cases hr : r.val < 256
    · simp only [hr, ↓reduceDIte, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        low20ValidFunc_valid_eq_one, mul_one, z2_add_self_b256]
      have hne : r ≠ c := fun h => hc (by rw [← h]; exact hr)
      simp [hne]
    · simp only [hr, ↓reduceDIte, low20ValidFunc_valid_eq_one]
      have heq : r = c := Fin.ext (by omega)
      simp [heq]

/-- **Augmented Bitcoin `secp256k1` `(secpCube7Bits, isValidSecpXBool)` (`256 → 257`, `k = 20`): `272 ≤ C.mcSize`!**
Upgrades Wave 25D's `268` to **`272`** (`+16` strictly past `n = 256`, `+15` strictly past `m = 257`!),
wired directly against all 16 certified `Low20` truth-table slices (`Low16Cert`/`Low18Cert1..3`/`Low20Cert4..15`). -/
theorem secp256k1_cube7_with_valid_mc_ge_272 (C : MCCircuit 256 257)
    (hC : ∀ x j, C.eval x j = secpCube7WithValidBits x j) :
    272 ≤ C.mcSize :=
  multiOutput_mc_ge_of_graded_biorthogonal (r := 257) (d := 16) (by decide) (by decide)
    cube20WithValidFunc cube20WithValidFunc_kills_deg16 secpCube7WithValidBits id
    cube20WithValidFunc_biorth C hC

/-- Full-`B₂` nonlinear-gate corollary on `secpCube7WithValidBits`: **`272 ≤ C.nonlinearGateCount`**! -/
theorem secp256k1_cube7_with_valid_b2_nonlinear_ge_272 (C : B2Circuit 256 257)
    (hC : ∀ x j, C.eval x j = secpCube7WithValidBits x j) :
    272 ≤ C.nonlinearGateCount :=
  multiOutput_b2_nonlinear_ge_of_graded_biorthogonal (r := 257) (d := 16) (by decide) (by decide)
    cube20WithValidFunc cube20WithValidFunc_kills_deg16 secpCube7WithValidBits id
    cube20WithValidFunc_biorth C hC

/-! ### 2.3 Bitcoin `secp256k1` Prime-Field Multiplication `mulModPBits` (`512 → 256`, `k = 20`): **`271 ≤ MC`**! -/

/-- Combined 16-slice XOR rows for `secp256k1` `k = 20` `mulModP` (assembled from `SecpMC257Shard8..11`). -/
def mul20Rows : List ℕ :=
  xorLists (xorLists mul20Part0 mul20Part1) (xorLists mul20Part2 mul20Part3)

private theorem mul20Rows_len : mul20Rows.length = 256 := by decide
private theorem mul20Rows_lt : mul20Rows.all (fun r => decide (r < 2 ^ 256)) = true := by decide

private theorem mul20_outer_ok : outerProd256 mul20Cols mul20Rows = targetId256 := by
  decide +kernel

private theorem mul20Rows_testBit_eq (i : Fin 256) (c : Fin 256) :
    boolToZ2 ((mul20Rows[i.val]'(by rw [mul20Rows_len]; exact i.isLt)).testBit c.val) =
      ∑ s : Fin 16,
        anfCoeffAt (maskToFinset 16 (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt)))
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (mulPNat Secp256k1.p Secp256k1.Gx (gyAligned20 + s.val * 65536 + decodeNat y16)).testBit c.val) := by
  have hp_len : mul20Part0.length = 256 ∧ mul20Part1.length = 256 ∧
      mul20Part2.length = 256 ∧ mul20Part3.length = 256 := by decide
  have hlen : ∀ (xs : List ℕ), xs.length = 256 →
      ∀ (ys : List ℕ), ys.length = 256 → (xorLists xs ys).length = 256 := fun xs hx ys hy => by
    rw [xorLists_length xs ys (by rw [hx, hy]), hx]
  have hget : (mul20Rows[i.val]'(by rw [mul20Rows_len]; exact i.isLt)) =
      (mul20Part0[i.val]'(by omega) ^^^ mul20Part1[i.val]'(by omega)) ^^^
      (mul20Part2[i.val]'(by omega) ^^^ mul20Part3[i.val]'(by omega)) := by
    have h01 := xorLists_getElem mul20Part0 mul20Part1 (by omega) i.val (by omega)
    have h23 := xorLists_getElem mul20Part2 mul20Part3 (by omega) i.val (by omega)
    have h03 := xorLists_getElem (xorLists mul20Part0 mul20Part1) (xorLists mul20Part2 mul20Part3)
      (by rw [hlen _ hp_len.1 _ hp_len.2.1, hlen _ hp_len.2.2.1 _ hp_len.2.2.2]) i.val
      (by rw [hlen _ hp_len.1 _ hp_len.2.1]; exact i.isLt)
    exact h03.trans (by rw [h01, h23])
  rw [hget]
  simp only [Nat.testBit_xor, boolToZ2_xor_sc]
  let g : ℕ → ZMod 2 := fun s =>
    anfCoeffAt (maskToFinset 16 (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt)))
      (boolFunToZ2 fun y16 : Fin 16 → Bool =>
        (mulPNat Secp256k1.p Secp256k1.Gx (gyAligned20 + s * 65536 + decodeNat y16)).testBit c.val)
  have hpart : ∀ (q off : ℕ) (hoff : off = q * 262144) (xs : List ℕ) (hxl : xs.length = 256),
      xor4Mul256Slices (gyAligned20 + off) mul20Masks = xs →
      boolToZ2 ((xs[i.val]'(by rw [hxl]; exact i.isLt)).testBit c.val) =
        g (4 * q) + g (4 * q + 1) + g (4 * q + 2) + g (4 * q + 3) := by
    intro q off hoff xs hxl heq
    have h1 := xor4Mul256Slices_getElem_testBit (gyAligned20 + off) mul20Masks
      mul20Masks_sorted mul20Masks_lt i.val (by rw [mul20Masks_len]; exact i.isLt) c.val c.isLt
    have hget_eq : (xor4Mul256Slices (gyAligned20 + off) mul20Masks)[i.val]'(by
        rw [xor4Mul256Slices_length, mul20Masks_len]; exact i.isLt) =
        xs[i.val]'(by rw [hxl]; exact i.isLt) := by
      congr 1
    rw [hget_eq] at h1
    rw [h1, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    have htr : ∀ (t : ℕ),
        anfCoeffAt (maskToFinset 16 (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt)))
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (mulPNat Secp256k1.p Secp256k1.Gx (gyAligned20 + off + t * 65536 + decodeNat y16)).testBit c.val) =
        g (4 * q + t) := fun t => by
      apply congrArg (anfCoeffAt (maskToFinset 16 (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt))))
      funext y16; unfold boolFunToZ2; dsimp only
      apply congrArg boolToZ2; apply congrArg (fun x : ℕ => x.testBit c.val)
      apply congrArg (mulPNat Secp256k1.p Secp256k1.Gx); omega
    rw [htr 0, htr 1, htr 2, htr 3, add_zero]
  rw [hpart 0 0 rfl mul20Part0 hp_len.1 mul20Part0_eq,
      hpart 1 262144 rfl mul20Part1 hp_len.2.1 mul20Part1_eq,
      hpart 2 524288 rfl mul20Part2 hp_len.2.2.1 mul20Part2_eq,
      hpart 3 786432 rfl mul20Part3 hp_len.2.2.2 mul20Part3_eq]
  have hsum16 : ∀ f : ℕ → ZMod 2,
      ((f (4 * 0) + f (4 * 0 + 1) + f (4 * 0 + 2) + f (4 * 0 + 3)) +
       (f (4 * 1) + f (4 * 1 + 1) + f (4 * 1 + 2) + f (4 * 1 + 3))) +
      ((f (4 * 2) + f (4 * 2 + 1) + f (4 * 2 + 2) + f (4 * 2 + 3)) +
       (f (4 * 3) + f (4 * 3 + 1) + f (4 * 3 + 2) + f (4 * 3 + 3))) =
      ∑ s : Fin 16, f s.val := fun f => by
    have hfr16 : List.finRange 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
    rw [Fin.sum_univ_def, hfr16]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change ((f 0 + f 1 + f 2 + f 3) + (f 4 + f 5 + f 6 + f 7)) +
           ((f 8 + f 9 + f 10 + f 11) + (f 12 + f 13 + f 14 + f 15)) =
           f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
             (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + f 15))))))))))))))
    ring
  exact hsum16 g

private noncomputable def mul20Func (r : Fin 256) : F2Fun (256 + 256) →ₗ[ZMod 2] ZMod 2 :=
  ∑ i : Fin 256,
    boolToZ2 ((mul20Cols[i.val]'(by rw [mul20Cols_len]; exact i.isLt)).testBit r.val) •
      subcubeAnfFunc
        (Fin.append (encodeNat 256 Secp256k1.Gx) (encodeNat 256 gyAligned20))
        (rightLowBitsEmb 20 (by decide))
        (maskToFinset 20 (15 * 2 ^ 16 + (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt))))

private theorem mul20Func_kills_deg16 (r : Fin 256) (g : (Fin (256 + 256) → Bool) → Bool)
    (hdeg : f2Degree g ≤ 16) :
    mul20Func r (boolFunToZ2 g) = 0 := by
  unfold mul20Func
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmi_lt : (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt)) < 2 ^ 16 :=
    list_all_getElem_decide_sc mul20Masks_lt i.val (by rw [mul20Masks_len]; exact i.isLt)
  have hwt16 : 12 < natPopcount 16 (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt)) :=
    list_all_getElem_decide_sc mul20Masks_wt i.val (by rw [mul20Masks_len]; exact i.isLt)
  have hwt20 : 16 < (maskToFinset 20 (15 * 2 ^ 16 + (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt)))).card := by
    rw [card_maskToFinset, natPopcount_add_f0000 _ hmi_lt]; omega
  rw [LinearMap.smul_apply, subcubeAnfFunc_eq_zero_of_f2Degree_le _ _ hwt20 hdeg, smul_zero]

private theorem mul20Func_biorth (r c : Fin 256) :
    mul20Func r (boolFunToZ2 fun z => mulModPBits 256 Secp256k1.p z c) = if r = c then 1 else 0 := by
  unfold mul20Func
  rw [LinearMap.sum_apply]
  have hterm : ∀ i : Fin 256,
      subcubeAnfFunc
        (Fin.append (encodeNat 256 Secp256k1.Gx) (encodeNat 256 gyAligned20))
        (rightLowBitsEmb 20 (by decide))
        (maskToFinset 20 (15 * 2 ^ 16 + (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt))))
        (boolFunToZ2 fun z => mulModPBits 256 Secp256k1.p z c) =
      boolToZ2 ((mul20Rows[i.val]'(by rw [mul20Rows_len]; exact i.isLt)).testBit c.val) := fun i => by
    have hmi_lt : (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt)) < 2 ^ 16 :=
      list_all_getElem_decide_sc mul20Masks_lt i.val (by rw [mul20Masks_len]; exact i.isLt)
    have hsub : (fun y : Fin 20 → Bool =>
        boolFunToZ2 (fun z => mulModPBits 256 Secp256k1.p z c)
          (subcubeEmbed (Fin.append (encodeNat 256 Secp256k1.Gx) (encodeNat 256 gyAligned20))
            (rightLowBitsEmb 20 (by decide)) y)) =
        boolFunToZ2 (fun y : Fin 20 → Bool =>
          (mulPNat Secp256k1.p Secp256k1.Gx (gyAligned20 + decodeNat y)).testBit c.val) := by
      funext y; unfold boolFunToZ2 mulPNat; dsimp only
      rw [mulModPBits_subcubeEmbed_rightLowBits 20 (by decide) Secp256k1.Gx gyAligned20
        gx_lt_two_pow_256_b256 gyAligned20_lt gyAligned20_low y c]
    rw [subcubeAnfFunc_apply, hsub,
      anfCoeffAt_sliced20_eq_sum (fun u => (mulPNat Secp256k1.p Secp256k1.Gx (gyAligned20 + u)).testBit c.val) _ hmi_lt,
      mul20Rows_testBit_eq i c]
    refine Finset.sum_congr rfl fun s _ => ?_
    apply congrArg (anfCoeffAt (maskToFinset 16 (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt))))
    funext y16; unfold boolFunToZ2; dsimp only
    apply congrArg boolToZ2; apply congrArg (fun x : ℕ => x.testBit c.val)
    apply congrArg (mulPNat Secp256k1.p Secp256k1.Gx); omega
  have hsum : (∑ i : Fin 256,
      (boolToZ2 ((mul20Cols[i.val]'(by rw [mul20Cols_len]; exact i.isLt)).testBit r.val) •
        subcubeAnfFunc
          (Fin.append (encodeNat 256 Secp256k1.Gx) (encodeNat 256 gyAligned20))
          (rightLowBitsEmb 20 (by decide))
          (maskToFinset 20 (15 * 2 ^ 16 + (mul20Masks[i.val]'(by rw [mul20Masks_len]; exact i.isLt)))))
        (boolFunToZ2 fun z => mulModPBits 256 Secp256k1.p z c)) =
      ∑ i : Fin mul20Rows.length,
        boolToZ2 ((mul20Cols[i.val]'(by rw [mul20Cols_len, ← mul20Rows_len]; exact i.isLt)).testBit r.val) *
        boolToZ2 (mul20Rows[i.val].testBit c.val) := by
    refine Finset.sum_bij (fun i _ => (⟨i.val, by rw [mul20Rows_len]; exact i.isLt⟩ : Fin mul20Rows.length))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin mul20Rows.length → ℕ) h))
      (fun j _ => ⟨⟨j.val, by rw [← mul20Rows_len]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by simp only [LinearMap.smul_apply, smul_eq_mul, hterm i])
  rw [hsum]
  have hrows_lt : ∀ row ∈ mul20Rows, row < 2 ^ 256 := fun row hrow => by
    rcases List.mem_iff_getElem.mp hrow with ⟨i, hi, rfl⟩
    exact list_all_getElem_decide_sc mul20Rows_lt i hi
  have hres := outerProd256_targetId_sound mul20Cols mul20Rows
    (by rw [mul20Cols_len, mul20Rows_len]) hrows_lt mul20_outer_ok r.val c.val r.isLt c.isLt
  rw [hres]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : c.val ≠ r.val := fun h => hrc (Fin.ext h.symm)
    simp [hrc, hne]

/-- **Bitcoin `secp256k1` Field Multiplication `(a, b) ↦ (a * b) mod p` (`512 → 256`, `k = 20`): `271 ≤ C.mcSize`!**
Upgrades Wave 25D's `267` to **`271`** (`+15` strictly past `256`!) for EVERY unrestricted
`MCCircuit (256 + 256) 256` computing `mulModPBits 256 Secp256k1.p`! -/
theorem secp256k1_mulModP_mc_ge_271 (C : MCCircuit (256 + 256) 256)
    (hC : ∀ z j, C.eval z j = mulModPBits 256 Secp256k1.p z j) :
    271 ≤ C.mcSize :=
  multiOutput_mc_ge_of_graded_biorthogonal (r := 256) (d := 16) (by decide) (by decide)
    mul20Func mul20Func_kills_deg16 (mulModPBits 256 Secp256k1.p) id mul20Func_biorth C hC

/-- Full-`B₂` nonlinear-gate corollary on `secp256k1` field multiplication: **`271 ≤ C.nonlinearGateCount`**! -/
theorem secp256k1_mulModP_b2_nonlinear_ge_271 (C : B2Circuit (256 + 256) 256)
    (hC : ∀ z j, C.eval z j = mulModPBits 256 Secp256k1.p z j) :
    271 ≤ C.nonlinearGateCount :=
  multiOutput_b2_nonlinear_ge_of_graded_biorthogonal (r := 256) (d := 16) (by decide) (by decide)
    mul20Func mul20Func_kills_deg16 (mulModPBits 256 Secp256k1.p) id mul20Func_biorth C hC

/-! ## Section 3: All Five 384-Bit `secp384k1` Candidates Strictly Past `384` (`395 ≤ MC`) -/

private theorem x0_384_lt : x0_384 < 2 ^ 384 := by decide
private theorem x0_384_low : ∀ j : Fin 16, x0_384.testBit j.val = false := by decide
private theorem a0_384_lt : a0_384 < 2 ^ 384 := by decide
private theorem y0_384_lt : y0_384 < 2 ^ 384 := by decide
private theorem y0_384_low : ∀ j : Fin 16, y0_384.testBit j.val = false := by decide

private theorem secp384_cubeB_mc_ge_395_of_cert (c384 : J0CurveParams)
    (h6 : 6 < c384.p) (hp384 : c384.p ≤ 2 ^ 384)
    (masks cols : List ℕ)
    (hmlen : masks.length = 384) (hclen : cols.length = 384)
    (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (hwt : masks.all (fun m => decide (12 < natPopcount 16 m)) = true)
    (houter : outerProd384 cols
      (extractSortedSlots 384
        (mobiusCubeP_4 384 c384.p 14 (cubePNat c384.p c384.b x0_384)
          (cubePD1 c384.p x0_384) (cubePD2 c384.p x0_384)).m 0 masks) = targetId384)
    (C : MCCircuit 384 384) (hC : ∀ x j, C.eval x j = secp384CubeBits c384 x j) :
    395 ≤ C.mcSize := by
  let L : Fin 384 → (F2Fun 384 →ₗ[ZMod 2] ZMod 2) := fun r =>
    ∑ i : Fin 384,
      boolToZ2 ((cols[i.val]'(by rw [hclen]; exact i.isLt)).testBit r.val) •
        subcubeAnfFunc (encodeNat 384 x0_384) (lowBitsEmb 384 16 (by decide))
          (maskToFinset 16 (masks[i.val]'(by rw [hmlen]; exact i.isLt)))
  refine multiOutput_mc_ge_of_graded_biorthogonal (r := 384) (d := 12) (by decide) (by decide)
    L ?_ (secp384CubeBits c384) id ?_ C hC
  · intro r g hdeg
    dsimp only [L]
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hwt_i : 12 < (maskToFinset 16 (masks[i.val]'(by rw [hmlen]; exact i.isLt))).card := by
      rw [card_maskToFinset]
      exact list_all_getElem_decide_sc hwt i.val (by rw [hmlen]; exact i.isLt)
    rw [LinearMap.smul_apply, subcubeAnfFunc_eq_zero_of_f2Degree_le _ _ hwt_i hdeg, smul_zero]
  · intro r c
    exact biorth_of_mobius384_outerProd
      (encodeNat 384 x0_384) (lowBitsEmb 384 16 (by decide))
      (secp384CubeBits c384) (fun u => cubePNat c384.p c384.b (x0_384 + u))
      (fun c' y => by
        unfold secp384CubeBits
        rw [decodeNat_subcubeEmbed_lowBits 384 16 (by decide) x0_384 x0_384_lt x0_384_low y])
      masks cols
      (mobiusCubeP_4 384 c384.p 14 (cubePNat c384.p c384.b x0_384)
        (cubePD1 c384.p x0_384) (cubePD2 c384.p x0_384)).m
      hmlen hclen hsorted hlt
      (mobiusCubeP_4_sound 384 c384.p c384.b h6 hp384 14 x0_384).1 houter r c

private theorem secp384_mulModP_mc_ge_395_of_cert (c384 : J0CurveParams)
    (ha : a0_384 < c384.p) (hp384 : c384.p ≤ 2 ^ 384)
    (masks cols : List ℕ)
    (hmlen : masks.length = 384) (hclen : cols.length = 384)
    (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (hwt : masks.all (fun m => decide (12 < natPopcount 16 m)) = true)
    (houter : outerProd384 cols
      (extractSortedSlots 384
        (mobiusMulP_4 384 c384.p a0_384 14 (mulPNat c384.p a0_384 y0_384)).m 0 masks) = targetId384)
    (C : MCCircuit (384 + 384) 384) (hC : ∀ z j, C.eval z j = mulModPBits 384 c384.p z j) :
    395 ≤ C.mcSize := by
  let L : Fin 384 → (F2Fun (384 + 384) →ₗ[ZMod 2] ZMod 2) := fun r =>
    ∑ i : Fin 384,
      boolToZ2 ((cols[i.val]'(by rw [hclen]; exact i.isLt)).testBit r.val) •
        subcubeAnfFunc
          (Fin.append (encodeNat 384 a0_384) (encodeNat 384 y0_384))
          (rightLowBitsEmb384 16 (by decide))
          (maskToFinset 16 (masks[i.val]'(by rw [hmlen]; exact i.isLt)))
  refine multiOutput_mc_ge_of_graded_biorthogonal (r := 384) (d := 12) (by decide) (by decide)
    L ?_ (mulModPBits 384 c384.p) id ?_ C hC
  · intro r g hdeg
    dsimp only [L]
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hwt_i : 12 < (maskToFinset 16 (masks[i.val]'(by rw [hmlen]; exact i.isLt))).card := by
      rw [card_maskToFinset]
      exact list_all_getElem_decide_sc hwt i.val (by rw [hmlen]; exact i.isLt)
    rw [LinearMap.smul_apply, subcubeAnfFunc_eq_zero_of_f2Degree_le _ _ hwt_i hdeg, smul_zero]
  · intro r c
    exact biorth_of_mobius384_outerProd
      (Fin.append (encodeNat 384 a0_384) (encodeNat 384 y0_384))
      (rightLowBitsEmb384 16 (by decide))
      (mulModPBits 384 c384.p) (fun u => mulPNat c384.p a0_384 (y0_384 + u))
      (fun c' y => mulModPBits384_subcubeEmbed_rightLowBits c384.p 16 (by decide) a0_384 y0_384
        a0_384_lt y0_384_lt y0_384_low y c')
      masks cols
      (mobiusMulP_4 384 c384.p a0_384 14 (mulPNat c384.p a0_384 y0_384)).m
      hmlen hclen hsorted hlt
      (mobiusMulP_4_sound 384 c384.p a0_384 ha hp384 14 y0_384).1 houter r c

/-- **All Five 384-Bit `secp384k1` Curve-Equation RHS Maps (`x ↦ (x³ + b) mod p`, `384 → 384`): `395 ≤ C.mcSize`!**
Breaks strictly past `384` by **`+11` `AND` gates** uniformly across EVERY candidate in
`Secp384k1CurveFloor.allSecp384k1Candidates`! -/
theorem secp384k1_cubeB_mc_ge_395 :
    ∀ c384 ∈ allSecp384k1Candidates,
      ∀ C : MCCircuit 384 384, (∀ x j, C.eval x j = secp384CubeBits c384 x j) → 395 ≤ C.mcSize := by
  intro c384 hc C hC
  simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact secp384_cubeB_mc_ge_395_of_cert callebtc384k1 (by decide) (by decide)
      callebtc384k1CubeMasks callebtc384k1CubeCols
      callebtc384k1CubeMasks_len callebtc384k1CubeCols_len
      callebtc384k1CubeMasks_sorted callebtc384k1CubeMasks_lt callebtc384k1CubeMasks_wt
      callebtc384k1_cube_outer_ok C hC
  · exact secp384_cubeB_mc_ge_395_of_cert roasbeefMain384k1 (by decide) (by decide)
      roasbeefMain384k1CubeMasks roasbeefMain384k1CubeCols
      roasbeefMain384k1CubeMasks_len roasbeefMain384k1CubeCols_len
      roasbeefMain384k1CubeMasks_sorted roasbeefMain384k1CubeMasks_lt roasbeefMain384k1CubeMasks_wt
      roasbeefMain384k1_cube_outer_ok C hC
  · exact secp384_cubeB_mc_ge_395_of_cert roasbeefSmallC384k1 (by decide) (by decide)
      roasbeefSmallC384k1CubeMasks roasbeefSmallC384k1CubeCols
      roasbeefSmallC384k1CubeMasks_len roasbeefSmallC384k1CubeCols_len
      roasbeefSmallC384k1CubeMasks_sorted roasbeefSmallC384k1CubeMasks_lt roasbeefSmallC384k1CubeMasks_wt
      roasbeefSmallC384k1_cube_outer_ok C hC
  · exact secp384_cubeB_mc_ge_395_of_cert roasbeefTwistOptB11 (by decide) (by decide)
      roasbeefTwistOptB11CubeMasks roasbeefTwistOptB11CubeCols
      roasbeefTwistOptB11CubeMasks_len roasbeefTwistOptB11CubeCols_len
      roasbeefTwistOptB11CubeMasks_sorted roasbeefTwistOptB11CubeMasks_lt roasbeefTwistOptB11CubeMasks_wt
      roasbeefTwistOptB11_cube_outer_ok C hC
  · exact secp384_cubeB_mc_ge_395_of_cert roasbeefLeanCert384k1 (by decide) (by decide)
      roasbeefLeanCert384k1CubeMasks roasbeefLeanCert384k1CubeCols
      roasbeefLeanCert384k1CubeMasks_len roasbeefLeanCert384k1CubeCols_len
      roasbeefLeanCert384k1CubeMasks_sorted roasbeefLeanCert384k1CubeMasks_lt roasbeefLeanCert384k1CubeMasks_wt
      roasbeefLeanCert384k1_cube_outer_ok C hC

/-- Full-`B₂` nonlinear-gate corollary for all 5 `secp384k1` curve-equation maps: **`395 ≤ C.nonlinearGateCount`**! -/
theorem secp384k1_cubeB_b2_nonlinear_ge_395 :
    ∀ c384 ∈ allSecp384k1Candidates,
      ∀ C : B2Circuit 384 384, (∀ x j, C.eval x j = secp384CubeBits c384 x j) → 395 ≤ C.nonlinearGateCount := by
  intro c384 hc C hC
  let M : MCCircuit 384 384 := b2Circuit_to_mcCircuit C
  have hM : ∀ x j, M.eval x j = secp384CubeBits c384 x j := fun x j =>
    (congrFun (b2Circuit_to_mcCircuit_eval C x) j).trans (hC x j)
  have h := secp384k1_cubeB_mc_ge_395 c384 hc M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-- **All Five 384-Bit `secp384k1` Prime-Field Multiplications (`768 → 384`): `395 ≤ C.mcSize`!**
Smashes Wave 23C's `384` floor by **`+11` `AND` gates** uniformly across EVERY candidate in
`Secp384k1CurveFloor.allSecp384k1Candidates`! -/
theorem secp384k1_mulModP_mc_ge_395 :
    ∀ c384 ∈ allSecp384k1Candidates,
      ∀ C : MCCircuit (384 + 384) 384, (∀ z j, C.eval z j = mulModPBits 384 c384.p z j) → 395 ≤ C.mcSize := by
  intro c384 hc C hC
  simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact secp384_mulModP_mc_ge_395_of_cert callebtc384k1 (by decide) (by decide)
      callebtc384k1MulMasks callebtc384k1MulCols
      callebtc384k1MulMasks_len callebtc384k1MulCols_len
      callebtc384k1MulMasks_sorted callebtc384k1MulMasks_lt callebtc384k1MulMasks_wt
      callebtc384k1_mul_outer_ok C hC
  · exact secp384_mulModP_mc_ge_395_of_cert roasbeefMain384k1 (by decide) (by decide)
      roasbeefMain384k1MulMasks roasbeefMain384k1MulCols
      roasbeefMain384k1MulMasks_len roasbeefMain384k1MulCols_len
      roasbeefMain384k1MulMasks_sorted roasbeefMain384k1MulMasks_lt roasbeefMain384k1MulMasks_wt
      roasbeefMain384k1_mul_outer_ok C hC
  · exact secp384_mulModP_mc_ge_395_of_cert roasbeefSmallC384k1 (by decide) (by decide)
      roasbeefSmallC384k1MulMasks roasbeefSmallC384k1MulCols
      roasbeefSmallC384k1MulMasks_len roasbeefSmallC384k1MulCols_len
      roasbeefSmallC384k1MulMasks_sorted roasbeefSmallC384k1MulMasks_lt roasbeefSmallC384k1MulMasks_wt
      roasbeefSmallC384k1_mul_outer_ok C hC
  · exact secp384_mulModP_mc_ge_395_of_cert roasbeefTwistOptB11 (by decide) (by decide)
      roasbeefTwistOptB11MulMasks roasbeefTwistOptB11MulCols
      roasbeefTwistOptB11MulMasks_len roasbeefTwistOptB11MulCols_len
      roasbeefTwistOptB11MulMasks_sorted roasbeefTwistOptB11MulMasks_lt roasbeefTwistOptB11MulMasks_wt
      roasbeefTwistOptB11_mul_outer_ok C hC
  · exact secp384_mulModP_mc_ge_395_of_cert roasbeefLeanCert384k1 (by decide) (by decide)
      roasbeefLeanCert384k1MulMasks roasbeefLeanCert384k1MulCols
      roasbeefLeanCert384k1MulMasks_len roasbeefLeanCert384k1MulCols_len
      roasbeefLeanCert384k1MulMasks_sorted roasbeefLeanCert384k1MulMasks_lt roasbeefLeanCert384k1MulMasks_wt
      roasbeefLeanCert384k1_mul_outer_ok C hC

/-- Full-`B₂` nonlinear-gate corollary for all 5 `secp384k1` field multiplications: **`395 ≤ C.nonlinearGateCount`**! -/
theorem secp384k1_mulModP_b2_nonlinear_ge_395 :
    ∀ c384 ∈ allSecp384k1Candidates,
      ∀ C : B2Circuit (384 + 384) 384, (∀ z j, C.eval z j = mulModPBits 384 c384.p z j) → 395 ≤ C.nonlinearGateCount := by
  intro c384 hc C hC
  let M : MCCircuit (384 + 384) 384 := b2Circuit_to_mcCircuit C
  have hM : ∀ z j, M.eval z j = mulModPBits 384 c384.p z j := fun z j =>
    (congrFun (b2Circuit_to_mcCircuit_eval C z) j).trans (hC z j)
  have h := secp384k1_mulModP_mc_ge_395 c384 hc M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-! ## Section 4: Unified Wave 26B Smuggler #3 Triple Crown Master Capstone -/

/-- **Wave 26B Master Capstone (`wave26b_smuggler3_triple_crown_master`):**
Packages ALL THREE Smuggler #3 multiplicative-complexity breakthroughs into a single theorem:
1. **Morse `N₄` (`arXiv:2608.30238`):** `EXACT MC(Mul₄ : 𝔽₂⁸ → 𝔽₂⁷) = 9 > 8` (`MC` & `B₂`),
2. **Bitcoin `secp256k1` `k = 20`:** `271 ≤ MC(cube7)`, `272 ≤ MC(cube7 + isValidSecpXBool)`,
   and `271 ≤ MC(mulModP)` (`MC` & `B₂`),
3. **All Five 384-Bit `secp384k1` Curves:** `395 ≤ MC(cubeB)` and `395 ≤ MC(mulModP)` uniformly
   for EVERY `c384 ∈ Secp384k1CurveFloor.allSecp384k1Candidates` (`MC` & `B₂`)! -/
theorem wave26b_smuggler3_triple_crown_master :
    -- (1) Morse exact N₄: MC(Mul₄ : 𝔽₂⁸ → 𝔽₂⁷) = 9 > 8 (MC & B₂)
    ((∀ C : MCCircuit 8 7, (∀ z r, C.eval z r = polyMulF2 4 z r) → 9 ≤ C.mcSize) ∧
     (∀ C : B2Circuit 8 7, (∀ z r, C.eval z r = polyMulF2 4 z r) → 9 ≤ C.nonlinearGateCount) ∧
     (∃ C : MCCircuit 8 7, C.mcSize = 9 ∧ ∀ z r, C.eval z r = polyMulF2 4 z r)) ∧
    -- (2) Bitcoin secp256k1 k = 20: 271 / 272 / 271 ≤ MC & B₂
    ((∀ C : MCCircuit 256 256, (∀ x j, C.eval x j = secpCube7Bits x j) → 271 ≤ C.mcSize) ∧
     (∀ C : B2Circuit 256 256, (∀ x j, C.eval x j = secpCube7Bits x j) → 271 ≤ C.nonlinearGateCount) ∧
     (∀ C : MCCircuit 256 257, (∀ x j, C.eval x j = secpCube7WithValidBits x j) → 272 ≤ C.mcSize) ∧
     (∀ C : B2Circuit 256 257, (∀ x j, C.eval x j = secpCube7WithValidBits x j) → 272 ≤ C.nonlinearGateCount) ∧
     (∀ C : MCCircuit (256 + 256) 256, (∀ z j, C.eval z j = mulModPBits 256 Secp256k1.p z j) → 271 ≤ C.mcSize) ∧
     (∀ C : B2Circuit (256 + 256) 256, (∀ z j, C.eval z j = mulModPBits 256 Secp256k1.p z j) → 271 ≤ C.nonlinearGateCount)) ∧
    -- (3) All 5 384-bit secp384k1 candidates: 395 ≤ MC & B₂ on cubeB & mulModP
    ((∀ c384 ∈ allSecp384k1Candidates, ∀ C : MCCircuit 384 384,
        (∀ x j, C.eval x j = secp384CubeBits c384 x j) → 395 ≤ C.mcSize) ∧
     (∀ c384 ∈ allSecp384k1Candidates, ∀ C : B2Circuit 384 384,
        (∀ x j, C.eval x j = secp384CubeBits c384 x j) → 395 ≤ C.nonlinearGateCount) ∧
     (∀ c384 ∈ allSecp384k1Candidates, ∀ C : MCCircuit (384 + 384) 384,
        (∀ z j, C.eval z j = mulModPBits 384 c384.p z j) → 395 ≤ C.mcSize) ∧
     (∀ c384 ∈ allSecp384k1Candidates, ∀ C : B2Circuit (384 + 384) 384,
        (∀ z j, C.eval z j = mulModPBits 384 c384.p z j) → 395 ≤ C.nonlinearGateCount)) :=
  ⟨⟨polyMulF2_4_mc_ge_9, polyMulF2_4_b2_nonlinear_ge_9, polyMulF2_4_mc_upper⟩,
   ⟨secp256k1_cube7_mc_ge_271, secp256k1_cube7_b2_nonlinear_ge_271,
    secp256k1_cube7_with_valid_mc_ge_272, secp256k1_cube7_with_valid_b2_nonlinear_ge_272,
    secp256k1_mulModP_mc_ge_271, secp256k1_mulModP_b2_nonlinear_ge_271⟩,
   ⟨secp384k1_cubeB_mc_ge_395, secp384k1_cubeB_b2_nonlinear_ge_395,
    secp384k1_mulModP_mc_ge_395, secp384k1_mulModP_b2_nonlinear_ge_395⟩⟩

end RhoFloor.SecpBeyond256MCFloor
