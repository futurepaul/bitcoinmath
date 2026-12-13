module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

set_option warn.sorry false

@[expose] public section

namespace CrossingWidthFreeFermion

open scoped BigOperators Classical

/-- The `N`-alphabet 4-index crossing (swap) tensor `X(x, y, u, v) = 1[x = v ∧ y = u]`. -/
def crossingTensor (R : Type*) [Semiring R] (N : ℕ) (x y u v : Fin N) : R :=
  if x = v ∧ y = u then 1 else 0

/-- Row flattening `(x, y) × (u, v)` of a 4-index tensor into an `N² × N²` matrix. -/
def rowFlat {R : Type*} {N : ℕ} (A : Fin N → Fin N → Fin N → Fin N → R) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  fun p q => A p.1 p.2 q.1 q.2

/-- Column flattening `(x, u) × (y, v)` of a 4-index tensor into an `N² × N²` matrix. -/
def colFlat {R : Type*} {N : ℕ} (A : Fin N → Fin N → Fin N → Fin N → R) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  fun p q => A p.1 q.1 p.2 q.2

/-- `HasFactorRank M r` states that `M` factors through inner dimension `r`
(for finite matrices over a field, this implies `Matrix.rank M ≤ r`). -/
def HasFactorRank {α β R : Type*} [Semiring R] (M : Matrix α β R) (r : ℕ) : Prop :=
  ∃ (U : Matrix α (Fin r) R) (V : Matrix (Fin r) β R), ∀ a b, M a b = ∑ k : Fin r, U a k * V k b

/-- Entrywise Frobenius inner product of two real 4-index tensors. -/
def frobInner {N : ℕ} (A B : Fin N → Fin N → Fin N → Fin N → ℝ) : ℝ :=
  ∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N, A x y u v * B x y u v

/-- Squared Frobenius norm `⟨A, A⟩_F` of a real 4-index tensor. -/
def frobNormSq {N : ℕ} (A : Fin N → Fin N → Fin N → Fin N → ℝ) : ℝ :=
  frobInner A A

/-- The `4 × 4` row flattening of the 1-bit swap-minus-identity tensor over a ring `R`. -/
def swap1BitDiff (R : Type*) [Ring R] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  rowFlat (fun x y u v => crossingTensor R 2 x y u v - (if x = u ∧ y = v then 1 else 0))

theorem crossing_hwy_width_lower_bound {K : Type*} [Field K] {N r c : ℕ} (hN : 0 < N)
    {d : K} (hd : d ≠ 0)
    (R C : Fin N → Fin N → Fin N → Fin N → K)
    (hsum : ∀ x y u v, R x y u v + C x y u v = d * crossingTensor K N x y u v)
    (hR : HasFactorRank (rowFlat R) r)
    (hC : HasFactorRank (colFlat C) c) :
    N ≤ r + c := by
  sorry

theorem crossing_decomp_rate_floor_half (lam P M : ℕ) (hlam : 1 ≤ lam) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (hbound : (2 ^ lam) ^ 2 ≤ P ^ 2 * M) :
    (1 / 2 : ℝ) - Real.logb 2 (P : ℝ) / (2 * (lam : ℝ)) ≤ Real.logb 2 (M : ℝ) / (4 * (lam : ℝ)) := by
  sorry

theorem crossing_width_exact_N3_gt_3 {K : Type*} [Field K] {r c : ℕ}
    (R C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → K)
    (hsum : ∀ x y u v, R x y u v + C x y u v = crossingTensor K 3 x y u v)
    (hR : HasFactorRank (rowFlat R) r)
    (hC : HasFactorRank (colFlat C) c) :
    4 ≤ r + c := by
  sorry

theorem crossing_orthogonal_wall_rho_one {N P M : ℕ}
    (A : Fin P → Fin N → Fin N → Fin N → Fin N → ℝ)
    (r c : Fin P → ℕ)
    (hsum : ∀ x y u v, (∑ i : Fin P, A i x y u v) = crossingTensor ℝ N x y u v)
    (hR : ∀ i, HasFactorRank (rowFlat (A i)) (r i))
    (hC : ∀ i, HasFactorRank (colFlat (A i)) (c i))
    (hprod : ∀ i, r i * c i ≤ M)
    (horth : (∑ i : Fin P, frobNormSq (A i)) ≤ (N : ℝ) ^ 2) :
    N ^ 4 ≤ P ^ 2 * M := by
  sorry

theorem crossing_nonnegative_wall_rho_one {N P M : ℕ}
    (A : Fin P → Fin N → Fin N → Fin N → Fin N → ℝ)
    (r c : Fin P → ℕ)
    (hsum : ∀ x y u v, (∑ i : Fin P, A i x y u v) = crossingTensor ℝ N x y u v)
    (hnn : ∀ i x y u v, 0 ≤ A i x y u v)
    (hR : ∀ i, HasFactorRank (rowFlat (A i)) (r i))
    (hC : ∀ i, HasFactorRank (colFlat (A i)) (c i))
    (hprod : ∀ i, r i * c i ≤ M) :
    N ^ 4 ≤ P ^ 2 * M := by
  sorry

theorem crossing_frobenius_cancellation_energy_floor {N P M : ℕ}
    (A : Fin P → Fin N → Fin N → Fin N → Fin N → ℝ)
    (r c : Fin P → ℕ)
    (hsum : ∀ x y u v, (∑ i : Fin P, A i x y u v) = crossingTensor ℝ N x y u v)
    (hR : ∀ i, HasFactorRank (rowFlat (A i)) (r i))
    (hC : ∀ i, HasFactorRank (colFlat (A i)) (c i))
    (hprod : ∀ i, r i * c i ≤ M) :
    (N : ℝ) ^ 8 ≤ (P : ℝ) ^ 2 * (M : ℝ) * (∑ i : Fin P, frobNormSq (A i)) ^ 2 := by
  sorry

theorem rational_locality_mode_density_lower_bound {R : Type*} [Ring R]
    (d N₀ : ℕ) (_hd : 1 ≤ d) (α : Fin d → R) (c : ℕ → R)
    (hrec : ∀ n, N₀ ≤ n → c (n + d) = ∑ j : Fin d, α j * c (n + j.val))
    (hinf : ∀ M, ∃ m, M ≤ m ∧ c m ≠ 0)
    (k : ℕ) :
    k ≤ ((Finset.Ico N₀ (N₀ + k * d)).filter fun w => c w ≠ 0).card := by
  sorry

theorem strict_partition_sqrt_entropy_floor (d m : ℕ) (w : Fin m → ℕ)
    (hw : ∀ j : Fin m, w j ≤ d * (j.val + 1)) :
    (Finset.univ.filter fun S : Finset (Fin m) =>
      (∑ j ∈ S, w j) ≤ d * (m * (m + 1) / 2)).card = 2 ^ m := by
  sorry

theorem free_fermion_unimodular_vandermonde (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n + j) * (n.choose j : ℤ) * ((k + j).choose j : ℤ)) = (k.choose n : ℤ) := by
  sorry

theorem anthropic_boson_vanishes_mod_p (p h : ℕ) (hp : 1 ≤ p) (hle : p ≤ h) :
    (h.factorial : ZMod p) = 0 := by
  sorry

theorem swap_1bit_nilpotent_iff_char2 {K : Type*} [Field K] :
    swap1BitDiff K * swap1BitDiff K = (-2 : K) • swap1BitDiff K ∧
    (swap1BitDiff K * swap1BitDiff K = 0 ↔ (2 : K) = 0) := by
  sorry

theorem octonion_N7_char3_chernoff_rate_bound :
    let ρOct7F3 : ℝ := Real.logb 2 ((142129 : ℝ) / 125) / (4 * Real.logb 2 7)
    (9 / 10 : ℝ) < ρOct7F3 ∧ ρOct7F3 < (181 / 200 : ℝ) ∧ ρOct7F3 < (11 / 12 : ℝ) := by
  sorry

theorem crossing_rate_complete_hierarchy :
    let ρFock : ℝ := 1 / Real.sqrt 2
    let ρF2   : ℝ := Real.logb 2 ((256 : ℝ) / 27) / 4
    let ρZ    : ℝ := Real.logb 2 12 / 4
    let ρOct7 : ℝ := Real.logb 2 ((142129 : ℝ) / 125) / (4 * Real.logb 2 7)
    (1 / 2 : ℝ) < ρFock ∧ ρFock < (18 / 25 : ℝ) ∧
    (4 / 5 : ℝ) < ρF2 ∧ ρF2 < (13 / 16 : ℝ) ∧
    (179 / 200 : ℝ) < ρZ ∧ ρZ < (9 / 10 : ℝ) ∧
    (9 / 10 : ℝ) < ρOct7 ∧ ρOct7 < (181 / 200 : ℝ) ∧
    (181 / 200 : ℝ) < (11 / 12 : ℝ) ∧
    Real.sqrt 2 < (142 / 100 : ℝ) ∧ (142 / 100 : ℝ) < (162 / 100 : ℝ) := by
  sorry

end CrossingWidthFreeFermion
