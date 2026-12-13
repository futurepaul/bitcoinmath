module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

set_option maxRecDepth 65536

set_option maxHeartbeats 1600000

set_option exponentiation.threshold 1024

namespace AlgebraicRigidityIPS.Rigidity

open scoped BigOperators Matrix Polynomial

open Finset

section Section1RigidityAndLemma2

/-- Number of entries where matrices `A` and `L` differ. -/
noncomputable def matHammingDist {ι κ F : Type*} [Fintype ι] [Fintype κ]
    (A L : Matrix ι κ F) : ℕ :=
  letI := Classical.decEq F
  (Finset.univ.filter (fun p : ι × κ => A p.1 p.2 ≠ L p.1 p.2)).card

/-- Existence of a rank-`≤ r` approximation within Hamming distance `≤ s` (always witnessed by `L = 0`, `s = |ι|*|κ|`). -/
theorem exists_lowRank_approx {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    (A : Matrix ι κ F) (r : ℕ) :
    ∃ s : ℕ, ∃ L : Matrix ι κ F, L.rank ≤ r ∧ matHammingDist A L ≤ s := by
  refine ⟨Fintype.card (ι × κ), 0, ?_, ?_⟩
  · rw [Matrix.rank_zero]; exact Nat.zero_le r
  · classical
    simpa [matHammingDist] using Finset.card_filter_le (Finset.univ : Finset (ι × κ))
      (fun p : ι × κ => A p.1 p.2 ≠ (0 : Matrix ι κ F) p.1 p.2)

/-- Exact Valiant matrix rigidity `R_A^F(r) := min { d_H(A, L) | rank_F(L) ≤ r }`. -/
noncomputable def matrixRigidity {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    (A : Matrix ι κ F) (r : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_lowRank_approx A r)

end Section1RigidityAndLemma2



section Section4F2WeilBreakthrough

open scoped Polynomial

/-- Binary quadratic-nonresidue matrix `M[x, y] = 1[χ₂(P_y(x)) = -1]` over `𝔽₂`. -/
noncomputable def polyLegendreMatrix (p : ℕ) [Fact p.Prime] {κ : Type*}
    (P : κ → Polynomial (ZMod p)) : Matrix (ZMod p) κ (ZMod 2) :=
  fun x y => if quadraticChar (ZMod p) ((P y).eval x) = -1 then 1 else 0

/-- The `p × p` binary Legendre–Hankel matrix `L_p[x, y] = 1[χ₂(x + y) = -1]` over `𝔽₂`. -/
noncomputable def legendreHankelF2 (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) (ZMod 2) :=
  polyLegendreMatrix p (fun y : ZMod p => Polynomial.X + Polynomial.C y)

/-- The `p × p` circulant binary polynomial-multiplication matrix `T_p[x, y] = 1[χ₂(x - y) = -1]` over `𝔽₂`. -/
noncomputable def circulantLegendreToeplitzF2 (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) (ZMod 2) :=
  fun x y => if quadraticChar (ZMod p) (x - y) = -1 then 1 else 0

end Section4F2WeilBreakthrough

section Section5ThreeTensors

open scoped Polynomial

/-- A 3-way tensor over `F`. -/
abbrev Tensor3 (α β γ F : Type*) := α → β → γ → F

/-- CP-rank `≤ r`: `T(x, y, z) = ∑_{i < r} u_i(x) v_i(y) w_i(z)`. -/
def HasCPRankLe3 {α β γ F : Type*} [Semiring F] (T : Tensor3 α β γ F) (r : ℕ) : Prop :=
  ∃ (u : Fin r → α → F) (v : Fin r → β → F) (w : Fin r → γ → F),
    ∀ x y z, T x y z = ∑ i : Fin r, u i x * v i y * w i z

/-- Hamming distance between two 3-way tensors. -/
noncomputable def tensor3HammingDist {α β γ F : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (T L : Tensor3 α β γ F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : α × β × γ => T p.1 p.2.1 p.2.2 ≠ L p.1 p.2.1 p.2.2)).card

theorem exists_lowCPRank3_approx {α β γ F : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Semiring F] (T : Tensor3 α β γ F) (r : ℕ) :
    ∃ s : ℕ, ∃ L : Tensor3 α β γ F, HasCPRankLe3 L r ∧ tensor3HammingDist T L ≤ s := by
  refine ⟨Fintype.card (α × β × γ), fun _ _ _ => 0, ?_, ?_⟩
  · exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => by simp⟩
  · classical
    simpa [tensor3HammingDist] using Finset.card_filter_le (Finset.univ : Finset (α × β × γ))
      (fun p : α × β × γ => T p.1 p.2.1 p.2.2 ≠ (0 : F))

/-- Exact 3-tensor CP-rank rigidity `R_T^F(r) := min { d_H(T, L) | CP-rank_F(L) ≤ r }`. -/
noncomputable def tensor3CPRigidity {α β γ F : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Semiring F] (T : Tensor3 α β γ F) (r : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_lowCPRank3_approx T r)

/-- Explicit `p × p × p` binary 3-tensor `T_quad^(3)[x, y, z] = 1[χ₂(x² + yx + z) = -1]`. -/
noncomputable def tensor3QuadF2 (p : ℕ) [Fact p.Prime] :
    Tensor3 (ZMod p) (ZMod p) (ZMod p) (ZMod 2) :=
  fun x y z => if quadraticChar (ZMod p) (x ^ 2 + y * x + z) = -1 then 1 else 0

/-- The set `I_2(𝔽_p)` of pairs `(y, z) ∈ 𝔽_p²` whose monic quadratic `X² + yX + z` has
non-square discriminant `χ₂(y² - 4z) = -1` (hence irreducible with zero roots in `𝔽_p`). -/
abbrev IrredQuad (p : ℕ) [Fact p.Prime] :=
  { q : ZMod p × ZMod p // quadraticChar (ZMod p) (q.1 ^ 2 - 4 * q.2) = -1 }

noncomputable instance instFintypeIrredQuad (p : ℕ) [Fact p.Prime] : Fintype (IrredQuad p) := by
  classical exact Subtype.fintype _

end Section5ThreeTensors

section Section6BarriersAndFalsifications

namespace SimplicialComplex

end SimplicialComplex

end Section6BarriersAndFalsifications

end AlgebraicRigidityIPS.Rigidity
