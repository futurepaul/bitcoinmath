module

public import MMBeyondHalfRM3

/-!
# Solution Module for `mm-beyond-half-rm3`

Exports complete, kernel-checked proofs of all 13 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`MMBeyondHalfRM3`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MMBeyondHalfRM3

open scoped BigOperators Matrix

/-! ### Headline Theorems -/

/-- Arbitrary-field bounded-slice-rank alternating trilinear form kernel bound: over every field `K`,
if every two-form slice `T a` of an alternating trilinear form `T` has rank at most `M`, then
`finrank K E - finrank K (LinearMap.ker T) ≤ (M + 1) * (M + M * (M - 1) / 2)`. -/
theorem alternating_trilinear_bounded_slice_rank_codim_le {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {M : ℕ}
    (T : E →ₗ[K] E →ₗ[K] E →ₗ[K] K)
    (halt12 : ∀ x y : E, T x x y = 0)
    (halt23 : ∀ x y : E, T x y y = 0)
    (hrk : ∀ a : E, Module.finrank K (LinearMap.range (T a)) ≤ M) :
    Module.finrank K E - Module.finrank K (LinearMap.ker T) ≤ (M + 1) * (M + M * (M - 1) / 2) :=
  Proofs.alternating_trilinear_bounded_slice_rank_codim_le T halt12 halt23 hrk

/-- Quarter-weight dichotomy for cubic Boolean functions (`RM(3, N)`): every function
`f : (Fin N → ZMod 2) → ZMod 2` of semantic algebraic degree `≤ 3` and Hamming weight
`4 * wtZ2 f ≤ 2 ^ N` either drops to algebraic degree `≤ 2` on a linear hyperplane `LinearMap.ker L`,
or has two-argument `polarForm f` of separable rank at most `3150`. -/
theorem rm3_quarter_weight_dichotomy {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ N) :
    (∃ L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1)) ∨
    (∃ (G H : Fin 3150 → (Fin N → ZMod 2) → ZMod 2),
      ∀ x y : Fin N → ZMod 2, polarForm f x y = ∑ k : Fin 3150, G k x * H k y) :=
  Proofs.rm3_quarter_weight_dichotomy hf hwt

/-- Unconditional tensor-rank extraction bound for arbitrary-depth degree-`3`
multiplicative-complexity circuits computing `f2MM n` over `𝔽₂`. -/
theorem track23_deg3_mc_f2mm_beyond_half {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track23_deg3_mc_f2mm_beyond_half C hcomp hdeg3

/-- Linear-scale extraction corollary for arbitrary-depth degree-`3` `f2MM n` circuits at any
rational ratio `num / den < 1` with `den * cubicSpanDim C.program ≤ num * n²`. -/
theorem track23_deg3_mc_f2mm_linear_scale {n num den : ℕ}
    (hnum : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program)
    (hbound : den * cubicSpanDim C.program ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt (cubicSpanDim C.program) ∧
    f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track23_deg3_mc_f2mm_linear_scale hnum C hcomp hdeg3 hbound

/-- Unconditional tensor-rank extraction bound for unbounded-degree `IsAffineSteppedAbove 3`
circuits computing `f2MM n` over `𝔽₂`. -/
theorem track23_affine_stepped_above3_beyond_half {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hstep : IsAffineSteppedAbove 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize :=
  Proofs.track23_affine_stepped_above3_beyond_half C hcomp hstep

/-- Unconditional factor-`2` tensor-rank upper bound for arbitrary-depth `IsAffineSteppedAbove 2`
circuits computing `f2MM n` over `𝔽₂`. -/
theorem track23_affine_stepped_above2_sharp {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hstep : IsAffineSteppedAbove 2 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 2 * C.mcSize :=
  Proofs.track23_affine_stepped_above2_sharp C hcomp hstep

/-- Unconditional tensor-rank extraction bound for unbounded-degree `IsRankBoundedAbove3 r`
circuits computing `f2MM n` over `𝔽₂`. -/
theorem track23_bounded_rank_deg4_beyond_track12 {n r : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr : IsRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + r * degQuotDim C.program 3)) ≤
      3150 * C.mcSize :=
  Proofs.track23_bounded_rank_deg4_beyond_track12 C hcomp hr

/-- Single-gate cubic affine-erasure wall on `𝔽₂^6`: `deg3WallFn` is a product of two quadratic
functions of algebraic degree `≤ 3`, drops to degree `≤ 2` on some subspace of codimension `≤ 2`,
and resists dropping to degree `≤ 2` on every affine subspace of codimension `≤ 1`. -/
theorem deg3_single_gate_resists_one_affine_cut :
    (IsDegLe 2 deg3WallLeft ∧ IsDegLe 2 deg3WallRight ∧ IsDegLe 3 deg3WallFn) ∧
    (∃ V₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2),
      6 - Module.finrank (ZMod 2) V₂ ≤ 2 ∧
      IsDegLe 2 (fun y : V₂ => deg3WallFn y.1)) ∧
    (∀ (V : Submodule (ZMod 2) (Fin 6 → ZMod 2)) (x₀ : Fin 6 → ZMod 2),
      6 - Module.finrank (ZMod 2) V ≤ 1 →
      ¬ IsDegLe 2 (fun y : V => deg3WallFn (y.1 + x₀))) :=
  Proofs.deg3_single_gate_resists_one_affine_cut

/-- Simultaneous cubic affine-erasure lower bound on `𝔽₂^{6t}`: for every `t : ℕ`, the `t` disjoint
copies `z ↦ deg3WallFn (blockProj6 t b z)` cannot all drop to degree `≤ 2` on any affine subspace
of codimension `< 2 * t`. -/
theorem deg3_disjoint_copies_resist_lt_2t_affine_cuts (t : ℕ)
    (V : Submodule (ZMod 2) (Fin (6 * t) → ZMod 2))
    (x₀ : Fin (6 * t) → ZMod 2)
    (hcodim : 6 * t - Module.finrank (ZMod 2) V < 2 * t) :
    ∃ b : Fin t, ¬ IsDegLe 2 (fun y : V => deg3WallFn (blockProj6 t b (y.1 + x₀))) :=
  Proofs.deg3_disjoint_copies_resist_lt_2t_affine_cuts t V x₀ hcodim

/-- General linear output projection on the codimension-`(n - 1)²` block subspace over every field
`K` and every `n ≥ 1`: extracts exact `MM_{⌊√n⌋}` via linear input embeddings and a general linear
output map. -/
theorem general_proj_beats_sandwich_wall_by_sqrt_n (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    let c := Nat.sqrt n
    let V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | ∀ i j : Fin n, i.1 < n - 1 → j.1 < n - 1 → p.1 i j = 0 }
        zero_mem' := fun _ _ _ _ => rfl
        add_mem' := fun hp hq i j hi hj => by
          show (_ : K) + _ = 0; rw [hp i j hi hj, hq i j hi hj, add_zero]
        smul_mem' := fun s _ hp i j hi hj => by
          show s * (_ : K) = 0; rw [hp i j hi hj, mul_zero] }
    (n * n + n * n) - Module.finrank K V = (n - 1) * (n - 1) ∧
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (π : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin c) (Fin c) K),
      (∀ X Y, (ΦA X, ΦB Y) ∈ V) ∧
      (∀ X Y, π (ΦA X * ΦB Y) = X * Y) :=
  Proofs.general_proj_beats_sandwich_wall_by_sqrt_n K hn

/-- Coupled cross-term `MM_m` extraction on the codimension-`(2 m)²` diagonal graph `{(A, A)}`
over every field `K`. -/
theorem coupled_diagonal_extract_half_n (K : Type*) [Field K] (m : ℕ) :
    let n := m + m
    let W : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | p.1 = p.2 }
        zero_mem' := rfl
        add_mem' := fun h1 h2 => congrArg₂ (· + ·) h1 h2
        smul_mem' := fun s _ h => congrArg (s • ·) h }
    (n * n + n * n) - Module.finrank K W = n * n ∧
    ∃ (A₁ A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K),
      (∀ X, (A₁ X, A₁ X) ∈ W) ∧ (∀ Y, (A₂ Y, A₂ Y) ∈ W) ∧
      (∀ X Y, P * (A₁ X * A₂ Y + A₂ Y * A₁ X) * Q = X * Y) :=
  Proofs.coupled_diagonal_extract_half_n K m

/-- Coupled cross-term `MM_m` extraction on the codimension-`(2 m)²` transpose graph `{(A, Aᵀ)}`
over every field `K`. -/
theorem coupled_transpose_extract_half_n (K : Type*) [Field K] (m : ℕ) :
    let n := m + m
    let W : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | p.2 = p.1ᵀ }
        zero_mem' := Matrix.transpose_zero.symm
        add_mem' := fun h1 h2 => by
          change _ + _ = (_ + _)ᵀ; rw [Matrix.transpose_add, ← h1, ← h2]
        smul_mem' := fun s _ h => by
          change s • _ = (s • _)ᵀ; rw [Matrix.transpose_smul, ← h] }
    (n * n + n * n) - Module.finrank K W = n * n ∧
    ∃ (A₁ A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K),
      (∀ X, (A₁ X, (A₁ X)ᵀ) ∈ W) ∧ (∀ Y, (A₂ Y, (A₂ Y)ᵀ) ∈ W) ∧
      (∀ X Y, P * (A₁ X * (A₂ Y)ᵀ + A₂ Y * (A₁ X)ᵀ) * Q = X * Y) :=
  Proofs.coupled_transpose_extract_half_n K m

/-- Characterization of coupled cross-term annihilation for linear graphs `{(A, Φ A)}` over every
field `K` for `n ≥ 2`: `A * Φ B + B * Φ A = 0` identically if and only if `Φ = 0`. -/
theorem coupled_graph_annihilation_iff_zero {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (Φ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) :
    (∀ A B : Matrix (Fin n) (Fin n) K, A * Φ B + B * Φ A = 0) ↔ Φ = 0 :=
  Proofs.coupled_graph_annihilation_iff_zero hn Φ

end MMBeyondHalfRM3
