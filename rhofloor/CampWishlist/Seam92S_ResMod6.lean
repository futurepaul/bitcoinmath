module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-!
# Seam 92S Core Formalization (`CampWishlist.Seam92S_ResMod6`)

**ZERO `sorry`s, ZERO custom `axiom`s, ZERO `native_decide`.**

Formally certifies the four reusable Camp 3/4 foundational mathematical engines underlying
**Seam 92S** (`sketches/blueprints/seam_92s_rung1_resmod6_boolean_cnf_and_interp/SEAM_REPORT.md`),
which broke out of Camp 2 into Camp 3 with an unconditional `2^{Ω((N / log²(2N))^{1/10})}`
unrestricted-depth, arbitrary-switch, zero-foreign-rank-cap DAG Rung-1 `Res(MOD_6)` lower bound
on explicit Boolean CNFs (and `2^{Ω(N^{1/10})}` on 6-valued CSPs):

1. **Product-Lattice `ℒ₂ × ℒ₃` Dimension & Modularity (`92S` §1):**
   Joint dimension `d(X) = finrank X.1 + finrank X.2`, relative dimension `d(P | U) = d(P) - d(P ⊓ U)`,
   componentwise modular identity `d(P ⊔ Q) + d(P ⊓ Q) = d(P) + d(Q)`, relative-dimension chain
   additivity `d((P ⊔ W) ⊓ W₁ | W) + d(P ⊔ W₁ | W₁) = d(P | W) ≤ d(P | U)`, and 3-step piece
   telescoping along `U ≤ W ≤ W₁`.
2. **Supermodular Block Closure Engine (`92S` §2):**
   Coordinate subspaces `V_A` on `m` blocks of `b` coordinates, supermodularity of
   `F_X(A) = T * d(X ⊓ V_A) - |A|` over `ℤ`, closure of maximizers under union and existence/uniqueness
   of the largest maximizer `A_max(X)`, closure `bar X = X ⊔ V_{A_max(X)}` satisfying `X ≤ bar X`,
   `|A_max(X)| ≤ T * d(X)`, sharp `(2b - 1/T)` and `2bT * d(X)` dimension bounds, monotonicity and
   idempotence (`X ≤ bar Y → A_max(X) ⊆ A_max(Y) → bar X ≤ bar Y`), direct-sum residual
   decomposition `bar X = V_A ⊕ Z`, and strict residual inequality `T * d(Z ⊓ V_J) < |J|` for every
   nonempty `J ⊆ [m] \ A_max(X)`.
3. **Closure-Game Walk Potential, Inequalities & Full Walk Induction (`92S` §1):**
   Exact potential `φ(g) = max(λ^g - u^2, 0)` with `u = 2^{1/(4h)}`, `λ = u^{1/δ}`,
   `η_j = (u^{4j} - 1) / (6 h R)`, proving `u^5 - u^2 ≤ u^4 - 1`, weight inflation
   `|p'| ≤ (u^2 + η_{j-1} R) |p| ≤ u^3 |p|`, pointwise splitting
   `p_B φ(g) ≤ (u^5 - u^2) p_B + u^3 p_B φ(g₁) + u p'_B φ(g₂)`, exact recurrence, terminal
   contradiction `¬ (2^w - u^2 ≤ η_h 2^w r)`, the full abstract Walk Induction Theorem on
   `j ∈ {0, ..., h}` yielding `L < r (2 h (K + 1) + b₀)`, and the explicit exponent bound
   `h^6 w^4 > 2^{-11} L μ / β` for `b₀ ≤ 6`.
4. **Basis-Averaging Positive Boolean Extension Core (`92S` §3):**
   3-bit majority fibers `F₀, F₁` affinely spanning both `𝔽₂³` and `𝔽₃³`, exact local joint-character
   modulus bound `‖(1/4) ∑_{x ∈ F} (-1)^{u·x} ω^{v·x}‖² ≤ 15/16 < (31/32)²` and product-fiber bound
   `(31/32)^{s(v)}`, greedy matroid basis-averaging price inequality `∑_{j ∈ B} c_j ≤ (1/T) ∑_j c_j`
   (plus finite-dimensional Hahn–Banach basis-law existence and residual-subspace bridge), exact
   exponential-moment product identity, `D₀ < 3/2` when `12 m a^T ≤ 1/8`, and the conditioned
   extension bound `D₀ / (2 - D₀) * ((1 + a)/2)^k ≤ 3 * ((1 + a)/2)^k ≤ 4 * 2^{-k / 768}`
   certifying `μ = 1 / 768`.
-/

@[expose] public section

namespace CampWishlist.Seam92S

open scoped BigOperators

/-! ## Section 1: Product-Lattice `ℒ₂ × ℒ₃` Dimension & Modularity (`92S` §1) -/

section ProductLattice

/-- General product lattice of subspaces `Subspace K₂ V₂ × Subspace K₃ V₃`. -/
abbrev ProdLattice (K₂ V₂ K₃ V₃ : Type*)
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂]
    [Field K₃] [AddCommGroup V₃] [Module K₃ V₃] : Type _ :=
  Subspace K₂ V₂ × Subspace K₃ V₃

/-- Concrete `Res(MOD_6)` product lattice `ℒ₂ × ℒ₃` on `N` scalar coordinates (`92S` §1). -/
abbrev Mod6Lattice (N : ℕ) : Type :=
  ProdLattice (ZMod 2) (Fin N → ZMod 2) (ZMod 3) (Fin N → ZMod 3)

/-- Joint dimension `d(X) = dim X₁ + dim X₂` on the product lattice `ℒ₂ × ℒ₃`. -/
noncomputable def jointDim {K₂ V₂ K₃ V₃ : Type*}
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂]
    [Field K₃] [AddCommGroup V₃] [Module K₃ V₃]
    (X : ProdLattice K₂ V₂ K₃ V₃) : ℕ :=
  Module.finrank K₂ X.1 + Module.finrank K₃ X.2

/-- Relative dimension `d(P | U) = d(P) - d(P ⊓ U)` on the product lattice `ℒ₂ × ℒ₃`. -/
noncomputable def relDim {K₂ V₂ K₃ V₃ : Type*}
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂]
    [Field K₃] [AddCommGroup V₃] [Module K₃ V₃]
    (P U : ProdLattice K₂ V₂ K₃ V₃) : ℕ :=
  jointDim P - jointDim (P ⊓ U)

variable {K₂ V₂ K₃ V₃ : Type*}
  [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
  [Field K₃] [AddCommGroup V₃] [Module K₃ V₃] [Module.Finite K₃ V₃]

omit [Module.Finite K₂ V₂] [Module.Finite K₃ V₃] in
/-- Joint dimension of the bottom subspace `(⊥, ⊥)` is `0`. -/
@[simp]
theorem jointDim_bot : jointDim (⊥ : ProdLattice K₂ V₂ K₃ V₃) = 0 := by
  simp [jointDim]

/-- Joint dimension is monotone on `ℒ₂ × ℒ₃`. -/
theorem jointDim_mono {P Q : ProdLattice K₂ V₂ K₃ V₃} (h : P ≤ Q) :
    jointDim P ≤ jointDim Q :=
  Nat.add_le_add (Submodule.finrank_mono h.1) (Submodule.finrank_mono h.2)

/-- In finite dimensions, `P ≤ Q` with equal joint dimensions forces `P = Q`. -/
theorem eq_of_le_of_jointDim_eq {P Q : ProdLattice K₂ V₂ K₃ V₃}
    (hle : P ≤ Q) (heq : jointDim P = jointDim Q) : P = Q := by
  have h1 : Module.finrank K₂ P.1 ≤ Module.finrank K₂ Q.1 := Submodule.finrank_mono hle.1
  have h2 : Module.finrank K₃ P.2 ≤ Module.finrank K₃ Q.2 := Submodule.finrank_mono hle.2
  have heq1 : Module.finrank K₂ P.1 = Module.finrank K₂ Q.1 := by unfold jointDim at heq; omega
  have heq2 : Module.finrank K₃ P.2 = Module.finrank K₃ Q.2 := by unfold jointDim at heq; omega
  exact Prod.ext (Submodule.eq_of_le_of_finrank_eq hle.1 heq1)
    (Submodule.eq_of_le_of_finrank_eq hle.2 heq2)

/-- Strict containment strictly increases joint dimension. -/
theorem jointDim_lt_of_lt {P Q : ProdLattice K₂ V₂ K₃ V₃} (hlt : P < Q) :
    jointDim P < jointDim Q := by
  have hle : jointDim P ≤ jointDim Q := jointDim_mono hlt.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact hlt.ne (eq_of_le_of_jointDim_eq hlt.le heq)

/-- **Componentwise Modular Identity (`92S` §1):**
`d(P ⊔ Q) + d(P ⊓ Q) = d(P) + d(Q)`. -/
theorem jointDim_sup_add_inf (P Q : ProdLattice K₂ V₂ K₃ V₃) :
    jointDim (P ⊔ Q) + jointDim (P ⊓ Q) = jointDim P + jointDim Q := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P.1 Q.1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq P.2 Q.2
  change (Module.finrank K₂ ↥(P.1 ⊔ Q.1) + Module.finrank K₃ ↥(P.2 ⊔ Q.2)) +
      (Module.finrank K₂ ↥(P.1 ⊓ Q.1) + Module.finrank K₃ ↥(P.2 ⊓ Q.2)) =
    (Module.finrank K₂ P.1 + Module.finrank K₃ P.2) +
      (Module.finrank K₂ Q.1 + Module.finrank K₃ Q.2)
  omega

/-- Subadditivity of joint dimension under join: `d(P ⊔ Q) ≤ d(P) + d(Q)`. -/
theorem jointDim_sup_le (P Q : ProdLattice K₂ V₂ K₃ V₃) :
    jointDim (P ⊔ Q) ≤ jointDim P + jointDim Q := by
  have h := jointDim_sup_add_inf P Q
  omega

/-- Joint dimension of a meet is at most the left factor's dimension. -/
theorem jointDim_inf_le_left (P Q : ProdLattice K₂ V₂ K₃ V₃) :
    jointDim (P ⊓ Q) ≤ jointDim P :=
  jointDim_mono inf_le_left

/-- Joint dimension of a meet is at most the right factor's dimension. -/
theorem jointDim_inf_le_right (P Q : ProdLattice K₂ V₂ K₃ V₃) :
    jointDim (P ⊓ Q) ≤ jointDim Q :=
  jointDim_mono inf_le_right

/-- Joint dimension is additive on disjoint product subspaces. -/
theorem jointDim_sup_of_disjoint {P Q : ProdLattice K₂ V₂ K₃ V₃} (h : Disjoint P Q) :
    jointDim (P ⊔ Q) = jointDim P + jointDim Q := by
  have hinf : P ⊓ Q = ⊥ := disjoint_iff.mp h
  have hmod := jointDim_sup_add_inf P Q
  rw [hinf, jointDim_bot, add_zero] at hmod
  exact hmod

/-- On `Mod6Lattice N`, the full space `⊤` has joint dimension `2 * N`. -/
theorem jointDim_mod6_top (N : ℕ) : jointDim (⊤ : Mod6Lattice N) = 2 * N := by
  unfold jointDim
  change Module.finrank (ZMod 2) (⊤ : Subspace (ZMod 2) (Fin N → ZMod 2)) +
      Module.finrank (ZMod 3) (⊤ : Subspace (ZMod 3) (Fin N → ZMod 3)) = 2 * N
  rw [finrank_top, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
  omega

/-- Modularity equivalence for relative dimension: `d(P | U) = d(P ⊔ U) - d(U)`. -/
theorem relDim_eq_sup_sub (P U : ProdLattice K₂ V₂ K₃ V₃) :
    relDim P U = jointDim (P ⊔ U) - jointDim U := by
  unfold relDim
  have hmod := jointDim_sup_add_inf P U
  have hle1 : jointDim (P ⊓ U) ≤ jointDim P := jointDim_inf_le_left P U
  have hle2 : jointDim U ≤ jointDim (P ⊔ U) := jointDim_mono le_sup_right
  omega

omit [Module.Finite K₂ V₂] [Module.Finite K₃ V₃] in
/-- Relative dimension over `⊥` is joint dimension. -/
@[simp]
theorem relDim_bot_right (P : ProdLattice K₂ V₂ K₃ V₃) : relDim P ⊥ = jointDim P := by
  simp [relDim]

omit [Module.Finite K₂ V₂] [Module.Finite K₃ V₃] in
/-- Relative dimension of `P` over itself is `0`. -/
@[simp]
theorem relDim_self (P : ProdLattice K₂ V₂ K₃ V₃) : relDim P P = 0 := by
  simp [relDim]

/-- `d(P | U) = 0 ↔ P ≤ U`. -/
theorem relDim_eq_zero_iff {P U : ProdLattice K₂ V₂ K₃ V₃} :
    relDim P U = 0 ↔ P ≤ U := by
  constructor
  · intro h0
    unfold relDim at h0
    have hle : jointDim (P ⊓ U) ≤ jointDim P := jointDim_inf_le_left P U
    have heq : jointDim (P ⊓ U) = jointDim P := by omega
    have hinf : P ⊓ U = P := eq_of_le_of_jointDim_eq inf_le_left heq
    exact inf_eq_left.mp hinf
  · intro hle
    unfold relDim
    rw [inf_eq_left.mpr hle, Nat.sub_self]

/-- Absorbing `U` on the left does not change relative dimension over `U`:
`d(P ⊔ U | U) = d(P | U)`. -/
theorem relDim_sup_right (P U : ProdLattice K₂ V₂ K₃ V₃) :
    relDim (P ⊔ U) U = relDim P U := by
  rw [relDim_eq_sup_sub, relDim_eq_sup_sub, sup_assoc, sup_idem]

/-- When `U ≤ P`, `d(P | U) = d(P) - d(U)`. -/
theorem relDim_of_le {P U : ProdLattice K₂ V₂ K₃ V₃} (h : U ≤ P) :
    relDim P U = jointDim P - jointDim U := by
  rw [relDim_eq_sup_sub, sup_eq_left.mpr h]

omit [Module.Finite K₂ V₂] [Module.Finite K₃ V₃] in
/-- Relative dimension is at most total joint dimension: `d(P | U) ≤ d(P)`. -/
theorem relDim_le_jointDim (P U : ProdLattice K₂ V₂ K₃ V₃) :
    relDim P U ≤ jointDim P :=
  Nat.sub_le _ _

/-- Relative dimension is monotone in the left argument: `P ≤ Q → d(P | U) ≤ d(Q | U)`. -/
theorem relDim_mono_left {P Q : ProdLattice K₂ V₂ K₃ V₃} (U : ProdLattice K₂ V₂ K₃ V₃)
    (h : P ≤ Q) : relDim P U ≤ relDim Q U := by
  rw [relDim_eq_sup_sub, relDim_eq_sup_sub]
  exact Nat.sub_le_sub_right (jointDim_mono (sup_le_sup_right h U)) _

/-- Relative dimension is antitone in the conditioning argument:
`U ≤ W → d(P | W) ≤ d(P | U)`. -/
theorem relDim_antitone_right (P : ProdLattice K₂ V₂ K₃ V₃) {U W : ProdLattice K₂ V₂ K₃ V₃}
    (h : U ≤ W) : relDim P W ≤ relDim P U := by
  unfold relDim
  exact Nat.sub_le_sub_left (jointDim_mono (inf_le_inf_left P h)) _

/-- Subadditivity of relative dimension under join: `d(P ⊔ Q | U) ≤ d(P | U) + d(Q | U)`. -/
theorem relDim_sup_le (P Q U : ProdLattice K₂ V₂ K₃ V₃) :
    relDim (P ⊔ Q) U ≤ relDim P U + relDim Q U := by
  rw [relDim_eq_sup_sub, relDim_eq_sup_sub, relDim_eq_sup_sub]
  have hmod := jointDim_sup_add_inf (P ⊔ U) (Q ⊔ U)
  have hsup : (P ⊔ U) ⊔ (Q ⊔ U) = P ⊔ Q ⊔ U := by
    ext <;> simp [sup_assoc, sup_left_comm]
  have hU_inf : U ≤ (P ⊔ U) ⊓ (Q ⊔ U) := le_inf le_sup_right le_sup_right
  have hU_dim : jointDim U ≤ jointDim ((P ⊔ U) ⊓ (Q ⊔ U)) := jointDim_mono hU_inf
  have hP_dim : jointDim U ≤ jointDim (P ⊔ U) := jointDim_mono le_sup_right
  have hQ_dim : jointDim U ≤ jointDim (Q ⊔ U) := jointDim_mono le_sup_right
  rw [hsup] at hmod
  omega

omit [Module.Finite K₂ V₂] [Module.Finite K₃ V₃] in
/-- Componentwise lattice modularity on `ProdLattice`:
if `U ≤ W`, then `(X ⊔ U) ⊓ W = (X ⊓ W) ⊔ U`. -/
theorem prod_sup_inf_assoc_of_le {X U W : ProdLattice K₂ V₂ K₃ V₃} (h : U ≤ W) :
    (X ⊔ U) ⊓ W = (X ⊓ W) ⊔ U := by
  rw [sup_comm X U, sup_comm (X ⊓ W) U]
  exact Prod.ext (sup_inf_assoc_of_le X.1 h.1) (sup_inf_assoc_of_le X.2 h.2)

/-- **Relative-Dimension Chain Additivity (`92S` §1):**
For any chain `U ≤ W ≤ W₁` and any `P`,
`d((P ⊔ W) ⊓ W₁ | W) + d(P ⊔ W₁ | W₁) = d(P | W) ≤ d(P | U)`. -/
theorem relDim_chain_add {U W W₁ : ProdLattice K₂ V₂ K₃ V₃}
    (hUW : U ≤ W) (hWW₁ : W ≤ W₁) (P : ProdLattice K₂ V₂ K₃ V₃) :
    relDim ((P ⊔ W) ⊓ W₁) W + relDim (P ⊔ W₁) W₁ = relDim P W ∧
      relDim P W ≤ relDim P U := by
  refine ⟨?_, relDim_antitone_right P hUW⟩
  have hW_le : W ≤ (P ⊔ W) ⊓ W₁ := le_inf le_sup_right hWW₁
  have hD1 : relDim ((P ⊔ W) ⊓ W₁) W = jointDim ((P ⊔ W) ⊓ W₁) - jointDim W :=
    relDim_of_le hW_le
  have hD2 : relDim (P ⊔ W₁) W₁ = jointDim (P ⊔ W₁) - jointDim W₁ :=
    relDim_of_le le_sup_right
  have hPW : relDim P W = jointDim (P ⊔ W) - jointDim W := relDim_eq_sup_sub P W
  have hmod := jointDim_sup_add_inf (P ⊔ W) W₁
  have hsup : (P ⊔ W) ⊔ W₁ = P ⊔ W₁ := by
    rw [sup_assoc, sup_eq_right.mpr hWW₁]
  rw [hsup] at hmod
  have h1 : jointDim W ≤ jointDim ((P ⊔ W) ⊓ W₁) := jointDim_mono hW_le
  have h2 : jointDim W₁ ≤ jointDim (P ⊔ W₁) := jointDim_mono le_sup_right
  have h3 : jointDim W ≤ jointDim (P ⊔ W) := jointDim_mono le_sup_right
  rw [hD1, hD2, hPW]
  omega

/-- Two-step telescoping of relative dimension along `U ≤ W`:
`d(Q | U) = d(Q ⊓ W | U) + d(Q | W)`. -/
theorem relDim_two_step_split {U W : ProdLattice K₂ V₂ K₃ V₃} (hUW : U ≤ W)
    (Q : ProdLattice K₂ V₂ K₃ V₃) :
    relDim Q U = relDim (Q ⊓ W) U + relDim Q W := by
  unfold relDim
  have hinf : Q ⊓ W ⊓ U = Q ⊓ U := by
    rw [inf_assoc, inf_eq_right.mpr hUW]
  rw [hinf]
  have h1 : jointDim (Q ⊓ U) ≤ jointDim (Q ⊓ W) := jointDim_mono (inf_le_inf_left Q hUW)
  have h2 : jointDim (Q ⊓ W) ≤ jointDim Q := jointDim_inf_le_left Q W
  omega

/-- **Three-Step Piece Telescoping (`92S` §1):**
For any chain `U ≤ W ≤ W₁` and any subspace `Q`,
`d(Q | U) = d(Q ⊓ W | U) + d(Q ⊓ W₁ | W) + d(Q | W₁)`. -/
theorem relDim_three_step_split {U W W₁ : ProdLattice K₂ V₂ K₃ V₃}
    (hUW : U ≤ W) (hWW₁ : W ≤ W₁) (Q : ProdLattice K₂ V₂ K₃ V₃) :
    relDim Q U = relDim (Q ⊓ W) U + relDim (Q ⊓ W₁) W + relDim Q W₁ := by
  rw [relDim_two_step_split hUW Q, relDim_two_step_split hWW₁ Q, add_assoc]

end ProductLattice

/-! ## Section 2: Supermodular Block Closure Engine (`92S` §2) -/

section SupermodularBlockClosure

/-- Coordinate subspace supported on block set `A ⊆ Fin m` (each block has `b` coordinates). -/
def blockCoordSubspace (K : Type*) [Field K] (m b : ℕ) (A : Finset (Fin m)) :
    Subspace K (Fin m × Fin b → K) where
  carrier := { f | ∀ p : Fin m × Fin b, p.1 ∉ A → f p = 0 }
  add_mem' := by
    intro f g hf hg p hp
    simp [hf p hp, hg p hp]
  zero_mem' := by
    intro p _
    rfl
  smul_mem' := by
    intro c f hf p hp
    simp [hf p hp]

/-- Product coordinate subspace `V_A = (V_{A,2}, V_{A,3})` on block set `A ⊆ Fin m`. -/
def blockProdSpace (K₂ K₃ : Type*) [Field K₂] [Field K₃] (m b : ℕ) (A : Finset (Fin m)) :
    ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃) :=
  (blockCoordSubspace K₂ m b A, blockCoordSubspace K₃ m b A)

@[simp]
theorem mem_blockCoordSubspace {K : Type*} [Field K] {m b : ℕ} {A : Finset (Fin m)}
    {f : Fin m × Fin b → K} :
    f ∈ blockCoordSubspace K m b A ↔ ∀ p : Fin m × Fin b, p.1 ∉ A → f p = 0 :=
  Iff.rfl

@[simp]
theorem blockCoordSubspace_empty (K : Type*) [Field K] (m b : ℕ) :
    blockCoordSubspace K m b ∅ = ⊥ := by
  ext f
  simp only [mem_blockCoordSubspace, Finset.notMem_empty, not_false_eq_true, forall_true_left,
    Submodule.mem_bot]
  exact ⟨fun h => funext h, fun h p => by simp [h]⟩

@[simp]
theorem blockCoordSubspace_univ (K : Type*) [Field K] (m b : ℕ) :
    blockCoordSubspace K m b Finset.univ = ⊤ := by
  ext f
  simp

theorem blockCoordSubspace_mono {K : Type*} [Field K] {m b : ℕ} {A B : Finset (Fin m)}
    (h : A ⊆ B) : blockCoordSubspace K m b A ≤ blockCoordSubspace K m b B := by
  intro f hf p hp
  exact hf p (fun hpA => hp (h hpA))

theorem blockCoordSubspace_union (K : Type*) [Field K] (m b : ℕ) (A B : Finset (Fin m)) :
    blockCoordSubspace K m b (A ∪ B) =
      blockCoordSubspace K m b A ⊔ blockCoordSubspace K m b B := by
  apply le_antisymm
  · intro f hf
    let fA : Fin m × Fin b → K := fun p => if p.1 ∈ A then f p else 0
    let fB : Fin m × Fin b → K := fun p => if p.1 ∈ A then 0 else f p
    have hfA : fA ∈ blockCoordSubspace K m b A := by
      intro p hp
      simp [fA, hp]
    have hfB : fB ∈ blockCoordSubspace K m b B := by
      intro p hp
      by_cases hpA : p.1 ∈ A
      · simp [fB, hpA]
      · have hpAB : p.1 ∉ A ∪ B := by simp [hpA, hp]
        simp [fB, hpA, hf p hpAB]
    have hsum : fA + fB = f := by
      ext p
      by_cases hpA : p.1 ∈ A <;> simp [fA, fB, hpA]
    rw [← hsum]
    exact Submodule.add_mem_sup hfA hfB
  · exact sup_le (blockCoordSubspace_mono Finset.subset_union_left)
      (blockCoordSubspace_mono Finset.subset_union_right)

theorem blockCoordSubspace_inter (K : Type*) [Field K] (m b : ℕ) (A B : Finset (Fin m)) :
    blockCoordSubspace K m b (A ∩ B) =
      blockCoordSubspace K m b A ⊓ blockCoordSubspace K m b B := by
  ext f
  simp only [mem_blockCoordSubspace, Finset.mem_inter, not_and_or, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨hA, hB⟩ p (hp | hp)
    · exact hA p hp
    · exact hB p hp

/-- Linear equivalence identifying `blockCoordSubspace K m b A` with functions on `A × Fin b`. -/
def blockCoordSubspaceEquiv (K : Type*) [Field K] (m b : ℕ) (A : Finset (Fin m)) :
    blockCoordSubspace K m b A ≃ₗ[K] ({ i : Fin m // i ∈ A } × Fin b → K) where
  toFun f q := f.1 (q.1.1, q.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨fun p => if hp : p.1 ∈ A then g (⟨p.1, hp⟩, p.2) else 0, by
      intro p hp
      simp [hp]⟩
  left_inv f := by
    ext p
    by_cases hp : p.1 ∈ A
    · simp [hp]
    · simp [hp, f.2 p hp]
  right_inv g := by
    ext q
    simp [q.1.2]

/-- Dimension of a single-field block coordinate subspace: `finrank V_A = b * |A|`. -/
theorem finrank_blockCoordSubspace (K : Type*) [Field K] (m b : ℕ) (A : Finset (Fin m)) :
    Module.finrank K (blockCoordSubspace K m b A) = b * A.card := by
  rw [(blockCoordSubspaceEquiv K m b A).finrank_eq, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fin, Nat.mul_comm]

@[simp]
theorem blockProdSpace_empty (K₂ K₃ : Type*) [Field K₂] [Field K₃] (m b : ℕ) :
    blockProdSpace K₂ K₃ m b ∅ = ⊥ :=
  Prod.ext (blockCoordSubspace_empty K₂ m b) (blockCoordSubspace_empty K₃ m b)

@[simp]
theorem blockProdSpace_univ (K₂ K₃ : Type*) [Field K₂] [Field K₃] (m b : ℕ) :
    blockProdSpace K₂ K₃ m b Finset.univ = ⊤ :=
  Prod.ext (blockCoordSubspace_univ K₂ m b) (blockCoordSubspace_univ K₃ m b)

theorem blockProdSpace_mono {K₂ K₃ : Type*} [Field K₂] [Field K₃] {m b : ℕ}
    {A B : Finset (Fin m)} (h : A ⊆ B) :
    blockProdSpace K₂ K₃ m b A ≤ blockProdSpace K₂ K₃ m b B :=
  ⟨blockCoordSubspace_mono h, blockCoordSubspace_mono h⟩

theorem blockProdSpace_union (K₂ K₃ : Type*) [Field K₂] [Field K₃] (m b : ℕ)
    (A B : Finset (Fin m)) :
    blockProdSpace K₂ K₃ m b (A ∪ B) =
      blockProdSpace K₂ K₃ m b A ⊔ blockProdSpace K₂ K₃ m b B :=
  Prod.ext (blockCoordSubspace_union K₂ m b A B) (blockCoordSubspace_union K₃ m b A B)

theorem blockProdSpace_inter (K₂ K₃ : Type*) [Field K₂] [Field K₃] (m b : ℕ)
    (A B : Finset (Fin m)) :
    blockProdSpace K₂ K₃ m b (A ∩ B) =
      blockProdSpace K₂ K₃ m b A ⊓ blockProdSpace K₂ K₃ m b B :=
  Prod.ext (blockCoordSubspace_inter K₂ m b A B) (blockCoordSubspace_inter K₃ m b A B)

theorem disjoint_blockProdSpace_of_disjoint {K₂ K₃ : Type*} [Field K₂] [Field K₃] {m b : ℕ}
    {A B : Finset (Fin m)} (h : Disjoint A B) :
    Disjoint (blockProdSpace K₂ K₃ m b A) (blockProdSpace K₂ K₃ m b B) := by
  rw [disjoint_iff, ← blockProdSpace_inter, Finset.disjoint_iff_inter_eq_empty.mp h,
    blockProdSpace_empty]

/-- Joint dimension of the product block coordinate subspace: `d(V_A) = 2 * b * |A|`. -/
theorem jointDim_blockProdSpace (K₂ K₃ : Type*) [Field K₂] [Field K₃] (m b : ℕ)
    (A : Finset (Fin m)) :
    jointDim (blockProdSpace K₂ K₃ m b A) = 2 * b * A.card := by
  unfold jointDim blockProdSpace
  rw [finrank_blockCoordSubspace, finrank_blockCoordSubspace]
  ring

section ClosureOperator

open scoped Classical

variable {K₂ K₃ : Type*} [Field K₂] [Field K₃] {m b : ℕ}

/-- Supermodular block-closure objective `F_X(A) = T * d(X ⊓ V_A) - |A|` over `ℤ` (`92S` §2). -/
noncomputable def blockObjective (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃))
    (A : Finset (Fin m)) : ℤ :=
  (T : ℤ) * (jointDim (X ⊓ blockProdSpace K₂ K₃ m b A) : ℤ) - (A.card : ℤ)

/-- `F_X(∅) = 0`. -/
@[simp]
theorem blockObjective_empty (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    blockObjective T X ∅ = 0 := by
  simp [blockObjective]

/-- Intersection dimension `A ↦ d(X ⊓ V_A)` is supermodular on `Finset (Fin m)`. -/
theorem jointDim_inf_blockProdSpace_supermodular
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃))
    (A B : Finset (Fin m)) :
    jointDim (X ⊓ blockProdSpace K₂ K₃ m b A) +
      jointDim (X ⊓ blockProdSpace K₂ K₃ m b B) ≤
    jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∪ B)) +
      jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∩ B)) := by
  have hmod := jointDim_sup_add_inf
    (X ⊓ blockProdSpace K₂ K₃ m b A) (X ⊓ blockProdSpace K₂ K₃ m b B)
  have hsup_le :
      (X ⊓ blockProdSpace K₂ K₃ m b A) ⊔ (X ⊓ blockProdSpace K₂ K₃ m b B) ≤
        X ⊓ blockProdSpace K₂ K₃ m b (A ∪ B) := by
    rw [blockProdSpace_union]
    exact sup_le (inf_le_inf_left X le_sup_left) (inf_le_inf_left X le_sup_right)
  have hinf_eq :
      (X ⊓ blockProdSpace K₂ K₃ m b A) ⊓ (X ⊓ blockProdSpace K₂ K₃ m b B) =
        X ⊓ blockProdSpace K₂ K₃ m b (A ∩ B) := by
    rw [blockProdSpace_inter]
    exact le_antisymm
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_inf inf_le_right inf_le_right))
      (le_inf (inf_le_inf_left X inf_le_left) (inf_le_inf_left X inf_le_right))
  rw [← hmod, hinf_eq]
  exact Nat.add_le_add_right (jointDim_mono hsup_le) _

/-- **Supermodularity of `F_X` (`92S` §2):**
`F_X(A) + F_X(B) ≤ F_X(A ∪ B) + F_X(A ∩ B)` for all `A, B ⊆ Fin m`. -/
theorem blockObjective_supermodular (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃))
    (A B : Finset (Fin m)) :
    blockObjective T X A + blockObjective T X B ≤
      blockObjective T X (A ∪ B) + blockObjective T X (A ∩ B) := by
  unfold blockObjective
  have hsup : ((jointDim (X ⊓ blockProdSpace K₂ K₃ m b A) : ℤ) +
      (jointDim (X ⊓ blockProdSpace K₂ K₃ m b B) : ℤ)) ≤
      (jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∪ B)) : ℤ) +
      (jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∩ B)) : ℤ) := by
    exact_mod_cast jointDim_inf_blockProdSpace_supermodular X A B
  have hcard : ((A ∪ B).card : ℤ) + ((A ∩ B).card : ℤ) = (A.card : ℤ) + (B.card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have hT : (0 : ℤ) ≤ (T : ℤ) := Int.natCast_nonneg T
  nlinarith

/-- Predicate: `A` maximizes `F_X` over all block subsets of `Fin m`. -/
def IsBlockMaximizer (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃))
    (A : Finset (Fin m)) : Prop :=
  ∀ B : Finset (Fin m), blockObjective T X B ≤ blockObjective T X A

/-- **Union (and intersection) of two maximizers is a maximizer (`92S` §2).** -/
theorem isBlockMaximizer_union {T : ℕ}
    {X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)}
    {A B : Finset (Fin m)}
    (hA : IsBlockMaximizer T X A) (hB : IsBlockMaximizer T X B) :
    IsBlockMaximizer T X (A ∪ B) ∧ IsBlockMaximizer T X (A ∩ B) := by
  have hsup := blockObjective_supermodular T X A B
  have hAB : blockObjective T X A = blockObjective T X B := le_antisymm (hB A) (hA B)
  have hU : blockObjective T X (A ∪ B) ≤ blockObjective T X A := hA (A ∪ B)
  have hI : blockObjective T X (A ∩ B) ≤ blockObjective T X A := hA (A ∩ B)
  have hUeq : blockObjective T X (A ∪ B) = blockObjective T X A := by linarith
  have hIeq : blockObjective T X (A ∩ B) = blockObjective T X A := by linarith
  exact ⟨fun C => (hA C).trans_eq hUeq.symm, fun C => (hA C).trans_eq hIeq.symm⟩

/-- Finite nonempty family of all maximizers of `blockObjective T X`. -/
noncomputable def maximizerFamily (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun A => ∀ B : Finset (Fin m), blockObjective T X B ≤ blockObjective T X A)

private lemma maximizerFamily_nonempty (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    (maximizerFamily T X).Nonempty := by
  obtain ⟨A, _, hmax⟩ := Finset.exists_max_image Finset.univ (blockObjective T X)
    ⟨∅, Finset.mem_univ ∅⟩
  exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, fun B => hmax B (Finset.mem_univ B)⟩⟩

/-- **Unique largest maximizer `A_max(X)` of `F_X` on `Finset (Fin m)` (`92S` §2).** -/
noncomputable def maxBlockSet (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) : Finset (Fin m) :=
  (maximizerFamily T X).biUnion id

private lemma biUnion_isBlockMaximizer {T : ℕ}
    {X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)}
    (S : Finset (Finset (Fin m))) (hSne : S.Nonempty)
    (hS : ∀ A ∈ S, IsBlockMaximizer T X A) :
    IsBlockMaximizer T X (S.biUnion id) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hSne Finset.not_nonempty_empty
  | insert A s hAs ih =>
    rw [Finset.biUnion_insert, id_eq]
    by_cases hs : s.Nonempty
    · exact (isBlockMaximizer_union (hS A (Finset.mem_insert_self A s))
        (ih hs (fun B hB => hS B (Finset.mem_insert_of_mem hB)))).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.biUnion_empty, Finset.union_empty]
      exact hS A (Finset.mem_insert_self A s)

/-- `maxBlockSet T X` maximizes `F_X`. -/
theorem maxBlockSet_isMaximizer (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    IsBlockMaximizer T X (maxBlockSet T X) := by
  unfold maxBlockSet
  refine biUnion_isBlockMaximizer _ (maximizerFamily_nonempty T X) ?_
  intro A hA
  exact (Finset.mem_filter.mp hA).2

/-- Every maximizer of `F_X` is contained in `maxBlockSet T X`. -/
theorem subset_maxBlockSet_of_isMaximizer {T : ℕ}
    {X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)}
    {A : Finset (Fin m)} (hA : IsBlockMaximizer T X A) :
    A ⊆ maxBlockSet T X := by
  have hmem : A ∈ maximizerFamily T X :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩
  exact Finset.subset_biUnion_of_mem id hmem

/-- Uniqueness of the largest maximizer `A_max(X)`. -/
theorem maxBlockSet_unique {T : ℕ}
    {X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)}
    {A : Finset (Fin m)} (hmax : IsBlockMaximizer T X A)
    (hlargest : ∀ B, IsBlockMaximizer T X B → B ⊆ A) :
    A = maxBlockSet T X :=
  Finset.Subset.antisymm (subset_maxBlockSet_of_isMaximizer hmax)
    (hlargest _ (maxBlockSet_isMaximizer T X))

/-- Every strict superset of `maxBlockSet T X` has strictly smaller objective value. -/
theorem blockObjective_lt_of_ssubset {T : ℕ}
    {X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)}
    {B : Finset (Fin m)} (hss : maxBlockSet T X ⊂ B) :
    blockObjective T X B < blockObjective T X (maxBlockSet T X) := by
  refine lt_of_le_of_ne (maxBlockSet_isMaximizer T X B) ?_
  intro heq
  have hBmax : IsBlockMaximizer T X B := fun C => (maxBlockSet_isMaximizer T X C).trans_eq heq.symm
  have hsub : B ⊆ maxBlockSet T X := subset_maxBlockSet_of_isMaximizer hBmax
  exact hss.not_subset hsub

/-- The maximum value of `F_X` is nonnegative: `0 ≤ F_X(A_max(X))`. -/
theorem blockObjective_maxBlockSet_nonneg (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    0 ≤ blockObjective T X (maxBlockSet T X) := by
  simpa [blockObjective_empty] using maxBlockSet_isMaximizer T X ∅

/-- **Supermodular Block Closure (`92S` §2):** `bar X = X ⊔ V_{A_max(X)}`. -/
noncomputable def blockClosure (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃) :=
  X ⊔ blockProdSpace K₂ K₃ m b (maxBlockSet T X)

/-- **Canonical Residual Complement (`92S` §2):** `Z = bar X ⊓ V_{A_max(X)ᶜ}`. -/
noncomputable def blockResidual (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃) :=
  blockClosure T X ⊓ blockProdSpace K₂ K₃ m b (maxBlockSet T X)ᶜ

/-- Extensivity: `X ≤ bar X`. -/
theorem le_blockClosure (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    X ≤ blockClosure T X :=
  le_sup_left

/-- Pin-set size bound: `|A_max(X)| ≤ T * d(X ⊓ V_{A_max(X)})`. -/
theorem card_maxBlockSet_le_mul_inf (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    (maxBlockSet T X).card ≤ T * jointDim (X ⊓ blockProdSpace K₂ K₃ m b (maxBlockSet T X)) := by
  have h0 := blockObjective_maxBlockSet_nonneg T X
  unfold blockObjective at h0
  omega

/-- Pin-set size bound: `|A_max(X)| ≤ T * d(X)`. -/
theorem card_maxBlockSet_le (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    (maxBlockSet T X).card ≤ T * jointDim X :=
  (card_maxBlockSet_le_mul_inf T X).trans
    (Nat.mul_le_mul_left T (jointDim_inf_le_left X _))

/-- Sharp integer dimension bound (`92S` §2):
`T * d(bar X) ≤ T * d(X) + (2 * b * T - 1) * |A_max(X)|`. -/
theorem jointDim_blockClosure_sharp_int (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    (T : ℤ) * (jointDim (blockClosure T X) : ℤ) ≤
      (T : ℤ) * (jointDim X : ℤ) +
        (2 * (b : ℤ) * (T : ℤ) - 1) * ((maxBlockSet T X).card : ℤ) := by
  have hmod :
      (jointDim (blockClosure T X) : ℤ) +
        (jointDim (X ⊓ blockProdSpace K₂ K₃ m b (maxBlockSet T X)) : ℤ) =
      (jointDim X : ℤ) + (2 * (b : ℤ) * ((maxBlockSet T X).card : ℤ)) := by
    have hm := jointDim_sup_add_inf X (blockProdSpace K₂ K₃ m b (maxBlockSet T X))
    rw [jointDim_blockProdSpace] at hm
    change jointDim (blockClosure T X) +
        jointDim (X ⊓ blockProdSpace K₂ K₃ m b (maxBlockSet T X)) =
      jointDim X + 2 * b * (maxBlockSet T X).card at hm
    exact_mod_cast hm
  have hcard : ((maxBlockSet T X).card : ℤ) ≤
      (T : ℤ) * (jointDim (X ⊓ blockProdSpace K₂ K₃ m b (maxBlockSet T X)) : ℤ) := by
    exact_mod_cast card_maxBlockSet_le_mul_inf T X
  have hT : (0 : ℤ) ≤ (T : ℤ) := Int.natCast_nonneg T
  nlinarith

/-- Sharp real dimension bound (`92S` §2):
`d(bar X) ≤ d(X) + (2 * b - 1 / T) * |A_max(X)|` for `1 ≤ T`. -/
theorem jointDim_blockClosure_sharp_real {T : ℕ} (hT : 1 ≤ T)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    (jointDim (blockClosure T X) : ℝ) ≤
      (jointDim X : ℝ) + (2 * (b : ℝ) - 1 / (T : ℝ)) * ((maxBlockSet T X).card : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : T ≠ 0))
  have hint :
      (T : ℝ) * (jointDim (blockClosure T X) : ℝ) ≤
        (T : ℝ) * (jointDim X : ℝ) +
          (2 * (b : ℝ) * (T : ℝ) - 1) * ((maxBlockSet T X).card : ℝ) := by
    exact_mod_cast jointDim_blockClosure_sharp_int T X
  have hmul :
      (T : ℝ) * ((jointDim X : ℝ) + (2 * (b : ℝ) - 1 / (T : ℝ)) * ((maxBlockSet T X).card : ℝ)) =
        (T : ℝ) * (jointDim X : ℝ) +
          (2 * (b : ℝ) * (T : ℝ) - 1) * ((maxBlockSet T X).card : ℝ) := by
    field_simp
  nlinarith

/-- **Closure Dimension Blowup Bound (`92S` §2):**
For `1 ≤ T`, `d(bar X) ≤ 2 * b * T * d(X)` (so `β = 2 * b * T`). -/
theorem jointDim_blockClosure_le {T : ℕ} (hT : 1 ≤ T)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    jointDim (blockClosure T X) ≤ 2 * b * T * jointDim X := by
  by_cases hb : b = 0
  · subst hb
    have htop : jointDim (blockClosure T X) ≤ jointDim (blockProdSpace K₂ K₃ m 0 Finset.univ) := by
      rw [blockProdSpace_univ]
      exact jointDim_mono le_top
    rw [jointDim_blockProdSpace] at htop
    simpa using htop
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
    have hsharp := jointDim_blockClosure_sharp_int T X
    have hcard : ((maxBlockSet T X).card : ℤ) ≤ (T : ℤ) * (jointDim X : ℤ) := by
      exact_mod_cast card_maxBlockSet_le T X
    have hcoef : (0 : ℤ) ≤ 2 * (b : ℤ) * (T : ℤ) - 1 := by
      have : (1 : ℤ) ≤ (b : ℤ) * (T : ℤ) := by
        exact_mod_cast Nat.mul_pos hb1 (Nat.pos_of_ne_zero (by omega : T ≠ 0))
      nlinarith
    have hTpos : (0 : ℤ) < (T : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : T ≠ 0))
    have hineq :
        (T : ℤ) * (jointDim (blockClosure T X) : ℤ) ≤
          (T : ℤ) * (2 * (b : ℤ) * (T : ℤ) * (jointDim X : ℤ)) := by
      nlinarith
    have hdiv : (jointDim (blockClosure T X) : ℤ) ≤
        2 * (b : ℤ) * (T : ℤ) * (jointDim X : ℤ) :=
      le_of_mul_le_mul_left hineq hTpos
    exact_mod_cast hdiv

/-- **Monotonicity of largest maximizers under `X ≤ bar Y` (`92S` §2):**
If `X ≤ bar Y`, then `A_max(X) ⊆ A_max(Y)`. -/
theorem maxBlockSet_subset_of_le_blockClosure {T : ℕ}
    {X Y : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)}
    (hXY : X ≤ blockClosure T Y) :
    maxBlockSet T X ⊆ maxBlockSet T Y := by
  let A := maxBlockSet T X
  let B := maxBlockSet T Y
  -- Show `A ∪ B` is also a maximizer for `Y` by comparing conditional dimensions of `V_A`.
  have hX_diff :
      (jointDim (X ⊓ blockProdSpace K₂ K₃ m b A) : ℤ) -
        (jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∩ B)) : ℤ) =
      2 * (b : ℤ) * ((A.card : ℤ) - ((A ∩ B).card : ℤ)) -
        (relDim (blockProdSpace K₂ K₃ m b A) (X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B)) : ℤ) := by
    have hmA := jointDim_sup_add_inf X (blockProdSpace K₂ K₃ m b A)
    have hmAB := jointDim_sup_add_inf X (blockProdSpace K₂ K₃ m b (A ∩ B))
    rw [jointDim_blockProdSpace] at hmA hmAB
    have hrel :
        relDim (blockProdSpace K₂ K₃ m b A) (X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B)) =
          jointDim (X ⊔ blockProdSpace K₂ K₃ m b A) -
            jointDim (X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B)) := by
      rw [relDim_eq_sup_sub]
      have hsup :
          blockProdSpace K₂ K₃ m b A ⊔ (X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B)) =
            X ⊔ blockProdSpace K₂ K₃ m b A := by
        have hle : blockProdSpace K₂ K₃ m b (A ∩ B) ≤ blockProdSpace K₂ K₃ m b A :=
          blockProdSpace_mono Finset.inter_subset_left
        rw [sup_left_comm, sup_comm (blockProdSpace K₂ K₃ m b A), sup_eq_right.mpr hle, sup_comm]
      rw [hsup]
    have hle_sup :
        jointDim (X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B)) ≤
          jointDim (X ⊔ blockProdSpace K₂ K₃ m b A) :=
      jointDim_mono (sup_le_sup_left (blockProdSpace_mono Finset.inter_subset_left) X)
    have hmA_Z :
        (jointDim (X ⊔ blockProdSpace K₂ K₃ m b A) : ℤ) +
          (jointDim (X ⊓ blockProdSpace K₂ K₃ m b A) : ℤ) =
        (jointDim X : ℤ) + 2 * (b : ℤ) * (A.card : ℤ) := by
      exact_mod_cast hmA
    have hmAB_Z :
        (jointDim (X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B)) : ℤ) +
          (jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∩ B)) : ℤ) =
        (jointDim X : ℤ) + 2 * (b : ℤ) * ((A ∩ B).card : ℤ) := by
      exact_mod_cast hmAB
    have hrel_Z :
        (relDim (blockProdSpace K₂ K₃ m b A) (X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B)) : ℤ) =
          (jointDim (X ⊔ blockProdSpace K₂ K₃ m b A) : ℤ) -
            (jointDim (X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B)) : ℤ) := by
      rw [hrel, Nat.cast_sub hle_sup]
    linarith
  have hY_diff :
      (jointDim (Y ⊓ blockProdSpace K₂ K₃ m b (A ∪ B)) : ℤ) -
        (jointDim (Y ⊓ blockProdSpace K₂ K₃ m b B) : ℤ) =
      2 * (b : ℤ) * (((A ∪ B).card : ℤ) - (B.card : ℤ)) -
        (relDim (blockProdSpace K₂ K₃ m b A) (blockClosure T Y) : ℤ) := by
    have hmU := jointDim_sup_add_inf Y (blockProdSpace K₂ K₃ m b (A ∪ B))
    have hmB := jointDim_sup_add_inf Y (blockProdSpace K₂ K₃ m b B)
    rw [jointDim_blockProdSpace] at hmU hmB
    have hrel :
        relDim (blockProdSpace K₂ K₃ m b A) (blockClosure T Y) =
          jointDim (Y ⊔ blockProdSpace K₂ K₃ m b (A ∪ B)) -
            jointDim (Y ⊔ blockProdSpace K₂ K₃ m b B) := by
      rw [relDim_eq_sup_sub]
      change jointDim (blockProdSpace K₂ K₃ m b A ⊔ (Y ⊔ blockProdSpace K₂ K₃ m b B)) -
          jointDim (Y ⊔ blockProdSpace K₂ K₃ m b B) = _
      have hsup :
          blockProdSpace K₂ K₃ m b A ⊔ (Y ⊔ blockProdSpace K₂ K₃ m b B) =
            Y ⊔ blockProdSpace K₂ K₃ m b (A ∪ B) := by
        rw [blockProdSpace_union, sup_left_comm]
      rw [hsup]
    have hle_sup :
        jointDim (Y ⊔ blockProdSpace K₂ K₃ m b B) ≤
          jointDim (Y ⊔ blockProdSpace K₂ K₃ m b (A ∪ B)) :=
      jointDim_mono (sup_le_sup_left (blockProdSpace_mono Finset.subset_union_right) Y)
    have hmU_Z :
        (jointDim (Y ⊔ blockProdSpace K₂ K₃ m b (A ∪ B)) : ℤ) +
          (jointDim (Y ⊓ blockProdSpace K₂ K₃ m b (A ∪ B)) : ℤ) =
        (jointDim Y : ℤ) + 2 * (b : ℤ) * ((A ∪ B).card : ℤ) := by
      exact_mod_cast hmU
    have hmB_Z :
        (jointDim (Y ⊔ blockProdSpace K₂ K₃ m b B) : ℤ) +
          (jointDim (Y ⊓ blockProdSpace K₂ K₃ m b B) : ℤ) =
        (jointDim Y : ℤ) + 2 * (b : ℤ) * (B.card : ℤ) := by
      exact_mod_cast hmB
    have hrel_Z :
        (relDim (blockProdSpace K₂ K₃ m b A) (blockClosure T Y) : ℤ) =
          (jointDim (Y ⊔ blockProdSpace K₂ K₃ m b (A ∪ B)) : ℤ) -
            (jointDim (Y ⊔ blockProdSpace K₂ K₃ m b B) : ℤ) := by
      rw [hrel, Nat.cast_sub hle_sup]
    linarith
  have hsub_cond : X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B) ≤ blockClosure T Y :=
    sup_le hXY (le_trans (blockProdSpace_mono Finset.inter_subset_right) le_sup_right)
  have hrel_le :
      (relDim (blockProdSpace K₂ K₃ m b A) (blockClosure T Y) : ℤ) ≤
        (relDim (blockProdSpace K₂ K₃ m b A) (X ⊔ blockProdSpace K₂ K₃ m b (A ∩ B)) : ℤ) := by
    exact_mod_cast relDim_antitone_right (blockProdSpace K₂ K₃ m b A) hsub_cond
  have hcard : ((A ∪ B).card : ℤ) + ((A ∩ B).card : ℤ) = (A.card : ℤ) + (B.card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have hdim_gain :
      (jointDim (X ⊓ blockProdSpace K₂ K₃ m b A) : ℤ) -
        (jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∩ B)) : ℤ) ≤
      (jointDim (Y ⊓ blockProdSpace K₂ K₃ m b (A ∪ B)) : ℤ) -
        (jointDim (Y ⊓ blockProdSpace K₂ K₃ m b B) : ℤ) := by
    nlinarith
  have hXmax : blockObjective T X (A ∩ B) ≤ blockObjective T X A :=
    maxBlockSet_isMaximizer T X (A ∩ B)
  have hT : (0 : ℤ) ≤ (T : ℤ) := Int.natCast_nonneg T
  have hYgain : blockObjective T Y B ≤ blockObjective T Y (A ∪ B) := by
    unfold blockObjective at hXmax ⊢
    nlinarith
  have hUB_max : IsBlockMaximizer T Y (A ∪ B) :=
    fun C => (maxBlockSet_isMaximizer T Y C).trans hYgain
  have hUB_sub : A ∪ B ⊆ B := subset_maxBlockSet_of_isMaximizer hUB_max
  exact Finset.subset_union_left.trans hUB_sub

/-- **Closure Property (`92S` §2):** `X ≤ bar Y → bar X ≤ bar Y`. -/
theorem blockClosure_le_of_le_blockClosure {T : ℕ}
    {X Y : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)}
    (hXY : X ≤ blockClosure T Y) :
    blockClosure T X ≤ blockClosure T Y := by
  unfold blockClosure
  exact sup_le hXY
    (le_trans (blockProdSpace_mono (maxBlockSet_subset_of_le_blockClosure hXY)) le_sup_right)

/-- Monotonicity of block closure: `X ≤ Y → bar X ≤ bar Y`. -/
theorem blockClosure_mono {T : ℕ}
    {X Y : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)}
    (hXY : X ≤ Y) : blockClosure T X ≤ blockClosure T Y :=
  blockClosure_le_of_le_blockClosure (hXY.trans (le_blockClosure T Y))

/-- Idempotence of block closure: `bar (bar X) = bar X`. -/
theorem blockClosure_idem (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    blockClosure T (blockClosure T X) = blockClosure T X :=
  le_antisymm (blockClosure_le_of_le_blockClosure le_rfl) (le_blockClosure T _)

/-- `A_max(bar X) = A_max(X)`. -/
theorem maxBlockSet_blockClosure (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    maxBlockSet T (blockClosure T X) = maxBlockSet T X :=
  Finset.Subset.antisymm
    (maxBlockSet_subset_of_le_blockClosure le_rfl)
    (maxBlockSet_subset_of_le_blockClosure ((le_blockClosure T X).trans (le_blockClosure T _)))

/-- Direct-sum decomposition `bar X = V_{A_max(X)} ⊔ Z` (`92S` §2). -/
theorem blockClosure_eq_sup_residual (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    blockClosure T X =
      blockProdSpace K₂ K₃ m b (maxBlockSet T X) ⊔ blockResidual T X := by
  unfold blockResidual
  have hle : blockProdSpace K₂ K₃ m b (maxBlockSet T X) ≤ blockClosure T X := le_sup_right
  have hmod := prod_sup_inf_assoc_of_le
    (X := blockProdSpace K₂ K₃ m b (maxBlockSet T X)ᶜ) hle
  have htop :
      blockProdSpace K₂ K₃ m b (maxBlockSet T X)ᶜ ⊔
          blockProdSpace K₂ K₃ m b (maxBlockSet T X) = ⊤ := by
    have hunion : (maxBlockSet T X)ᶜ ∪ maxBlockSet T X = Finset.univ := by
      ext i; simp
    rw [← blockProdSpace_union, hunion, blockProdSpace_univ]
  rw [htop, top_inf_eq] at hmod
  rw [sup_comm, inf_comm]
  exact hmod

/-- Disjointness of `V_{A_max(X)}` and the residual complement `Z` (`92S` §2). -/
theorem disjoint_blockProdSpace_residual (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    Disjoint (blockProdSpace K₂ K₃ m b (maxBlockSet T X)) (blockResidual T X) := by
  refine Disjoint.mono_right inf_le_right ?_
  exact disjoint_blockProdSpace_of_disjoint disjoint_compl_right

/-- Exact intersection dimension formula outside `A_max(X)`:
for `J` disjoint from `A_max(X)`, `d(bar X ⊓ V_J) = d(X ⊓ V_{A_max ∪ J}) - d(X ⊓ V_{A_max})`. -/
theorem jointDim_blockClosure_inf_eq_sub (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃))
    {J : Finset (Fin m)} (hdisj : Disjoint (maxBlockSet T X) J) :
    jointDim (blockClosure T X ⊓ blockProdSpace K₂ K₃ m b J) +
      jointDim (X ⊓ blockProdSpace K₂ K₃ m b (maxBlockSet T X)) =
    jointDim (X ⊓ blockProdSpace K₂ K₃ m b (maxBlockSet T X ∪ J)) := by
  let A := maxBlockSet T X
  -- Compute `d(bar X ⊓ V_{A ∪ J})` in two ways by lattice modularity.
  have hway1 :
      blockClosure T X ⊓ blockProdSpace K₂ K₃ m b (A ∪ J) =
        blockProdSpace K₂ K₃ m b A ⊔ (blockClosure T X ⊓ blockProdSpace K₂ K₃ m b J) := by
    have hleA : blockProdSpace K₂ K₃ m b A ≤ blockClosure T X := le_sup_right
    rw [blockProdSpace_union, sup_comm (blockProdSpace K₂ K₃ m b A),
      inf_comm (blockClosure T X),
      prod_sup_inf_assoc_of_le (X := blockProdSpace K₂ K₃ m b J) hleA,
      sup_comm, inf_comm]
  have hdisj1 :
      Disjoint (blockProdSpace K₂ K₃ m b A)
        (blockClosure T X ⊓ blockProdSpace K₂ K₃ m b J) :=
    Disjoint.mono_right inf_le_right (disjoint_blockProdSpace_of_disjoint hdisj)
  have hdim1 :
      jointDim (blockClosure T X ⊓ blockProdSpace K₂ K₃ m b (A ∪ J)) =
        jointDim (blockProdSpace K₂ K₃ m b A) +
          jointDim (blockClosure T X ⊓ blockProdSpace K₂ K₃ m b J) := by
    rw [hway1, jointDim_sup_of_disjoint hdisj1]
  have hway2 :
      blockClosure T X ⊓ blockProdSpace K₂ K₃ m b (A ∪ J) =
        (X ⊓ blockProdSpace K₂ K₃ m b (A ∪ J)) ⊔ blockProdSpace K₂ K₃ m b A :=
    prod_sup_inf_assoc_of_le (blockProdSpace_mono Finset.subset_union_left)
  have hinf2 :
      (X ⊓ blockProdSpace K₂ K₃ m b (A ∪ J)) ⊓ blockProdSpace K₂ K₃ m b A =
        X ⊓ blockProdSpace K₂ K₃ m b A := by
    have hinner :
        blockProdSpace K₂ K₃ m b (A ∪ J) ⊓ blockProdSpace K₂ K₃ m b A =
          blockProdSpace K₂ K₃ m b A :=
      inf_eq_right.mpr (blockProdSpace_mono Finset.subset_union_left)
    rw [inf_assoc, hinner]
  have hdim2 := jointDim_sup_add_inf
    (X ⊓ blockProdSpace K₂ K₃ m b (A ∪ J)) (blockProdSpace K₂ K₃ m b A)
  rw [← hway2, hinf2] at hdim2
  change jointDim (blockClosure T X ⊓ blockProdSpace K₂ K₃ m b J) +
      jointDim (X ⊓ blockProdSpace K₂ K₃ m b A) =
    jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∪ J))
  omega

/-- **Strict Residual Inequality on `bar X` (`92S` §2):**
For every nonempty `J` disjoint from `A_max(X)`, `T * d(bar X ⊓ V_J) < |J|`. -/
theorem strict_residual_ineq_closure (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃))
    {J : Finset (Fin m)} (hJne : J.Nonempty) (hdisj : Disjoint (maxBlockSet T X) J) :
    T * jointDim (blockClosure T X ⊓ blockProdSpace K₂ K₃ m b J) < J.card := by
  let A := maxBlockSet T X
  have hss : A ⊂ A ∪ J := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro heq
    rcases hJne with ⟨i, hi⟩
    have hiA : i ∈ A := by
      rw [heq]
      exact Finset.mem_union_right A hi
    exact Finset.disjoint_left.mp hdisj hiA hi
  have hlt := blockObjective_lt_of_ssubset (T := T) (X := X) hss
  have hcard : (A ∪ J).card = A.card + J.card := Finset.card_union_of_disjoint hdisj
  have hdim := jointDim_blockClosure_inf_eq_sub T X hdisj
  unfold blockObjective at hlt
  change (T : ℤ) * (jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∪ J)) : ℤ) - ((A ∪ J).card : ℤ) <
      (T : ℤ) * (jointDim (X ⊓ blockProdSpace K₂ K₃ m b A) : ℤ) - (A.card : ℤ) at hlt
  have hcardZ : ((A ∪ J).card : ℤ) = (A.card : ℤ) + (J.card : ℤ) := by exact_mod_cast hcard
  have hdimZ :
      (jointDim (blockClosure T X ⊓ blockProdSpace K₂ K₃ m b J) : ℤ) +
        (jointDim (X ⊓ blockProdSpace K₂ K₃ m b A) : ℤ) =
      (jointDim (X ⊓ blockProdSpace K₂ K₃ m b (A ∪ J)) : ℤ) := by
    exact_mod_cast hdim
  have hresZ : (T : ℤ) * (jointDim (blockClosure T X ⊓ blockProdSpace K₂ K₃ m b J) : ℤ) <
      (J.card : ℤ) := by
    nlinarith
  exact_mod_cast hresZ

/-- **Strict Residual Inequality on the Residual Complement `Z` (`92S` §2):**
For every nonempty `J ⊆ (A_max(X))ᶜ`, `T * d(Z ⊓ V_J) < |J|`. -/
theorem strict_residual_ineq (T : ℕ)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃))
    {J : Finset (Fin m)} (hJne : J.Nonempty) (hJsub : J ⊆ (maxBlockSet T X)ᶜ) :
    T * jointDim (blockResidual T X ⊓ blockProdSpace K₂ K₃ m b J) < J.card := by
  have hdisj : Disjoint (maxBlockSet T X) J := Finset.subset_compl_iff_disjoint_left.mp hJsub
  have heq :
      blockResidual T X ⊓ blockProdSpace K₂ K₃ m b J =
        blockClosure T X ⊓ blockProdSpace K₂ K₃ m b J := by
    unfold blockResidual
    have hinner :
        blockProdSpace K₂ K₃ m b (maxBlockSet T X)ᶜ ⊓ blockProdSpace K₂ K₃ m b J =
          blockProdSpace K₂ K₃ m b J :=
      inf_eq_right.mpr (blockProdSpace_mono hJsub)
    rw [inf_assoc, hinner]
  rw [heq]
  exact strict_residual_ineq_closure T X hJne hdisj

/-- **Strict Residual Inequality for ANY complement `Z ≤ bar X` (`92S` §2):**
If `Z ≤ bar X`, then for every nonempty `J ⊆ (A_max(X))ᶜ`, `T * d(Z ⊓ V_J) < |J|`. -/
theorem strict_residual_ineq_of_le_closure (T : ℕ)
    {X Z : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)}
    (hZ : Z ≤ blockClosure T X)
    {J : Finset (Fin m)} (hJne : J.Nonempty) (hJsub : J ⊆ (maxBlockSet T X)ᶜ) :
    T * jointDim (Z ⊓ blockProdSpace K₂ K₃ m b J) < J.card := by
  have hdisj : Disjoint (maxBlockSet T X) J := Finset.subset_compl_iff_disjoint_left.mp hJsub
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_left T (jointDim_mono (inf_le_inf_right _ hZ)))
    (strict_residual_ineq_closure T X hJne hdisj)

/-- Singleton residual consistency corollary (`92S` §2):
for `1 ≤ T` and any unpinned block `i ∉ A_max(X)`, `Z ⊓ V_{ {i} } = ⊥`. -/
theorem residual_singleton_eq_bot {T : ℕ} (hT : 1 ≤ T)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃))
    {i : Fin m} (hi : i ∉ maxBlockSet T X) :
    blockResidual T X ⊓ blockProdSpace K₂ K₃ m b {i} = ⊥ := by
  have hsub : ({i} : Finset (Fin m)) ⊆ (maxBlockSet T X)ᶜ := by
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact Finset.mem_compl.mpr hi
  have hlt := strict_residual_ineq T X (Finset.singleton_nonempty i) hsub
  rw [Finset.card_singleton] at hlt
  have h0 : jointDim (blockResidual T X ⊓ blockProdSpace K₂ K₃ m b {i}) = 0 := by
    by_contra hne
    have hpos : 1 ≤ jointDim (blockResidual T X ⊓ blockProdSpace K₂ K₃ m b {i}) :=
      Nat.pos_of_ne_zero hne
    have : 1 ≤ T * jointDim (blockResidual T X ⊓ blockProdSpace K₂ K₃ m b {i}) :=
      Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) hpos
    omega
  exact (eq_of_le_of_jointDim_eq bot_le (by rw [jointDim_bot, h0])).symm

end ClosureOperator

end SupermodularBlockClosure

/-! ## Section 3: Closure-Game Walk Potential, Inequalities & Full Walk Induction (`92S` §1) -/

section ClosureGameWalk

/-- Walk base parameter `u = 2 ^ (1 / (4 * h))` (`92S` §1). -/
noncomputable def walkU (h : ℕ) : ℝ := (2 : ℝ) ^ (1 / (4 * (h : ℝ)))

/-- Walk per-dimension base `λ = u ^ (1 / δ)` (`92S` §1). -/
noncomputable def walkLam (h δ : ℕ) : ℝ := (walkU h) ^ (1 / (δ : ℝ))

/-- Walk potential `φ(g) = max(λ^g - u^2, 0)` (`92S` §1). -/
noncomputable def walkPhi (h δ : ℕ) (g : ℝ) : ℝ :=
  max ((walkLam h δ) ^ g - (walkU h) ^ 2) 0

/-- Walk inductive rate `η_j = (u^(4*j) - 1) / (6 * h * R)` (`92S` §1). -/
noncomputable def walkEta (h : ℕ) (R : ℝ) (j : ℕ) : ℝ :=
  ((walkU h) ^ (4 * j) - 1) / (6 * (h : ℝ) * R)

theorem walkU_pos (h : ℕ) : 0 < walkU h := by
  unfold walkU
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem one_le_walkU (h : ℕ) : 1 ≤ walkU h := by
  unfold walkU
  exact Real.one_le_rpow (by norm_num) (by positivity)

theorem one_lt_walkU {h : ℕ} (hh : 1 ≤ h) : 1 < walkU h := by
  unfold walkU
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  exact Real.one_lt_rpow (by norm_num) (by positivity)

theorem walkU_pow_four_h {h : ℕ} (hh : 1 ≤ h) : (walkU h) ^ (4 * h) = 2 := by
  unfold walkU
  have hhne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : 1 / (4 * (h : ℝ)) * ((4 * h : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [hexp, Real.rpow_one]

theorem walkU_pow_four_le_two {h : ℕ} (hh : 1 ≤ h) : (walkU h) ^ 4 ≤ 2 := by
  rw [← walkU_pow_four_h hh]
  exact pow_le_pow_right₀ (one_le_walkU h) (by omega : 4 ≤ 4 * h)

theorem walkU_sq_lt_two {h : ℕ} (hh : 1 ≤ h) : (walkU h) ^ 2 < 2 := by
  have h4 : ((walkU h) ^ 2) ^ 2 ≤ 2 := by
    have : ((walkU h) ^ 2) ^ 2 = (walkU h) ^ 4 := by ring
    rw [this]
    exact walkU_pow_four_le_two hh
  have hu : 0 ≤ (walkU h) ^ 2 := sq_nonneg _
  nlinarith

theorem walkLam_pos (h δ : ℕ) : 0 < walkLam h δ := by
  unfold walkLam
  exact Real.rpow_pos_of_pos (walkU_pos h) _

theorem one_le_walkLam (h δ : ℕ) : 1 ≤ walkLam h δ := by
  unfold walkLam
  exact Real.one_le_rpow (one_le_walkU h) (by positivity)

theorem walkLam_rpow_delta {h δ : ℕ} (hδ : 1 ≤ δ) :
    (walkLam h δ) ^ (δ : ℝ) = walkU h := by
  unfold walkLam
  have hδne : (δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : δ ≠ 0)
  rw [← Real.rpow_mul (le_of_lt (walkU_pos h))]
  have hexp : 1 / (δ : ℝ) * (δ : ℝ) = 1 := by field_simp
  rw [hexp, Real.rpow_one]

theorem walkLam_rpow_two_delta {h δ : ℕ} (hδ : 1 ≤ δ) :
    (walkLam h δ) ^ (2 * (δ : ℝ)) = (walkU h) ^ 2 := by
  rw [mul_comm, Real.rpow_mul (le_of_lt (walkLam_pos h δ)), walkLam_rpow_delta hδ,
    Real.rpow_two]

theorem walkLam_rpow_four_h_w_delta {h w δ : ℕ} (hh : 1 ≤ h) (hδ : 1 ≤ δ) :
    (walkLam h δ) ^ ((4 * h * w * δ : ℕ) : ℝ) = (2 : ℝ) ^ w := by
  have hmul : ((4 * h * w * δ : ℕ) : ℝ) = (δ : ℝ) * ((4 * h * w : ℕ) : ℝ) := by
    push_cast; ring
  rw [hmul, Real.rpow_mul (le_of_lt (walkLam_pos h δ)), walkLam_rpow_delta hδ,
    Real.rpow_natCast, pow_mul, walkU_pow_four_h hh]

theorem walkPhi_nonneg (h δ : ℕ) (g : ℝ) : 0 ≤ walkPhi h δ g :=
  le_max_right _ _

theorem walkPhi_mono (h δ : ℕ) {g₁ g₂ : ℝ} (hle : g₁ ≤ g₂) :
    walkPhi h δ g₁ ≤ walkPhi h δ g₂ := by
  unfold walkPhi
  exact max_le_max_right 0 (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (one_le_walkLam h δ) hle) _)

theorem walkLam_rpow_le_sq_add_phi (h δ : ℕ) (g : ℝ) :
    (walkLam h δ) ^ g ≤ (walkU h) ^ 2 + walkPhi h δ g := by
  unfold walkPhi
  linarith [le_max_left ((walkLam h δ) ^ g - (walkU h) ^ 2) 0]

theorem walkPhi_eq_zero_of_le_two_delta {h δ : ℕ} (hδ : 1 ≤ δ) {g : ℝ}
    (hg : g ≤ 2 * (δ : ℝ)) : walkPhi h δ g = 0 := by
  unfold walkPhi
  refine max_eq_right ?_
  have hle : (walkLam h δ) ^ g ≤ (walkLam h δ) ^ (2 * (δ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_walkLam h δ) hg
  rw [walkLam_rpow_two_delta hδ] at hle
  linarith

theorem two_delta_lt_of_walkPhi_pos {h δ : ℕ} (hδ : 1 ≤ δ) {g : ℝ}
    (hpos : 0 < walkPhi h δ g) : 2 * (δ : ℝ) < g := by
  by_contra hle
  push Not at hle
  linarith [walkPhi_eq_zero_of_le_two_delta (h := h) hδ hle]

/-- **Walk Key Inequality 1 (`92S` §1):**
`u^5 - u^2 ≤ u^4 - 1` whenever `1 ≤ u` and `u^4 ≤ 2`, via the exact factorization
`(u^4 - 1) - (u^5 - u^2) = (u - 1) * (u + 1 - u^4)`. -/
theorem walkU_five_sub_sq_le_general {u : ℝ} (hu1 : 1 ≤ u) (hu4 : u ^ 4 ≤ 2) :
    u ^ 5 - u ^ 2 ≤ u ^ 4 - 1 := by
  have hfac : (u ^ 4 - 1) - (u ^ 5 - u ^ 2) = (u - 1) * (u + 1 - u ^ 4) := by ring
  have h1 : 0 ≤ u - 1 := by linarith
  have h2 : 0 ≤ u + 1 - u ^ 4 := by linarith
  nlinarith

/-- Specialized Walk Key Inequality 1 for `u = 2^{1/(4h)}` (`h ≥ 1`). -/
theorem walkU_five_sub_sq_le {h : ℕ} (hh : 1 ≤ h) :
    (walkU h) ^ 5 - (walkU h) ^ 2 ≤ (walkU h) ^ 4 - 1 :=
  walkU_five_sub_sq_le_general (one_le_walkU h) (walkU_pow_four_le_two hh)

/-- Lower bound `u - 1 ≥ (ln 2) / (4h)` (`92S` §1). -/
theorem walkU_sub_one_ge_log_two {h : ℕ} (_hh : 1 ≤ h) :
    Real.log 2 / (4 * (h : ℝ)) ≤ walkU h - 1 := by
  unfold walkU
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp : Real.log 2 * (1 / (4 * (h : ℝ))) = Real.log 2 / (4 * (h : ℝ)) := by ring
  rw [hexp]
  linarith [Real.add_one_le_exp (Real.log 2 / (4 * (h : ℝ)))]

/-- Strict bound `1 / (6h) < u - 1` (`92S` §1, since `ln 2 > 2/3`). -/
theorem one_div_six_h_lt_walkU_sub_one {h : ℕ} (hh : 1 ≤ h) :
    1 / (6 * (h : ℝ)) < walkU h - 1 := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hlog : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : 1 / (6 * (h : ℝ)) < Real.log 2 / (4 * (h : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact lt_of_lt_of_le h1 (walkU_sub_one_ge_log_two hh)

/-- Nonnegativity of `η_j`. -/
theorem walkEta_nonneg {h : ℕ} {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : 0 ≤ walkEta h R j := by
  unfold walkEta
  have hpow : 1 ≤ (walkU h) ^ (4 * j) := one_le_pow₀ (one_le_walkU h)
  exact div_nonneg (by linarith) (by positivity)

/-- `η_0 = 0`. -/
@[simp]
theorem walkEta_zero (h : ℕ) (R : ℝ) : walkEta h R 0 = 0 := by
  simp [walkEta]

/-- For `j ≤ h` and `R > 0`, `η_j * R ≤ 1 / (6h)`. -/
theorem walkEta_mul_R_le {h j : ℕ} (hh : 1 ≤ h) (hj : j ≤ h) {R : ℝ} (hR : 0 < R) :
    walkEta h R j * R ≤ 1 / (6 * (h : ℝ)) := by
  unfold walkEta
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hRne : R ≠ 0 := ne_of_gt hR
  have hpow : (walkU h) ^ (4 * j) ≤ 2 := by
    rw [← walkU_pow_four_h hh]
    exact pow_le_pow_right₀ (one_le_walkU h) (by omega)
  have hcancel : ((walkU h) ^ (4 * j) - 1) / (6 * (h : ℝ) * R) * R =
      ((walkU h) ^ (4 * j) - 1) / (6 * (h : ℝ)) := by
    field_simp
  rw [hcancel]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Walk Key Inequality 2a (Scalar Inflation Factor, `92S` §1):**
`u^2 + η_j * R ≤ u^3` for all `j ≤ h`, `h ≥ 1`, `R > 0`. -/
theorem walkU_sq_add_eta_mul_R_le_cube {h j : ℕ} (hh : 1 ≤ h) (hj : j ≤ h) {R : ℝ} (hR : 0 < R) :
    (walkU h) ^ 2 + walkEta h R j * R ≤ (walkU h) ^ 3 := by
  have h1 := walkEta_mul_R_le hh hj hR
  have h2 := one_div_six_h_lt_walkU_sub_one hh
  have hu : 1 ≤ walkU h := one_le_walkU h
  have hu2 : 1 ≤ (walkU h) ^ 2 := one_le_pow₀ hu
  have h3 : walkU h - 1 ≤ (walkU h) ^ 2 * (walkU h - 1) :=
    le_mul_of_one_le_left (by linarith) hu2
  nlinarith

/-- **Walk Key Inequality 2b (Weight Inflation Bound, `92S` §1):**
If `p'_B = p_B * λ^{a_B}` and `∑ p_B φ(a_B) ≤ η_{j-1} * |p| * R`, then
`|p'| ≤ (u^2 + η_{j-1} * R) * |p| ≤ u^3 * |p|`. -/
theorem walk_weight_inflation_bound {ι : Type*} (S : Finset ι) {h δ j : ℕ}
    (hh : 1 ≤ h) (hj : j ≤ h) {R : ℝ} (hR : 0 < R)
    (p a : ι → ℝ) (hp : ∀ B ∈ S, 0 ≤ p B)
    (hphi : ∑ B ∈ S, p B * walkPhi h δ (a B) ≤ walkEta h R j * (∑ B ∈ S, p B) * R) :
    (∑ B ∈ S, p B * (walkLam h δ) ^ (a B)) ≤
        ((walkU h) ^ 2 + walkEta h R j * R) * (∑ B ∈ S, p B) ∧
      ((walkU h) ^ 2 + walkEta h R j * R) * (∑ B ∈ S, p B) ≤
        (walkU h) ^ 3 * (∑ B ∈ S, p B) := by
  have hp_sum : 0 ≤ ∑ B ∈ S, p B := Finset.sum_nonneg hp
  have hstep1 :
      (∑ B ∈ S, p B * (walkLam h δ) ^ (a B)) ≤
        ((walkU h) ^ 2 + walkEta h R j * R) * (∑ B ∈ S, p B) := by
    calc
      ∑ B ∈ S, p B * (walkLam h δ) ^ (a B)
        ≤ ∑ B ∈ S, p B * ((walkU h) ^ 2 + walkPhi h δ (a B)) := by
            refine Finset.sum_le_sum fun B hB => ?_
            exact mul_le_mul_of_nonneg_left (walkLam_rpow_le_sq_add_phi h δ (a B)) (hp B hB)
      _ = (walkU h) ^ 2 * (∑ B ∈ S, p B) + ∑ B ∈ S, p B * walkPhi h δ (a B) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun B _ => by ring
      _ ≤ (walkU h) ^ 2 * (∑ B ∈ S, p B) + walkEta h R j * (∑ B ∈ S, p B) * R := by
            linarith
      _ = ((walkU h) ^ 2 + walkEta h R j * R) * (∑ B ∈ S, p B) := by ring
  exact ⟨hstep1, mul_le_mul_of_nonneg_right (walkU_sq_add_eta_mul_R_le_cube hh hj hR) hp_sum⟩

/-- **Walk Key Inequality 3 (Pointwise Splitting Inequality, `92S` §1):**
Whenever `g ≤ δ + g₁ + g₂`, `g₁ ≤ a_B`, `p_B ≥ 0`, and `p'_B = p_B * λ^{a_B}`,
`p_B * φ(g) ≤ (u^5 - u^2) * p_B + u^3 * p_B * φ(g₁) + u * p'_B * φ(g₂)`. -/
theorem walk_pointwise_split {h δ : ℕ} (hδ : 1 ≤ δ) {pB g g₁ g₂ aB : ℝ}
    (hpB : 0 ≤ pB) (hg : g ≤ (δ : ℝ) + g₁ + g₂) (hg₁ : g₁ ≤ aB) :
    pB * walkPhi h δ g ≤
      ((walkU h) ^ 5 - (walkU h) ^ 2) * pB +
        (walkU h) ^ 3 * pB * walkPhi h δ g₁ +
        walkU h * (pB * (walkLam h δ) ^ aB) * walkPhi h δ g₂ := by
  have hu1 : 1 ≤ walkU h := one_le_walkU h
  have hu0 : 0 ≤ walkU h := by linarith
  have hlam1 : 1 ≤ walkLam h δ := one_le_walkLam h δ
  have hlam0 : 0 < walkLam h δ := walkLam_pos h δ
  have hphi1 : 0 ≤ walkPhi h δ g₁ := walkPhi_nonneg h δ g₁
  have hphi2 : 0 ≤ walkPhi h δ g₂ := walkPhi_nonneg h δ g₂
  have h52 : 0 ≤ (walkU h) ^ 5 - (walkU h) ^ 2 := by
    have : (walkU h) ^ 2 ≤ (walkU h) ^ 5 := pow_le_pow_right₀ hu1 (by omega)
    linarith
  have hscalar :
      walkPhi h δ g ≤
        ((walkU h) ^ 5 - (walkU h) ^ 2) +
          (walkU h) ^ 3 * walkPhi h δ g₁ +
          walkU h * (walkLam h δ) ^ aB * walkPhi h δ g₂ := by
    unfold walkPhi
    refine max_le ?_ ?_
    · have hpow_g : (walkLam h δ) ^ g ≤ walkU h * (walkLam h δ) ^ g₁ * (walkLam h δ) ^ g₂ := by
        calc
          (walkLam h δ) ^ g
            ≤ (walkLam h δ) ^ ((δ : ℝ) + g₁ + g₂) :=
                Real.rpow_le_rpow_of_exponent_le hlam1 hg
          _ = (walkLam h δ) ^ (δ : ℝ) * (walkLam h δ) ^ g₁ * (walkLam h δ) ^ g₂ := by
                rw [Real.rpow_add hlam0, Real.rpow_add hlam0]
          _ = walkU h * (walkLam h δ) ^ g₁ * (walkLam h δ) ^ g₂ := by
                rw [walkLam_rpow_delta hδ]
      have hg1_bound : (walkLam h δ) ^ g₁ ≤ (walkU h) ^ 2 + walkPhi h δ g₁ :=
        walkLam_rpow_le_sq_add_phi h δ g₁
      have hg2_bound : (walkLam h δ) ^ g₂ ≤ (walkU h) ^ 2 + walkPhi h δ g₂ :=
        walkLam_rpow_le_sq_add_phi h δ g₂
      have hlam_g1_a : (walkLam h δ) ^ g₁ ≤ (walkLam h δ) ^ aB :=
        Real.rpow_le_rpow_of_exponent_le hlam1 hg₁
      have hlam_g1_pos : 0 ≤ (walkLam h δ) ^ g₁ := le_of_lt (Real.rpow_pos_of_pos hlam0 _)
      have hstepA :
          walkU h * (walkLam h δ) ^ g₁ * (walkLam h δ) ^ g₂ ≤
            walkU h * (walkLam h δ) ^ g₁ * ((walkU h) ^ 2 + walkPhi h δ g₂) := by
        exact mul_le_mul_of_nonneg_left hg2_bound (mul_nonneg hu0 hlam_g1_pos)
      have hstepB :
          walkU h * (walkLam h δ) ^ g₁ * (walkU h) ^ 2 ≤
            (walkU h) ^ 3 * ((walkU h) ^ 2 + walkPhi h δ g₁) := by
        have : walkU h * (walkLam h δ) ^ g₁ * (walkU h) ^ 2 =
            (walkU h) ^ 3 * (walkLam h δ) ^ g₁ := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hg1_bound (pow_nonneg hu0 3)
      have hstepC :
          walkU h * (walkLam h δ) ^ g₁ * walkPhi h δ g₂ ≤
            walkU h * (walkLam h δ) ^ aB * walkPhi h δ g₂ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_g1_a hu0) hphi2
      calc
        (walkLam h δ) ^ g - (walkU h) ^ 2
          ≤ walkU h * (walkLam h δ) ^ g₁ * (walkLam h δ) ^ g₂ - (walkU h) ^ 2 :=
              sub_le_sub_right hpow_g _
        _ ≤ walkU h * (walkLam h δ) ^ g₁ * ((walkU h) ^ 2 + walkPhi h δ g₂) - (walkU h) ^ 2 :=
              sub_le_sub_right hstepA _
        _ = (walkU h * (walkLam h δ) ^ g₁ * (walkU h) ^ 2 - (walkU h) ^ 2) +
              walkU h * (walkLam h δ) ^ g₁ * walkPhi h δ g₂ := by ring
        _ ≤ ((walkU h) ^ 3 * ((walkU h) ^ 2 + walkPhi h δ g₁) - (walkU h) ^ 2) +
              walkU h * (walkLam h δ) ^ aB * walkPhi h δ g₂ :=
              add_le_add (sub_le_sub_right hstepB _) hstepC
        _ = ((walkU h) ^ 5 - (walkU h) ^ 2) + (walkU h) ^ 3 * walkPhi h δ g₁ +
              walkU h * (walkLam h δ) ^ aB * walkPhi h δ g₂ := by ring
    · have ha_pos : 0 ≤ (walkLam h δ) ^ aB := le_of_lt (Real.rpow_pos_of_pos hlam0 _)
      positivity
  have hmul := mul_le_mul_of_nonneg_left hscalar hpB
  linarith

/-- **Walk Key Inequality 4 (Exact Recurrence, `92S` §1):**
`(u^4 - 1) / (6 h R) + u^4 * η_j = η_{j+1}`. -/
theorem walkEta_recurrence (h : ℕ) (R : ℝ) (j : ℕ) :
    ((walkU h) ^ 4 - 1) / (6 * (h : ℝ) * R) + (walkU h) ^ 4 * walkEta h R j =
      walkEta h R (j + 1) := by
  unfold walkEta
  have hpow : (walkU h) ^ (4 * (j + 1)) = (walkU h) ^ 4 * (walkU h) ^ (4 * j) := by
    rw [show 4 * (j + 1) = 4 + 4 * j by omega, pow_add]
  rw [hpow, ← mul_div_assoc, ← add_div]
  congr 1
  ring

/-- **Walk Key Inequality 5a (Terminal Rate Bound, `92S` §1):**
`η_h * r ≤ 1 / (12 h)` whenever `h ≥ 1`, `r > 0`, and `2 * r ≤ R`. -/
theorem walkEta_h_mul_r_le {h : ℕ} (hh : 1 ≤ h) {r R : ℝ} (hr : 0 < r) (hR : 2 * r ≤ R) :
    walkEta h R h * r ≤ 1 / (12 * (h : ℝ)) := by
  unfold walkEta
  rw [walkU_pow_four_h hh]
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hRpos : 0 < R := by linarith
  have h1 : ((2 : ℝ) - 1) / (6 * (h : ℝ) * R) * r = r / (6 * (h : ℝ) * R) := by ring
  rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Walk Key Inequality 5b (Terminal Gap, `92S` §1):**
`2^w / (12 h) < 2^w - u^2` for all `2 ≤ h ≤ w`. -/
theorem walk_terminal_gap {h w : ℕ} (hh : 2 ≤ h) (hhw : h ≤ w) :
    (2 : ℝ) ^ w / (12 * (h : ℝ)) < (2 : ℝ) ^ w - (walkU h) ^ 2 := by
  have hh1 : 1 ≤ h := by omega
  have hu2 : (walkU h) ^ 2 < 2 := walkU_sq_lt_two hh1
  have hw2 : 2 ≤ w := by omega
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ w := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hw2
    linarith
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hfrac : (2 : ℝ) ^ w / (12 * (h : ℝ)) ≤ (2 : ℝ) ^ w / 24 := by
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  linarith

/-- **Walk Key Inequality 5c (Terminal Contradiction, `92S` §1):**
For `2 ≤ h ≤ w`, `r > 0`, `2 * r ≤ R`, it is impossible that `2^w - u^2 ≤ η_h * 2^w * r`. -/
theorem walk_terminal_contradiction {h w : ℕ} (hh : 2 ≤ h) (hhw : h ≤ w)
    {r R : ℝ} (hr : 0 < r) (hR : 2 * r ≤ R) :
    ¬ ((2 : ℝ) ^ w - (walkU h) ^ 2 ≤ walkEta h R h * (2 : ℝ) ^ w * r) := by
  intro hle
  have hrate := walkEta_h_mul_r_le (by omega : 1 ≤ h) hr hR
  have hgap := walk_terminal_gap hh hhw
  have h2w : (0 : ℝ) ≤ (2 : ℝ) ^ w := by positivity
  have hrhs : walkEta h R h * (2 : ℝ) ^ w * r ≤ (2 : ℝ) ^ w / (12 * (h : ℝ)) := by
    calc
      walkEta h R h * (2 : ℝ) ^ w * r
        = (walkEta h R h * r) * (2 : ℝ) ^ w := by ring
      _ ≤ (1 / (12 * (h : ℝ))) * (2 : ℝ) ^ w := mul_le_mul_of_nonneg_right hrate h2w
      _ = (2 : ℝ) ^ w / (12 * (h : ℝ)) := by ring
  linarith

/-! ### Exact `92S` §1 Parameter Arithmetic (`r`, `R`, `ν`, `K`, and `h^6 w^4 > 2^{-11} L μ / β`) -/

/-- Step-width threshold `δ = ⌈(h + 2) w / μ⌉` (`92S` §1 line 23). -/
noncomputable def walkDelta (h w : ℕ) (μ : ℝ) : ℕ :=
  Nat.ceil (((h + 2 : ℕ) : ℝ) * (w : ℝ) / μ)

/-- Target rank threshold `r = 4 h w δ` (`92S` §1 line 23). -/
def walkRSmall (h w δ : ℕ) : ℕ := 4 * h * w * δ

/-- Closure-step budget `R = 2 β r` (`92S` §1 line 23). -/
def walkRBig (β r : ℕ) : ℕ := 2 * β * r

/-- Weight-violation threshold `ν = δ / (3 h R)` (`92S` §1 line 24). -/
noncomputable def walkNu (h δ R : ℕ) : ℝ := (δ : ℝ) / (3 * (h : ℝ) * (R : ℝ))

/-- Preparation iteration cap `K = 96 β h^3 w^2` (`92S` §1 line 24). -/
def walkK (h w β : ℕ) : ℕ := 96 * β * h ^ 3 * w ^ 2

/-- Exact identity `K = r / (ν * δ)` (`92S` §1 line 24). -/
theorem walkK_eq_r_div_nu_delta {h w δ β : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (hδ : 1 ≤ δ) (hβ : 1 ≤ β) :
    (walkK h w β : ℝ) =
      (walkRSmall h w δ : ℝ) /
        (walkNu h δ (walkRBig β (walkRSmall h w δ)) * (δ : ℝ)) := by
  unfold walkK walkRSmall walkRBig walkNu
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hw0 : (w : ℝ) ≠ 0 := by exact_mod_cast (by omega : w ≠ 0)
  have hδ0 : (δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : δ ≠ 0)
  have hβ0 : (β : ℝ) ≠ 0 := by exact_mod_cast (by omega : β ≠ 0)
  push_cast
  field_simp
  ring

/-- `r ≤ 9 h^2 w^2 / μ` for `2 ≤ h ≤ w` and `0 < μ ≤ 1` (`92S` §1 line 26). -/
theorem walkRSmall_le_nine {h w : ℕ} (hh : 2 ≤ h) (hhw : h ≤ w) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    (walkRSmall h w (walkDelta h w μ) : ℝ) ≤ 9 * (h : ℝ) ^ 2 * (w : ℝ) ^ 2 / μ := by
  unfold walkRSmall walkDelta
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (le_trans hh hhw)
  have hnonneg : 0 ≤ ((h + 2 : ℕ) : ℝ) * (w : ℝ) / μ := by positivity
  have hceil : (Nat.ceil (((h + 2 : ℕ) : ℝ) * (w : ℝ) / μ) : ℝ) <
      ((h + 2 : ℕ) : ℝ) * (w : ℝ) / μ + 1 := Nat.ceil_lt_add_one hnonneg
  have h1 : (1 : ℝ) ≤ (h : ℝ) * (w : ℝ) / (4 * μ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : ((h + 2 : ℕ) : ℝ) * (w : ℝ) / μ ≤ 2 * (h : ℝ) * (w : ℝ) / μ := by
    have : ((h + 2 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by push_cast; linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (le_of_lt hμ0)
  have hδ : (Nat.ceil (((h + 2 : ℕ) : ℝ) * (w : ℝ) / μ) : ℝ) ≤
      9 / 4 * ((h : ℝ) * (w : ℝ) / μ) := by
    have : 2 * (h : ℝ) * (w : ℝ) / μ + (h : ℝ) * (w : ℝ) / (4 * μ) =
        9 / 4 * ((h : ℝ) * (w : ℝ) / μ) := by ring
    linarith
  have h4hw : 0 ≤ 4 * (h : ℝ) * (w : ℝ) := by positivity
  calc
    ((4 * h * w * Nat.ceil (((h + 2 : ℕ) : ℝ) * (w : ℝ) / μ) : ℕ) : ℝ)
      = 4 * (h : ℝ) * (w : ℝ) * (Nat.ceil (((h + 2 : ℕ) : ℝ) * (w : ℝ) / μ) : ℝ) := by
          push_cast; ring
    _ ≤ 4 * (h : ℝ) * (w : ℝ) * (9 / 4 * ((h : ℝ) * (w : ℝ) / μ)) :=
          mul_le_mul_of_nonneg_left hδ h4hw
    _ = 9 * (h : ℝ) ^ 2 * (w : ℝ) ^ 2 / μ := by ring

/-- **Exact Parameter Exponent Lower Bound (`92S` §1 line 26):**
From `L < r * (2 * h * (K + 1) + b₀)` with `2 ≤ h ≤ w`, `1 ≤ β`, `0 < μ ≤ 1`, and `b₀ ≤ 6`,
we obtain `h^6 * w^4 > 2^{-11} * L * μ / β`. -/
theorem walk_room_lt_imp_exponent_lb {h w β b₀ L : ℕ} (hh : 2 ≤ h) (hhw : h ≤ w)
    (hβ : 1 ≤ β) (hb₀ : b₀ ≤ 6) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hL : L < walkRSmall h w (walkDelta h w μ) * (2 * h * (walkK h w β + 1) + b₀)) :
    (2 : ℝ) ^ (-(11 : ℤ)) * (L : ℝ) * μ / (β : ℝ) < (h : ℝ) ^ 6 * (w : ℝ) ^ 4 := by
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (le_trans hh hhw)
  have hβR : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  have hb₀R : (b₀ : ℝ) ≤ 6 := by exact_mod_cast hb₀
  have hr : (walkRSmall h w (walkDelta h w μ) : ℝ) ≤ 9 * (h : ℝ) ^ 2 * (w : ℝ) ^ 2 / μ :=
    walkRSmall_le_nine hh hhw hμ0 hμ1
  have hLreal :
      (L : ℝ) < (walkRSmall h w (walkDelta h w μ) : ℝ) *
        (2 * (h : ℝ) * ((walkK h w β : ℝ) + 1) + (b₀ : ℝ)) := by
    exact_mod_cast hL
  have hhw_big : 2 * (h : ℝ) + (b₀ : ℝ) ≤ (β : ℝ) * (h : ℝ) ^ 4 * (w : ℝ) ^ 2 := by
    have h2 : (4 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
    have h3 : (8 : ℝ) ≤ (h : ℝ) ^ 3 := by nlinarith
    have h4 : (8 : ℝ) * (h : ℝ) ≤ (h : ℝ) ^ 4 := by nlinarith
    have hw2 : (4 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
    have hbase : 2 * (h : ℝ) + 6 ≤ (h : ℝ) ^ 4 * (w : ℝ) ^ 2 := by nlinarith
    have hprod : (h : ℝ) ^ 4 * (w : ℝ) ^ 2 ≤ (β : ℝ) * (h : ℝ) ^ 4 * (w : ℝ) ^ 2 := by
      nlinarith
    linarith
  have hKterm :
      2 * (h : ℝ) * ((walkK h w β : ℝ) + 1) + (b₀ : ℝ) ≤
        193 * (β : ℝ) * (h : ℝ) ^ 4 * (w : ℝ) ^ 2 := by
    unfold walkK
    push_cast
    linarith
  have hKnonneg : 0 ≤ 2 * (h : ℝ) * ((walkK h w β : ℝ) + 1) + (b₀ : ℝ) := by positivity
  have hLbound :
      (L : ℝ) < (9 * (h : ℝ) ^ 2 * (w : ℝ) ^ 2 / μ) *
        (193 * (β : ℝ) * (h : ℝ) ^ 4 * (w : ℝ) ^ 2) := by
    calc
      (L : ℝ) < (walkRSmall h w (walkDelta h w μ) : ℝ) *
          (2 * (h : ℝ) * ((walkK h w β : ℝ) + 1) + (b₀ : ℝ)) := hLreal
      _ ≤ (9 * (h : ℝ) ^ 2 * (w : ℝ) ^ 2 / μ) *
          (2 * (h : ℝ) * ((walkK h w β : ℝ) + 1) + (b₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right hr hKnonneg
      _ ≤ (9 * (h : ℝ) ^ 2 * (w : ℝ) ^ 2 / μ) *
          (193 * (β : ℝ) * (h : ℝ) ^ 4 * (w : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hKterm (by positivity)
  have hsimp :
      (9 * (h : ℝ) ^ 2 * (w : ℝ) ^ 2 / μ) * (193 * (β : ℝ) * (h : ℝ) ^ 4 * (w : ℝ) ^ 2) =
        1737 * ((β : ℝ) / μ) * ((h : ℝ) ^ 6 * (w : ℝ) ^ 4) := by
    ring
  rw [hsimp] at hLbound
  have hmul : (L : ℝ) * (μ / (β : ℝ)) < 1737 * ((h : ℝ) ^ 6 * (w : ℝ) ^ 4) := by
    have hpos : 0 < μ / (β : ℝ) := by positivity
    have hlt := mul_lt_mul_of_pos_right hLbound hpos
    have hcancel : 1737 * ((β : ℝ) / μ) * ((h : ℝ) ^ 6 * (w : ℝ) ^ 4) * (μ / (β : ℝ)) =
        1737 * ((h : ℝ) ^ 6 * (w : ℝ) ^ 4) := by
      have hμne : μ ≠ 0 := ne_of_gt hμ0
      have hβne : (β : ℝ) ≠ 0 := by linarith
      field_simp
    rwa [hcancel] at hlt
  have h2048 : (2 : ℝ) ^ (-(11 : ℤ)) = 1 / 2048 := by norm_num
  rw [h2048]
  have hpos64 : 0 < (h : ℝ) ^ 6 * (w : ℝ) ^ 4 := by positivity
  have hLHS : 1 / 2048 * (L : ℝ) * μ / (β : ℝ) = ((L : ℝ) * (μ / (β : ℝ))) / 2048 := by ring
  rw [hLHS]
  linarith

/-! ### Full Abstract Closure-Game Structure & Walk Induction Theorem (`92S` §1) -/

/-- Abstract closure-game instance encapsulating all hypotheses of `92S` §1:
product-lattice closure operator, bounded-depth proof DAG with target absorption,
good assignments with restriction/batching, and base-step inference batching. -/
structure ClosureGame (K₂ V₂ K₃ V₃ : Type*)
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    [Field K₃] [AddCommGroup V₃] [Module K₃ V₃] [Module.Finite K₃ V₃] where
  h : ℕ
  w : ℕ
  δ : ℕ
  β : ℕ
  b₀ : ℕ
  L_cap : ℕ
  hh : 2 ≤ h
  hhw : h ≤ w
  hδ : 1 ≤ δ
  hβ : 1 ≤ β
  hb₀ : 1 ≤ b₀
  cl : ProdLattice K₂ V₂ K₃ V₃ → ProdLattice K₂ V₂ K₃ V₃
  le_cl : ∀ X, jointDim X ≤ L_cap → X ≤ cl X
  dim_cl_le : ∀ X, jointDim X ≤ L_cap → jointDim (cl X) ≤ β * jointDim X
  cl_mono_of_le_cl : ∀ X Y, jointDim X ≤ L_cap → jointDim Y ≤ L_cap → X ≤ cl Y → cl X ≤ cl Y
  Line : Type
  lineFintype : Fintype Line
  lineDecEq : DecidableEq Line
  card_line_le : @Fintype.card Line lineFintype ≤ 2 ^ w
  H : Line → ProdLattice K₂ V₂ K₃ V₃
  dim_H_le : ∀ C, jointDim (H C) ≤ walkRSmall h w δ
  isTarget : Line → Prop
  dim_H_target : ∀ B, isTarget B → jointDim (H B) = walkRSmall h w δ
  root : Line
  H_root : H root = ⊥
  not_target_root : ¬ isTarget root
  isBaseLine : Line → Prop
  dagDepth : Line → ℕ
  dagDepth_root : dagDepth root = 0
  baseLine_of_depth_ge : ∀ C, ¬ isTarget C → 2 ^ h ≤ dagDepth C → isBaseLine C
  GoodAssgn : Type
  dom : GoodAssgn → ProdLattice K₂ V₂ K₃ V₃
  matchesLine : GoodAssgn → Line → Prop
  matchesPiece : GoodAssgn → Line → ProdLattice K₂ V₂ K₃ V₃ → Prop
  target_matches_full : ∀ ρ B, isTarget B → matchesLine ρ B → matchesPiece ρ B (H B)
  piece_downward : ∀ ρ B Q Q', Q' ≤ Q → matchesPiece ρ B Q → matchesPiece ρ B Q'
  baseLine_consistent : ∀ ρ C, matchesLine ρ C → ¬ isBaseLine C
  emptyAssgn : GoodAssgn
  dom_emptyAssgn : dom emptyAssgn = cl ⊥
  matches_root_empty : matchesLine emptyAssgn root
  exists_restrict : ∀ (ρ : GoodAssgn) (Z : ProdLattice K₂ V₂ K₃ V₃),
    jointDim Z ≤ L_cap → cl Z ≤ dom ρ →
    ∃ ρ' : GoodAssgn, dom ρ' = cl Z ∧
      (∀ C, H C ≤ cl Z → (matchesLine ρ' C ↔ matchesLine ρ C)) ∧
      (∀ B Q, Q ≤ cl Z → (matchesPiece ρ' B Q ↔ matchesPiece ρ B Q))
  batch_extend : ∀ (ρ : GoodAssgn) (X Y : ProdLattice K₂ V₂ K₃ V₃)
    (L : Finset (Line × ProdLattice K₂ V₂ K₃ V₃)),
    jointDim X ≤ L_cap → jointDim Y ≤ L_cap → X ≤ Y → dom ρ = cl X →
    (∀ pq ∈ L, isTarget pq.1 ∧ pq.2 ≤ H pq.1) →
    L.card ≤ 2 ^ ((h + 1) * w) →
    ∃ ρ' : GoodAssgn, dom ρ' = cl Y ∧
      (∀ C, H C ≤ cl X → (matchesLine ρ' C ↔ matchesLine ρ C)) ∧
      (∀ B Q, Q ≤ cl X → (matchesPiece ρ' B Q ↔ matchesPiece ρ B Q)) ∧
      (∀ pq ∈ L, matchesPiece ρ' pq.1 (pq.2 ⊓ cl Y) → relDim (pq.2 ⊓ cl Y) (cl X) ≤ δ)
  base_step_batch : ∀ (ρ : GoodAssgn) (X : ProdLattice K₂ V₂ K₃ V₃) (A : Line)
    (L : Finset (Line × ProdLattice K₂ V₂ K₃ V₃)),
    jointDim X + b₀ * walkRSmall h w δ ≤ L_cap →
    dom ρ = cl X → ¬ isTarget A → ¬ isBaseLine A → matchesLine ρ A →
    (∀ pq ∈ L, isTarget pq.1 ∧ pq.2 ≤ H pq.1) →
    L.card ≤ 2 ^ ((h + 1) * w) →
    ∃ (C : Line) (ρ' : GoodAssgn),
      dagDepth A + 1 ≤ dagDepth C ∧
      dom ρ' = cl (X ⊔ H C) ∧
      matchesLine ρ' C ∧
      (∀ B Q, Q ≤ cl X → (matchesPiece ρ' B Q ↔ matchesPiece ρ B Q)) ∧
      (∀ pq ∈ L, pq.2 ≤ cl (X ⊔ H C) → matchesPiece ρ' pq.1 pq.2 → relDim pq.2 (cl X) ≤ δ)

namespace ClosureGame

open scoped Classical

variable {K₂ V₂ K₃ V₃ : Type*}
  [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
  [Field K₃] [AddCommGroup V₃] [Module K₃ V₃] [Module.Finite K₃ V₃]

/-- Target-line finset of a closure game. -/
noncomputable def targets (G : ClosureGame K₂ V₂ K₃ V₃) : Finset G.Line :=
  (@Finset.univ G.Line G.lineFintype).filter G.isTarget

/-- Derived small rank `r = 4 h w δ`. -/
def r (G : ClosureGame K₂ V₂ K₃ V₃) : ℕ := walkRSmall G.h G.w G.δ

/-- Derived large budget `R = 2 β r`. -/
def R (G : ClosureGame K₂ V₂ K₃ V₃) : ℕ := walkRBig G.β G.r

/-- Derived preparation cap `K = 96 β h^3 w^2`. -/
def K (G : ClosureGame K₂ V₂ K₃ V₃) : ℕ := walkK G.h G.w G.β

/-- Derived weight-violation threshold `ν = δ / (3 h R)`. -/
noncomputable def ν (G : ClosureGame K₂ V₂ K₃ V₃) : ℝ := walkNu G.h G.δ G.R

/-- Amortized subspace cost `c(X) = d(X) / r - d(cl X) / R` (`92S` §1 line 30). -/
noncomputable def cost (G : ClosureGame K₂ V₂ K₃ V₃) (X : ProdLattice K₂ V₂ K₃ V₃) : ℝ :=
  (jointDim X : ℝ) / (G.r : ℝ) - (jointDim (G.cl X) : ℝ) / (G.R : ℝ)

/-- Filtered finset of matched pieces of target `B` inside `P`. -/
noncomputable def matchedPieces (G : ClosureGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (P : ProdLattice K₂ V₂ K₃ V₃) (B : G.Line) :
    Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃) :=
  L.filter (fun pq => pq.1 = B ∧ pq.2 ≤ P ∧ G.matchesPiece ρ B pq.2)

theorem mem_matchedPieces {G : ClosureGame K₂ V₂ K₃ V₃} {ρ : G.GoodAssgn}
    {L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃)}
    {P : ProdLattice K₂ V₂ K₃ V₃} {B : G.Line}
    {pq : G.Line × ProdLattice K₂ V₂ K₃ V₃} :
    pq ∈ G.matchedPieces ρ L P B ↔
      pq ∈ L ∧ pq.1 = B ∧ pq.2 ≤ P ∧ G.matchesPiece ρ B pq.2 :=
  Finset.mem_filter

/-- Maximum matched piece gain `g_B(P | U)` over a piece list `L` (`92S` §1 line 36). -/
noncomputable def gain (G : ClosureGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U P : ProdLattice K₂ V₂ K₃ V₃) (B : G.Line) : ℕ :=
  (G.matchedPieces ρ L P B).sup (fun pq => relDim pq.2 U)

theorem r_pos (G : ClosureGame K₂ V₂ K₃ V₃) : 0 < G.r := by
  unfold r walkRSmall
  have hh0 : 0 < G.h := by have := G.hh; omega
  have hw0 : 0 < G.w := by have := G.hh; have := G.hhw; omega
  have hδ0 : 0 < G.δ := by have := G.hδ; omega
  positivity

theorem R_pos (G : ClosureGame K₂ V₂ K₃ V₃) : 0 < G.R := by
  unfold R walkRBig
  have hβ0 : 0 < G.β := by have := G.hβ; omega
  have hr0 := G.r_pos
  positivity

theorem K_pos (G : ClosureGame K₂ V₂ K₃ V₃) : 0 < G.K := by
  unfold K walkK
  have hh0 : 0 < G.h := by have := G.hh; omega
  have hw0 : 0 < G.w := by have := G.hh; have := G.hhw; omega
  have hβ0 : 0 < G.β := by have := G.hβ; omega
  positivity

theorem two_r_le_R (G : ClosureGame K₂ V₂ K₃ V₃) : 2 * (G.r : ℝ) ≤ (G.R : ℝ) := by
  unfold R walkRBig
  have hβ : (1 : ℝ) ≤ (G.β : ℝ) := by exact_mod_cast G.hβ
  have hr : (0 : ℝ) ≤ (G.r : ℝ) := by positivity
  push_cast
  nlinarith

theorem cl_bot_eq_bot (G : ClosureGame K₂ V₂ K₃ V₃) : G.cl ⊥ = ⊥ := by
  have hdim : jointDim (G.cl ⊥) ≤ G.β * jointDim (⊥ : ProdLattice K₂ V₂ K₃ V₃) :=
    G.dim_cl_le ⊥ (by simp)
  rw [jointDim_bot, mul_zero] at hdim
  exact (eq_of_le_of_jointDim_eq bot_le (by rw [jointDim_bot]; omega)).symm

/-- `d(X) ≤ 2 * r * c(X)` whenever `d(X) ≤ L_cap` (`92S` §1 line 30). -/
theorem jointDim_le_two_r_mul_cost (G : ClosureGame K₂ V₂ K₃ V₃)
    {X : ProdLattice K₂ V₂ K₃ V₃} (hX : jointDim X ≤ G.L_cap) :
    (jointDim X : ℝ) ≤ 2 * (G.r : ℝ) * G.cost X := by
  unfold cost R walkRBig
  have hrpos : (0 : ℝ) < (G.r : ℝ) := by exact_mod_cast G.r_pos
  have hβpos : (0 : ℝ) < (G.β : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by have := G.hβ; omega))
  have hdim : (jointDim (G.cl X) : ℝ) ≤ (G.β : ℝ) * (jointDim X : ℝ) := by
    exact_mod_cast G.dim_cl_le X hX
  have hdiv : (jointDim (G.cl X) : ℝ) / ((2 * G.β * G.r : ℕ) : ℝ) ≤
      (jointDim X : ℝ) / (2 * (G.r : ℝ)) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdiff : (jointDim X : ℝ) / (2 * (G.r : ℝ)) ≤
      (jointDim X : ℝ) / (G.r : ℝ) - (jointDim (G.cl X) : ℝ) / ((2 * G.β * G.r : ℕ) : ℝ) := by
    have : (jointDim X : ℝ) / (G.r : ℝ) - (jointDim X : ℝ) / (2 * (G.r : ℝ)) =
        (jointDim X : ℝ) / (2 * (G.r : ℝ)) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 2 * (G.r : ℝ))
  have hcancel : 2 * (G.r : ℝ) * ((jointDim X : ℝ) / (2 * (G.r : ℝ))) = (jointDim X : ℝ) := by
    field_simp
  linarith

theorem cost_sup_H_le (G : ClosureGame K₂ V₂ K₃ V₃)
    {X : ProdLattice K₂ V₂ K₃ V₃} (C : G.Line)
    (hX : jointDim X ≤ G.L_cap) (hXC : jointDim (X ⊔ G.H C) ≤ G.L_cap) :
    G.cost (X ⊔ G.H C) ≤
      G.cost X + 1 - (relDim (G.cl (X ⊔ G.H C)) (G.cl X) : ℝ) / (G.R : ℝ) := by
  unfold cost
  have hrpos : (0 : ℝ) < (G.r : ℝ) := by exact_mod_cast G.r_pos
  have hRpos : (0 : ℝ) < (G.R : ℝ) := by exact_mod_cast G.R_pos
  have hcl_le : G.cl X ≤ G.cl (X ⊔ G.H C) :=
    G.cl_mono_of_le_cl X (X ⊔ G.H C) hX hXC (le_sup_left.trans (G.le_cl _ hXC))
  have hrel : relDim (G.cl (X ⊔ G.H C)) (G.cl X) =
      jointDim (G.cl (X ⊔ G.H C)) - jointDim (G.cl X) := relDim_of_le hcl_le
  have hdim_cl : (jointDim (G.cl (X ⊔ G.H C)) : ℝ) =
      (jointDim (G.cl X) : ℝ) + (relDim (G.cl (X ⊔ G.H C)) (G.cl X) : ℝ) := by
    have hle := jointDim_mono hcl_le
    rw [hrel]
    have : jointDim (G.cl X) + (jointDim (G.cl (X ⊔ G.H C)) - jointDim (G.cl X)) =
        jointDim (G.cl (X ⊔ G.H C)) := by omega
    exact_mod_cast this.symm
  have hdim_sup : (jointDim (X ⊔ G.H C) : ℝ) ≤ (jointDim X : ℝ) + (G.r : ℝ) := by
    have h1 := jointDim_sup_le X (G.H C)
    have h2 := G.dim_H_le C
    change jointDim (G.H C) ≤ G.r at h2
    exact_mod_cast le_trans h1 (Nat.add_le_add_left h2 _)
  have hdiv1 : (jointDim (X ⊔ G.H C) : ℝ) / (G.r : ℝ) ≤ (jointDim X : ℝ) / (G.r : ℝ) + 1 := by
    rw [div_le_iff₀ hrpos]
    have : ((jointDim X : ℝ) / (G.r : ℝ) + 1) * (G.r : ℝ) = (jointDim X : ℝ) + (G.r : ℝ) := by
      field_simp
    linarith
  have hdiv2 : (jointDim (G.cl (X ⊔ G.H C)) : ℝ) / (G.R : ℝ) =
      (jointDim (G.cl X) : ℝ) / (G.R : ℝ) + (relDim (G.cl (X ⊔ G.H C)) (G.cl X) : ℝ) / (G.R : ℝ) := by
    rw [hdim_cl, add_div]
  linarith

theorem gain_le_relDim (G : ClosureGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U P : ProdLattice K₂ V₂ K₃ V₃) (B : G.Line) :
    G.gain ρ L U P B ≤ relDim P U := by
  unfold gain
  refine Finset.sup_le fun pq hpq => ?_
  have hpq' := (mem_matchedPieces.mp hpq).2
  exact relDim_mono_left U hpq'.2.1

theorem le_gain_of_mem (G : ClosureGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U P : ProdLattice K₂ V₂ K₃ V₃) {B : G.Line} {Q : ProdLattice K₂ V₂ K₃ V₃}
    (hmem : (B, Q) ∈ L) (hQP : Q ≤ P) (hmatch : G.matchesPiece ρ B Q) :
    relDim Q U ≤ G.gain ρ L U P B := by
  unfold gain
  have hfilt : (B, Q) ∈ G.matchedPieces ρ L P B :=
    mem_matchedPieces.mpr ⟨hmem, rfl, hQP, hmatch⟩
  rw [← Finset.insert_eq_of_mem hfilt, Finset.sup_insert]
  exact le_sup_left

theorem gain_mono_P (G : ClosureGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U : ProdLattice K₂ V₂ K₃ V₃) {P₁ P₂ : ProdLattice K₂ V₂ K₃ V₃} (hP : P₁ ≤ P₂)
    (B : G.Line) : G.gain ρ L U P₁ B ≤ G.gain ρ L U P₂ B := by
  unfold gain
  refine Finset.sup_mono ?_
  intro pq hpq
  rw [mem_matchedPieces] at hpq ⊢
  exact ⟨hpq.1, hpq.2.1, hpq.2.2.1.trans hP, hpq.2.2.2⟩

theorem exists_maximizing_piece (G : ClosureGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U P : ProdLattice K₂ V₂ K₃ V₃) (B : G.Line)
    (hpos : 0 < G.gain ρ L U P B) :
    ∃ Q, (B, Q) ∈ L ∧ Q ≤ P ∧ G.matchesPiece ρ B Q ∧ relDim Q U = G.gain ρ L U P B := by
  have hSne : (G.matchedPieces ρ L P B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : G.gain ρ L U P B = 0 := by
      unfold gain
      rw [hempty, Finset.sup_empty]
      rfl
    omega
  obtain ⟨pq, hpq, hsup⟩ :=
    Finset.exists_mem_eq_sup (G.matchedPieces ρ L P B) hSne (fun pq => relDim pq.2 U)
  have hpq' := mem_matchedPieces.mp hpq
  rcases pq with ⟨B', Q⟩
  dsimp at hpq' hsup
  rcases hpq' with ⟨hmem, rfl, hQP, hmatch⟩
  exact ⟨Q, hmem, hQP, hmatch, hsup.symm⟩

/-- Weighted intersection potential `Φ(Y) = ∑_{B ∈ targets} p_B * d(H_B ⊓ cl Y)` for Preparation. -/
private noncomputable def prepPotential (G : ClosureGame K₂ V₂ K₃ V₃)
    (p : G.Line → ℝ) (Y : ProdLattice K₂ V₂ K₃ V₃) : ℝ :=
  ∑ B ∈ G.targets, p B * (jointDim (G.H B ⊓ G.cl Y) : ℝ)

private lemma prepPotential_le (G : ClosureGame K₂ V₂ K₃ V₃) (p : G.Line → ℝ)
    (hp : ∀ B ∈ G.targets, 0 ≤ p B) (Y : ProdLattice K₂ V₂ K₃ V₃) :
    G.prepPotential p Y ≤ (G.r : ℝ) * (∑ B ∈ G.targets, p B) := by
  unfold prepPotential
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B hB => ?_
  have hle : (jointDim (G.H B ⊓ G.cl Y) : ℝ) ≤ (G.r : ℝ) := by
    have h1 := jointDim_inf_le_left (G.H B) (G.cl Y)
    have h2 := G.dim_H_le B
    change jointDim (G.H B) ≤ G.r at h2
    exact_mod_cast le_trans h1 h2
  rw [mul_comm (G.r : ℝ)]
  exact mul_le_mul_of_nonneg_left hle (hp B hB)

/-- **Preparation Lemma (`92S` §1 lines 30–34):**
Given `X` with `c(X) ≤ (h - 1) * (K + 1)` and nonnegative target weights `p`, under the room
budget `r * (2 * h * (K + 1) + b₀) ≤ L_cap`, there exists `Y ≥ X` with `jointDim Y ≤ L_cap`
and `c(Y) ≤ c(X) + K` such that for every line `C`:
- `d(cl (Y ⊔ H C) | cl Y) ≤ R`, and
- `∑_{B ∈ targets, d(H B ⊓ cl (Y ⊔ H C) | cl Y) ≥ δ} p B ≤ ν * |p|`. -/
theorem prepare (G : ClosureGame K₂ V₂ K₃ V₃)
    (hRoom : G.r * (2 * G.h * (G.K + 1) + G.b₀) ≤ G.L_cap)
    {X : ProdLattice K₂ V₂ K₃ V₃} (hXdim : jointDim X ≤ G.L_cap)
    (hXcost : G.cost X ≤ ((G.h - 1 : ℕ) : ℝ) * ((G.K : ℝ) + 1))
    (p : G.Line → ℝ) (hp : ∀ B ∈ G.targets, 0 ≤ p B) :
    ∃ Y : ProdLattice K₂ V₂ K₃ V₃,
      X ≤ Y ∧
      jointDim Y ≤ G.L_cap ∧
      G.cost Y ≤ G.cost X + (G.K : ℝ) ∧
      (∀ C : G.Line, jointDim (Y ⊔ G.H C) ≤ G.L_cap) ∧
      (∀ C : G.Line, relDim (G.cl (Y ⊔ G.H C)) (G.cl Y) ≤ G.R) ∧
      (∀ C : G.Line,
        (∑ B ∈ G.targets.filter (fun B => G.δ ≤ relDim (G.H B ⊓ G.cl (Y ⊔ G.H C)) (G.cl Y)),
          p B) ≤ G.ν * (∑ B ∈ G.targets, p B)) := by
  -- Strong induction on the remaining dimension `d(⊤) - d(cl Y)` with weight-violation count `t`.
  have hmain :
      ∀ (rem : ℕ) (Y : ProdLattice K₂ V₂ K₃ V₃) (t : ℕ),
        jointDim (⊤ : ProdLattice K₂ V₂ K₃ V₃) - jointDim (G.cl Y) ≤ rem →
        X ≤ Y →
        jointDim Y ≤ G.L_cap →
        G.cost Y ≤ G.cost X + (t : ℝ) →
        t ≤ G.K →
        (t : ℝ) * (G.ν * (G.δ : ℝ) * (∑ B ∈ G.targets, p B)) ≤ G.prepPotential p Y →
        (0 < t → (t : ℝ) * (G.ν * (G.δ : ℝ) * (∑ B ∈ G.targets, p B)) < G.prepPotential p Y) →
        ∃ Y' : ProdLattice K₂ V₂ K₃ V₃,
          X ≤ Y' ∧
          jointDim Y' ≤ G.L_cap ∧
          G.cost Y' ≤ G.cost X + (G.K : ℝ) ∧
          (∀ C : G.Line, jointDim (Y' ⊔ G.H C) ≤ G.L_cap) ∧
          (∀ C : G.Line, relDim (G.cl (Y' ⊔ G.H C)) (G.cl Y') ≤ G.R) ∧
          (∀ C : G.Line,
            (∑ B ∈ G.targets.filter (fun B => G.δ ≤ relDim (G.H B ⊓ G.cl (Y' ⊔ G.H C)) (G.cl Y')),
              p B) ≤ G.ν * (∑ B ∈ G.targets, p B)) := by
    intro rem
    induction rem with
    | zero =>
      intro Y t hrem hXY hYdim hYcost htK _ _
      have htop_eq : G.cl Y = ⊤ :=
        eq_of_le_of_jointDim_eq le_top (by
          have := jointDim_mono (le_top : G.cl Y ≤ ⊤)
          omega)
      have hY_cost_le : G.cost Y ≤ G.cost X + (G.K : ℝ) := by
        have htR : (t : ℝ) ≤ (G.K : ℝ) := by exact_mod_cast htK
        linarith
      have hYC_dim : ∀ C : G.Line, jointDim (Y ⊔ G.H C) ≤ G.L_cap := by
        intro C
        have hY_dim_bound : (jointDim Y : ℝ) ≤ 2 * (G.r : ℝ) * G.cost Y :=
          G.jointDim_le_two_r_mul_cost hYdim
        have hcost_h : G.cost Y ≤ (G.h : ℝ) * ((G.K : ℝ) + 1) := by
          have hh1 : ((G.h - 1 : ℕ) : ℝ) + 1 = (G.h : ℝ) := by
            have := G.hh; rw [Nat.cast_sub (by omega : 1 ≤ G.h), Nat.cast_one]; ring
          nlinarith
        have hY_nat : jointDim Y ≤ 2 * G.h * (G.K + 1) * G.r := by
          have h1 : (jointDim Y : ℝ) ≤ (2 * G.h * (G.K + 1) * G.r : ℕ) := by
            push_cast
            have hrpos : (0 : ℝ) ≤ (G.r : ℝ) := by positivity
            nlinarith
          exact_mod_cast h1
        have hHC := G.dim_H_le C
        change jointDim (G.H C) ≤ G.r at hHC
        have hb1 := G.hb₀
        have hsup := jointDim_sup_le Y (G.H C)
        have hle1 : 2 * G.h * (G.K + 1) * G.r + G.r ≤ G.r * (2 * G.h * (G.K + 1) + G.b₀) := by
          have : G.r ≤ G.r * G.b₀ := Nat.le_mul_of_pos_right G.r (by omega)
          nlinarith
        omega
      refine ⟨Y, hXY, hYdim, hY_cost_le, hYC_dim, ?_, ?_⟩
      · intro C
        rw [htop_eq, relDim_eq_sup_sub, sup_top_eq, Nat.sub_self]
        exact Nat.zero_le _
      · intro C
        have hfilt :
            G.targets.filter (fun B => G.δ ≤ relDim (G.H B ⊓ G.cl (Y ⊔ G.H C)) (G.cl Y)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro B _
          rw [htop_eq, relDim_eq_sup_sub, sup_top_eq, Nat.sub_self]
          have := G.hδ
          omega
        rw [hfilt, Finset.sum_empty]
        exact mul_nonneg (by unfold ν walkNu; positivity) (Finset.sum_nonneg hp)
    | succ rem ih =>
      intro Y t hrem hXY hYdim hYcost htK hpot_le hpot_lt
      have hY_cost_le : G.cost Y ≤ G.cost X + (G.K : ℝ) := by
        have htR : (t : ℝ) ≤ (G.K : ℝ) := by exact_mod_cast htK
        linarith
      have hYC_dim : ∀ C : G.Line, jointDim (Y ⊔ G.H C) ≤ G.L_cap := by
        intro C
        have hY_dim_bound : (jointDim Y : ℝ) ≤ 2 * (G.r : ℝ) * G.cost Y :=
          G.jointDim_le_two_r_mul_cost hYdim
        have hcost_h : G.cost Y ≤ (G.h : ℝ) * ((G.K : ℝ) + 1) := by
          have hh1 : ((G.h - 1 : ℕ) : ℝ) + 1 = (G.h : ℝ) := by
            have := G.hh; rw [Nat.cast_sub (by omega : 1 ≤ G.h), Nat.cast_one]; ring
          nlinarith
        have hY_nat : jointDim Y ≤ 2 * G.h * (G.K + 1) * G.r := by
          have h1 : (jointDim Y : ℝ) ≤ (2 * G.h * (G.K + 1) * G.r : ℕ) := by
            push_cast
            have hrpos : (0 : ℝ) ≤ (G.r : ℝ) := by positivity
            nlinarith
          exact_mod_cast h1
        have hHC := G.dim_H_le C
        change jointDim (G.H C) ≤ G.r at hHC
        have hb1 := G.hb₀
        have hsup := jointDim_sup_le Y (G.H C)
        have hle1 : 2 * G.h * (G.K + 1) * G.r + G.r ≤ G.r * (2 * G.h * (G.K + 1) + G.b₀) := by
          have : G.r ≤ G.r * G.b₀ := Nat.le_mul_of_pos_right G.r (by omega)
          nlinarith
        omega
      -- Case 1: Size violation `∃ C, R < d(cl (Y ⊔ H C) | cl Y)`.
      by_cases hsize : ∃ C : G.Line, G.R < relDim (G.cl (Y ⊔ G.H C)) (G.cl Y)
      · rcases hsize with ⟨C, hCsize⟩
        let Y' := Y ⊔ G.H C
        have hY'dim : jointDim Y' ≤ G.L_cap := hYC_dim C
        have hcl_le : G.cl Y ≤ G.cl Y' :=
          G.cl_mono_of_le_cl Y Y' hYdim hY'dim (le_sup_left.trans (G.le_cl Y' hY'dim))
        have hcl_lt : jointDim (G.cl Y) < jointDim (G.cl Y') := by
          have hrel := relDim_of_le hcl_le
          have hRpos := G.R_pos
          change G.R < relDim (G.cl Y') (G.cl Y) at hCsize
          omega
        have hrem' : jointDim (⊤ : ProdLattice K₂ V₂ K₃ V₃) - jointDim (G.cl Y') ≤ rem := by
          have htop_le := jointDim_mono (le_top : G.cl Y' ≤ ⊤)
          omega
        have hcost' : G.cost Y' ≤ G.cost X + (t : ℝ) := by
          have hstep := G.cost_sup_H_le C hYdim hY'dim
          have hRpos : (0 : ℝ) < (G.R : ℝ) := by exact_mod_cast G.R_pos
          have hgt1 : (1 : ℝ) < (relDim (G.cl Y') (G.cl Y) : ℝ) / (G.R : ℝ) := by
            rw [lt_div_iff₀ hRpos, one_mul]
            exact_mod_cast hCsize
          linarith
        have hpot_mono : G.prepPotential p Y ≤ G.prepPotential p Y' := by
          unfold prepPotential
          refine Finset.sum_le_sum fun B hB => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hp B hB)
          exact_mod_cast jointDim_mono (inf_le_inf_left (G.H B) hcl_le)
        exact ih Y' t hrem' (hXY.trans le_sup_left) hY'dim hcost' htK
          (hpot_le.trans hpot_mono) (fun ht0 => lt_of_lt_of_le (hpot_lt ht0) hpot_mono)
      · push Not at hsize
        -- Case 2: Weight violation `∃ C, ν |p| < ∑_{B : d(H B ⊓ cl (Y ⊔ H C) | cl Y) ≥ δ} p B`.
        by_cases hwt : ∃ C : G.Line,
            G.ν * (∑ B ∈ G.targets, p B) <
              ∑ B ∈ G.targets.filter (fun B => G.δ ≤ relDim (G.H B ⊓ G.cl (Y ⊔ G.H C)) (G.cl Y)),
                p B
        · rcases hwt with ⟨C, hCwt⟩
          let Y' := Y ⊔ G.H C
          have hY'dim : jointDim Y' ≤ G.L_cap := hYC_dim C
          have hcl_le : G.cl Y ≤ G.cl Y' :=
            G.cl_mono_of_le_cl Y Y' hYdim hY'dim (le_sup_left.trans (G.le_cl Y' hY'dim))
          let S := G.targets.filter (fun B => G.δ ≤ relDim (G.H B ⊓ G.cl Y') (G.cl Y))
          have hSne : S.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have h0 : (∑ B ∈ S, p B) = 0 := by rw [hempty, Finset.sum_empty]
            have hnn : 0 ≤ G.ν * (∑ B ∈ G.targets, p B) :=
              mul_nonneg (by unfold ν walkNu; positivity) (Finset.sum_nonneg hp)
            linarith
          have hcl_lt : jointDim (G.cl Y) < jointDim (G.cl Y') := by
            rcases hSne with ⟨B₀, hB₀⟩
            have hδle : G.δ ≤ relDim (G.H B₀ ⊓ G.cl Y') (G.cl Y) := (Finset.mem_filter.mp hB₀).2
            have hle_rel : relDim (G.H B₀ ⊓ G.cl Y') (G.cl Y) ≤ relDim (G.cl Y') (G.cl Y) :=
              relDim_mono_left (G.cl Y) inf_le_right
            have hrel_eq := relDim_of_le hcl_le
            have hδpos := G.hδ
            omega
          have hrem' : jointDim (⊤ : ProdLattice K₂ V₂ K₃ V₃) - jointDim (G.cl Y') ≤ rem := by
            have htop_le := jointDim_mono (le_top : G.cl Y' ≤ ⊤)
            omega
          have hcost' : G.cost Y' ≤ G.cost X + ((t + 1 : ℕ) : ℝ) := by
            have hstep := G.cost_sup_H_le C hYdim hY'dim
            have hnonneg : 0 ≤ (relDim (G.cl Y') (G.cl Y) : ℝ) / (G.R : ℝ) := by positivity
            push_cast
            linarith
          have hpot_inc :
              G.prepPotential p Y + G.ν * (G.δ : ℝ) * (∑ B ∈ G.targets, p B) <
                G.prepPotential p Y' := by
            have hdiff :
                G.prepPotential p Y' - G.prepPotential p Y =
                  ∑ B ∈ G.targets, p B * (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) := by
              unfold prepPotential
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun B _ => ?_
              have hinf : (G.H B ⊓ G.cl Y') ⊓ G.cl Y = G.H B ⊓ G.cl Y := by
                rw [inf_assoc, inf_eq_right.mpr hcl_le]
              have hrel : relDim (G.H B ⊓ G.cl Y') (G.cl Y) =
                  jointDim (G.H B ⊓ G.cl Y') - jointDim (G.H B ⊓ G.cl Y) := by
                unfold relDim; rw [hinf]
              have hle : jointDim (G.H B ⊓ G.cl Y) ≤ jointDim (G.H B ⊓ G.cl Y') :=
                jointDim_mono (inf_le_inf_left (G.H B) hcl_le)
              have hsub : (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) =
                  (jointDim (G.H B ⊓ G.cl Y') : ℝ) - (jointDim (G.H B ⊓ G.cl Y) : ℝ) := by
                rw [hrel, Nat.cast_sub hle]
              rw [hsub]
              ring
            have hSsub : S ⊆ G.targets := Finset.filter_subset _ _
            have hgeS :
                (G.δ : ℝ) * (∑ B ∈ S, p B) ≤
                  ∑ B ∈ G.targets, p B * (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) := by
              calc
                (G.δ : ℝ) * (∑ B ∈ S, p B)
                  = ∑ B ∈ S, p B * (G.δ : ℝ) := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun B _ => mul_comm _ _
                _ ≤ ∑ B ∈ S, p B * (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) := by
                      refine Finset.sum_le_sum fun B hB => ?_
                      have hB' := Finset.mem_filter.mp hB
                      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB'.2) (hp B hB'.1)
                _ ≤ ∑ B ∈ G.targets, p B * (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg hSsub fun B hB _ => ?_
                      exact mul_nonneg (hp B hB) (by positivity)
            have hδpos : (0 : ℝ) < (G.δ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by have := G.hδ; omega))
            have hstrict : G.ν * (G.δ : ℝ) * (∑ B ∈ G.targets, p B) < (G.δ : ℝ) * (∑ B ∈ S, p B) := by
              have hmul := mul_lt_mul_of_pos_left hCwt hδpos
              linarith
            linarith
          have hpot_lt' :
              ((t + 1 : ℕ) : ℝ) * (G.ν * (G.δ : ℝ) * (∑ B ∈ G.targets, p B)) <
                G.prepPotential p Y' := by
            push_cast
            linarith
          have ht1K : t + 1 ≤ G.K := by
            have hKeq : (G.K : ℝ) * (G.ν * (G.δ : ℝ)) = (G.r : ℝ) := by
              have hK := walkK_eq_r_div_nu_delta (by have := G.hh; omega : 1 ≤ G.h)
                (by have := G.hh; have := G.hhw; omega : 1 ≤ G.w) G.hδ G.hβ
              change (G.K : ℝ) = (G.r : ℝ) / (G.ν * (G.δ : ℝ)) at hK
              have hpos : 0 < G.ν * (G.δ : ℝ) := by
                unfold ν walkNu
                have := G.hh; have := G.hδ; have := G.R_pos
                positivity
              rw [hK, div_mul_cancel₀ _ (ne_of_gt hpos)]
            have hupper := G.prepPotential_le p hp Y'
            have hsum_pos : 0 < ∑ B ∈ G.targets, p B := by
              by_contra hle0
              push Not at hle0
              have hsum0 : ∑ B ∈ G.targets, p B = 0 := le_antisymm hle0 (Finset.sum_nonneg hp)
              have hS_le : ∑ B ∈ S, p B ≤ ∑ B ∈ G.targets, p B :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun B hB _ => hp B hB)
              rw [hsum0, mul_zero] at hCwt
              linarith
            have hltK : ((t + 1 : ℕ) : ℝ) * (G.ν * (G.δ : ℝ) * (∑ B ∈ G.targets, p B)) <
                (G.K : ℝ) * (G.ν * (G.δ : ℝ) * (∑ B ∈ G.targets, p B)) := by
              have : (G.K : ℝ) * (G.ν * (G.δ : ℝ) * (∑ B ∈ G.targets, p B)) =
                  (G.r : ℝ) * (∑ B ∈ G.targets, p B) := by
                rw [← mul_assoc, hKeq]
              linarith
            have hfac_pos : 0 < G.ν * (G.δ : ℝ) * (∑ B ∈ G.targets, p B) := by
              unfold ν walkNu
              have := G.hh; have := G.hδ; have := G.R_pos
              positivity
            have ht1_lt : ((t + 1 : ℕ) : ℝ) < (G.K : ℝ) :=
              lt_of_mul_lt_mul_right hltK (le_of_lt hfac_pos)
            exact_mod_cast le_of_lt ht1_lt
          exact ih Y' (t + 1) hrem' (hXY.trans le_sup_left) hY'dim hcost' ht1K
            (le_of_lt hpot_lt') (fun _ => hpot_lt')
        · push Not at hwt
          exact ⟨Y, hXY, hYdim, hY_cost_le, hYC_dim, hsize, hwt⟩
  refine hmain (jointDim (⊤ : ProdLattice K₂ V₂ K₃ V₃) - jointDim (G.cl X)) X 0
    le_rfl le_rfl hXdim (by simp) (Nat.zero_le _) ?_ (by intro h; omega)
  simp only [Nat.cast_zero, zero_mul]
  exact Finset.sum_nonneg fun B hB => mul_nonneg (hp B hB) (by positivity)

/-- **Full Abstract Walk Induction Theorem (`92S` §1 lines 38–54):**
For every `j ≤ h`, starting from `X` with `c(X) ≤ (h - j)(K + 1)`, line `A` matched by `ρ` on
`U = cl X`, piece list `L` of size `≤ 2^{(h - j + 1) w}`, and nonnegative target weights `p`,
after `2^j` walk steps we reach an endpoint `C` with a good extension `ρ'` on `cl (X ⊔ H C)`
matching `C` such that:
1. targets absorb (`isTarget A → C = A`),
2. non-target endpoints advance depth by at least `2^j`, and
3. simultaneously for every intermediate `cl X ≤ P ≤ cl (X ⊔ H C)`,
   `∑_{B ∈ targets} p_B * φ(g_B(P | cl X)) ≤ η_j * |p| * d(P | cl X)`. -/
theorem walk_induction (G : ClosureGame K₂ V₂ K₃ V₃)
    (hRoom : G.r * (2 * G.h * (G.K + 1) + G.b₀) ≤ G.L_cap) :
    ∀ (j : ℕ), j ≤ G.h →
      ∀ (X : ProdLattice K₂ V₂ K₃ V₃) (A : G.Line) (ρ : G.GoodAssgn)
        (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃)) (p : G.Line → ℝ),
        jointDim X ≤ G.L_cap →
        G.cost X ≤ ((G.h - j : ℕ) : ℝ) * ((G.K : ℝ) + 1) →
        G.dom ρ = G.cl X →
        G.H A ≤ G.cl X →
        G.matchesLine ρ A →
        (∀ pq ∈ L, G.isTarget pq.1 ∧ pq.2 ≤ G.H pq.1) →
        L.card ≤ 2 ^ ((G.h - j + 1) * G.w) →
        (∀ B ∈ G.targets, 0 ≤ p B) →
        ∃ (C : G.Line) (ρ' : G.GoodAssgn),
          jointDim (X ⊔ G.H C) ≤ G.L_cap ∧
          G.dom ρ' = G.cl (X ⊔ G.H C) ∧
          G.matchesLine ρ' C ∧
          (∀ B Q, Q ≤ G.cl X → (G.matchesPiece ρ' B Q ↔ G.matchesPiece ρ B Q)) ∧
          (G.isTarget A → C = A) ∧
          (¬ G.isTarget C → G.dagDepth A + 2 ^ j ≤ G.dagDepth C) ∧
          (∀ P : ProdLattice K₂ V₂ K₃ V₃,
            G.cl X ≤ P → P ≤ G.cl (X ⊔ G.H C) →
              (∑ B ∈ G.targets, p B * walkPhi G.h G.δ (G.gain ρ' L (G.cl X) P B : ℝ)) ≤
                walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) *
                  (relDim P (G.cl X) : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro _ X A ρ L p hXdim hXcost hdom hHA hmatchA hLvalid hLcard hp
    have hX_bound : jointDim X + G.b₀ * G.r ≤ G.L_cap := by
      have h1 : (jointDim X : ℝ) ≤ 2 * (G.r : ℝ) * G.cost X :=
        G.jointDim_le_two_r_mul_cost hXdim
      have h2 : (jointDim X : ℝ) ≤ (2 * G.h * (G.K + 1) * G.r : ℕ) := by
        simp only [Nat.sub_zero] at hXcost
        push_cast
        have hr0 : (0 : ℝ) ≤ (G.r : ℝ) := by positivity
        nlinarith
      have h3 : jointDim X ≤ 2 * G.h * (G.K + 1) * G.r := by exact_mod_cast h2
      have h4 : 2 * G.h * (G.K + 1) * G.r + G.b₀ * G.r =
          G.r * (2 * G.h * (G.K + 1) + G.b₀) := by ring
      omega
    have hLcard' : L.card ≤ 2 ^ ((G.h + 1) * G.w) := by
      simpa [Nat.sub_zero] using hLcard
    by_cases hAtarg : G.isTarget A
    · -- Base case at a target: loop at `C = A`, `ρ' = ρ`.
      have hXA_dim : jointDim (X ⊔ G.H A) ≤ G.L_cap := by
        have hsup := jointDim_sup_le X (G.H A)
        have hH := G.dim_H_le A
        change jointDim (G.H A) ≤ G.r at hH
        have hb1 := G.hb₀
        have : G.r ≤ G.b₀ * G.r := Nat.le_mul_of_pos_left G.r (by omega)
        omega
      have hcl_eq : G.cl (X ⊔ G.H A) = G.cl X :=
        le_antisymm
          (G.cl_mono_of_le_cl (X ⊔ G.H A) X hXA_dim hXdim (sup_le (G.le_cl X hXdim) hHA))
          (G.cl_mono_of_le_cl X (X ⊔ G.H A) hXdim hXA_dim (le_sup_left.trans (G.le_cl _ hXA_dim)))
      refine ⟨A, ρ, hXA_dim, by rw [hcl_eq, hdom], hmatchA, fun _ _ _ => Iff.rfl,
        fun _ => rfl, fun hnot => absurd hAtarg hnot, ?_⟩
      intro P hXP hPX
      rw [hcl_eq] at hPX
      have hPeq : P = G.cl X := le_antisymm hPX hXP
      subst hPeq
      rw [walkEta_zero, zero_mul, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun B _ => ?_)
      have hg0 : G.gain ρ L (G.cl X) (G.cl X) B = 0 := by
        have := G.gain_le_relDim ρ L (G.cl X) (G.cl X) B
        rw [relDim_self] at this
        omega
      rw [hg0, Nat.cast_zero, walkPhi_eq_zero_of_le_two_delta G.hδ (by positivity), mul_zero]
    · -- Base case at a non-target: axiom consistency excludes base lines, so batch to a premise `C`.
      have hnotBase : ¬ G.isBaseLine A := G.baseLine_consistent ρ A hmatchA
      obtain ⟨C, ρ', hdepth, hdom', hmatchC, hext, hbatch⟩ :=
        G.base_step_batch ρ X A L hX_bound hdom hAtarg hnotBase hmatchA hLvalid hLcard'
      have hXC_dim : jointDim (X ⊔ G.H C) ≤ G.L_cap := by
        have hsup := jointDim_sup_le X (G.H C)
        have hH := G.dim_H_le C
        change jointDim (G.H C) ≤ G.r at hH
        have hb1 := G.hb₀
        have : G.r ≤ G.b₀ * G.r := Nat.le_mul_of_pos_left G.r (by omega)
        omega
      refine ⟨C, ρ', hXC_dim, hdom', hmatchC, hext, fun h => absurd h hAtarg,
        fun _ => by simpa using hdepth, ?_⟩
      intro P _ hPX
      rw [walkEta_zero, zero_mul, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun B _ => ?_)
      have hg_le : G.gain ρ' L (G.cl X) P B ≤ G.δ := by
        by_cases h0 : G.gain ρ' L (G.cl X) P B = 0
        · omega
        · obtain ⟨Q, hQmem, hQP, hQmatch, hQeq⟩ :=
            G.exists_maximizing_piece ρ' L (G.cl X) P B (Nat.pos_of_ne_zero h0)
          rw [← hQeq]
          exact hbatch (B, Q) hQmem (hQP.trans hPX) hQmatch
      have hg_two : (G.gain ρ' L (G.cl X) P B : ℝ) ≤ 2 * (G.δ : ℝ) := by
        have : (G.gain ρ' L (G.cl X) P B : ℝ) ≤ (G.δ : ℝ) := by exact_mod_cast hg_le
        linarith
      rw [walkPhi_eq_zero_of_le_two_delta G.hδ hg_two, mul_zero]
  | succ j ih =>
    intro hj1 X A ρ L p hXdim hXcost hdom hHA hmatchA hLvalid hLcard hp
    -- Step 1: Prepare `Y ≥ X` with `c(Y) ≤ c(X) + K` and both size & weight bounds.
    have hXcost_prep : G.cost X ≤ ((G.h - 1 : ℕ) : ℝ) * ((G.K : ℝ) + 1) := by
      have hle_sub : ((G.h - (j + 1) : ℕ) : ℝ) ≤ ((G.h - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : G.h - (j + 1) ≤ G.h - 1)
      have hK1 : (0 : ℝ) ≤ (G.K : ℝ) + 1 := by positivity
      exact hXcost.trans (mul_le_mul_of_nonneg_right hle_sub hK1)
    obtain ⟨Y, hXY, hYdim, hYcost_add, hYC_dim, hSizeBound, hWtBound⟩ :=
      G.prepare hRoom hXdim hXcost_prep p hp
    let U := G.cl X
    let W := G.cl Y
    have hUW : U ≤ W := G.cl_mono_of_le_cl X Y hXdim hYdim (hXY.trans (G.le_cl Y hYdim))
    -- Step 2: Batch `L` from `U` to `W`.
    have hLcard_batch : L.card ≤ 2 ^ ((G.h + 1) * G.w) := by
      refine hLcard.trans (Nat.pow_le_pow_right (by norm_num) ?_)
      exact Nat.mul_le_mul_right G.w (by omega)
    obtain ⟨ρW, hdomW, hlineW, hpieceW, hbatchW⟩ :=
      G.batch_extend ρ X Y L hXdim hYdim hXY hdom hLvalid hLcard_batch
    have hmatchA_W : G.matchesLine ρW A := (hlineW A hHA).mpr hmatchA
    -- Step 3: Build first-half piece list `L₁ = {(B, Q ⊓ W_D) | (B, Q) ∈ L, D : Line}`.
    let _ : Fintype G.Line := G.lineFintype
    let _ : DecidableEq G.Line := G.lineDecEq
    let L₁ : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃) :=
      (L ×ˢ Finset.univ).image (fun pD => (pD.1.1, pD.1.2 ⊓ G.cl (Y ⊔ G.H pD.2)))
    have hL₁_valid : ∀ pq ∈ L₁, G.isTarget pq.1 ∧ pq.2 ≤ G.H pq.1 := by
      intro pq hpq
      rcases Finset.mem_image.mp hpq with ⟨⟨⟨B, Q⟩, D⟩, hmem, rfl⟩
      have hBQ := hLvalid (B, Q) (Finset.mem_product.mp hmem).1
      exact ⟨hBQ.1, inf_le_left.trans hBQ.2⟩
    have hL₁_card : L₁.card ≤ 2 ^ ((G.h - j + 1) * G.w) := by
      calc
        L₁.card ≤ (L ×ˢ (Finset.univ : Finset G.Line)).card := Finset.card_image_le
        _ = L.card * Fintype.card G.Line := by rw [Finset.card_product, Finset.card_univ]
        _ ≤ 2 ^ ((G.h - (j + 1) + 1) * G.w) * 2 ^ G.w :=
            Nat.mul_le_mul hLcard G.card_line_le
        _ = 2 ^ ((G.h - (j + 1) + 1) * G.w + G.w) := (pow_add 2 _ _).symm
        _ = 2 ^ ((G.h - j + 1) * G.w) := by
            congr 1
            have : G.h - (j + 1) + 1 + 1 = G.h - j + 1 := by omega
            calc
              (G.h - (j + 1) + 1) * G.w + G.w = (G.h - (j + 1) + 1 + 1) * G.w := by ring
              _ = (G.h - j + 1) * G.w := by rw [this]
    -- Step 4: Run the first half (`j` steps) from `Y` with `(L₁, p)`.
    have hYcost_j : G.cost Y ≤ ((G.h - j : ℕ) : ℝ) * ((G.K : ℝ) + 1) - 1 := by
      have hsub : ((G.h - j : ℕ) : ℝ) = ((G.h - (j + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : G.h - j = G.h - (j + 1) + 1)
      nlinarith
    obtain ⟨E, ρ₁, hYE_dim, hdom₁, hmatchE, hext₁, hEtarg, hEdepth, hPhi₁⟩ :=
      ih (by omega) Y A ρW L₁ p hYdim (by linarith) hdomW (hHA.trans hUW) hmatchA_W
        hL₁_valid hL₁_card hp
    let W₁ := G.cl (Y ⊔ G.H E)
    have hWW₁ : W ≤ W₁ :=
      G.cl_mono_of_le_cl Y (Y ⊔ G.H E) hYdim hYE_dim (le_sup_left.trans (G.le_cl _ hYE_dim))
    -- Step 5: Reweight `p'_B = p_B * λ^{a_B}` and prove weight inflation `|p'| ≤ u^3 |p|`.
    let a : G.Line → ℕ := fun B => G.gain ρ₁ L₁ W W₁ B
    let p' : G.Line → ℝ := fun B => p B * (walkLam G.h G.δ) ^ (a B : ℝ)
    have hp' : ∀ B ∈ G.targets, 0 ≤ p' B := fun B hB =>
      mul_nonneg (hp B hB) (le_of_lt (Real.rpow_pos_of_pos (walkLam_pos G.h G.δ) _))
    have hPhi₁_W₁ :
        (∑ B ∈ G.targets, p B * walkPhi G.h G.δ (a B : ℝ)) ≤
          walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) * (G.R : ℝ) := by
      have hW₁_bound := hPhi₁ W₁ hWW₁ le_rfl
      have hrelR : (relDim W₁ W : ℝ) ≤ (G.R : ℝ) := by exact_mod_cast hSizeBound E
      have hpref : 0 ≤ walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) :=
        mul_nonneg (walkEta_nonneg (by positivity) j) (Finset.sum_nonneg hp)
      exact hW₁_bound.trans (mul_le_mul_of_nonneg_left hrelR hpref)
    have hp'_sum_le :
        (∑ B ∈ G.targets, p' B) ≤ (walkU G.h) ^ 3 * (∑ B ∈ G.targets, p B) := by
      have hinf := walk_weight_inflation_bound G.targets (by have := G.hh; omega : 1 ≤ G.h)
        (by omega : j ≤ G.h) (by exact_mod_cast G.R_pos) p (fun B => (a B : ℝ)) hp hPhi₁_W₁
      exact hinf.1.trans hinf.2
    -- Step 6: Run the second half (`j` steps) from `Y ⊔ H E` with `(L, p')`.
    have hYE_cost : G.cost (Y ⊔ G.H E) ≤ ((G.h - j : ℕ) : ℝ) * ((G.K : ℝ) + 1) := by
      have hstep := G.cost_sup_H_le E hYdim hYE_dim
      have hnonneg : 0 ≤ (relDim W₁ W : ℝ) / (G.R : ℝ) := by positivity
      linarith
    have hLcard_j : L.card ≤ 2 ^ ((G.h - j + 1) * G.w) := by
      refine hLcard.trans (Nat.pow_le_pow_right (by norm_num) ?_)
      exact Nat.mul_le_mul_right G.w (by omega)
    have hHE_W₁ : G.H E ≤ W₁ := le_sup_right.trans (G.le_cl (Y ⊔ G.H E) hYE_dim)
    obtain ⟨C, ρ₂, hYEC_dim, hdom₂, hmatchC₂, hext₂, hCtarg, hCdepth, hPhi₂⟩ :=
      ih (by omega) (Y ⊔ G.H E) E ρ₁ L p' hYE_dim hYE_cost hdom₁ hHE_W₁ hmatchE
        hLvalid hLcard_j hp'
    -- Step 7: Restrict `ρ₂` from `cl (Y ⊔ H E ⊔ H C)` to `cl (X ⊔ H C)`.
    have hXC_le_YEC : X ⊔ G.H C ≤ Y ⊔ G.H E ⊔ G.H C :=
      sup_le_sup_right (hXY.trans le_sup_left) (G.H C)
    have hXC_dim : jointDim (X ⊔ G.H C) ≤ G.L_cap :=
      (jointDim_mono hXC_le_YEC).trans hYEC_dim
    have hclXC_le : G.cl (X ⊔ G.H C) ≤ G.cl (Y ⊔ G.H E ⊔ G.H C) :=
      G.cl_mono_of_le_cl (X ⊔ G.H C) (Y ⊔ G.H E ⊔ G.H C) hXC_dim hYEC_dim
        (hXC_le_YEC.trans (G.le_cl _ hYEC_dim))
    obtain ⟨ρC, hdomC, hlineC, hpieceC⟩ :=
      G.exists_restrict ρ₂ (X ⊔ G.H C) hXC_dim (hclXC_le.trans_eq hdom₂.symm)
    have hHC_clXC : G.H C ≤ G.cl (X ⊔ G.H C) := le_sup_right.trans (G.le_cl _ hXC_dim)
    have hmatchC : G.matchesLine ρC C := (hlineC C hHC_clXC).mpr hmatchC₂
    have hU_clXC : U ≤ G.cl (X ⊔ G.H C) :=
      G.cl_mono_of_le_cl X (X ⊔ G.H C) hXdim hXC_dim (le_sup_left.trans (G.le_cl _ hXC_dim))
    have hext_U : ∀ B Q, Q ≤ U → (G.matchesPiece ρC B Q ↔ G.matchesPiece ρ B Q) := by
      intro B Q hQU
      rw [hpieceC B Q (hQU.trans hU_clXC), hext₂ B Q (hQU.trans (hUW.trans hWW₁)),
        hext₁ B Q (hQU.trans hUW), hpieceW B Q hQU]
    -- Step 8: Target absorption & depth progress invariants.
    have hAbsorb : G.isTarget A → C = A := fun hAt => by
      have hEA : E = A := hEtarg hAt
      rw [hEA] at hCtarg
      exact hCtarg hAt
    have hDepthProg : ¬ G.isTarget C → G.dagDepth A + 2 ^ (j + 1) ≤ G.dagDepth C := by
      intro hCnot
      have hEnot : ¬ G.isTarget E := fun hEt => hCnot (by rw [hCtarg hEt]; exact hEt)
      have h1 := hEdepth hEnot
      have h2 := hCdepth hCnot
      rw [pow_succ']
      omega
    -- Step 9: Potential bound for arbitrary intermediate `U ≤ P ≤ cl (X ⊔ H C)`.
    refine ⟨C, ρC, hXC_dim, hdomC, hmatchC, hext_U, hAbsorb, hDepthProg, ?_⟩
    intro P hUP hP_clXC
    let D := relDim P U
    by_cases hDsmall : D ≤ 2 * G.δ
    · -- If `D ≤ 2 δ`, every gain is `≤ 2 δ`, so every `φ(g) = 0`.
      have hzero :
          (∑ B ∈ G.targets, p B * walkPhi G.h G.δ (G.gain ρC L U P B : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun B _ => ?_
        have hgle : G.gain ρC L U P B ≤ 2 * G.δ := (G.gain_le_relDim ρC L U P B).trans hDsmall
        have hgleR : (G.gain ρC L U P B : ℝ) ≤ 2 * (G.δ : ℝ) := by exact_mod_cast hgle
        rw [walkPhi_eq_zero_of_le_two_delta G.hδ hgleR, mul_zero]
      rw [hzero]
      exact mul_nonneg (mul_nonneg (walkEta_nonneg (by positivity) (j + 1)) (Finset.sum_nonneg hp))
        (by positivity)
    · -- Main case: `D > 2 δ`.
      push Not at hDsmall
      let P₁ := (P ⊔ W) ⊓ W₁
      let P₂ := P ⊔ W₁
      have hW_P₁ : W ≤ P₁ := le_inf le_sup_right hWW₁
      have hP₁_W₁ : P₁ ≤ W₁ := inf_le_right
      have hW₁_P₂ : W₁ ≤ P₂ := le_sup_right
      have hP₂_cl : P₂ ≤ G.cl (Y ⊔ G.H E ⊔ G.H C) :=
        sup_le (hP_clXC.trans hclXC_le)
          (G.cl_mono_of_le_cl (Y ⊔ G.H E) (Y ⊔ G.H E ⊔ G.H C) hYE_dim hYEC_dim
            (le_sup_left.trans (G.le_cl _ hYEC_dim)))
      have hChain := relDim_chain_add hUW hWW₁ P
      have hDsum : (relDim P₁ W : ℝ) + (relDim P₂ W₁ : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast (hChain.1.trans_le hChain.2)
      let g : G.Line → ℕ := fun B => G.gain ρC L U P B
      let g₁ : G.Line → ℕ := fun B => G.gain ρ₁ L₁ W P₁ B
      let g₂ : G.Line → ℕ := fun B => G.gain ρ₂ L W₁ P₂ B
      -- Active targets `B` where `2 δ < g B` (all others contribute `0` to the LHS).
      let S_act := G.targets.filter (fun B => 2 * G.δ < g B)
      -- Active targets all belong to the Preparation weight-violation set at `W_C = cl (Y ⊔ H C)`.
      have hSact_sub :
          S_act ⊆ G.targets.filter (fun B => G.δ ≤ relDim (G.H B ⊓ G.cl (Y ⊔ G.H C)) W) := by
        intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBtarg, hg_big⟩
        refine Finset.mem_filter.mpr ⟨hBtarg, ?_⟩
        have hg_pos : 0 < g B := by have := G.hδ; omega
        obtain ⟨Q, hQmem, hQP, hQmatchC, hQeq⟩ := G.exists_maximizing_piece ρC L U P B hg_pos
        have hQ_HB : Q ≤ G.H B := (hLvalid (B, Q) hQmem).2
        have hclXC_le_WC : G.cl (X ⊔ G.H C) ≤ G.cl (Y ⊔ G.H C) :=
          G.cl_mono_of_le_cl (X ⊔ G.H C) (Y ⊔ G.H C) hXC_dim (hYC_dim C)
            ((sup_le_sup_right hXY (G.H C)).trans (G.le_cl _ (hYC_dim C)))
        have hQ_WC : Q ≤ G.cl (Y ⊔ G.H C) := hQP.trans (hP_clXC.trans hclXC_le_WC)
        have hQmatch2 : G.matchesPiece ρ₂ B Q := (hpieceC B Q (hQP.trans hP_clXC)).mp hQmatchC
        have hQmatchW : G.matchesPiece ρW B (Q ⊓ W) := by
          have hm2 : G.matchesPiece ρ₂ B (Q ⊓ W) := G.piece_downward ρ₂ B Q (Q ⊓ W) inf_le_left hQmatch2
          have hm1 : G.matchesPiece ρ₁ B (Q ⊓ W) := (hext₂ B (Q ⊓ W) (inf_le_right.trans hWW₁)).mp hm2
          exact (hext₁ B (Q ⊓ W) inf_le_right).mp hm1
        have hQW_le_δ : relDim (Q ⊓ W) U ≤ G.δ := hbatchW (B, Q) hQmem hQmatchW
        have hsplit2 := relDim_two_step_split hUW Q
        change relDim Q U = g B at hQeq
        have hQW_gt : G.δ < relDim Q W := by omega
        exact le_of_lt (lt_of_lt_of_le hQW_gt (relDim_mono_left W (le_inf hQ_HB hQ_WC)))
      -- Pointwise gain splitting on every active target `B ∈ S_act`: `g B ≤ δ + g₁ B + g₂ B`.
      have hSplitActive : ∀ B ∈ S_act, g B ≤ G.δ + g₁ B + g₂ B := by
        intro B hB
        have hg_big : 2 * G.δ < g B := (Finset.mem_filter.mp hB).2
        have hg_pos : 0 < g B := by have := G.hδ; omega
        obtain ⟨Q, hQmem, hQP, hQmatchC, hQeq⟩ := G.exists_maximizing_piece ρC L U P B hg_pos
        have hQmatch2 : G.matchesPiece ρ₂ B Q := (hpieceC B Q (hQP.trans hP_clXC)).mp hQmatchC
        -- 1st term: batch bound on `Q ⊓ W`.
        have hQmatchW : G.matchesPiece ρW B (Q ⊓ W) := by
          have hm2 := G.piece_downward ρ₂ B Q (Q ⊓ W) inf_le_left hQmatch2
          have hm1 := (hext₂ B (Q ⊓ W) (inf_le_right.trans hWW₁)).mp hm2
          exact (hext₁ B (Q ⊓ W) inf_le_right).mp hm1
        have hterm1 : relDim (Q ⊓ W) U ≤ G.δ := hbatchW (B, Q) hQmem hQmatchW
        -- 2nd term: piece `(B, Q ⊓ W₁) ∈ L₁` inside `P₁`.
        have hQW₁_mem : (B, Q ⊓ W₁) ∈ L₁ := by
          refine Finset.mem_image.mpr ⟨((B, Q), E), Finset.mem_product.mpr ⟨hQmem, Finset.mem_univ E⟩, rfl⟩
        have hQW₁_le_P₁ : Q ⊓ W₁ ≤ P₁ := le_inf (inf_le_left.trans (hQP.trans le_sup_left)) inf_le_right
        have hQmatch1 : G.matchesPiece ρ₁ B (Q ⊓ W₁) :=
          (hext₂ B (Q ⊓ W₁) inf_le_right).mp (G.piece_downward ρ₂ B Q (Q ⊓ W₁) inf_le_left hQmatch2)
        have hterm2 : relDim (Q ⊓ W₁) W ≤ g₁ B :=
          G.le_gain_of_mem ρ₁ L₁ W P₁ hQW₁_mem hQW₁_le_P₁ hQmatch1
        -- 3rd term: original piece `(B, Q) ∈ L` inside `P₂`.
        have hterm3 : relDim Q W₁ ≤ g₂ B :=
          G.le_gain_of_mem ρ₂ L W₁ P₂ hQmem (hQP.trans le_sup_left) hQmatch2
        have h3step := relDim_three_step_split hUW hWW₁ Q
        change relDim Q U = g B at hQeq
        omega
      -- Active mass bound: `∑_{B ∈ S_act} p_B ≤ ν |p| ≤ (D / (6 h R)) * |p|`.
      have hActMass :
          (∑ B ∈ S_act, p B) ≤ ((D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.targets, p B) := by
        have h1 : (∑ B ∈ S_act, p B) ≤ G.ν * (∑ B ∈ G.targets, p B) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hSact_sub (fun B hB _ =>
            hp B (Finset.mem_filter.mp hB).1)).trans (hWtBound C)
        have hνle : G.ν ≤ (D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ)) := by
          unfold ν walkNu
          have h2δD : 2 * (G.δ : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_of_lt hDsmall
          have hhh : (0 : ℝ) < (G.h : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by have := G.hh; omega))
          have hRR : (0 : ℝ) < (G.R : ℝ) := by exact_mod_cast G.R_pos
          have heq : (G.δ : ℝ) / (3 * (G.h : ℝ) * (G.R : ℝ)) =
              (2 * (G.δ : ℝ)) / (6 * (G.h : ℝ) * (G.R : ℝ)) := by ring
          rw [heq]
          exact div_le_div_of_nonneg_right h2δD (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_right hνle (Finset.sum_nonneg hp))
      -- Sum the pointwise splitting inequality over `S_act`.
      have hSumActiveEq :
          (∑ B ∈ G.targets, p B * walkPhi G.h G.δ (g B : ℝ)) =
            ∑ B ∈ S_act, p B * walkPhi G.h G.δ (g B : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro B hBtarg hBnot
        have hle2δ : g B ≤ 2 * G.δ := by
          by_contra hgt
          push Not at hgt
          exact hBnot (Finset.mem_filter.mpr ⟨hBtarg, hgt⟩)
        rw [walkPhi_eq_zero_of_le_two_delta G.hδ (by exact_mod_cast hle2δ), mul_zero]
      have hSumSplit :
          (∑ B ∈ S_act, p B * walkPhi G.h G.δ (g B : ℝ)) ≤
            ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * (∑ B ∈ S_act, p B) +
              (walkU G.h) ^ 3 * (∑ B ∈ G.targets, p B * walkPhi G.h G.δ (g₁ B : ℝ)) +
              walkU G.h * (∑ B ∈ G.targets, p' B * walkPhi G.h G.δ (g₂ B : ℝ)) := by
        calc
          ∑ B ∈ S_act, p B * walkPhi G.h G.δ (g B : ℝ)
            ≤ ∑ B ∈ S_act,
                (((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * p B +
                  (walkU G.h) ^ 3 * p B * walkPhi G.h G.δ (g₁ B : ℝ) +
                  walkU G.h * p' B * walkPhi G.h G.δ (g₂ B : ℝ)) := by
                refine Finset.sum_le_sum fun B hB => ?_
                have hBtarg : B ∈ G.targets := (Finset.mem_filter.mp hB).1
                have hg1_le_a : (g₁ B : ℝ) ≤ (a B : ℝ) := by
                  exact_mod_cast G.gain_mono_P ρ₁ L₁ W hP₁_W₁ B
                have hg_split : (g B : ℝ) ≤ (G.δ : ℝ) + (g₁ B : ℝ) + (g₂ B : ℝ) := by
                  exact_mod_cast hSplitActive B hB
                exact walk_pointwise_split G.hδ (hp B hBtarg) hg_split hg1_le_a
          _ = ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * (∑ B ∈ S_act, p B) +
                (walkU G.h) ^ 3 * (∑ B ∈ S_act, p B * walkPhi G.h G.δ (g₁ B : ℝ)) +
                walkU G.h * (∑ B ∈ S_act, p' B * walkPhi G.h G.δ (g₂ B : ℝ)) := by
                simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          _ ≤ ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * (∑ B ∈ S_act, p B) +
                (walkU G.h) ^ 3 * (∑ B ∈ G.targets, p B * walkPhi G.h G.δ (g₁ B : ℝ)) +
                walkU G.h * (∑ B ∈ G.targets, p' B * walkPhi G.h G.δ (g₂ B : ℝ)) := by
                have hsub1 : (∑ B ∈ S_act, p B * walkPhi G.h G.δ (g₁ B : ℝ)) ≤
                    ∑ B ∈ G.targets, p B * walkPhi G.h G.δ (g₁ B : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun B hB _ => mul_nonneg (hp B hB) (walkPhi_nonneg _ _ _))
                have hsub2 : (∑ B ∈ S_act, p' B * walkPhi G.h G.δ (g₂ B : ℝ)) ≤
                    ∑ B ∈ G.targets, p' B * walkPhi G.h G.δ (g₂ B : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun B hB _ => mul_nonneg (hp' B hB) (walkPhi_nonneg _ _ _))
                have hu0 : 0 ≤ walkU G.h := le_of_lt (walkU_pos G.h)
                have hu3 : 0 ≤ (walkU G.h) ^ 3 := pow_nonneg hu0 3
                linarith [mul_le_mul_of_nonneg_left hsub1 hu3, mul_le_mul_of_nonneg_left hsub2 hu0]
      -- Apply induction hypotheses, `u^5 - u^2 ≤ u^4 - 1`, `|p'| ≤ u^3 |p|`, `D₁ + D₂ ≤ D`, and recurrence!
      have hIH1 := hPhi₁ P₁ hW_P₁ hP₁_W₁
      have hIH2 := hPhi₂ P₂ hW₁_P₂ hP₂_cl
      have hu1 : 1 ≤ walkU G.h := one_le_walkU G.h
      have hu0 : 0 ≤ walkU G.h := by linarith
      have hu52_le : (walkU G.h) ^ 5 - (walkU G.h) ^ 2 ≤ (walkU G.h) ^ 4 - 1 :=
        walkU_five_sub_sq_le (by have := G.hh; omega)
      have hu52_nn : 0 ≤ (walkU G.h) ^ 5 - (walkU G.h) ^ 2 := by
        have : (walkU G.h) ^ 2 ≤ (walkU G.h) ^ 5 := pow_le_pow_right₀ hu1 (by omega)
        linarith
      have htermA :
          ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * (∑ B ∈ S_act, p B) ≤
            (((walkU G.h) ^ 4 - 1) / (6 * (G.h : ℝ) * (G.R : ℝ))) *
              (∑ B ∈ G.targets, p B) * (D : ℝ) := by
        calc
          ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * (∑ B ∈ S_act, p B)
            ≤ ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) *
                (((D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.targets, p B)) :=
                  mul_le_mul_of_nonneg_left hActMass hu52_nn
          _ ≤ ((walkU G.h) ^ 4 - 1) *
                (((D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.targets, p B)) :=
                  mul_le_mul_of_nonneg_right hu52_le
                    (mul_nonneg (by positivity) (Finset.sum_nonneg hp))
          _ = (((walkU G.h) ^ 4 - 1) / (6 * (G.h : ℝ) * (G.R : ℝ))) *
                (∑ B ∈ G.targets, p B) * (D : ℝ) := by ring
      have htermB :
          (walkU G.h) ^ 3 * (∑ B ∈ G.targets, p B * walkPhi G.h G.δ (g₁ B : ℝ)) ≤
            (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) *
              (relDim P₁ W : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hIH1 (pow_nonneg hu0 3)
        have h34 : (walkU G.h) ^ 3 ≤ (walkU G.h) ^ 4 := pow_le_pow_right₀ hu1 (by omega)
        have hnn : 0 ≤ walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) * (relDim P₁ W : ℝ) :=
          mul_nonneg (mul_nonneg (walkEta_nonneg (by positivity) j) (Finset.sum_nonneg hp))
            (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h34 hnn
        linarith
      have htermC :
          walkU G.h * (∑ B ∈ G.targets, p' B * walkPhi G.h G.δ (g₂ B : ℝ)) ≤
            (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) *
              (relDim P₂ W₁ : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hIH2 hu0
        have h2 :
            walkU G.h * (walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p' B) * (relDim P₂ W₁ : ℝ)) ≤
              walkU G.h * (walkEta G.h (G.R : ℝ) j * ((walkU G.h) ^ 3 * (∑ B ∈ G.targets, p B)) *
                (relDim P₂ W₁ : ℝ)) := by
          have hnn1 : 0 ≤ walkU G.h * walkEta G.h (G.R : ℝ) j * (relDim P₂ W₁ : ℝ) :=
            mul_nonneg (mul_nonneg hu0 (walkEta_nonneg (by positivity) j)) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hp'_sum_le hnn1
          linarith
        have hring :
            walkU G.h * (walkEta G.h (G.R : ℝ) j * ((walkU G.h) ^ 3 * (∑ B ∈ G.targets, p B)) *
                (relDim P₂ W₁ : ℝ)) =
              (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) *
                (relDim P₂ W₁ : ℝ) := by ring
        linarith
      have hCombine :
          (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) * (relDim P₁ W : ℝ) +
            (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) * (relDim P₂ W₁ : ℝ) ≤
            (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) * (D : ℝ) := by
        have hnn : 0 ≤ (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) :=
          mul_nonneg (mul_nonneg (pow_nonneg hu0 4) (walkEta_nonneg (by positivity) j))
            (Finset.sum_nonneg hp)
        have hmul := mul_le_mul_of_nonneg_left hDsum hnn
        linarith
      have hRec := walkEta_recurrence G.h (G.R : ℝ) j
      have hFinalEq :
          (((walkU G.h) ^ 4 - 1) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.targets, p B) * (D : ℝ) +
            (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.targets, p B) * (D : ℝ) =
          walkEta G.h (G.R : ℝ) (j + 1) * (∑ B ∈ G.targets, p B) * (D : ℝ) := by
        rw [← hRec]
        ring
      rw [hSumActiveEq]
      linarith

/-- **Main Abstract Closure-Game Room Lower Bound (`92S` §1 line 26):**
Any valid closure-game refutation of size `≤ 2^w` and depth `≤ 2^h` MUST satisfy
`L_cap < r * (2 * h * (K + 1) + b₀)`. -/
theorem room_lt (G : ClosureGame K₂ V₂ K₃ V₃) :
    G.L_cap < G.r * (2 * G.h * (G.K + 1) + G.b₀) := by
  let _ : Fintype G.Line := G.lineFintype
  let _ : DecidableEq G.Line := G.lineDecEq
  by_contra hge
  push Not at hge
  -- Start walk at `X = ⊥`, `A = root`, `j = h`, full target pieces, unit weights.
  let L0 : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃) := G.targets.image (fun B => (B, G.H B))
  have hL0_valid : ∀ pq ∈ L0, G.isTarget pq.1 ∧ pq.2 ≤ G.H pq.1 := by
    intro pq hpq
    rcases Finset.mem_image.mp hpq with ⟨B, hB, rfl⟩
    exact ⟨(Finset.mem_filter.mp hB).2, le_rfl⟩
  have hL0_card : L0.card ≤ 2 ^ ((G.h - G.h + 1) * G.w) := by
    simp only [Nat.sub_self, zero_add, one_mul]
    calc
      L0.card ≤ G.targets.card := Finset.card_image_le
      _ ≤ @Fintype.card G.Line G.lineFintype := Finset.card_filter_le _ _
      _ ≤ 2 ^ G.w := G.card_line_le
  have hcost0 : G.cost ⊥ ≤ ((G.h - G.h : ℕ) : ℝ) * ((G.K : ℝ) + 1) := by
    simp [cost, G.cl_bot_eq_bot]
  obtain ⟨C, ρ', hCdim, _, hmatchC, _, _, hCdepth, hPhi⟩ :=
    G.walk_induction hge G.h le_rfl ⊥ G.root G.emptyAssgn L0 (fun _ => (1 : ℝ))
      (by simp) hcost0 G.dom_emptyAssgn (by rw [G.H_root]; exact bot_le) G.matches_root_empty
      hL0_valid hL0_card (fun _ _ => zero_le_one)
  -- Endpoint `C` MUST be a target, otherwise `dagDepth C ≥ 2^h` forces `C` to be a matched base line.
  have hCtarg : G.isTarget C := by
    by_contra hnot
    have hdp : 2 ^ G.h ≤ G.dagDepth C := by
      have := hCdepth hnot
      rw [G.dagDepth_root, zero_add] at this
      exact this
    exact G.baseLine_consistent ρ' C hmatchC (G.baseLine_of_depth_ge C hnot hdp)
  -- Evaluate the potential bound at `P = H C`.
  have hHC_mem : C ∈ G.targets := by
    unfold targets
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ C, hCtarg⟩
  have hP_le : G.H C ≤ G.cl (⊥ ⊔ G.H C) := le_sup_right.trans (G.le_cl _ hCdim)
  have hbound := hPhi (G.H C) (by rw [G.cl_bot_eq_bot]; exact bot_le) hP_le
  rw [G.cl_bot_eq_bot, relDim_bot_right, G.dim_H_target C hCtarg] at hbound
  -- Lower-bound LHS by `φ(r) = 2^w - u^2`.
  have hgain_ge : G.r ≤ G.gain ρ' L0 ⊥ (G.H C) C := by
    have hmem : (C, G.H C) ∈ L0 := Finset.mem_image.mpr ⟨C, hHC_mem, rfl⟩
    have hmatchP : G.matchesPiece ρ' C (G.H C) := G.target_matches_full ρ' C hCtarg hmatchC
    have hle := G.le_gain_of_mem ρ' L0 ⊥ (G.H C) hmem le_rfl hmatchP
    rwa [relDim_bot_right, G.dim_H_target C hCtarg] at hle
  have hphi_r : (2 : ℝ) ^ G.w - (walkU G.h) ^ 2 ≤ walkPhi G.h G.δ (G.gain ρ' L0 ⊥ (G.H C) C : ℝ) := by
    have hmono := walkPhi_mono G.h G.δ (by exact_mod_cast hgain_ge : (G.r : ℝ) ≤ (G.gain ρ' L0 ⊥ (G.H C) C : ℝ))
    have hlam_r : (walkLam G.h G.δ) ^ (G.r : ℝ) = (2 : ℝ) ^ G.w :=
      walkLam_rpow_four_h_w_delta (by have := G.hh; omega) G.hδ
    have hphi_eq : (2 : ℝ) ^ G.w - (walkU G.h) ^ 2 ≤ walkPhi G.h G.δ (G.r : ℝ) := by
      unfold walkPhi
      rw [hlam_r]
      exact le_max_left _ _
    exact hphi_eq.trans hmono
  have hLHS : (2 : ℝ) ^ G.w - (walkU G.h) ^ 2 ≤
      ∑ B ∈ G.targets, (1 : ℝ) * walkPhi G.h G.δ (G.gain ρ' L0 ⊥ (G.H C) B : ℝ) := by
    have hsingle := Finset.single_le_sum
      (f := fun B => (1 : ℝ) * walkPhi G.h G.δ (G.gain ρ' L0 ⊥ (G.H C) B : ℝ))
      (fun B _ => mul_nonneg zero_le_one (walkPhi_nonneg _ _ _)) hHC_mem
    linarith
  -- Upper-bound RHS by `η_h * 2^w * r`.
  have hcard_le : (∑ _B ∈ G.targets, (1 : ℝ)) ≤ (2 : ℝ) ^ G.w := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : G.targets.card ≤ 2 ^ G.w :=
      (Finset.card_filter_le _ _).trans G.card_line_le
    exact_mod_cast h1
  have hRHS :
      walkEta G.h (G.R : ℝ) G.h * (∑ _B ∈ G.targets, (1 : ℝ)) * (G.r : ℝ) ≤
        walkEta G.h (G.R : ℝ) G.h * (2 : ℝ) ^ G.w * (G.r : ℝ) := by
    have hη := walkEta_nonneg (h := G.h) (by positivity : (0 : ℝ) ≤ (G.R : ℝ)) G.h
    have hr0 : (0 : ℝ) ≤ (G.r : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le hη) hr0
  exact walk_terminal_contradiction G.hh G.hhw (by exact_mod_cast G.r_pos) G.two_r_le_R
    (hLHS.trans (hbound.trans hRHS))

/-- **Full Abstract Closure-Game Exponent Lower Bound Corollary (`92S` §1 line 26):**
When `δ = ⌈(h + 2) w / μ⌉` (`0 < μ ≤ 1`) and `b₀ ≤ 6`,
`h^6 * w^4 > 2^{-11} * L_cap * μ / β`. -/
theorem exponent_lb (G : ClosureGame K₂ V₂ K₃ V₃) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδeq : G.δ = walkDelta G.h G.w μ) (hb₀6 : G.b₀ ≤ 6) :
    (2 : ℝ) ^ (-(11 : ℤ)) * (G.L_cap : ℝ) * μ / (G.β : ℝ) < (G.h : ℝ) ^ 6 * (G.w : ℝ) ^ 4 := by
  have hroom := G.room_lt
  unfold r K at hroom
  rw [hδeq] at hroom
  exact walk_room_lt_imp_exponent_lb G.hh G.hhw G.hβ hb₀6 hμ0 hμ1 hroom

end ClosureGame

end ClosureGameWalk

/-! ## Section 4: Basis-Averaging Positive Boolean Extension Core (`92S` §3) -/

section BooleanExtensionCore

/-! ### 4A. 3-Bit Majority Fibers, Affine Spanning & Local Character Modulus Bound -/

/-- Cast a Boolean bit to `0` or `1` in any ring/monoid with `0` and `1`. -/
def bitTo (R : Type*) [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Embed a 3-bit string `Fin 3 → Bool` into `Fin 3 → R`. -/
def bitVec (R : Type*) [Zero R] [One R] (x : Fin 3 → Bool) : Fin 3 → R :=
  fun i => bitTo R (x i)

/-- The 8 three-bit patterns of the two 3-bit majority fibers (`92S` §3). -/
def b000 : Fin 3 → Bool := fun _ => false
def b100 : Fin 3 → Bool := fun i => decide (i = 0)
def b010 : Fin 3 → Bool := fun i => decide (i = 1)
def b001 : Fin 3 → Bool := fun i => decide (i = 2)
def b111 : Fin 3 → Bool := fun _ => true
def b011 : Fin 3 → Bool := fun i => decide (i ≠ 0)
def b101 : Fin 3 → Bool := fun i => decide (i ≠ 1)
def b110 : Fin 3 → Bool := fun i => decide (i ≠ 2)

/-- Majority-0 fiber `F₀ = {000, 100, 010, 001}` (`92S` §3). -/
def majFiber0 : Finset (Fin 3 → Bool) := {b000, b100, b010, b001}

/-- Majority-1 fiber `F₁ = {111, 011, 101, 110}` (`92S` §3). -/
def majFiber1 : Finset (Fin 3 → Bool) := {b111, b011, b101, b110}

/-- The 4-element 3-bit majority fiber for output bit `y`. -/
def majFiber (y : Bool) : Finset (Fin 3 → Bool) :=
  if y then majFiber1 else majFiber0

theorem card_majFiber0 : majFiber0.card = 4 := by decide

theorem card_majFiber1 : majFiber1.card = 4 := by decide

theorem card_majFiber (y : Bool) : (majFiber y).card = 4 := by
  cases y <;> simp [majFiber, card_majFiber0, card_majFiber1]

/-- Any linear functional over ANY commutative ring `R` that is constant on `majFiber y` is zero. -/
theorem majFiber_functional_const_imp_zero {R : Type*} [CommRing R] (y : Bool)
    (u : Fin 3 → R) (c : R)
    (hconst : ∀ x ∈ majFiber y, (∑ i : Fin 3, u i * bitTo R (x i)) = c) :
    u = 0 := by
  cases y
  · have h0 := hconst b000 (by simp [majFiber, majFiber0])
    have h1 := hconst b100 (by simp [majFiber, majFiber0])
    have h2 := hconst b010 (by simp [majFiber, majFiber0])
    have h3 := hconst b001 (by simp [majFiber, majFiber0])
    simp [b000, b100, b010, b001, bitTo] at h0 h1 h2 h3
    ext i
    fin_cases i
    · change u 0 = 0; rw [h1, ← h0]
    · change u 1 = 0; rw [h2, ← h0]
    · change u 2 = 0; rw [h3, ← h0]
  · have h0 := hconst b111 (by simp [majFiber, majFiber1])
    have h1 := hconst b011 (by simp [majFiber, majFiber1])
    have h2 := hconst b101 (by simp [majFiber, majFiber1])
    have h3 := hconst b110 (by simp [majFiber, majFiber1])
    simp [Fin.sum_univ_three, b111, b011, b101, b110, bitTo] at h0 h1 h2 h3
    ext i
    fin_cases i
    · change u 0 = 0
      have : u 0 + (u 1 + u 2) = 0 + (u 1 + u 2) := by rw [← add_assoc, h0, zero_add, h1]
      exact add_right_cancel this
    · change u 1 = 0
      have : u 1 + (u 0 + u 2) = 0 + (u 0 + u 2) := by
        calc
          u 1 + (u 0 + u 2) = u 0 + u 1 + u 2 := by ring
          _ = c := h0
          _ = u 0 + u 2 := h2.symm
          _ = 0 + (u 0 + u 2) := (zero_add _).symm
      exact add_right_cancel this
    · change u 2 = 0
      have : (u 0 + u 1) + u 2 = (u 0 + u 1) + 0 := by rw [h0, add_zero, h3]
      exact add_left_cancel this

/-- **Affine Span Theorem over ANY field `K` (`92S` §3):**
Both majority fibers `F₀` and `F₁` affinely span `K^3`. -/
theorem majFiber_affineSpan_top (K : Type*) [Field K] (y : Bool) :
    affineSpan K (bitVec K '' (majFiber y : Set (Fin 3 → Bool))) = ⊤ := by
  let S : Set (Fin 3 → K) := bitVec K '' (majFiber y : Set (Fin 3 → Bool))
  have hvec : ∀ i : Fin 3, Pi.single i (1 : K) ∈ vectorSpan K S := by
    cases y
    · have h0mem : bitVec K b000 ∈ S := ⟨b000, by simp [majFiber, majFiber0], rfl⟩
      have h1mem : bitVec K b100 ∈ S := ⟨b100, by simp [majFiber, majFiber0], rfl⟩
      have h2mem : bitVec K b010 ∈ S := ⟨b010, by simp [majFiber, majFiber0], rfl⟩
      have h3mem : bitVec K b001 ∈ S := ⟨b001, by simp [majFiber, majFiber0], rfl⟩
      intro i
      fin_cases i
      · change Pi.single (0 : Fin 3) (1 : K) ∈ vectorSpan K S
        have heq : (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) = bitVec K b100 -ᵥ bitVec K b000 := by
          ext j; fin_cases j <;> simp [bitVec, bitTo, b100, b000]
        rw [heq]; exact vsub_mem_vectorSpan K h1mem h0mem
      · change Pi.single (1 : Fin 3) (1 : K) ∈ vectorSpan K S
        have heq : (Pi.single (1 : Fin 3) (1 : K) : Fin 3 → K) = bitVec K b010 -ᵥ bitVec K b000 := by
          ext j; fin_cases j <;> simp [bitVec, bitTo, b010, b000]
        rw [heq]; exact vsub_mem_vectorSpan K h2mem h0mem
      · change Pi.single (2 : Fin 3) (1 : K) ∈ vectorSpan K S
        have heq : (Pi.single (2 : Fin 3) (1 : K) : Fin 3 → K) = bitVec K b001 -ᵥ bitVec K b000 := by
          ext j; fin_cases j <;> simp [bitVec, bitTo, b001, b000]
        rw [heq]; exact vsub_mem_vectorSpan K h3mem h0mem
    · have h0mem : bitVec K b111 ∈ S := ⟨b111, by simp [majFiber, majFiber1], rfl⟩
      have h1mem : bitVec K b011 ∈ S := ⟨b011, by simp [majFiber, majFiber1], rfl⟩
      have h2mem : bitVec K b101 ∈ S := ⟨b101, by simp [majFiber, majFiber1], rfl⟩
      have h3mem : bitVec K b110 ∈ S := ⟨b110, by simp [majFiber, majFiber1], rfl⟩
      intro i
      fin_cases i
      · change Pi.single (0 : Fin 3) (1 : K) ∈ vectorSpan K S
        have heq : (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) = bitVec K b111 -ᵥ bitVec K b011 := by
          ext j; fin_cases j <;> simp [bitVec, bitTo, b111, b011]
        rw [heq]; exact vsub_mem_vectorSpan K h0mem h1mem
      · change Pi.single (1 : Fin 3) (1 : K) ∈ vectorSpan K S
        have heq : (Pi.single (1 : Fin 3) (1 : K) : Fin 3 → K) = bitVec K b111 -ᵥ bitVec K b101 := by
          ext j; fin_cases j <;> simp [bitVec, bitTo, b111, b101]
        rw [heq]; exact vsub_mem_vectorSpan K h0mem h2mem
      · change Pi.single (2 : Fin 3) (1 : K) ∈ vectorSpan K S
        have heq : (Pi.single (2 : Fin 3) (1 : K) : Fin 3 → K) = bitVec K b111 -ᵥ bitVec K b110 := by
          ext j; fin_cases j <;> simp [bitVec, bitTo, b111, b110]
        rw [heq]; exact vsub_mem_vectorSpan K h0mem h3mem
  have hvec_all : ∀ v : Fin 3 → K, v ∈ vectorSpan K S := by
    intro v
    have hdecomp : v = ∑ i : Fin 3, v i • (Pi.single i (1 : K) : Fin 3 → K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (v i) (hvec i)
  have hbase : ∃ p₀ ∈ S, True := by
    cases y
    · exact ⟨bitVec K b000, ⟨b000, by simp [majFiber, majFiber0], rfl⟩, trivial⟩
    · exact ⟨bitVec K b111, ⟨b111, by simp [majFiber, majFiber1], rfl⟩, trivial⟩
  rcases hbase with ⟨p₀, hp₀, _⟩
  rw [eq_top_iff]
  intro v _
  have hv : (v -ᵥ p₀) +ᵥ p₀ = v := vsub_vadd v p₀
  rw [← hv]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (by rw [direction_affineSpan]; exact hvec_all (v -ᵥ p₀))
    (subset_affineSpan K S hp₀)

/-- Both majority fibers affinely span `𝔽₂³`. -/
theorem majFiber_affineSpan_zmod2 (y : Bool) :
    affineSpan (ZMod 2) (bitVec (ZMod 2) '' (majFiber y : Set (Fin 3 → Bool))) = ⊤ :=
  majFiber_affineSpan_top (ZMod 2) y

/-- Both majority fibers affinely span `𝔽₃³`. -/
theorem majFiber_affineSpan_zmod3 (y : Bool) :
    affineSpan (ZMod 3) (bitVec (ZMod 3) '' (majFiber y : Set (Fin 3 → Bool))) = ⊤ :=
  majFiber_affineSpan_top (ZMod 3) y

/-- Primitive cube root of unity `ω = exp(2 π i / 3) ∈ ℂ`. -/
noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega3_eq : omega3 = (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  unfold omega3
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  ring

theorem omega3_sq_eq : omega3 ^ 2 = (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [omega3_eq]
  apply Complex.ext
  · simp [pow_two, Complex.mul_re, Complex.add_re, Complex.mul_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [pow_two, Complex.mul_im, Complex.add_im, Complex.mul_re]
    ring

theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [show omega3 ^ 3 = omega3 ^ 2 * omega3 by ring, omega3_sq_eq, omega3_eq]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [Complex.mul_re, Complex.mul_im]
    ring

theorem normSq_omega3 : Complex.normSq omega3 = 1 := by
  rw [omega3_eq, Complex.normSq_apply]
  have hre : ((-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I).re = -1 / 2 := by
    simp
  have him : ((-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I).im = Real.sqrt 3 / 2 := by
    simp
  rw [hre, him]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Joint mod-6 phase `(-1)^a * ω^b` for `(a, b) ∈ ZMod 2 × ZMod 3`. -/
noncomputable def jointPhase (a : ZMod 2) (b : ZMod 3) : ℂ :=
  (-1 : ℂ) ^ a.val * omega3 ^ b.val

theorem normSq_jointPhase (a : ZMod 2) (b : ZMod 3) :
    Complex.normSq (jointPhase a b) = 1 := by
  unfold jointPhase
  rw [map_mul, map_pow, map_pow, normSq_omega3, one_pow, mul_one]
  have hneg : Complex.normSq (-1 : ℂ) = 1 := by simp [Complex.normSq_apply]
  rw [hneg, one_pow]

/-- Exact separation of distinct 6th roots of unity:
if `(a₁, b₁) ≠ (a₂, b₂)` in `ZMod 2 × ZMod 3`, then `‖phase(a₁, b₁) - phase(a₂, b₂)‖² ≥ 1`. -/
theorem one_le_normSq_sub_jointPhase {a₁ a₂ : ZMod 2} {b₁ b₂ : ZMod 3}
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    1 ≤ Complex.normSq (jointPhase a₁ b₁ - jointPhase a₂ b₂) := by
  have hz2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
    intro a; fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hz3_cases : ∀ b : ZMod 3, b = 0 ∨ b = 1 ∨ b = 2 := by
    intro b; fin_cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hval2 : (2 : ZMod 3).val = 2 := by decide
  have hphase_factor :
      ∀ (a : ZMod 2) (b : ZMod 3), (a, b) ≠ (0, 0) →
        1 ≤ Complex.normSq (1 - jointPhase a b) := by
    intro a b hab
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rcases hz2_cases a with rfl | rfl <;> rcases hz3_cases b with rfl | rfl | rfl
    · exact absurd rfl hab
    · have hval : 1 - jointPhase 0 1 = (3 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
        simp only [jointPhase, ZMod.val_zero, pow_zero, one_mul, ZMod.val_one, pow_one, omega3_eq]
        ring
      rw [hval, Complex.normSq_apply]
      have hre : ((3 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I).re = 3 / 2 := by simp
      have him : ((3 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I).im = -(Real.sqrt 3 / 2) := by simp
      rw [hre, him]; nlinarith
    · have hval : 1 - jointPhase 0 2 = (3 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
        simp only [jointPhase, ZMod.val_zero, pow_zero, one_mul, hval2, omega3_sq_eq]
        ring
      rw [hval, Complex.normSq_apply]
      have hre : ((3 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I).re = 3 / 2 := by simp
      have him : ((3 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I).im = Real.sqrt 3 / 2 := by simp
      rw [hre, him]; nlinarith
    · have hval : 1 - jointPhase 1 0 = (2 : ℂ) := by
        simp only [jointPhase, ZMod.val_one, pow_one, ZMod.val_zero, pow_zero, mul_one]
        norm_num
      rw [hval, Complex.normSq_apply]
      norm_num
    · have hval : 1 - jointPhase 1 1 = (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
        simp only [jointPhase, ZMod.val_one, pow_one, omega3_eq]
        ring
      rw [hval, Complex.normSq_apply]
      have hre : ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I).re = 1 / 2 := by simp
      have him : ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I).im = Real.sqrt 3 / 2 := by simp
      rw [hre, him]; nlinarith
    · have hval : 1 - jointPhase 1 2 = (1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
        simp only [jointPhase, ZMod.val_one, pow_one, hval2, omega3_sq_eq]
        ring
      rw [hval, Complex.normSq_apply]
      have hre : ((1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I).re = 1 / 2 := by simp
      have him : ((1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I).im = -(Real.sqrt 3 / 2) := by simp
      rw [hre, him]; nlinarith
  have hmul_phase :
      jointPhase a₂ b₂ = jointPhase a₁ b₁ * jointPhase (a₂ - a₁) (b₂ - b₁) := by
    have h2_mod : ∀ n : ℕ, (-1 : ℂ) ^ (n % 2) = (-1 : ℂ) ^ n := by
      intro n
      have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul]
      norm_num
    have h3_mod : ∀ n : ℕ, omega3 ^ (n % 3) = omega3 ^ n := by
      intro n
      have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, omega3_cube, one_pow, one_mul]
    have h2 : (-1 : ℂ) ^ a₂.val = (-1 : ℂ) ^ a₁.val * (-1 : ℂ) ^ (a₂ - a₁).val := by
      have hadd : a₁ + (a₂ - a₁) = a₂ := add_sub_cancel a₁ a₂
      conv_lhs => rw [← hadd]
      rw [ZMod.val_add, h2_mod, pow_add]
    have h3 : omega3 ^ b₂.val = omega3 ^ b₁.val * omega3 ^ (b₂ - b₁).val := by
      have hadd : b₁ + (b₂ - b₁) = b₂ := add_sub_cancel b₁ b₂
      conv_lhs => rw [← hadd]
      rw [ZMod.val_add, h3_mod, pow_add]
    unfold jointPhase
    rw [h2, h3]
    ring
  have hne_diff : (a₂ - a₁, b₂ - b₁) ≠ (0, 0) := by
    intro h0
    apply hne
    have h1 : a₂ - a₁ = 0 := congrArg Prod.fst h0
    have h2 : b₂ - b₁ = 0 := congrArg Prod.snd h0
    exact Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm
  have hsub : jointPhase a₁ b₁ - jointPhase a₂ b₂ =
      jointPhase a₁ b₁ * (1 - jointPhase (a₂ - a₁) (b₂ - b₁)) := by
    rw [hmul_phase]; ring
  rw [hsub, map_mul, normSq_jointPhase, one_mul]
  exact hphase_factor (a₂ - a₁) (b₂ - b₁) hne_diff

/-- Exact 4-point parallelogram / pairwise squared-distance identity over `ℂ`:
`‖z₀ + z₁ + z₂ + z₃‖² + ∑_{0≤i<j≤3} ‖z_i - z_j‖² = 4 (‖z₀‖² + ‖z₁‖² + ‖z₂‖² + ‖z₃‖²)`. -/
theorem normSq_four_sum_add_pairwise (z₀ z₁ z₂ z₃ : ℂ) :
    Complex.normSq (z₀ + z₁ + z₂ + z₃) +
      (Complex.normSq (z₀ - z₁) + Complex.normSq (z₀ - z₂) + Complex.normSq (z₀ - z₃) +
        Complex.normSq (z₁ - z₂) + Complex.normSq (z₁ - z₃) + Complex.normSq (z₂ - z₃)) =
    4 * (Complex.normSq z₀ + Complex.normSq z₁ + Complex.normSq z₂ + Complex.normSq z₃) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Local joint mod-6 character on a 3-bit block (`92S` §3):
`χ_{u,v}(x) = (-1)^{u·x} * ω^{v·x}`. -/
noncomputable def localChar (u : Fin 3 → ZMod 2) (v : Fin 3 → ZMod 3) (x : Fin 3 → Bool) : ℂ :=
  jointPhase (∑ i : Fin 3, u i * bitTo (ZMod 2) (x i))
    (∑ i : Fin 3, v i * bitTo (ZMod 3) (x i))

/-- **Exact Local Character Squared-Modulus Bound (`92S` §3):**
For EVERY nonzero `(u, v) ∈ (ZMod 2)^3 × (ZMod 3)^3` and either majority fiber `F_y`,
`‖(1/4) ∑_{x ∈ F_y} χ_{u,v}(x)‖² ≤ 15/16`. -/
theorem majFiber_localChar_norm_sq_le (y : Bool) (u : Fin 3 → ZMod 2) (v : Fin 3 → ZMod 3)
    (huv : (u, v) ≠ (0, 0)) :
    ‖(1 / 4 : ℂ) * ∑ x ∈ majFiber y, localChar u v x‖ ^ 2 ≤ 15 / 16 := by
  -- Helper for any 4 points `x₀, x₁, x₂, x₃` with at least one distinct pair of phase exponents.
  have hfour : ∀ (x₀ x₁ x₂ x₃ : Fin 3 → Bool),
      (∃ i j : Fin 4,
        let xs : Fin 4 → (Fin 3 → Bool) := fun k => match k with
          | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃
        (∑ k : Fin 3, u k * bitTo (ZMod 2) (xs i k),
         ∑ k : Fin 3, v k * bitTo (ZMod 3) (xs i k)) ≠
        (∑ k : Fin 3, u k * bitTo (ZMod 2) (xs j k),
         ∑ k : Fin 3, v k * bitTo (ZMod 3) (xs j k))) →
      Complex.normSq (localChar u v x₀ + localChar u v x₁ + localChar u v x₂ + localChar u v x₃) ≤ 15 := by
    intro x₀ x₁ x₂ x₃ hne
    let xs : Fin 4 → (Fin 3 → Bool) := fun k => match k with
      | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃
    have hpara := normSq_four_sum_add_pairwise
      (localChar u v x₀) (localChar u v x₁) (localChar u v x₂) (localChar u v x₃)
    have hz0 : Complex.normSq (localChar u v x₀) = 1 := normSq_jointPhase _ _
    have hz1 : Complex.normSq (localChar u v x₁) = 1 := normSq_jointPhase _ _
    have hz2 : Complex.normSq (localChar u v x₂) = 1 := normSq_jointPhase _ _
    have hz3 : Complex.normSq (localChar u v x₃) = 1 := normSq_jointPhase _ _
    have hpair_ge :
        1 ≤ Complex.normSq (localChar u v x₀ - localChar u v x₁) +
          Complex.normSq (localChar u v x₀ - localChar u v x₂) +
          Complex.normSq (localChar u v x₀ - localChar u v x₃) +
          Complex.normSq (localChar u v x₁ - localChar u v x₂) +
          Complex.normSq (localChar u v x₁ - localChar u v x₃) +
          Complex.normSq (localChar u v x₂ - localChar u v x₃) := by
      rcases hne with ⟨i, j, hij⟩
      have hge1 : 1 ≤ Complex.normSq (localChar u v (xs i) - localChar u v (xs j)) :=
        one_le_normSq_sub_jointPhase hij
      have hnn01 := Complex.normSq_nonneg (localChar u v x₀ - localChar u v x₁)
      have hnn02 := Complex.normSq_nonneg (localChar u v x₀ - localChar u v x₂)
      have hnn03 := Complex.normSq_nonneg (localChar u v x₀ - localChar u v x₃)
      have hnn12 := Complex.normSq_nonneg (localChar u v x₁ - localChar u v x₂)
      have hnn13 := Complex.normSq_nonneg (localChar u v x₁ - localChar u v x₃)
      have hnn23 := Complex.normSq_nonneg (localChar u v x₂ - localChar u v x₃)
      have hsymm : ∀ a b : ℂ, Complex.normSq (a - b) = Complex.normSq (b - a) := by
        intro a b; rw [← neg_sub b a, Complex.normSq_neg]
      fin_cases i <;> fin_cases j <;> dsimp only [xs] at hge1 hij
      · exact absurd rfl hij
      · linarith
      · linarith
      · linarith
      · rw [hsymm] at hge1; linarith
      · exact absurd rfl hij
      · linarith
      · linarith
      · rw [hsymm] at hge1; linarith
      · rw [hsymm] at hge1; linarith
      · exact absurd rfl hij
      · linarith
      · rw [hsymm] at hge1; linarith
      · rw [hsymm] at hge1; linarith
      · rw [hsymm] at hge1; linarith
      · exact absurd rfl hij
    linarith
  -- Convert `‖(1/4) * S‖^2` to `Complex.normSq S / 16`.
  have hnorm_eq :
      ‖(1 / 4 : ℂ) * ∑ x ∈ majFiber y, localChar u v x‖ ^ 2 =
        Complex.normSq (∑ x ∈ majFiber y, localChar u v x) / 16 := by
    rw [norm_mul, mul_pow, show ‖(1 / 4 : ℂ)‖ ^ 2 = 1 / 16 by norm_num, ← Complex.normSq_eq_norm_sq]
    ring
  rw [hnorm_eq]
  -- Deduce existence of two distinct phase pairs on `majFiber y` from affine spanning!
  have hnot_const :
      ∃ x₁ ∈ majFiber y, ∃ x₂ ∈ majFiber y,
        (∑ k : Fin 3, u k * bitTo (ZMod 2) (x₁ k),
         ∑ k : Fin 3, v k * bitTo (ZMod 3) (x₁ k)) ≠
        (∑ k : Fin 3, u k * bitTo (ZMod 2) (x₂ k),
         ∑ k : Fin 3, v k * bitTo (ZMod 3) (x₂ k)) := by
    by_contra hall
    push Not at hall
    have hne_fib : (majFiber y).Nonempty := by
      cases y
      · exact ⟨b000, by simp [majFiber, majFiber0]⟩
      · exact ⟨b111, by simp [majFiber, majFiber1]⟩
    rcases hne_fib with ⟨x₀, hx₀⟩
    have hu0 : u = 0 := majFiber_functional_const_imp_zero y u
      (∑ k : Fin 3, u k * bitTo (ZMod 2) (x₀ k))
      (fun x hx => congrArg Prod.fst (hall x hx x₀ hx₀))
    have hv0 : v = 0 := majFiber_functional_const_imp_zero y v
      (∑ k : Fin 3, v k * bitTo (ZMod 3) (x₀ k))
      (fun x hx => congrArg Prod.snd (hall x hx x₀ hx₀))
    exact huv (Prod.ext hu0 hv0)
  -- Expand the 4-element sum for `y = false` and `y = true`.
  cases y
  · have hsum :
        (∑ x ∈ majFiber false, localChar u v x) =
          localChar u v b000 + localChar u v b100 + localChar u v b010 + localChar u v b001 := by
      have hd1 : b000 ∉ ({b100, b010, b001} : Finset (Fin 3 → Bool)) := by decide
      have hd2 : b100 ∉ ({b010, b001} : Finset (Fin 3 → Bool)) := by decide
      have hd3 : b010 ∉ ({b001} : Finset (Fin 3 → Bool)) := by decide
      simp only [majFiber, Bool.false_eq_true, ↓reduceIte, majFiber0,
        Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
      ring
    rw [hsum]
    have hpair : ∃ i j : Fin 4,
        let xs : Fin 4 → (Fin 3 → Bool) := fun k => match k with
          | 0 => b000 | 1 => b100 | 2 => b010 | 3 => b001
        (∑ k : Fin 3, u k * bitTo (ZMod 2) (xs i k),
         ∑ k : Fin 3, v k * bitTo (ZMod 3) (xs i k)) ≠
        (∑ k : Fin 3, u k * bitTo (ZMod 2) (xs j k),
         ∑ k : Fin 3, v k * bitTo (ZMod 3) (xs j k)) := by
      rcases hnot_const with ⟨x₁, hx₁, x₂, hx₂, hne⟩
      have hidx : ∀ x ∈ majFiber false, ∃ i : Fin 4,
          (match i with | 0 => b000 | 1 => b100 | 2 => b010 | 3 => b001) = x := by
        intro x hx
        simp only [majFiber, Bool.false_eq_true, ↓reduceIte, majFiber0, Finset.mem_insert,
          Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      rcases hidx x₁ hx₁ with ⟨i, rfl⟩
      rcases hidx x₂ hx₂ with ⟨j, rfl⟩
      exact ⟨i, j, hne⟩
    have h15 := hfour b000 b100 b010 b001 hpair
    linarith
  · have hsum :
        (∑ x ∈ majFiber true, localChar u v x) =
          localChar u v b111 + localChar u v b011 + localChar u v b101 + localChar u v b110 := by
      have hd1 : b111 ∉ ({b011, b101, b110} : Finset (Fin 3 → Bool)) := by decide
      have hd2 : b011 ∉ ({b101, b110} : Finset (Fin 3 → Bool)) := by decide
      have hd3 : b101 ∉ ({b110} : Finset (Fin 3 → Bool)) := by decide
      simp only [majFiber, ↓reduceIte, majFiber1,
        Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
      ring
    rw [hsum]
    have hpair : ∃ i j : Fin 4,
        let xs : Fin 4 → (Fin 3 → Bool) := fun k => match k with
          | 0 => b111 | 1 => b011 | 2 => b101 | 3 => b110
        (∑ k : Fin 3, u k * bitTo (ZMod 2) (xs i k),
         ∑ k : Fin 3, v k * bitTo (ZMod 3) (xs i k)) ≠
        (∑ k : Fin 3, u k * bitTo (ZMod 2) (xs j k),
         ∑ k : Fin 3, v k * bitTo (ZMod 3) (xs j k)) := by
      rcases hnot_const with ⟨x₁, hx₁, x₂, hx₂, hne⟩
      have hidx : ∀ x ∈ majFiber true, ∃ i : Fin 4,
          (match i with | 0 => b111 | 1 => b011 | 2 => b101 | 3 => b110) = x := by
        intro x hx
        simp only [majFiber, ↓reduceIte, majFiber1, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      rcases hidx x₁ hx₁ with ⟨i, rfl⟩
      rcases hidx x₂ hx₂ with ⟨j, rfl⟩
      exact ⟨i, j, hne⟩
    have h15 := hfour b111 b011 b101 b110 hpair
    linarith

/-- **Local Character Modulus Bound (`92S` §3):**
`‖(1/4) ∑_{x ∈ F_y} χ_{u,v}(x)‖ ≤ 31/32` for every nonzero `(u, v)`. -/
theorem majFiber_localChar_norm_le (y : Bool) (u : Fin 3 → ZMod 2) (v : Fin 3 → ZMod 3)
    (huv : (u, v) ≠ (0, 0)) :
    ‖(1 / 4 : ℂ) * ∑ x ∈ majFiber y, localChar u v x‖ ≤ 31 / 32 := by
  have hsq := majFiber_localChar_norm_sq_le y u v huv
  have hnn : 0 ≤ ‖(1 / 4 : ℂ) * ∑ x ∈ majFiber y, localChar u v x‖ := norm_nonneg _
  nlinarith

/-- For the trivial local character `(0, 0)`, the fiber average equals `1`. -/
theorem majFiber_localChar_zero (y : Bool) :
    (1 / 4 : ℂ) * ∑ x ∈ majFiber y, localChar 0 0 x = 1 := by
  have hterm : ∀ x ∈ majFiber y, localChar 0 0 x = 1 := by
    intro x _
    simp [localChar, jointPhase]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_majFiber, nsmul_eq_mul, mul_one]
  norm_num

/-- Block support `s(u, v)` of a joint row pair on `m` 3-bit blocks. -/
def blockSupport {m : ℕ} (u : Fin m × Fin 3 → ZMod 2) (v : Fin m × Fin 3 → ZMod 3) :
    Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => (fun i => u (j, i), fun i => v (j, i)) ≠ (0, 0))

/-- Product-fiber joint character expectation on `m` independent 3-bit majority blocks (`92S` §3). -/
noncomputable def prodFiberExpect {m : ℕ} (y : Fin m → Bool)
    (u : Fin m × Fin 3 → ZMod 2) (v : Fin m × Fin 3 → ZMod 3) : ℂ :=
  ∏ j : Fin m, ((1 / 4 : ℂ) * ∑ x ∈ majFiber (y j),
    localChar (fun i => u (j, i)) (fun i => v (j, i)) x)

/-- **Product-Fiber Character Decay Bound (`92S` §3 line 82):**
`|𝔼 χ_{u,v}| ≤ (31/32)^{s(u, v)}` on every product of 3-bit majority fibers. -/
theorem prodFiberExpect_norm_le {m : ℕ} (y : Fin m → Bool)
    (u : Fin m × Fin 3 → ZMod 2) (v : Fin m × Fin 3 → ZMod 3) :
    ‖prodFiberExpect y u v‖ ≤ (31 / 32 : ℝ) ^ (blockSupport u v).card := by
  unfold prodFiberExpect
  rw [norm_prod]
  have hsplit :
      (∏ j : Fin m, ‖(1 / 4 : ℂ) * ∑ x ∈ majFiber (y j),
          localChar (fun i => u (j, i)) (fun i => v (j, i)) x‖) =
        ∏ j ∈ blockSupport u v, ‖(1 / 4 : ℂ) * ∑ x ∈ majFiber (y j),
          localChar (fun i => u (j, i)) (fun i => v (j, i)) x‖ := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro j _ hjnot
    have hzero : ((fun i => u (j, i)), (fun i => v (j, i))) = (0, 0) := by
      by_contra hne
      exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    have hu0 : (fun i => u (j, i)) = 0 := congrArg Prod.fst hzero
    have hv0 : (fun i => v (j, i)) = 0 := congrArg Prod.snd hzero
    rw [hu0, hv0, majFiber_localChar_zero, norm_one]
  rw [hsplit]
  calc
    ∏ j ∈ blockSupport u v, ‖(1 / 4 : ℂ) * ∑ x ∈ majFiber (y j),
        localChar (fun i => u (j, i)) (fun i => v (j, i)) x‖
      ≤ ∏ _j ∈ blockSupport u v, (31 / 32 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j hj => ?_
          exact majFiber_localChar_norm_le (y j) _ _ (Finset.mem_filter.mp hj).2
    _ = (31 / 32 : ℝ) ^ (blockSupport u v).card := by
          rw [Finset.prod_const]

/-! ### 4B. Greedy Matroid Basis-Averaging Price Inequality & Separation Law (`92S` §3) -/

section GreedyBasisAveraging

/-- Predicate: `B ⊆ Fin n` indexes a column basis of `col : Fin n → V`. -/
def IsColBasis (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (col : Fin n → V) (B : Finset (Fin n)) : Prop :=
  LinearIndependent K (fun j : B => col j.1) ∧
    Submodule.span K (col '' (B : Set (Fin n))) = Submodule.span K (Set.range col)

/-- Rank lost upon deleting column subset `S ⊆ Fin n` (`92S` §3 line 86). -/
noncomputable def rankLoss (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (col : Fin n → V) (S : Finset (Fin n)) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range col)) -
    Module.finrank K (Submodule.span K (col '' ((Sᶜ : Finset (Fin n)) : Set (Fin n))))

private lemma card_eq_finrank_span_of_linearIndependent {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {n : ℕ}
    (col : Fin n → V) (B : Finset (Fin n))
    (hli : LinearIndependent K (fun j : B => col j.1)) :
    B.card = Module.finrank K (Submodule.span K (col '' (B : Set (Fin n)))) := by
  have hrange : Set.range (fun j : B => col j.1) = col '' (B : Set (Fin n)) := by
    ext v
    simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- **Greedy Matroid Basis-Averaging Price Inequality (`92S` §3 line 86):**
If deleting any column subset `S` loses rank at most `|S| / T` (`T > 0`), then for EVERY
nonnegative price vector `c : Fin n → ℝ`, there exists a column basis `B` of total price
`∑_{j ∈ B} c j ≤ (1 / T) * ∑_j c j`. -/
theorem greedy_basis_price_le {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {n : ℕ}
    (col : Fin n → V) {T : ℝ} (_hT : 0 < T)
    (hLoss : ∀ S : Finset (Fin n), (rankLoss K col S : ℝ) ≤ (S.card : ℝ) / T)
    (c : Fin n → ℝ) (hc : ∀ j : Fin n, 0 ≤ c j) :
    ∃ B : Finset (Fin n), IsColBasis K col B ∧
      (∑ j ∈ B, c j) ≤ (1 / T) * (∑ j : Fin n, c j) := by
  classical
  -- Sort columns by nondecreasing price via `σ = Tuple.sort c`.
  let σ : Equiv.Perm (Fin n) := Tuple.sort c
  have hmono : Monotone (c ∘ σ) := Tuple.monotone_sort c
  -- Prefix subspaces `U k = span { col (σ i) | i.val < k }`.
  let U : ℕ → Subspace K V := fun k =>
    Submodule.span K ((fun i : Fin n => col (σ i)) '' { i : Fin n | i.val < k })
  -- Greedy basis indices in sorted order: include `i` iff `col (σ i) ∉ U i.val`.
  let Bidx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => col (σ i) ∉ U i.val)
  let B : Finset (Fin n) := Bidx.image σ
  -- 1. Prefix spanning property by induction on `k ≤ n`.
  have hprefix_span : ∀ k : ℕ, k ≤ n →
      Submodule.span K ((fun i : Fin n => col (σ i)) ''
        ((Bidx.filter (fun i : Fin n => i.val < k) : Finset (Fin n)) : Set (Fin n))) = U k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [U]
    | succ k ih =>
      intro hkn
      let ik : Fin n := ⟨k, hkn⟩
      have hU_succ : U (k + 1) = U k ⊔ Submodule.span K {col (σ ik)} := by
        unfold U
        rw [← Submodule.span_union]
        congr 1
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases hlt : i.val < k
          · exact Or.inl ⟨i, hlt, rfl⟩
          · have heq : i = ik := Fin.ext (show i.val = k by omega)
            exact Or.inr (by rw [heq])
        · rintro (⟨i, hi, rfl⟩ | rfl)
          · exact ⟨i, by omega, rfl⟩
          · exact ⟨ik, Nat.lt_succ_self k, rfl⟩
      have hU_ih := ih (by omega)
      by_cases hmem : col (σ ik) ∈ U k
      · -- `ik ∉ Bidx`, so neither side grows.
        have hfilt_eq :
            Bidx.filter (fun i : Fin n => i.val < k + 1) =
              Bidx.filter (fun i : Fin n => i.val < k) := by
          ext i
          simp only [Finset.mem_filter, Bidx, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hnot, hlt⟩
            refine ⟨hnot, ?_⟩
            by_contra hge
            have heq : i = ik := Fin.ext (show i.val = k by omega)
            subst heq
            exact hnot hmem
          · rintro ⟨hnot, hlt⟩
            exact ⟨hnot, by omega⟩
        rw [hfilt_eq, hU_ih, hU_succ, sup_eq_left.mpr (Submodule.span_le.mpr (by simp [hmem]))]
      · -- `ik ∈ Bidx`, so both sides add `col (σ ik)`.
        have hik_B : ik ∈ Bidx := Finset.mem_filter.mpr ⟨Finset.mem_univ ik, hmem⟩
        have hfilt_eq :
            Bidx.filter (fun i : Fin n => i.val < k + 1) =
              insert ik (Bidx.filter (fun i : Fin n => i.val < k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hiB, hlt⟩
            by_cases hlt' : i.val < k
            · exact Or.inr ⟨hiB, hlt'⟩
            · exact Or.inl (Fin.ext (show i.val = k by omega))
          · rintro (rfl | ⟨hiB, hlt⟩)
            · exact ⟨hik_B, Nat.lt_succ_self k⟩
            · exact ⟨hiB, by omega⟩
        rw [hfilt_eq, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq,
          Submodule.span_union, hU_ih, hU_succ, sup_comm]
  -- 2. Full spanning: `span (col '' B) = span (range col)`.
  have hB_span : Submodule.span K (col '' (B : Set (Fin n))) = Submodule.span K (Set.range col) := by
    have himg : col '' (B : Set (Fin n)) =
        (fun i : Fin n => col (σ i)) ''
          ((Bidx.filter (fun i : Fin n => i.val < n) : Finset (Fin n)) : Set (Fin n)) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, B, Finset.mem_image, Finset.mem_filter, Fin.is_lt,
        and_true]
      exact ⟨by rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩,
             by rintro ⟨i, hi, rfl⟩; exact ⟨σ i, ⟨i, hi, rfl⟩, rfl⟩⟩
    have hUn : U n = Submodule.span K (Set.range col) := by
      unfold U
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.is_lt, true_and, Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
    rw [himg, hprefix_span n le_rfl, hUn]
  -- 3. Linear independence of `Bidx` (and hence `B`): largest nonzero index gives a contradiction.
  have hBidx_li : LinearIndependent K (fun i : Bidx => col (σ i.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hsupp_ne : (Finset.univ.filter (fun i : Bidx => g i ≠ 0)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      intro i
      by_contra hgi
      have : i ∈ Finset.univ.filter (fun i : Bidx => g i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    let S := Finset.univ.filter (fun i : Bidx => g i ≠ 0)
    obtain ⟨imax, himax_S, hmax⟩ := Finset.exists_max_image S (fun i : Bidx => i.1.val) hsupp_ne
    have hgmax : g imax ≠ 0 := (Finset.mem_filter.mp himax_S).2
    have hcol_mem : col (σ imax.1) ∈ U imax.1.val := by
      have hsum_S : ∑ i ∈ S, g i • col (σ i.1) = 0 := by
        rw [← hg]
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro i _ hiS
        have hgi0 : g i = 0 := by
          by_contra hne0
          exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩)
        simp [hgi0]
      rw [← Finset.add_sum_erase S _ himax_S] at hsum_S
      have hsolve : col (σ imax.1) = -(g imax)⁻¹ • ∑ i ∈ S.erase imax, g i • col (σ i.1) := by
        have h1 : g imax • col (σ imax.1) = -(∑ i ∈ S.erase imax, g i • col (σ i.1)) :=
          eq_neg_of_add_eq_zero_left hsum_S
        calc
          col (σ imax.1) = (g imax)⁻¹ • (g imax • col (σ imax.1)) := by
              rw [inv_smul_smul₀ hgmax]
          _ = (g imax)⁻¹ • (-(∑ i ∈ S.erase imax, g i • col (σ i.1))) := by rw [h1]
          _ = -(g imax)⁻¹ • ∑ i ∈ S.erase imax, g i • col (σ i.1) := by simp
      rw [hsolve]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => ?_)
      have hiS : i ∈ S := Finset.mem_of_mem_erase hi
      have hine : i ≠ imax := Finset.ne_of_mem_erase hi
      have hle : i.1.val ≤ imax.1.val := hmax i hiS
      have hlt : i.1.val < imax.1.val := by
        refine lt_of_le_of_ne hle ?_
        intro heq
        apply hine
        exact Subtype.ext (Fin.ext heq)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, hlt, rfl⟩)
    exact (Finset.mem_filter.mp imax.2).2 hcol_mem
  have hB_li : LinearIndependent K (fun j : B => col j.1) := by
    let e : Bidx ≃ B :=
      { toFun := fun i => ⟨σ i.1, Finset.mem_image_of_mem σ i.2⟩
        invFun := fun j =>
          ⟨σ.symm j.1, by
            rcases Finset.mem_image.mp j.2 with ⟨i, hi, hij⟩
            have : σ.symm j.1 = i := by rw [← hij]; simp
            rwa [this]⟩
        left_inv := fun i => Subtype.ext (by simp)
        right_inv := fun j => Subtype.ext (by simp) }
    have hcomp : (fun i : Bidx => col (σ i.1)) = (fun j : B => col j.1) ∘ e := by
      ext i; rfl
    rw [hcomp] at hBidx_li
    exact (linearIndependent_equiv e).mp hBidx_li
  -- 4. Threshold count bound: for every `t : Fin n`, `|(Bidx.filter (· ≥ t))| ≤ (n - t.val) / T`.
  have hthresh : ∀ t : Fin n,
      ((Bidx.filter (fun i : Fin n => t ≤ i)).card : ℝ) ≤ ((n - t.val : ℕ) : ℝ) / T := by
    intro t
    let B_lt := Bidx.filter (fun i : Fin n => i.val < t.val)
    let B_ge := Bidx.filter (fun i : Fin n => t ≤ i)
    have hdisj : Disjoint B_lt B_ge := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hlt : i.val < t.val := (Finset.mem_filter.mp h1).2
      have hge : t.val ≤ i.val := (Finset.mem_filter.mp h2).2
      omega
    have hunion : B_lt ∪ B_ge = Bidx := by
      ext i
      simp only [B_lt, B_ge, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        by_cases h : i.val < t.val
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, Fin.le_def.mpr (by omega)⟩
    have hcard_split : B_lt.card + B_ge.card = Bidx.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hBidx_card : Bidx.card = Module.finrank K (Submodule.span K (Set.range col)) := by
      have h1 : B.card = Bidx.card := Finset.card_image_of_injective _ σ.injective
      rw [← h1, card_eq_finrank_span_of_linearIndependent col B hB_li, hB_span]
    have hB_lt_card : B_lt.card = Module.finrank K (U t.val) := by
      let B_lt_img := B_lt.image σ
      have hsub_li : LinearIndependent K (fun j : B_lt_img => col j.1) := by
        let incl : B_lt_img → B := fun j =>
          ⟨j.1, Finset.image_subset_image (Finset.filter_subset _ _) j.2⟩
        have hinj : Function.Injective incl := fun a b hab =>
          Subtype.ext (congrArg (fun x : B => x.1) hab)
        exact hB_li.comp incl hinj
      have hcard_eq : B_lt_img.card = B_lt.card := Finset.card_image_of_injective _ σ.injective
      have hspan_eq : Submodule.span K (col '' (B_lt_img : Set (Fin n))) = U t.val := by
        have himg : col '' (B_lt_img : Set (Fin n)) =
            (fun i : Fin n => col (σ i)) '' (B_lt : Set (Fin n)) := by
          ext v
          simp only [Set.mem_image, Finset.mem_coe, B_lt_img, Finset.mem_image]
          exact ⟨by rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩,
                 by rintro ⟨i, hi, rfl⟩; exact ⟨σ i, ⟨i, hi, rfl⟩, rfl⟩⟩
        rw [himg]
        exact hprefix_span t.val (le_of_lt t.isLt)
      rw [← hcard_eq, card_eq_finrank_span_of_linearIndependent col B_lt_img hsub_li, hspan_eq]
    -- Let `S_t = { σ i | t ≤ i }`. Then `|S_t| = n - t.val` and `span(col '' S_tᶜ) = U t.val`.
    let S_t : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n => t ≤ i)).image σ
    have hSt_card : S_t.card = n - t.val := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hbij : (Finset.univ.filter (fun i : Fin n => t ≤ i)).card =
          (Finset.Ico t.val n).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          have hge : t.val ≤ i.val := (Finset.mem_filter.mp hi).2
          exact Finset.mem_Ico.mpr ⟨hge, i.isLt⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          exact ⟨⟨k, hk2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hk1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have hSt_compl_span :
        Submodule.span K (col '' ((S_tᶜ : Finset (Fin n)) : Set (Fin n))) = U t.val := by
      unfold U
      congr 1
      ext v
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_compl, S_t, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hjnot, rfl⟩
        refine ⟨σ.symm j, ?_, by simp⟩
        by_contra hge
        apply hjnot
        exact ⟨σ.symm j, Fin.le_def.mpr (by omega), by simp⟩
      · rintro ⟨i, hilt, rfl⟩
        refine ⟨σ i, ?_, rfl⟩
        rintro ⟨i', hi'ge, heq⟩
        have : i' = i := σ.injective heq
        subst this
        have : t.val ≤ i'.val := hi'ge
        omega
    have hge_eq_loss : B_ge.card = rankLoss K col S_t := by
      unfold rankLoss
      rw [hSt_compl_span, ← hBidx_card, ← hB_lt_card]
      omega
    rw [hge_eq_loss, ← hSt_card]
    exact hLoss S_t
  -- 5. Discrete Abel summation (layer-cake formula) for nonnegative sorted prices.
  let gap : Fin n → ℝ := fun t =>
    if h0 : t.val = 0 then c (σ t) else c (σ t) - c (σ ⟨t.val - 1, by omega⟩)
  have hgap_nn : ∀ t : Fin n, 0 ≤ gap t := by
    intro t
    unfold gap
    split_ifs with h0
    · exact hc (σ t)
    · have htlt : t.val < n := t.isLt
      have hle : (⟨t.val - 1, by omega⟩ : Fin n) ≤ t := Fin.le_def.mpr (Nat.sub_le t.val 1)
      have := hmono hle
      dsimp [Function.comp] at this
      linarith
  have hc_decomp : ∀ i : Fin n, c (σ i) = ∑ t ∈ Finset.univ.filter (fun t : Fin n => t ≤ i), gap t := by
    intro i
    have hind : ∀ k : ℕ, (hk : k < n) →
        c (σ ⟨k, hk⟩) = ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val ≤ k), gap t := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hfilt : Finset.univ.filter (fun t : Fin n => t.val ≤ 0) = {⟨0, hk⟩} := by
          ext t; simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton]
        simp [gap]
      | succ k ih =>
        intro hk
        have hk' : k < n := by omega
        have hfilt :
            Finset.univ.filter (fun t : Fin n => t.val ≤ k + 1) =
              insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun t : Fin n => t.val ≤ k)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨k + 1, hk⟩ : Fin n) ∉ Finset.univ.filter (fun t : Fin n => t.val ≤ k) := by
          simp
        rw [hfilt, Finset.sum_insert hnot, ← ih hk']
        have hgap_succ : gap ⟨k + 1, hk⟩ = c (σ ⟨k + 1, hk⟩) - c (σ ⟨k, hk'⟩) := by
          simp [gap]
        rw [hgap_succ]
        ring
    exact hind i.val i.isLt
  -- Swap sums on `B` and on `univ`!
  have hsum_B :
      (∑ j ∈ B, c j) = ∑ t : Fin n, gap t * ((Bidx.filter (fun i : Fin n => t ≤ i)).card : ℝ) := by
    have h1 : (∑ j ∈ B, c j) = ∑ i ∈ Bidx, c (σ i) :=
      Finset.sum_image (fun a _ b _ hab => σ.injective hab)
    rw [h1]
    calc
      ∑ i ∈ Bidx, c (σ i)
        = ∑ i ∈ Bidx, ∑ t : Fin n, (if t ≤ i then gap t else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hc_decomp i, Finset.sum_filter]
      _ = ∑ t : Fin n, ∑ i ∈ Bidx, (if t ≤ i then gap t else 0) := Finset.sum_comm
      _ = ∑ t : Fin n, gap t * ((Bidx.filter (fun i : Fin n => t ≤ i)).card : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_all :
      (∑ j : Fin n, c j) = ∑ t : Fin n, gap t * ((n - t.val : ℕ) : ℝ) := by
    have h1 : (∑ j : Fin n, c j) = ∑ i : Fin n, c (σ i) :=
      (Equiv.sum_comp σ c).symm
    rw [h1]
    calc
      ∑ i : Fin n, c (σ i)
        = ∑ i : Fin n, ∑ t : Fin n, (if t ≤ i then gap t else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hc_decomp i, Finset.sum_filter]
      _ = ∑ t : Fin n, ∑ i : Fin n, (if t ≤ i then gap t else 0) := Finset.sum_comm
      _ = ∑ t : Fin n, gap t * ((n - t.val : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 2
            have hbij : (Finset.univ.filter (fun i : Fin n => t ≤ i)).card =
                (Finset.Ico t.val n).card := by
              refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
              · intro i hi
                exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
              · intro a _ b _ hab; exact Fin.ext hab
              · intro k hk
                rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
                exact ⟨⟨k, hk2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hk1⟩, rfl⟩
            rw [hbij, Nat.card_Ico]
  -- Combine via the threshold inequality!
  refine ⟨B, ⟨hB_li, hB_span⟩, ?_⟩
  rw [hsum_B, hsum_all, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  calc
    gap t * ((Bidx.filter (fun i : Fin n => t ≤ i)).card : ℝ)
      ≤ gap t * (((n - t.val : ℕ) : ℝ) / T) :=
          mul_le_mul_of_nonneg_left (hthresh t) (hgap_nn t)
    _ = 1 / T * (gap t * ((n - t.val : ℕ) : ℝ)) := by ring

/-- **Residual-Subspace Rank-Loss Bridge (`92S` §3 line 86):**
For any subspace `Z ≤ (Fin m × Fin b → K)` obeying the residual condition
`T * dim (Z ⊓ V_J) ≤ |J|` for all block sets `J ⊆ Fin m`, the coordinate evaluation columns
`evalCol p : Z →ₗ[K] K` satisfy `rankLoss evalCol S ≤ |S| / T` for every `S ⊆ Fin m × Fin b`. -/
theorem subspace_eval_rankLoss_le {K : Type*} [Field K] {m b : ℕ}
    (Z : Subspace K (Fin m × Fin b → K)) {T : ℝ} (hT : 0 < T)
    (hRes : ∀ J : Finset (Fin m),
      (T : ℝ) * (Module.finrank K ↥(Z ⊓ blockCoordSubspace K m b J) : ℝ) ≤ (J.card : ℝ)) :
    let e : Fin (m * b) ≃ Fin m × Fin b := finProdFinEquiv.symm
    let evalCol : Fin (m * b) → (Z →ₗ[K] K) := fun idx =>
      { toFun := fun z => z.1 (e idx)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    ∀ S : Finset (Fin (m * b)), (rankLoss K evalCol S : ℝ) ≤ (S.card : ℝ) / T := by
  classical
  intro e evalCol S
  -- Evaluate `dim (span (range evalCol))` and `dim (span (evalCol '' Sᶜ))` via restriction maps!
  -- Restriction linear map `res R : Z →ₗ[K] (R → K)` has kernel `{ z ∈ Z | ∀ idx ∈ R, z (e idx) = 0 }`.
  have hdual_span :
      ∀ (R : Finset (Fin (m * b))),
        Module.finrank K (Submodule.span K (evalCol '' (R : Set (Fin (m * b))))) +
          Module.finrank K ↥(LinearMap.ker (LinearMap.pi (fun idx : R => evalCol idx.1))) =
        Module.finrank K Z := by
    intro R
    -- `dual` of `res : Z →ₗ[K] (R → K)` has range precisely `span (evalCol '' R)`!
    let res : Z →ₗ[K] (R → K) := LinearMap.pi (fun idx : R => evalCol idx.1)
    let dualMap : (R → K) →ₗ[K] (Z →ₗ[K] K) :=
      { toFun := fun α => ∑ idx : R, α idx • evalCol idx.1
        map_add' := fun α β => by
          ext z; simp [Finset.sum_add_distrib, add_smul]
        map_smul' := fun c α => by
          ext z; simp [Finset.smul_sum, mul_smul] }
    have hrange_eq : LinearMap.range dualMap = Submodule.span K (evalCol '' (R : Set (Fin (m * b)))) := by
      apply le_antisymm
      · rintro _ ⟨α, rfl⟩
        refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ (α idx) ?_
        exact Submodule.subset_span ⟨idx.1, idx.2, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨idx, hidx, rfl⟩
        refine ⟨Pi.single ⟨idx, hidx⟩ 1, ?_⟩
        ext z
        simp [dualMap, Pi.single_apply]
    -- Show `finrank (range dualMap) = finrank (range res)` by pairing `Z / ker res` with `range dualMap`.
    -- Actually even simpler: `dualMap` is literally `res.dualMap` composed with standard dual of `R → K`!
    -- Even more directly: `finrank (range res) = finrank (range (LinearMap.dualMap res))`!
    let evalDual : (R → K) ≃ₗ[K] Module.Dual K (R → K) :=
      { toFun := fun α =>
          { toFun := fun v => ∑ idx : R, α idx * v idx
            map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c v => by simp [Finset.mul_sum, mul_left_comm] }
        map_add' := fun α β => by ext v; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c α => by ext v; simp [Finset.mul_sum, mul_assoc]
        invFun := fun φ idx => φ (Pi.single idx 1)
        left_inv := fun α => by
          ext idx
          simp [Pi.single_apply]
        right_inv := fun φ => by
          ext idx
          simp [Pi.single_apply] }
    have hcomp : dualMap = res.dualMap.comp evalDual.toLinearMap := by
      ext α z
      simp [dualMap, evalDual, res, LinearMap.dualMap_apply]
    have hrange_dual : LinearMap.range dualMap = LinearMap.range res.dualMap := by
      rw [hcomp, LinearMap.range_comp_of_range_eq_top _ evalDual.range]
    have hfinrank_dual : Module.finrank K (LinearMap.range res.dualMap) =
        Module.finrank K (LinearMap.range res) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker res
      have h2 := LinearMap.finrank_range_add_finrank_ker res.dualMap
      have hker_dual :
          Module.finrank K (LinearMap.ker res.dualMap) +
            Module.finrank K (LinearMap.range res) = Module.finrank K (R → K) := by
        have hsub : LinearMap.ker res.dualMap = (LinearMap.range res).dualAnnihilator := by
          ext φ
          simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.ext_iff,
            LinearMap.dualMap_apply, LinearMap.zero_apply, LinearMap.mem_range]
          constructor
          · rintro h _ ⟨z, rfl⟩; exact h z
          · intro h z; exact h (res z) ⟨z, rfl⟩
        rw [hsub]
        have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range res)
        omega
      have hdim_dual : Module.finrank K (Module.Dual K (R → K)) = Module.finrank K (R → K) :=
        Subspace.dual_finrank_eq
      omega
    rw [← hrange_eq, hrange_dual, hfinrank_dual]
    exact LinearMap.finrank_range_add_finrank_ker res
  -- Apply `hdual_span` to `R = Finset.univ` (kernel is `⊥`!) and `R = Sᶜ`.
  have hfull : Module.finrank K (Submodule.span K (Set.range evalCol)) = Module.finrank K Z := by
    have h1 := hdual_span Finset.univ
    have himg : evalCol '' ((Finset.univ : Finset (Fin (m * b))) : Set (Fin (m * b))) =
        Set.range evalCol := by
      ext f; simp
    have hker0 : LinearMap.ker (LinearMap.pi (fun idx : (Finset.univ : Finset (Fin (m * b))) => evalCol idx.1)) = ⊥ := by
      ext z
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro hz
        apply Subtype.ext
        ext p
        have h := congrFun hz ⟨e.symm p, Finset.mem_univ _⟩
        simpa [evalCol] using h
      · rintro rfl; ext idx; rfl
    rw [himg, hker0, finrank_bot, add_zero] at h1
    exact h1
  have hcompl := hdual_span Sᶜ
  -- Kernel on `Sᶜ` injects linearly into `Z ⊓ blockCoordSubspace K m b J` where `J = (S.image e).image Prod.fst`.
  let J : Finset (Fin m) := S.image (fun idx => (e idx).1)
  have hker_le :
      Module.finrank K ↥(LinearMap.ker (LinearMap.pi (fun idx : (Sᶜ : Finset (Fin (m * b))) => evalCol idx.1))) ≤
        Module.finrank K ↥(Z ⊓ blockCoordSubspace K m b J) := by
    let incl : ↥(LinearMap.ker (LinearMap.pi (fun idx : (Sᶜ : Finset (Fin (m * b))) => evalCol idx.1))) →ₗ[K]
        ↥(Z ⊓ blockCoordSubspace K m b J) :=
      { toFun := fun z =>
          ⟨z.1.1, z.1.2, by
            intro p hpJ
            have hnotS : e.symm p ∉ S := by
              intro hS
              apply hpJ
              exact Finset.mem_image.mpr ⟨e.symm p, hS, by simp⟩
            have hmemC : e.symm p ∈ Sᶜ := Finset.mem_compl.mpr hnotS
            have hz := congrFun z.2 ⟨e.symm p, hmemC⟩
            simpa [evalCol] using hz⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := by
      intro x y hab
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(Z ⊓ blockCoordSubspace K m b J) => z.1) hab))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hloss_le : rankLoss K evalCol S ≤ Module.finrank K ↥(Z ⊓ blockCoordSubspace K m b J) := by
    unfold rankLoss
    rw [hfull]
    omega
  have hJ_card : J.card ≤ S.card := Finset.card_image_le
  have hResJ := hRes J
  have h1 : (rankLoss K evalCol S : ℝ) ≤ (Module.finrank K ↥(Z ⊓ blockCoordSubspace K m b J) : ℝ) := by
    exact_mod_cast hloss_le
  have h2 : (J.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hJ_card
  rw [le_div_iff₀ hT]
  nlinarith

/-- **Basis-Averaging Law Existence via Finite-Dimensional Separation (`92S` §3 line 86):**
Under the column rank-loss condition `rankLoss K col S ≤ |S| / T` (`T > 0`), there exists a
probability distribution `w` supported on the column bases of `col` whose marginal inclusion
probability on EVERY column `j : Fin n` is at most `1 / T`. -/
theorem exists_basis_averaging_law {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {n : ℕ}
    (col : Fin n → V) {T : ℝ} (hT : 0 < T)
    (hLoss : ∀ S : Finset (Fin n), (rankLoss K col S : ℝ) ≤ (S.card : ℝ) / T) :
    ∃ (bases : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ),
      (∀ B ∈ bases, IsColBasis K col B) ∧
      (∀ B ∈ bases, 0 ≤ w B) ∧
      (∑ B ∈ bases, w B = 1) ∧
      (∀ j : Fin n, (∑ B ∈ bases, if j ∈ B then w B else 0) ≤ 1 / T) := by
  classical
  let ind : Finset (Fin n) → (Fin n → ℝ) := fun B j => if j ∈ B then 1 else 0
  let allBases : Finset (Finset (Fin n)) := Finset.univ.filter (IsColBasis K col)
  let S_pts : Finset (Fin n → ℝ) := allBases.image ind
  let K_hull : Set (Fin n → ℝ) := convexHull ℝ (S_pts : Set (Fin n → ℝ))
  let Box : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (1 / T))
  -- Show `K_hull` and `Box` intersect (otherwise Hahn-Banach separation contradicts `greedy_basis_price_le`!).
  have hmeet : (K_hull ∩ Box).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint K_hull Box := Set.disjoint_iff_inter_eq_empty.mpr hempty
    have hK_compact : IsCompact K_hull := S_pts.finite_toSet.isCompact_convexHull ℝ
    have hK_conv : Convex ℝ K_hull := convex_convexHull ℝ _
    have hBox_closed : IsClosed Box := isClosed_set_pi fun _ _ => isClosed_Icc
    have hBox_conv : Convex ℝ Box := convex_pi fun _ _ => convex_Icc _ _
    obtain ⟨f, u, v, hfK, huv, hfBox⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_compact hBox_conv hBox_closed hdisj
    -- Negate `f` to get `∀ y ∈ Box, g y < -v < -u < ∀ x ∈ K_hull, g x`.
    -- Actually `hfK : ∀ x ∈ K_hull, f x < u`, `u < v`, `hfBox : ∀ y ∈ Box, v < f y`.
    -- Define `g = -f`, so `∀ y ∈ Box, g y < -v < -u < ∀ x ∈ K_hull, g x`.
    let wvec : Fin n → ℝ := fun j => -(f (Pi.single j 1))
    let c : Fin n → ℝ := fun j => max (wvec j) 0
    have hc : ∀ j, 0 ≤ c j := fun j => le_max_right _ _
    have hfeval : ∀ x : Fin n → ℝ, -f x = ∑ j : Fin n, x j * wvec j := by
      intro x
      have hx : x = ∑ j : Fin n, x j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      simp [wvec]
    -- Choose `x* ∈ Box` maximizing `∑ x_j wvec_j`, namely `x*_j = if 0 ≤ wvec j then 1/T else 0`.
    let xstar : Fin n → ℝ := fun j => if 0 ≤ wvec j then 1 / T else 0
    have hxstar_mem : xstar ∈ Box := by
      intro j _
      simp only [xstar, Set.mem_Icc]
      split_ifs
      · exact ⟨by positivity, le_rfl⟩
      · exact ⟨le_rfl, by positivity⟩
    have hxstar_val : -f xstar = (1 / T) * ∑ j : Fin n, c j := by
      rw [hfeval xstar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [xstar, c]
      split_ifs with h0
      · rw [max_eq_left h0]
      · push Not at h0; rw [max_eq_right (le_of_lt h0)]; ring
    have hbox_lt : (1 / T) * (∑ j : Fin n, c j) < -v := by
      rw [← hxstar_val]
      linarith [hfBox xstar hxstar_mem]
    -- By `greedy_basis_price_le`, find a column basis `B` with `∑_{j ∈ B} c j ≤ (1 / T) ∑ c j`.
    obtain ⟨B, hBbasis, hBprice⟩ := greedy_basis_price_le col hT hLoss c hc
    have hB_mem_K : ind B ∈ K_hull :=
      subset_convexHull ℝ (S_pts : Set (Fin n → ℝ))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem ind
          (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hBbasis⟩)))
    have hB_gt : -u < ∑ j ∈ B, c j := by
      have h1 : -u < -f (ind B) := by linarith [hfK (ind B) hB_mem_K]
      have h2 : -f (ind B) ≤ ∑ j ∈ B, c j := by
        rw [hfeval (ind B)]
        have hsum_ind : (∑ j : Fin n, ind B j * wvec j) = ∑ j ∈ B, wvec j := by
          have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ B) = B := by ext j; simp
          calc
            ∑ j : Fin n, ind B j * wvec j
              = ∑ j : Fin n, if j ∈ B then wvec j else 0 := by
                  refine Finset.sum_congr rfl fun j _ => by simp [ind]
            _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∈ B), wvec j := by
                  rw [Finset.sum_filter]
            _ = ∑ j ∈ B, wvec j := by rw [hfilt]
        rw [hsum_ind]
        exact Finset.sum_le_sum fun j _ => le_max_left (wvec j) 0
      linarith
    linarith
  -- Extract the convex combination from `x ∈ K_hull ∩ Box` via `convexHull_eq` / `Finset.centerMass`.
  rcases hmeet with ⟨x, hxK, hxBox⟩
  dsimp only [K_hull] at hxK
  rw [Finset.convexHull_eq] at hxK
  rcases hxK with ⟨wpts, hw_nn, hw_sum, hx_eq⟩
  -- Pull back weights from `S_pts = allBases.image ind` to `allBases` (note `ind` is injective!).
  have hind_inj : Function.Injective ind := by
    intro B₁ B₂ heq
    ext j
    have hj := congrFun heq j
    simp only [ind] at hj
    by_cases h1 : j ∈ B₁ <;> by_cases h2 : j ∈ B₂ <;> simp_all
  let w : Finset (Fin n) → ℝ := fun B => wpts (ind B)
  refine ⟨allBases, w, fun B hB => (Finset.mem_filter.mp hB).2,
    fun B hB => hw_nn (ind B) (Finset.mem_image_of_mem ind hB), ?_, ?_⟩
  · have hsum_img : (∑ p ∈ S_pts, wpts p) = ∑ B ∈ allBases, w B :=
      Finset.sum_image (fun a _ b _ hab => hind_inj hab)
    rw [← hsum_img, hw_sum]
  · intro j
    have hcm : (S_pts.centerMass wpts id) j = x j := congrFun hx_eq j
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hcm
    simp only [id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcm
    have hsum_j :
        (∑ B ∈ allBases, if j ∈ B then w B else 0) =
          ∑ p ∈ S_pts, wpts p * p j := by
      symm
      rw [Finset.sum_image (fun a _ b _ hab => hind_inj hab)]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp [w, ind]
    rw [hsum_j, hcm]
    exact (hxBox j (Set.mem_univ j)).2

/-- **End-to-End Bridge (`92S` §§2–3): Block-Closure Residual (Left Factor, e.g. `ZMod 2`)
→ Basis-Averaging Law with Marginals `≤ 1 / T`.** -/
theorem blockResidual_basis_averaging_left {K₂ K₃ : Type*} [Field K₂] [Field K₃]
    {m b T : ℕ} (hT : 1 ≤ T)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    let e : Fin (m * b) ≃ Fin m × Fin b := finProdFinEquiv.symm
    let Z₁ : Subspace K₂ (Fin m × Fin b → K₂) := (blockResidual T X).1
    let evalCol : Fin (m * b) → (Z₁ →ₗ[K₂] K₂) := fun idx =>
      { toFun := fun z => z.1 (e idx), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    ∃ (bases : Finset (Finset (Fin (m * b)))) (w : Finset (Fin (m * b)) → ℝ),
      (∀ B ∈ bases, IsColBasis K₂ evalCol B) ∧
      (∀ B ∈ bases, 0 ≤ w B) ∧
      (∑ B ∈ bases, w B = 1) ∧
      (∀ j : Fin (m * b), (∑ B ∈ bases, if j ∈ B then w B else 0) ≤ 1 / (T : ℝ)) := by
  intro e Z₁ evalCol
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : T ≠ 0))
  have hRes : ∀ J : Finset (Fin m),
      (T : ℝ) * (Module.finrank K₂ ↥(Z₁ ⊓ blockCoordSubspace K₂ m b J) : ℝ) ≤ (J.card : ℝ) := by
    intro J
    let J' : Finset (Fin m) := J ∩ (maxBlockSet T X)ᶜ
    have hinf_eq : Z₁ ⊓ blockCoordSubspace K₂ m b J = Z₁ ⊓ blockCoordSubspace K₂ m b J' := by
      have hZle : Z₁ ≤ blockCoordSubspace K₂ m b (maxBlockSet T X)ᶜ := inf_le_right
      rw [blockCoordSubspace_inter]
      apply le_antisymm
      · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hZle))
      · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
    rw [hinf_eq]
    by_cases hJ' : J'.Nonempty
    · have hlt := strict_residual_ineq T X hJ' Finset.inter_subset_right
      have hdim_le : Module.finrank K₂ ↥(Z₁ ⊓ blockCoordSubspace K₂ m b J') ≤
          jointDim (blockResidual T X ⊓ blockProdSpace K₂ K₃ m b J') := Nat.le_add_right _ _
      have hcard_le : J'.card ≤ J.card := Finset.card_le_card Finset.inter_subset_left
      have hnat : T * Module.finrank K₂ ↥(Z₁ ⊓ blockCoordSubspace K₂ m b J') ≤ J.card :=
        le_trans (Nat.mul_le_mul_left T hdim_le) (le_trans (le_of_lt hlt) hcard_le)
      exact_mod_cast hnat
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ', blockCoordSubspace_empty, inf_bot_eq,
        finrank_bot, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
  exact exists_basis_averaging_law evalCol hTpos (subspace_eval_rankLoss_le Z₁ hTpos hRes)

/-- **End-to-End Bridge (`92S` §§2–3): Block-Closure Residual (Right Factor, e.g. `ZMod 3`)
→ Basis-Averaging Law with Marginals `≤ 1 / T`.** -/
theorem blockResidual_basis_averaging_right {K₂ K₃ : Type*} [Field K₂] [Field K₃]
    {m b T : ℕ} (hT : 1 ≤ T)
    (X : ProdLattice K₂ (Fin m × Fin b → K₂) K₃ (Fin m × Fin b → K₃)) :
    let e : Fin (m * b) ≃ Fin m × Fin b := finProdFinEquiv.symm
    let Z₂ : Subspace K₃ (Fin m × Fin b → K₃) := (blockResidual T X).2
    let evalCol : Fin (m * b) → (Z₂ →ₗ[K₃] K₃) := fun idx =>
      { toFun := fun z => z.1 (e idx), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    ∃ (bases : Finset (Finset (Fin (m * b)))) (w : Finset (Fin (m * b)) → ℝ),
      (∀ B ∈ bases, IsColBasis K₃ evalCol B) ∧
      (∀ B ∈ bases, 0 ≤ w B) ∧
      (∑ B ∈ bases, w B = 1) ∧
      (∀ j : Fin (m * b), (∑ B ∈ bases, if j ∈ B then w B else 0) ≤ 1 / (T : ℝ)) := by
  intro e Z₂ evalCol
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : T ≠ 0))
  have hRes : ∀ J : Finset (Fin m),
      (T : ℝ) * (Module.finrank K₃ ↥(Z₂ ⊓ blockCoordSubspace K₃ m b J) : ℝ) ≤ (J.card : ℝ) := by
    intro J
    let J' : Finset (Fin m) := J ∩ (maxBlockSet T X)ᶜ
    have hinf_eq : Z₂ ⊓ blockCoordSubspace K₃ m b J = Z₂ ⊓ blockCoordSubspace K₃ m b J' := by
      have hZle : Z₂ ≤ blockCoordSubspace K₃ m b (maxBlockSet T X)ᶜ := inf_le_right
      rw [blockCoordSubspace_inter]
      apply le_antisymm
      · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hZle))
      · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
    rw [hinf_eq]
    by_cases hJ' : J'.Nonempty
    · have hlt := strict_residual_ineq T X hJ' Finset.inter_subset_right
      have hdim_le : Module.finrank K₃ ↥(Z₂ ⊓ blockCoordSubspace K₃ m b J') ≤
          jointDim (blockResidual T X ⊓ blockProdSpace K₂ K₃ m b J') := Nat.le_add_left _ _
      have hcard_le : J'.card ≤ J.card := Finset.card_le_card Finset.inter_subset_left
      have hnat : T * Module.finrank K₃ ↥(Z₂ ⊓ blockCoordSubspace K₃ m b J') ≤ J.card :=
        le_trans (Nat.mul_le_mul_left T hdim_le) (le_trans (le_of_lt hlt) hcard_le)
      exact_mod_cast hnat
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ', blockCoordSubspace_empty, inf_bot_eq,
        finrank_bot, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
  exact exists_basis_averaging_law evalCol hTpos (subspace_eval_rankLoss_le Z₂ hTpos hRes)

end GreedyBasisAveraging

/-! ### 4C. Exponential-Moment Product, Old-Factor Bound & Conditioning Bound (`μ = 1/768`) -/

/-- Hamming weight of a coordinate vector `x : Fin d → ZMod p`. -/
def hammingWeight {p d : ℕ} (x : Fin d → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => x i ≠ 0)).card

/-- **Single-Factor Hamming-Weight Product Identity (`92S` §3):**
`∑_{x : Fin d → ZMod p} α^{hw(x)} = (1 + (p - 1) * α)^d` for every `p ≥ 1`. -/
theorem sum_pow_hammingWeight_zmod (p d : ℕ) [NeZero p] (α : ℝ) :
    (∑ x : Fin d → ZMod p, α ^ hammingWeight x) =
      (1 + ((p - 1 : ℕ) : ℝ) * α) ^ d := by
  have hterm : ∀ x : Fin d → ZMod p,
      α ^ hammingWeight x = ∏ i : Fin d, (if x i = 0 then (1 : ℝ) else α) := by
    intro x
    unfold hammingWeight
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (r : ZMod p) => if r = 0 then (1 : ℝ) else α)]
  have hsingle : (∑ r : ZMod p, (if r = 0 then (1 : ℝ) else α)) =
      1 + ((p - 1 : ℕ) : ℝ) * α := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [↓reduceIte]
    have hrest :
        (∑ r ∈ Finset.univ.erase (0 : ZMod p), (if r = 0 then (1 : ℝ) else α)) =
          ∑ _r ∈ Finset.univ.erase (0 : ZMod p), α := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : r ≠ 0 := Finset.ne_of_mem_erase hr
      simp [hne]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card p, nsmul_eq_mul]
  simp [hsingle]

/-- **Full 4-Factor Exponential-Moment Product Identity (`92S` §3 line 96):**
For independent coordinate parametrizations of `F = F₂ × F₃` with old dimensions `d₂, d₃`
and new dimensions `k₂, k₃`,
`∑_{v ∈ F} a^{T n₀(v) + n₁(v)} = (1 + a^T)^{d₂} (1 + a)^{k₂} (1 + 2 a^T)^{d₃} (1 + 2 a)^{k₃}`. -/
theorem exp_moment_product_identity (d₂ k₂ d₃ k₃ T : ℕ) (a : ℝ) :
    (∑ v : ((Fin d₂ → ZMod 2) × (Fin k₂ → ZMod 2)) × ((Fin d₃ → ZMod 3) × (Fin k₃ → ZMod 3)),
      a ^ (T * (hammingWeight v.1.1 + hammingWeight v.2.1) +
        (hammingWeight v.1.2 + hammingWeight v.2.2))) =
    (1 + a ^ T) ^ d₂ * (1 + a) ^ k₂ * (1 + 2 * a ^ T) ^ d₃ * (1 + 2 * a) ^ k₃ := by
  have hexp :
      ∀ (v20 : Fin d₂ → ZMod 2) (v21 : Fin k₂ → ZMod 2)
        (v30 : Fin d₃ → ZMod 3) (v31 : Fin k₃ → ZMod 3),
        a ^ (T * (hammingWeight v20 + hammingWeight v30) +
          (hammingWeight v21 + hammingWeight v31)) =
        ((a ^ T) ^ hammingWeight v20 * a ^ hammingWeight v21) *
          ((a ^ T) ^ hammingWeight v30 * a ^ hammingWeight v31) := by
    intro v20 v21 v30 v31
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hexp]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_pow_hammingWeight_zmod 2 d₂ (a ^ T), sum_pow_hammingWeight_zmod 2 k₂ a,
    sum_pow_hammingWeight_zmod 3 d₃ (a ^ T), sum_pow_hammingWeight_zmod 3 k₃ a]
  norm_num
  ring

/-- Finite-distribution Jensen inequality for `t ↦ a^t` (`a > 0`):
`a^(∑ w_i x_i) ≤ ∑ w_i a^(x_i)` whenever `w_i ≥ 0` and `∑ w_i = 1`. -/
theorem rpow_weighted_sum_le {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a)
    (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    a ^ (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * a ^ (x i) := by
  have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
  have hj := hconv.map_sum_le (t := s) (w := w) (p := fun i => Real.log a * x i) hw hsum
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  have h1 : Real.exp (∑ i ∈ s, w i * (Real.log a * x i)) = a ^ (∑ i ∈ s, w i * x i) := by
    rw [Real.rpow_def_of_pos ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i ∈ s, w i * Real.exp (Real.log a * x i)) = ∑ i ∈ s, w i * a ^ (x i) := by
    refine Finset.sum_congr rfl fun i _ => by rw [Real.rpow_def_of_pos ha]
  rwa [h1, h2] at hj

/-- Old-syndrome Fourier factor `D₀ = (1 + a^T)^{d₂} (1 + 2 a^T)^{d₃}` (`92S` §3 line 98). -/
def oldFactor (d₂ d₃ T : ℕ) (a : ℝ) : ℝ :=
  (1 + a ^ T) ^ d₂ * (1 + 2 * a ^ T) ^ d₃

/-- Exact numerical bound `exp(1/8) < 3/2` (`92S` §3 line 98). -/
theorem exp_one_eighth_lt_three_halves : Real.exp (1 / 8 : ℝ) < 3 / 2 := by
  have hpow8 : (Real.exp (1 / 8 : ℝ)) ^ 8 < (3 / 2 : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]
    have h1 : ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 := by norm_num
    rw [h1]
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h32 : (3 : ℝ) < (3 / 2 : ℝ) ^ 8 := by norm_num
    linarith
  by_contra hge
  push Not at hge
  have hpow_ge : (3 / 2 : ℝ) ^ 8 ≤ (Real.exp (1 / 8 : ℝ)) ^ 8 :=
    pow_le_pow_left₀ (by norm_num) hge 8
  linarith

/-- Exponential domination of `D₀`: `D₀ ≤ exp((d₂ + 2 d₃) * a^T)`. -/
theorem oldFactor_le_exp (d₂ d₃ T : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    oldFactor d₂ d₃ T a ≤ Real.exp (((d₂ + 2 * d₃ : ℕ) : ℝ) * a ^ T) := by
  unfold oldFactor
  have haT : 0 ≤ a ^ T := pow_nonneg ha T
  have h1 : (1 + a ^ T) ^ d₂ ≤ Real.exp ((d₂ : ℝ) * a ^ T) := by
    calc
      (1 + a ^ T) ^ d₂ ≤ (Real.exp (a ^ T)) ^ d₂ :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (a ^ T)]) d₂
      _ = Real.exp ((d₂ : ℝ) * a ^ T) := (Real.exp_nat_mul _ _).symm
  have h2 : (1 + 2 * a ^ T) ^ d₃ ≤ Real.exp ((d₃ : ℝ) * (2 * a ^ T)) := by
    calc
      (1 + 2 * a ^ T) ^ d₃ ≤ (Real.exp (2 * a ^ T)) ^ d₃ :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * a ^ T)]) d₃
      _ = Real.exp ((d₃ : ℝ) * (2 * a ^ T)) := (Real.exp_nat_mul _ _).symm
  calc
    (1 + a ^ T) ^ d₂ * (1 + 2 * a ^ T) ^ d₃
      ≤ Real.exp ((d₂ : ℝ) * a ^ T) * Real.exp ((d₃ : ℝ) * (2 * a ^ T)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp ((d₂ : ℝ) * a ^ T + (d₃ : ℝ) * (2 * a ^ T)) := (Real.exp_add _ _).symm
    _ = Real.exp (((d₂ + 2 * d₃ : ℕ) : ℝ) * a ^ T) := by
          congr 1; push_cast; ring

/-- **Old-Factor Bound (`92S` §3 line 98):**
Whenever `d₂ + 2 * d₃ ≤ 12 * m` and `12 * m * a^T ≤ 1/8` (`a ≥ 0`), we have `D₀ < 3/2`. -/
theorem oldFactor_lt_three_halves {d₂ d₃ m T : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hdim : d₂ + 2 * d₃ ≤ 12 * m) (hsmall : 12 * (m : ℝ) * a ^ T ≤ 1 / 8) :
    oldFactor d₂ d₃ T a < 3 / 2 := by
  have haT : 0 ≤ a ^ T := pow_nonneg ha T
  have hdimR : ((d₂ + 2 * d₃ : ℕ) : ℝ) ≤ 12 * (m : ℝ) := by exact_mod_cast hdim
  have hexp_le : ((d₂ + 2 * d₃ : ℕ) : ℝ) * a ^ T ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right hdimR haT).trans hsmall
  calc
    oldFactor d₂ d₃ T a ≤ Real.exp (((d₂ + 2 * d₃ : ℕ) : ℝ) * a ^ T) :=
        oldFactor_le_exp d₂ d₃ T ha
    _ ≤ Real.exp (1 / 8 : ℝ) := Real.exp_le_exp.mpr hexp_le
    _ < 3 / 2 := exp_one_eighth_lt_three_halves

/-- `D₀ / (2 - D₀) < 3` whenever `0 ≤ D₀ < 3/2`. -/
theorem oldFactor_ratio_lt_three {D₀ : ℝ} (_hD0 : 0 ≤ D₀) (hD32 : D₀ < 3 / 2) :
    D₀ / (2 - D₀) < 3 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Bernoulli bound for `c = 31/32`, `a = c^{1/12}` (`92S` §3 line 104):
`a ≤ 383/384`, i.e., `1 - a ≥ (1 - c) / 12 = 1 / 384`. -/
theorem boolean_a_le : ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ≤ 383 / 384 := by
  have ha0 : 0 ≤ (31 / 32 : ℝ) ^ (1 / 12 : ℝ) := by positivity
  have hpow12 : ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ^ 12 ≤ (383 / 384 : ℝ) ^ 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 31 / 32)]
    have hexp : (1 / 12 : ℝ) * ((12 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    have hbern := one_add_mul_le_pow (a := -(1 / 384 : ℝ)) (by norm_num) 12
    have h1 : (1 : ℝ) + -(1 / 384 : ℝ) = 383 / 384 := by norm_num
    have h2 : (1 : ℝ) + (12 : ℕ) * -(1 / 384 : ℝ) = 31 / 32 := by norm_num
    rw [h1, h2] at hbern
    exact hbern
  by_contra hgt
  push Not at hgt
  have hpow_lt : (383 / 384 : ℝ) ^ 12 < ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ^ 12 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

/-- Equivalent lower bound `1 - a ≥ (1 - c) / 12 = 1 / 384` for `a = (31/32)^{1/12}`. -/
theorem one_sub_boolean_a_ge :
    (1 - (31 / 32 : ℝ)) / 12 ≤ 1 - (31 / 32 : ℝ) ^ (1 / 12 : ℝ) := by
  have := boolean_a_le
  linarith

/-- Exponential decay of `a^T`: `((31/32)^{1/12})^T ≤ exp(-T / 384)`. -/
theorem boolean_a_pow_le_exp (T : ℕ) :
    ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ^ T ≤ Real.exp (-(T : ℝ) / 384) := by
  have ha0 : 0 ≤ (31 / 32 : ℝ) ^ (1 / 12 : ℝ) := by positivity
  have ha_exp : (31 / 32 : ℝ) ^ (1 / 12 : ℝ) ≤ Real.exp (-(1 / 384 : ℝ)) := by
    have h1 := boolean_a_le
    have h2 := Real.add_one_le_exp (-(1 / 384 : ℝ))
    linarith
  calc
    ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ^ T
      ≤ (Real.exp (-(1 / 384 : ℝ))) ^ T := pow_le_pow_left₀ ha0 ha_exp T
    _ = Real.exp ((T : ℝ) * (-(1 / 384 : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-(T : ℝ) / 384) := by congr 1; ring

/-- Threshold lemma (`92S` §3 line 98):
for `m ≥ 1` and `T ≥ 384 * ln(96 m)`, we have `12 * m * a^T ≤ 1/8`. -/
theorem boolean_T_threshold_gives_one_eighth {m T : ℕ} (hm : 1 ≤ m)
    (hT : 384 * Real.log (96 * (m : ℝ)) ≤ (T : ℝ)) :
    12 * (m : ℝ) * ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ^ T ≤ 1 / 8 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have h96pos : (0 : ℝ) < 96 * (m : ℝ) := by positivity
  have hexp_le : -(T : ℝ) / 384 ≤ -Real.log (96 * (m : ℝ)) := by linarith
  have haT : ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ^ T ≤ 1 / (96 * (m : ℝ)) := by
    calc
      ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ^ T
        ≤ Real.exp (-(T : ℝ) / 384) := boolean_a_pow_le_exp T
      _ ≤ Real.exp (-Real.log (96 * (m : ℝ))) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp (Real.log (96 * (m : ℝ))))⁻¹ := Real.exp_neg _
      _ = (96 * (m : ℝ))⁻¹ := by rw [Real.exp_log h96pos]
      _ = 1 / (96 * (m : ℝ)) := (one_div _).symm
  calc
    12 * (m : ℝ) * ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ^ T
      ≤ 12 * (m : ℝ) * (1 / (96 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left haT (by positivity)
    _ = 1 / 8 := by field_simp; ring

/-- Ternary-vs-binary per-equation comparison: for `0 ≤ a ≤ 1`, `(1 + 2a)/3 ≤ (1 + a)/2`. -/
theorem ternary_factor_le_binary_factor {a : ℝ} (ha1 : a ≤ 1) :
    (1 + 2 * a) / 3 ≤ (1 + a) / 2 := by
  linarith

/-- Per-dimension contraction for `μ = 1 / 768`:
`(1 + (31/32)^{1/12}) / 2 ≤ 2^{-1/768}`. -/
theorem half_one_add_boolean_a_le_rpow :
    (1 + (31 / 32 : ℝ) ^ (1 / 12 : ℝ)) / 2 ≤ (2 : ℝ) ^ (-(1 / 768 : ℝ)) := by
  have ha := boolean_a_le
  have h1 : (1 + (31 / 32 : ℝ) ^ (1 / 12 : ℝ)) / 2 ≤ 1 - 1 / 768 := by linarith
  have h2 : (1 : ℝ) - 1 / 768 ≤ Real.exp (-(1 / 768 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 768 : ℝ))]
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h3 : Real.exp (-(1 / 768 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 768 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact h1.trans (h2.trans h3)

/-- **Conditioned Extension Inequality (`92S` §3 line 102, `μ = 1/768`):**
For `0 ≤ D₀ < 3/2`, `k : ℕ`, and `a = (31/32)^{1/12}`,
`D₀ / (2 - D₀) * ((1 + a) / 2)^k ≤ 3 * ((1 + a) / 2)^k ≤ 4 * 2^{-(k : ℝ) / 768}`. -/
theorem conditioned_extension_bound {D₀ : ℝ} (hD0 : 0 ≤ D₀) (hD32 : D₀ < 3 / 2) (k : ℕ) :
    let a : ℝ := (31 / 32 : ℝ) ^ (1 / 12 : ℝ)
    D₀ / (2 - D₀) * ((1 + a) / 2) ^ k ≤ 3 * ((1 + a) / 2) ^ k ∧
      3 * ((1 + a) / 2) ^ k ≤ 4 * (2 : ℝ) ^ (-(k : ℝ) / 768) := by
  intro a
  have ha0 : 0 ≤ a := by positivity
  have hbase_nn : 0 ≤ (1 + a) / 2 := by positivity
  have hratio : D₀ / (2 - D₀) ≤ 3 := le_of_lt (oldFactor_ratio_lt_three hD0 hD32)
  refine ⟨mul_le_mul_of_nonneg_right hratio (pow_nonneg hbase_nn k), ?_⟩
  have hpow : ((1 + a) / 2) ^ k ≤ (2 : ℝ) ^ (-(k : ℝ) / 768) := by
    calc
      ((1 + a) / 2) ^ k
        ≤ ((2 : ℝ) ^ (-(1 / 768 : ℝ))) ^ k :=
            pow_le_pow_left₀ hbase_nn half_one_add_boolean_a_le_rpow k
      _ = (2 : ℝ) ^ ((-(1 / 768 : ℝ)) * (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (-(k : ℝ) / 768) := by congr 1; ring
  have h2pos : 0 ≤ (2 : ℝ) ^ (-(k : ℝ) / 768) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Combined Fourier-Conditioning Extension Theorem (`92S` §3 lines 98–103):**
Given old dimensions `d₂, d₃` with `d₂ + 2 d₃ ≤ 12 m`, threshold `12 m a^T ≤ 1/8` for
`a = (31/32)^{1/12}`, test dimensions `k₂, k₃`, old-syndrome probability lower bound
`P_old ≥ (2 - D₀) / M`, and joint prescription probability upper bound
`P_joint ≤ (D₀ / M) * ((1 + a)/2)^{k₂} * ((1 + 2a)/3)^{k₃}` (`M > 0`), the conditional
prescription probability obeys `P_joint / P_old ≤ 4 * 2^{-((k₂ + k₃ : ℕ) : ℝ) / 768}`. -/
theorem fourier_conditioned_extension_mu_768 {d₂ d₃ k₂ k₃ m T : ℕ}
    {M P_old P_joint : ℝ} (hM : 0 < M)
    (hdim : d₂ + 2 * d₃ ≤ 12 * m)
    (hsmall : 12 * (m : ℝ) * ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) ^ T ≤ 1 / 8)
    (hPold : (2 - oldFactor d₂ d₃ T ((31 / 32 : ℝ) ^ (1 / 12 : ℝ))) / M ≤ P_old)
    (hPjoint : P_joint ≤
      oldFactor d₂ d₃ T ((31 / 32 : ℝ) ^ (1 / 12 : ℝ)) / M *
        ((1 + (31 / 32 : ℝ) ^ (1 / 12 : ℝ)) / 2) ^ k₂ *
        ((1 + 2 * (31 / 32 : ℝ) ^ (1 / 12 : ℝ)) / 3) ^ k₃) :
    P_joint / P_old ≤ 4 * (2 : ℝ) ^ (-((k₂ + k₃ : ℕ) : ℝ) / 768) := by
  let a : ℝ := (31 / 32 : ℝ) ^ (1 / 12 : ℝ)
  let D₀ : ℝ := oldFactor d₂ d₃ T a
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := boolean_a_le.trans (by norm_num)
  have hD0_nn : 0 ≤ D₀ := by unfold D₀ oldFactor; positivity
  have hD0_lt : D₀ < 3 / 2 := oldFactor_lt_three_halves ha0 hdim hsmall
  have h2sub_pos : 0 < 2 - D₀ := by linarith
  have hPold_pos : 0 < P_old := lt_of_lt_of_le (div_pos h2sub_pos hM) hPold
  have h32 : ((1 + 2 * a) / 3) ^ k₃ ≤ ((1 + a) / 2) ^ k₃ :=
    pow_le_pow_left₀ (by positivity) (ternary_factor_le_binary_factor ha1) k₃
  have hjoint_le : P_joint ≤ (D₀ / M) * ((1 + a) / 2) ^ (k₂ + k₃) := by
    rw [pow_add, ← mul_assoc]
    exact hPjoint.trans (mul_le_mul_of_nonneg_left h32 (by positivity))
  have hcond := conditioned_extension_bound hD0_nn hD0_lt (k₂ + k₃)
  have hdiv : P_joint / P_old ≤ D₀ / (2 - D₀) * ((1 + a) / 2) ^ (k₂ + k₃) := by
    rw [div_le_iff₀ hPold_pos]
    calc
      P_joint ≤ (D₀ / M) * ((1 + a) / 2) ^ (k₂ + k₃) := hjoint_le
      _ = D₀ / (2 - D₀) * ((1 + a) / 2) ^ (k₂ + k₃) * ((2 - D₀) / M) := by
          have hne : 2 - D₀ ≠ 0 := ne_of_gt h2sub_pos
          field_simp
      _ ≤ D₀ / (2 - D₀) * ((1 + a) / 2) ^ (k₂ + k₃) * P_old :=
          mul_le_mul_of_nonneg_left hPold (by positivity)
  exact hdiv.trans (hcond.1.trans hcond.2)

end BooleanExtensionCore

end CampWishlist.Seam92S
