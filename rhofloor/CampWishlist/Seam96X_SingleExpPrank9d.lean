module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Seam 96X Core Formalization (`CampWishlist.Seam96X_SingleExpPrank9d`)

**Zero incomplete proofs, zero custom postulates, zero compiler-trusted evaluation.**

Formally certifies the four Camp-3 tensor-geometry and composite-ring engines of
**Seam 96X §§5–6**:

1. **Part I (`96X §5`) — Analytic Rank vs. Partition Rank Foundations:**
   - Multilinear maps over finite fields `F`, zero probability `zeroProb`, analytic rank
     `r = -log_q Pr[F = 0]`, and partition rank `P` (sums of products of scalar multilinear
     forms on nonempty input subsets with vector multilinear maps on their complements).
   - Sequential scalar-vanishing lower bound `q^{-P} ≤ Pr[F = 0]` (`r ≤ P`).
   - Multiaffine kernel-translation / drop-lower-terms lemma, simultaneous vanishing
     subadditivity `Pr[U = 0 ∧ V = 0] ≥ Pr[U = 0] * Pr[V = 0]` and tuple iteration,
     linear input restriction monotonicity, output projection monotonicity, and
     direct-sum additivity of analytic rank.

2. **Part II (`96X §5.1`) — Suffix-Priced Triangular Lifting, Square-Zero Ideal Algebra, & Master Ratio (3):**
   - Product-grid parameters `B_i = 2 W^{d - 1 - i}`, `D_i = ∑_{j > i} B_j`, proving
     `D_i / B_i < 1 / (W - 1)` and `((B_i + D_i) / B_i)^d ≤ a_i`.
   - Multivariate polynomial boxes, Grid Injection, commuting `2^d`-dimensional square-zero
     algebra (`I^{d + 1} = 0`), double-root Jet-Grid Injection, polynomial-matrix kernel
     dimension lower bound `dim U ≥ B_i^d (b - a_i ρ)`, and mean evaluated / jet dimensions.
   - Displacement-coordinate inversion through degree `d` on `SqZeroIdeal F d`.
   - Discrete base-`Q` Shannon entropy (uniform maximality, chain rule, conditioning monotonicity),
     suffix-priced deficit recurrence `Δ_i - Δ_{i+1} ≤ (a_i - 1) ρ_i`, `ρ_i ≤ a^{d - 2 - i} r`,
     `(N - 1) E[b'] + E[t] ≤ δ r`, and the Master Ratio Inequality (3).

3. **Part III (`96X §§5.2–5.3`) — Field-Extension Descent, Hermite Jets, Five-Leg `< 87,676`, & All-Arity `P ≤ 390 · 9^d r` / `P ≤ 9^d r` (`d ≥ 128`):**
   - Field-extension multiplication descent `R(d, m)`: `r' ≤ R(d, m) r / m`, partition-rank
     restriction `P_F ≤ m P_E`, and exact cancellation of the expansion factor `m`.
   - Algebraic & arithmetic place counts `cardMonicIrred F k`, Gauss identity
     `∑_{d ∣ k} d · cardMonicIrred F d = q^k`, `k · places(k) ≥ 2^{k - 1}`, and `q ≥ 3` dominance.
   - Full algebraic soundness of every multiplication-rank rule (`s = 1`, `m = 1`, `m^s`,
     Karatsuba `R(2, 2) ≤ 3`, two-group splits, degree-2 tower over `𝔽_{q^m}`, and Hermite
     jet interpolation via formal-increment `K[Y]` shifts and separability).
   - Certified 4-factor Hermite jet schedule (`R(4, 2) ≤ 9`, `R(4, 3) ≤ 34`, `R(4, 4) ≤ 45`,
     `R(4, 5) ≤ 122`, `R(4, 6) ≤ 170`, `R(4, 31) ≤ 2720`), grid fit `≤ 2^31`, and exact
     rational inequality `2720 (4 + 7 a + 15 a^2) / (17 - 16 a^3) < 87676`.
   - All-arity parameter choice `W = 1 + 4 d^2 2^d`, `E ≤ 8 d^2`, `a^{d-1} ≤ 4 N / (4 N - 1)`,
     suffix cost `≤ 3 N`, closed induction `24 s · 20^s R(s, m) ≤ 87^s` (`s ≥ 256`), root bound
     `3 R(d, E) / (9/2)^d ≤ (5 d / 24)(29/30)^d < 1` (`d ≥ 256`), and pure kernel-verified
     small-arity certificate (`2 ≤ d < 256`, `128 ≤ s < 256`), certifying
     `P ≤ 390 · 9^d r` (`d ≥ 2`), `P ≤ 9^d r` (`d ≥ 128`), and `P ≤ 87676 r` (`d = 4`).

4. **Part IV (`96X §6`) — Composite Ring `ZMod 6` Spectral Factorization & Persistent Factor-2 Cut Gap:**
   - CRT orthogonal idempotent splitting `3, 4 : ZMod 6`, `ZMod 6 ≃+* ZMod 2 × ZMod 3`,
     tensor-rank identity `R_6 = max(R_2, R_3)`, grouped tensor powers, and Fekete's root limit.
   - Spectral Factorization Theorem: every normalized spectral point on finite free `ZMod 6`-modules
     factors through `ZMod 2` or `ZMod 3`.
   - CRT cut-profile partition rank identity `max(P_2, P_3) ≤ P_6 ≤ P_2 + P_3` and direct-sum
     lower bound `P_6(⨁ T_i) ≥ (∑ P_6(T_i)) / (780 · 9^d)`.
   - Explicit 3-leg `ZMod 6` tensor `gapTensor m` achieving `P_2(T^{⊗ u}) = m^u`,
     `P_3(T^{⊗ u}) = m^u`, yet `P_6(T^{⊗ u}) = 2 m^u` for every positive tensor power `u ≥ 1`,
     along with exact failure of unnormalized direct-sum superadditivity.
-/

@[expose] public section

namespace CampWishlist.Seam96X

open scoped BigOperators Matrix

/-! ============================================================================================
## Part I (`96X §5`): Analytic Rank vs. Partition Rank Foundations
============================================================================================ -/

section Part1_AnalyticAndPartitionRank

/-! ### 1A. Zero Probability & Analytic Rank of Finite Maps -/

/-- Exact fraction of inputs in a finite domain `α` mapped to `0 : β`. -/
noncomputable def zeroProb {α β : Type*} [Fintype α] [Zero β] [DecidableEq β]
    (f : α → β) : ℝ :=
  ((Finset.univ.filter (fun x : α => f x = 0)).card : ℝ) / (Fintype.card α : ℝ)

theorem zeroProb_nonneg {α β : Type*} [Fintype α] [Zero β] [DecidableEq β] (f : α → β) :
    0 ≤ zeroProb f := by
  unfold zeroProb
  positivity

theorem zeroProb_le_one {α β : Type*} [Fintype α] [Zero β] [DecidableEq β] (f : α → β) :
    zeroProb f ≤ 1 := by
  unfold zeroProb
  by_cases hα : Fintype.card α = 0
  · simp [hα]
  · have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le Finset.univ (fun x : α => f x = 0)

theorem zeroProb_pos_of_exists_zero {α β : Type*} [Fintype α] [Zero β] [DecidableEq β]
    (f : α → β) (hx : ∃ x : α, f x = 0) : 0 < zeroProb f := by
  obtain ⟨x, hx0⟩ := hx
  have : Nonempty α := ⟨x⟩
  unfold zeroProb
  have hnum : 0 < (Finset.univ.filter (fun y : α => f y = 0)).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩⟩
  have hden : 0 < Fintype.card α := Fintype.card_pos
  exact div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)

/-- Standard `F`-multilinear map abbreviation (`RingHom.id F`). -/
abbrev MMap (F : Type*) [Semiring F] {ι : Type*} (V : ι → Type*) (W : Type*)
    [∀ i, AddCommMonoid (V i)] [AddCommMonoid W] [∀ i, Module F (V i)] [Module F W] :=
  MultilinearMap (RingHom.id F) V W

/-- Every `d`-linear map (`d ≥ 1`) vanishes at `0`, so its zero probability is strictly positive. -/
theorem zeroProb_multilinear_pos {F : Type*} [CommSemiring F] {d : ℕ} (hd : 1 ≤ d)
    {V : Fin d → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {W : Type*} [AddCommMonoid W] [Module F W] [DecidableEq W]
    (M : MMap F V W) : 0 < zeroProb M := by
  refine zeroProb_pos_of_exists_zero M ⟨0, ?_⟩
  let i0 : Fin d := ⟨0, hd⟩
  exact M.map_coord_zero i0 rfl

/-- Analytic rank `r(M) = -log_q Pr[M = 0]` of a map over a finite field `F` of size `q`. -/
noncomputable def analyticRank (F : Type*) [Fintype F]
    {α β : Type*} [Fintype α] [Zero β] [DecidableEq β] (f : α → β) : ℝ :=
  -Real.logb (Fintype.card F : ℝ) (zeroProb f)

theorem card_field_gt_one (F : Type*) [Field F] [Fintype F] : 1 < Fintype.card F :=
  Fintype.one_lt_card

theorem card_field_real_gt_one (F : Type*) [Field F] [Fintype F] : (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast card_field_gt_one F

theorem analyticRank_nonneg {F : Type*} [Field F] [Fintype F]
    {α β : Type*} [Fintype α] [Zero β] [DecidableEq β] (f : α → β) (hf : 0 < zeroProb f) :
    0 ≤ analyticRank F f := by
  unfold analyticRank
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := card_field_real_gt_one F
  have hlog : Real.logb (Fintype.card F : ℝ) (zeroProb f) ≤ 0 :=
    Real.logb_nonpos hq (le_of_lt hf) (zeroProb_le_one f)
  linarith

/-- Multiplicative equivalence `q^{-r} = Pr[f = 0]` whenever `Pr[f = 0] > 0`. -/
theorem rpow_neg_analyticRank {F : Type*} [Field F] [Fintype F]
    {α β : Type*} [Fintype α] [Zero β] [DecidableEq β] (f : α → β) (hf : 0 < zeroProb f) :
    (Fintype.card F : ℝ) ^ (-analyticRank F f) = zeroProb f := by
  unfold analyticRank
  rw [neg_neg]
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := card_field_real_gt_one F
  exact Real.rpow_logb (by linarith) (ne_of_gt hq) hf

/-- Monotonicity of analytic rank: larger zero probability implies smaller analytic rank. -/
theorem analyticRank_le_of_zeroProb_le {F : Type*} [Field F] [Fintype F]
    {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Zero β₁] [Zero β₂]
    [DecidableEq β₁] [DecidableEq β₂] {f : α₁ → β₁} {g : α₂ → β₂}
    (hf : 0 < zeroProb f) (hle : zeroProb f ≤ zeroProb g) :
    analyticRank F g ≤ analyticRank F f := by
  unfold analyticRank
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := card_field_real_gt_one F
  have hlog := Real.logb_le_logb_of_le hq hf hle
  linarith

/-- Translating `q^{-B} ≤ Pr[f = 0]` directly to `analyticRank F f ≤ B`. -/
theorem analyticRank_le_of_rpow_le {F : Type*} [Field F] [Fintype F]
    {α β : Type*} [Fintype α] [Zero β] [DecidableEq β] (f : α → β) {B : ℝ}
    (hle : (Fintype.card F : ℝ) ^ (-B) ≤ zeroProb f) :
    analyticRank F f ≤ B := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := card_field_real_gt_one F
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (-B) := Real.rpow_pos_of_pos hq_pos (-B)
  have hlog := Real.logb_le_logb_of_le hq hpow_pos hle
  rw [Real.logb_rpow hq_pos (ne_of_gt hq)] at hlog
  unfold analyticRank
  linarith

/-! ### 1B. Partition Rank & Sequential Scalar-Vanishing Lower Bound (`r ≤ P`) -/

/-- A single partition-rank-1 term for a `d`-linear map `V → W`: the product of a scalar
multilinear form on a nonempty input subset `S ⊆ Fin d` with a vector multilinear map on `Sᶜ`. -/
structure PartitionTerm (F : Type*) [CommSemiring F] {d : ℕ}
    (V : Fin d → Type*) [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)]
    (W : Type*) [AddCommMonoid W] [Module F W] where
  S : Finset (Fin d)
  S_nonempty : S.Nonempty
  scalar : MMap F (fun i : S => V i.1) F
  vec : MMap F (fun i : {i : Fin d // i ∉ S} => V i.1) W

/-- Evaluation of a `PartitionTerm` as an actual `MMap F V W`. -/
def PartitionTerm.toMultilinearMap {F : Type*} [CommSemiring F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)]
    {W : Type*} [AddCommMonoid W] [Module F W]
    (t : PartitionTerm F V W) : MMap F V W where
  toFun x := t.scalar (fun i => x i.1) • t.vec (fun i => x i.1)
  map_update_add' := by
    intro dec x i v₁ v₂
    by_cases hi : i ∈ t.S
    · have hvec : ∀ v : V i,
          (fun j : {j : Fin d // j ∉ t.S} => Function.update x i v j.1) =
            (fun j : {j : Fin d // j ∉ t.S} => x j.1) := by
        intro v; funext j
        have hne : j.1 ≠ i := fun h => j.2 (h ▸ hi)
        exact Function.update_of_ne hne v x
      have hsc : ∀ v : V i,
          (fun j : t.S => Function.update x i v j.1) =
            Function.update (fun j : t.S => x j.1) ⟨i, hi⟩ v := by
        intro v; funext j
        by_cases hj : j.1 = i
        · have hj' : j = ⟨i, hi⟩ := Subtype.ext hj
          subst hj'; simp
        · have hj' : j ≠ ⟨i, hi⟩ := fun h => hj (congrArg Subtype.val h)
          simp [Function.update_of_ne hj, Function.update_of_ne hj']
      simp only [hvec, hsc, t.scalar.map_update_add, add_smul]
    · have hsc : ∀ v : V i,
          (fun j : t.S => Function.update x i v j.1) = (fun j : t.S => x j.1) := by
        intro v; funext j
        have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
        exact Function.update_of_ne hne v x
      have hvec : ∀ v : V i,
          (fun j : {j : Fin d // j ∉ t.S} => Function.update x i v j.1) =
            Function.update (fun j : {j : Fin d // j ∉ t.S} => x j.1) ⟨i, hi⟩ v := by
        intro v; funext j
        by_cases hj : j.1 = i
        · have hj' : j = ⟨i, hi⟩ := Subtype.ext hj
          subst hj'; simp
        · have hj' : j ≠ ⟨i, hi⟩ := fun h => hj (congrArg Subtype.val h)
          simp [Function.update_of_ne hj, Function.update_of_ne hj']
      simp only [hsc, hvec, t.vec.map_update_add, smul_add]
  map_update_smul' := by
    intro dec x i c v
    by_cases hi : i ∈ t.S
    · have hvec : ∀ w : V i,
          (fun j : {j : Fin d // j ∉ t.S} => Function.update x i w j.1) =
            (fun j : {j : Fin d // j ∉ t.S} => x j.1) := by
        intro w; funext j
        have hne : j.1 ≠ i := fun h => j.2 (h ▸ hi)
        exact Function.update_of_ne hne w x
      have hsc : ∀ w : V i,
          (fun j : t.S => Function.update x i w j.1) =
            Function.update (fun j : t.S => x j.1) ⟨i, hi⟩ w := by
        intro w; funext j
        by_cases hj : j.1 = i
        · have hj' : j = ⟨i, hi⟩ := Subtype.ext hj
          subst hj'; simp
        · have hj' : j ≠ ⟨i, hi⟩ := fun h => hj (congrArg Subtype.val h)
          simp [Function.update_of_ne hj, Function.update_of_ne hj']
      simp only [hvec, hsc]
      rw [t.scalar.map_update_smul, smul_eq_mul, mul_smul]
    · have hsc : ∀ w : V i,
          (fun j : t.S => Function.update x i w j.1) = (fun j : t.S => x j.1) := by
        intro w; funext j
        have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
        exact Function.update_of_ne hne w x
      have hvec : ∀ w : V i,
          (fun j : {j : Fin d // j ∉ t.S} => Function.update x i w j.1) =
            Function.update (fun j : {j : Fin d // j ∉ t.S} => x j.1) ⟨i, hi⟩ w := by
        intro w; funext j
        by_cases hj : j.1 = i
        · have hj' : j = ⟨i, hi⟩ := Subtype.ext hj
          subst hj'; simp
        · have hj' : j ≠ ⟨i, hi⟩ := fun h => hj (congrArg Subtype.val h)
          simp [Function.update_of_ne hj, Function.update_of_ne hj']
      simp only [hsc, hvec]
      rw [t.vec.map_update_smul, smul_comm]

/-- A `d`-linear map `M` has partition rank at most `P` if it is a sum of `P` partition terms. -/
def HasPartitionRank {F : Type*} [CommSemiring F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)]
    {W : Type*} [AddCommMonoid W] [Module F W]
    (M : MMap F V W) (P : ℕ) : Prop :=
  ∃ t : Fin P → PartitionTerm F V W, M = ∑ k : Fin P, (t k).toMultilinearMap

/-- Partition rank of a `d`-linear map `M`. -/
noncomputable def partitionRank {F : Type*} [CommSemiring F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)]
    {W : Type*} [AddCommMonoid W] [Module F W]
    (M : MMap F V W) : ℕ :=
  sInf {P : ℕ | HasPartitionRank M P}

theorem partitionRank_le_of_hasPartitionRank {F : Type*} [CommSemiring F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)]
    {W : Type*} [AddCommMonoid W] [Module F W]
    {M : MMap F V W} {P : ℕ} (h : HasPartitionRank M P) :
    partitionRank M ≤ P :=
  Nat.sInf_le h

/-- Kernel cardinality lower bound for a linear map into `ι → F`:
`|F|^{|ι|} * |ker L| ≥ |V|`. -/
theorem card_ker_mul_pow_ge {F V ι : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [Fintype ι]
    (L : V →ₗ[F] (ι → F)) [DecidablePred (fun v : V => L v = 0)] :
    Fintype.card V ≤ Fintype.card F ^ Fintype.card ι *
      (Finset.univ.filter (fun v : V => L v = 0)).card := by
  classical
  have hker_card : (Finset.univ.filter (fun v : V => L v = 0)).card = Fintype.card L.ker := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp [LinearMap.mem_ker]
  rw [hker_card]
  have hfin := LinearMap.finrank_range_add_finrank_ker L
  have hrange_le : Module.finrank F L.range ≤ Fintype.card ι := by
    calc
      Module.finrank F L.range ≤ Module.finrank F (ι → F) := Submodule.finrank_le _
      _ = Fintype.card ι := Module.finrank_pi F
  have hV : Fintype.card V = Fintype.card F ^ Module.finrank F V := Module.card_eq_pow_finrank
  have hK : Fintype.card L.ker = Fintype.card F ^ Module.finrank F L.ker :=
    Module.card_eq_pow_finrank
  rw [hV, hK, ← pow_add, ← hfin]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  exact Nat.pow_le_pow_right hq (Nat.add_le_add_right hrange_le _)

/-- **Sequential Scalar-Vanishing Lower Bound (`96X §5`):**
For any `P` scalar multilinear forms on nonempty subsets `S_k ⊆ Fin d`, forcing every scalar
form to vanish at its largest input index `max'(S_k)` loses at most `q^P` in cardinality:
`|Π_i V_i| ≤ q^P * |{x | ∀ k, scalar_k(x) = 0}|`. -/
theorem card_common_scalar_zeros_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, Fintype (V i)] {W : Type*} [AddCommGroup W] [Module F W]
    {P : ℕ} (t : Fin P → PartitionTerm F V W) :
    Fintype.card (∀ i : Fin d, V i) ≤
      Fintype.card F ^ P *
        (Finset.univ.filter (fun x : ∀ i : Fin d, V i =>
          ∀ k : Fin P, (t k).scalar (fun j => x j.1) = 0)).card := by
  classical
  -- Group terms by their maximum input coordinate `lastIdx k = (t k).S.max' ...`
  let lastIdx : Fin P → Fin d := fun k => (t k).S.max' (t k).S_nonempty
  -- Induction on prefix length `m : 0 .. d`
  have hprefix : ∀ (m : ℕ) (hm : m ≤ d),
      (∏ i : Fin m, Fintype.card (V ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)) ≤
        Fintype.card F ^ (Finset.univ.filter (fun k : Fin P => (lastIdx k).1 < m)).card *
          (Finset.univ.filter (fun x : ∀ i : Fin m, V ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ =>
            ∀ (k : Fin P) (hk : (lastIdx k).1 < m),
              (t k).scalar (fun j =>
                x ⟨j.1.1, Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hk⟩) = 0)).card := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hcard1 : (Finset.univ.filter (fun x : ∀ i : Fin 0, V ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ =>
          ∀ (k : Fin P) (hk : (lastIdx k).1 < 0),
            (t k).scalar (fun j =>
              x ⟨j.1.1, Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hk⟩) = 0)).card = 1 := by
        rw [Finset.filter_true_of_mem (fun x _ k hk => False.elim (Nat.not_lt_zero _ hk))]
        simp
      rw [hcard1]
      simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ d := Nat.le_of_succ_le hm
      set iM : Fin d := ⟨m, hm⟩
      let G_m : Finset (Fin P) := Finset.univ.filter (fun k : Fin P => (lastIdx k).1 = m)
      let G_lt : Finset (Fin P) := Finset.univ.filter (fun k : Fin P => (lastIdx k).1 < m)
      let G_le : Finset (Fin P) := Finset.univ.filter (fun k : Fin P => (lastIdx k).1 < m + 1)
      have hG_split : G_le.card = G_lt.card + G_m.card := by
        have hdisj : Disjoint G_lt G_m := by
          rw [Finset.disjoint_filter]
          intro k _ h1 h2; omega
        have hunion : G_le = G_lt ∪ G_m := by
          ext k
          simp only [G_le, G_lt, G_m, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          omega
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      let DomPrev := ∀ i : Fin m, V ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩
      let DomCurr := ∀ i : Fin (m + 1), V ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
      let GoodPrev : Finset DomPrev := Finset.univ.filter (fun x =>
        ∀ (k : Fin P) (hk : (lastIdx k).1 < m),
          (t k).scalar (fun j =>
            x ⟨j.1.1, Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hk⟩) = 0)
      let GoodCurr : Finset DomCurr := Finset.univ.filter (fun x =>
        ∀ (k : Fin P) (hk : (lastIdx k).1 < m + 1),
          (t k).scalar (fun j =>
            x ⟨j.1.1, Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hk⟩) = 0)
      -- Split `DomCurr ≃ DomPrev × V iM`
      let snoc : DomPrev → V iM → DomCurr := fun x v i =>
        if h : i.1 < m then x ⟨i.1, h⟩
        else (show ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ = iM from
          Fin.ext (by have hi2 := i.2; dsimp only [iM]; omega)) ▸ v
      have hsnoc_lt : ∀ (x : DomPrev) (v : V iM) (j : ℕ) (hj : j < m),
          snoc x v ⟨j, Nat.lt_succ_of_lt hj⟩ = x ⟨j, hj⟩ := by
        intro x v j hj
        simp [snoc, hj]
      have hsnoc_eq : ∀ (x : DomPrev) (v : V iM),
          snoc x v ⟨m, Nat.lt_succ_self m⟩ = v := by
        intro x v
        simp only [snoc, lt_irrefl, dite_false]
        rfl
      -- For each `x ∈ GoodPrev`, build the linear map `L_x : V iM →ₗ[F] (G_m → F)`
      have hfiber : ∀ x ∈ GoodPrev,
          Fintype.card (V iM) ≤ Fintype.card F ^ G_m.card *
            (Finset.univ.filter (fun v : V iM => snoc x v ∈ GoodCurr)).card := by
        intro x hx
        have hx_good : ∀ (k : Fin P) (hk : (lastIdx k).1 < m),
            (t k).scalar (fun j =>
              x ⟨j.1.1, Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hk⟩) = 0 :=
          (Finset.mem_filter.mp hx).2
        -- Construct linear functional for each `k ∈ G_m`
        let L : V iM →ₗ[F] (G_m → F) :=
          LinearMap.pi fun k =>
            let hk_eq : (lastIdx k.1).1 = m := (Finset.mem_filter.mp k.2).2
            let hiM_mem : iM ∈ (t k.1).S := by
              have hmem : lastIdx k.1 ∈ (t k.1).S := Finset.max'_mem (t k.1).S (t k.1).S_nonempty
              have heq : lastIdx k.1 = iM := Fin.ext hk_eq
              exact heq ▸ hmem
            let base : ∀ j : (t k.1).S, V j.1 := fun j =>
              if hj : j.1.1 < m then x ⟨j.1.1, hj⟩ else 0
            (t k.1).scalar.toLinearMap base ⟨iM, hiM_mem⟩
        have hker_sub : Finset.univ.filter (fun v : V iM => L v = 0) ⊆
            Finset.univ.filter (fun v : V iM => snoc x v ∈ GoodCurr) := by
          intro v hv
          have hLv : L v = 0 := (Finset.mem_filter.mp hv).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          intro k hk
          by_cases hklt : (lastIdx k).1 < m
          · have heq : (fun j : (t k).S =>
                snoc x v ⟨j.1.1, Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hk⟩) =
                (fun j : (t k).S =>
                  x ⟨j.1.1, Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hklt⟩) := by
              funext j
              have hjlt : j.1.1 < m := Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hklt
              exact hsnoc_lt x v j.1.1 hjlt
            rw [heq]
            exact hx_good k hklt
          · have hkeq : (lastIdx k).1 = m := by omega
            have hk_mem : k ∈ G_m := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkeq⟩
            have hLk : L v ⟨k, hk_mem⟩ = 0 := congrFun hLv ⟨k, hk_mem⟩
            have hiM_mem : iM ∈ (t k).S := by
              have hmem : lastIdx k ∈ (t k).S := Finset.max'_mem (t k).S (t k).S_nonempty
              have heq : lastIdx k = iM := Fin.ext hkeq
              exact heq ▸ hmem
            have harg : (fun j : (t k).S =>
                snoc x v ⟨j.1.1, Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hk⟩) =
                Function.update (fun j : (t k).S =>
                  if hj : j.1.1 < m then x ⟨j.1.1, hj⟩ else 0) ⟨iM, hiM_mem⟩ v := by
              funext j
              rcases j with ⟨⟨jv, hjl⟩, hjmem⟩
              by_cases hj : jv < m
              · have hjne : (⟨⟨jv, hjl⟩, hjmem⟩ : (t k).S) ≠ ⟨iM, hiM_mem⟩ := fun h => by
                  have := congrArg (fun z : (t k).S => z.1.1) h
                  dsimp only [iM] at this; omega
                rw [Function.update_of_ne hjne]
                simp [snoc, hj]
              · have hjeq_val : jv = m := by
                  have hle : jv ≤ (lastIdx k).1 := Finset.le_max' (t k).S ⟨jv, hjl⟩ hjmem
                  omega
                subst hjeq_val
                have : Function.update (fun j : (t k).S =>
                    if hj : j.1.1 < jv then x ⟨j.1.1, hj⟩ else (0 : V j.1))
                    ⟨iM, hiM_mem⟩ v ⟨iM, hiM_mem⟩ = v := Function.update_self _ _ _
                exact (hsnoc_eq x v).trans this.symm
            rw [harg]
            exact hLk
        calc
          Fintype.card (V iM)
            ≤ Fintype.card F ^ Fintype.card G_m *
                (Finset.univ.filter (fun v : V iM => L v = 0)).card := card_ker_mul_pow_ge L
          _ = Fintype.card F ^ G_m.card *
                (Finset.univ.filter (fun v : V iM => L v = 0)).card := by rw [Fintype.card_coe]
          _ ≤ Fintype.card F ^ G_m.card *
                (Finset.univ.filter (fun v : V iM => snoc x v ∈ GoodCurr)).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hker_sub)
      -- Sum fiber counts over `x ∈ GoodPrev` and inject into `GoodCurr`
      have hsum_le : ∑ x ∈ GoodPrev, (Finset.univ.filter (fun v : V iM => snoc x v ∈ GoodCurr)).card ≤
          GoodCurr.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun p => snoc p.1 p.2) ?_ ?_
        · intro p hp
          exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        · intro p₁ _ p₂ _ heq
          have hx_eq : p₁.1 = p₂.1 := by
            funext i
            have h1 := congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.2⟩
            simpa [hsnoc_lt] using h1
          have hv_eq : p₁.2 = p₂.2 := by
            have h2 := congrFun heq ⟨m, Nat.lt_succ_self m⟩
            simpa [hsnoc_eq] using h2
          exact Sigma.ext hx_eq (heq_of_eq hv_eq)
      have hprod_split : (∏ i : Fin (m + 1), Fintype.card (V ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)) =
          (∏ i : Fin m, Fintype.card (V ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩)) * Fintype.card (V iM) := by
        rw [Fin.prod_univ_castSucc]
        rfl
      have hstep : GoodPrev.card * Fintype.card (V iM) ≤
          Fintype.card F ^ G_m.card * GoodCurr.card := by
        calc
          GoodPrev.card * Fintype.card (V iM)
            = ∑ _x ∈ GoodPrev, Fintype.card (V iM) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ GoodPrev, Fintype.card F ^ G_m.card *
                (Finset.univ.filter (fun v : V iM => snoc x v ∈ GoodCurr)).card :=
              Finset.sum_le_sum hfiber
          _ = Fintype.card F ^ G_m.card *
                ∑ x ∈ GoodPrev, (Finset.univ.filter (fun v : V iM => snoc x v ∈ GoodCurr)).card := by
              rw [Finset.mul_sum]
          _ ≤ Fintype.card F ^ G_m.card * GoodCurr.card := Nat.mul_le_mul_left _ hsum_le
      have hih := ih hm'
      rw [hprod_split, hG_split, pow_add]
      calc
        (∏ i : Fin m, Fintype.card (V ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩)) * Fintype.card (V iM)
          ≤ (Fintype.card F ^ G_lt.card * GoodPrev.card) * Fintype.card (V iM) :=
            Nat.mul_le_mul_right _ hih
        _ = Fintype.card F ^ G_lt.card * (GoodPrev.card * Fintype.card (V iM)) := by ring
        _ ≤ Fintype.card F ^ G_lt.card * (Fintype.card F ^ G_m.card * GoodCurr.card) :=
            Nat.mul_le_mul_left _ hstep
        _ = Fintype.card F ^ G_lt.card * Fintype.card F ^ G_m.card * GoodCurr.card := by ring
  -- Instantiate at `m = d`
  have hd := hprefix d (le_refl d)
  have hG_all : (Finset.univ.filter (fun k : Fin P => (lastIdx k).1 < d)).card = P := by
    rw [Finset.filter_true_of_mem (fun k _ => (lastIdx k).2)]
    simp
  rw [hG_all] at hd
  have hdom : Fintype.card (∀ i : Fin d, V i) = ∏ i : Fin d, Fintype.card (V i) :=
    Fintype.card_pi
  rw [hdom]
  have hfilt_eq :
      (Finset.univ.filter (fun x : ∀ i : Fin d, V i =>
        ∀ k : Fin P, (t k).scalar (fun j => x j.1) = 0)) =
      (Finset.univ.filter (fun x : ∀ i : Fin d, V ⟨i.1, i.2⟩ =>
        ∀ (k : Fin P) (hk : (lastIdx k).1 < d),
          (t k).scalar (fun j =>
            x ⟨j.1.1, Nat.lt_of_le_of_lt (Finset.le_max' (t k).S j.1 j.2) hk⟩) = 0)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h k _ => h k, fun h k => h k (lastIdx k).2⟩
  rw [hfilt_eq]
  exact hd

/-- **Partition-Rank Lower Bound on Zero Probability (`96X §5`):**
If `M` has partition rank at most `P`, then `q^{-P} ≤ Pr[M = 0]`. -/
theorem rpow_neg_le_zeroProb_of_hasPartitionRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, Fintype (V i)] {W : Type*} [AddCommGroup W] [Module F W] [DecidableEq W]
    {M : MMap F V W} {P : ℕ} (hP : HasPartitionRank M P) :
    (Fintype.card F : ℝ) ^ (-(P : ℝ)) ≤ zeroProb M := by
  obtain ⟨t, rfl⟩ := hP
  have hsub : Finset.univ.filter (fun x : ∀ i : Fin d, V i =>
      ∀ k : Fin P, (t k).scalar (fun j => x j.1) = 0) ⊆
      Finset.univ.filter (fun x : ∀ i : Fin d, V i =>
        (∑ k : Fin P, (t k).toMultilinearMap) x = 0) := by
    intro x hx
    have hzero := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rw [sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    change (t k).scalar (fun j => x j.1) • (t k).vec (fun j => x j.1) = 0
    rw [hzero k, zero_smul]
  have hcard := (card_common_scalar_zeros_ge t).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
  have hdom_pos : (0 : ℝ) < (Fintype.card (∀ i : Fin d, V i) : ℝ) := by
    have : Nonempty (∀ i : Fin d, V i) := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardR : (Fintype.card (∀ i : Fin d, V i) : ℝ) ≤
      (Fintype.card F : ℝ) ^ P *
        ((Finset.univ.filter (fun x : ∀ i : Fin d, V i =>
          (∑ k : Fin P, (t k).toMultilinearMap) x = 0)).card : ℝ) := by
    exact_mod_cast hcard
  unfold zeroProb
  rw [Real.rpow_neg (le_of_lt hq_pos), Real.rpow_natCast, inv_eq_one_div,
    div_le_div_iff₀ (pow_pos hq_pos P) hdom_pos]
  linarith

/-- **Analytic Rank ≤ Partition Rank (`96X §5`):**
For every `d`-linear map `M` having a partition decomposition of size `P`, `r(M) ≤ P`. -/
theorem analyticRank_le_of_hasPartitionRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, Fintype (V i)] {W : Type*} [AddCommGroup W] [Module F W] [DecidableEq W]
    {M : MMap F V W} {P : ℕ} (hP : HasPartitionRank M P) :
    analyticRank F M ≤ (P : ℝ) :=
  analyticRank_le_of_rpow_le M (rpow_neg_le_zeroProb_of_hasPartitionRank hP)

/-- Every `d`-linear map (`d ≥ 1`) over finite-dimensional spaces has a finite partition
decomposition, so `analyticRank F M ≤ partitionRank M`. -/
theorem analyticRank_le_partitionRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, Fintype (V i)] {W : Type*} [AddCommGroup W] [Module F W] [DecidableEq W]
    (M : MMap F V W) (hex : ∃ P, HasPartitionRank M P) :
    analyticRank F M ≤ (partitionRank M : ℝ) :=
  analyticRank_le_of_hasPartitionRank
    (Nat.sInf_mem (show {P : ℕ | HasPartitionRank M P}.Nonempty from hex))

/-! ### 1C. Multiaffine Kernel Translation, Drop-Lower-Terms, & Simultaneous Vanishing -/

/-- One-variable affine kernel translation: for any additive map `L : V →+ W` and constant `c : W`,
the affine fiber `{v | L v + c = 0}` has cardinality at most `|{v | L v = 0}|`. -/
theorem card_affine_zero_le_card_ker {V W : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup W] [DecidableEq W] (L : V →+ W) (c : W) :
    (Finset.univ.filter (fun v : V => L v + c = 0)).card ≤
      (Finset.univ.filter (fun v : V => L v = 0)).card := by
  by_cases hne : (Finset.univ.filter (fun v : V => L v + c = 0)).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hLv₀ : L v₀ + c = 0 := (Finset.mem_filter.mp hv₀).2
    refine Finset.card_le_card_of_injOn (fun v => v - v₀) ?_ ?_
    · intro v hv
      have hLv : L v + c = 0 := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, sub_eq_zero]
      exact add_right_cancel (hLv.trans hLv₀.symm)
    · intro v₁ _ v₂ _ heq
      exact sub_left_inj.mp heq
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- A map `A : (∀ i : Fin d, V i) → W` is multiaffine if every single-coordinate slice
`v ↦ A (update x i v) - A (update x i 0)` is additive in `v`. -/
def IsMultiaffine {d : ℕ} {V : Fin d → Type*} [∀ i, AddCommGroup (V i)]
    {W : Type*} [AddCommGroup W] (A : (∀ i : Fin d, V i) → W) : Prop :=
  ∀ (i : Fin d) (x : ∀ j : Fin d, V j) (v₁ v₂ : V i),
    A (Function.update x i (v₁ + v₂)) - A (Function.update x i 0) =
      (A (Function.update x i v₁) - A (Function.update x i 0)) +
        (A (Function.update x i v₂) - A (Function.update x i 0))

/-- Drop the part independent of coordinate `i`: `dropCoord i A x = A x - A (update x i 0)`. -/
def dropCoord {d : ℕ} {V : Fin d → Type*} [∀ i, Zero (V i)]
    {W : Type*} [Sub W] (i : Fin d) (A : (∀ j : Fin d, V j) → W) :
    (∀ j : Fin d, V j) → W :=
  fun x => A x - A (Function.update x i 0)

theorem isMultiaffine_dropCoord {d : ℕ} {V : Fin d → Type*} [∀ i, AddCommGroup (V i)]
    {W : Type*} [AddCommGroup W] {A : (∀ j : Fin d, V j) → W}
    (hA : IsMultiaffine A) (i : Fin d) : IsMultiaffine (dropCoord i A) := by
  intro j x v₁ v₂
  unfold dropCoord
  by_cases hij : j = i
  · subst hij
    have h0 : Function.update (Function.update x j 0) j 0 = Function.update x j 0 := by simp
    have h1 : ∀ v : V j, Function.update (Function.update x j v) j 0 = Function.update x j 0 := by
      intro v; simp
    simp only [h1, sub_self, sub_zero]
    exact hA j x v₁ v₂
  · have hcomm : ∀ v : V j,
        Function.update (Function.update x j v) i 0 =
          Function.update (Function.update x i 0) j v := by
      intro v; funext k
      by_cases hki : k = i
      · subst hki; simp [Ne.symm hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij]
        · simp [hki, hkj]
    simp only [hcomm]
    have h1 := hA j x v₁ v₂
    have h2 := hA j (Function.update x i 0) v₁ v₂
    have h12 := congrArg₂ (· - ·) h1 h2
    calc
      A (Function.update x j (v₁ + v₂)) - A (Function.update (Function.update x i 0) j (v₁ + v₂)) -
          (A (Function.update x j 0) - A (Function.update (Function.update x i 0) j 0))
        = (A (Function.update x j (v₁ + v₂)) - A (Function.update x j 0)) -
            (A (Function.update (Function.update x i 0) j (v₁ + v₂)) -
              A (Function.update (Function.update x i 0) j 0)) := by abel
      _ = ((A (Function.update x j v₁) - A (Function.update x j 0)) +
            (A (Function.update x j v₂) - A (Function.update x j 0))) -
          ((A (Function.update (Function.update x i 0) j v₁) -
              A (Function.update (Function.update x i 0) j 0)) +
            (A (Function.update (Function.update x i 0) j v₂) -
              A (Function.update (Function.update x i 0) j 0))) := h12
      _ = (A (Function.update x j v₁) - A (Function.update (Function.update x i 0) j v₁) -
            (A (Function.update x j 0) - A (Function.update (Function.update x i 0) j 0))) +
          (A (Function.update x j v₂) - A (Function.update (Function.update x i 0) j v₂) -
            (A (Function.update x j 0) - A (Function.update (Function.update x i 0) j 0))) := by abel

/-- **Single-Coordinate Drop-Lower-Terms Lemma (`96X §5`):**
Dropping the part independent of coordinate `i` in a multiaffine map weakly increases the number
of zeros (and hence `zeroProb`). -/
theorem card_zero_le_card_zero_dropCoord {d : ℕ} {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
    {W : Type*} [AddCommGroup W] [DecidableEq W]
    {A : (∀ j : Fin d, V j) → W} (hA : IsMultiaffine A) (i : Fin d) :
    (Finset.univ.filter (fun x => A x = 0)).card ≤
      (Finset.univ.filter (fun x => dropCoord i A x = 0)).card := by
  classical
  let Rest := ∀ j : {j : Fin d // j ≠ i}, V j.1
  let merge : Rest → V i → (∀ j : Fin d, V j) := fun r v j =>
    if h : j = i then h ▸ v else r ⟨j, h⟩
  let split : (∀ j : Fin d, V j) → Rest × V i := fun x => (fun j => x j.1, x i)
  have hmerge_split : ∀ x, merge (split x).1 (split x).2 = x := by
    intro x; funext j
    by_cases h : j = i
    · subst h; simp [merge, split]
    · simp [merge, split, h]
  have hsplit_merge : ∀ r v, split (merge r v) = (r, v) := by
    intro r v
    ext j
    · simp [merge, split, j.2]
    · simp [merge, split]
  have hcard_eq : ∀ (f : (∀ j : Fin d, V j) → W),
      (Finset.univ.filter (fun x => f x = 0)).card =
        ∑ r : Rest, (Finset.univ.filter (fun v : V i => f (merge r v) = 0)).card := by
    intro f
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => ⟨(split x).1, (split x).2⟩) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hmerge_split]
      exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      have h1 : split x₁ = split x₂ := Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2)
      rw [← hmerge_split x₁, ← hmerge_split x₂, h1]
    · intro p hp
      refine ⟨merge p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, ?_⟩
      simp [hsplit_merge]
  rw [hcard_eq A, hcard_eq (dropCoord i A)]
  refine Finset.sum_le_sum fun r _ => ?_
  let x0 : ∀ j : Fin d, V j := merge r 0
  have hupd : ∀ v : V i, Function.update x0 i v = merge r v := by
    intro v; funext j
    by_cases h : j = i
    · subst h; simp [merge]
    · simp [x0, merge, h]
  let L : V i →+ W :=
    { toFun := fun v => A (merge r v) - A (merge r 0)
      map_zero' := sub_self _
      map_add' := fun v₁ v₂ => by
        have h := hA i x0 v₁ v₂
        simpa [hupd] using h }
  have h1 : Finset.univ.filter (fun v : V i => A (merge r v) = 0) =
      Finset.univ.filter (fun v : V i => L v + A (merge r 0) = 0) := by
    ext v; simp [L]
  have h2 : Finset.univ.filter (fun v : V i => dropCoord i A (merge r v) = 0) =
      Finset.univ.filter (fun v : V i => L v = 0) := by
    refine Finset.filter_congr fun v _ => ?_
    have hupd0 : Function.update (merge r v) i 0 = merge r 0 := by
      rw [← hupd v, Function.update_idem, hupd 0]
    change A (merge r v) - A (Function.update (merge r v) i 0) = 0 ↔
      A (merge r v) - A (merge r 0) = 0
    rw [hupd0]
  rw [h1, h2]
  exact card_affine_zero_le_card_ker L (A (merge r 0))

/-- Drop lower terms across coordinates `0, 1, ..., k - 1` sequentially. -/
def dropPrefix {d : ℕ} {V : Fin d → Type*} [∀ i, Zero (V i)]
    {W : Type*} [Sub W] :
    (k : ℕ) → k ≤ d → ((∀ j : Fin d, V j) → W) → ((∀ j : Fin d, V j) → W)
  | 0, _, A => A
  | k + 1, hk, A => dropCoord ⟨k, hk⟩ (dropPrefix k (Nat.le_of_succ_le hk) A)

/-- Drop lower terms across ALL `d` coordinates to extract the top multilinear homogeneous part. -/
def topMultilinear {d : ℕ} {V : Fin d → Type*} [∀ i, Zero (V i)]
    {W : Type*} [Sub W] (A : (∀ j : Fin d, V j) → W) : (∀ j : Fin d, V j) → W :=
  dropPrefix d (le_refl d) A

theorem isMultiaffine_dropPrefix {d : ℕ} {V : Fin d → Type*} [∀ i, AddCommGroup (V i)]
    {W : Type*} [AddCommGroup W] {A : (∀ j : Fin d, V j) → W} (hA : IsMultiaffine A) :
    ∀ (k : ℕ) (hk : k ≤ d), IsMultiaffine (dropPrefix k hk A)
  | 0, _ => hA
  | k + 1, hk => isMultiaffine_dropCoord (isMultiaffine_dropPrefix hA k (Nat.le_of_succ_le hk)) _

theorem card_zero_le_card_zero_dropPrefix {d : ℕ} {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
    {W : Type*} [AddCommGroup W] [DecidableEq W]
    {A : (∀ j : Fin d, V j) → W} (hA : IsMultiaffine A) :
    ∀ (k : ℕ) (hk : k ≤ d),
      (Finset.univ.filter (fun x => A x = 0)).card ≤
        (Finset.univ.filter (fun x => dropPrefix k hk A x = 0)).card
  | 0, _ => le_refl _
  | k + 1, hk =>
    (card_zero_le_card_zero_dropPrefix hA k (Nat.le_of_succ_le hk)).trans
      (card_zero_le_card_zero_dropCoord (isMultiaffine_dropPrefix hA k (Nat.le_of_succ_le hk)) _)

/-- **Full Drop-Lower-Terms Theorem (`96X §5`):**
For any multiaffine map `A`, `Pr[A = 0] ≤ Pr[topMultilinear A = 0]`. -/
theorem zeroProb_le_topMultilinear {d : ℕ} {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
    {W : Type*} [AddCommGroup W] [DecidableEq W]
    {A : (∀ j : Fin d, V j) → W} (hA : IsMultiaffine A) :
    zeroProb A ≤ zeroProb (topMultilinear A) := by
  unfold zeroProb topMultilinear
  have hle := card_zero_le_card_zero_dropPrefix hA d (le_refl d)
  gcongr

/-- Dropping lower terms of a translated multilinear map `x ↦ M (x + y)` recovers `M`. -/
theorem dropPrefix_translate_multilinear {F : Type*} [CommRing F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {W : Type*} [AddCommGroup W] [Module F W]
    (M : MMap F V W) (y : ∀ i : Fin d, V i) :
    ∀ (k : ℕ) (hk : k ≤ d) (x : ∀ i : Fin d, V i),
      dropPrefix k hk (fun z => M (z + y)) x =
        M (fun i => if i.1 < k then x i else x i + y i)
  | 0, _, x => by
    have h : (fun i : Fin d => if i.1 < 0 then x i else x i + y i) = x + y := by
      funext i; simp
    rw [dropPrefix, h]
  | k + 1, hk, x => by
    have hk' := Nat.le_of_succ_le hk
    rw [dropPrefix, dropCoord,
      dropPrefix_translate_multilinear M y k hk' x,
      dropPrefix_translate_multilinear M y k hk' (Function.update x ⟨k, hk⟩ 0)]
    let u : ∀ i : Fin d, V i := fun i => if i.1 < k then x i else x i + y i
    have h1 : (fun i : Fin d => if i.1 < k then x i else x i + y i) =
        Function.update u ⟨k, hk⟩ (x ⟨k, hk⟩ + y ⟨k, hk⟩) := by
      funext i
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp [u]
      · simp [u, Function.update_of_ne hi]
    have h2 : (fun i : Fin d =>
        if i.1 < k then Function.update x ⟨k, hk⟩ 0 i else Function.update x ⟨k, hk⟩ 0 i + y i) =
        Function.update u ⟨k, hk⟩ (y ⟨k, hk⟩) := by
      funext i
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp [u]
      · simp [u, Function.update_of_ne hi]
    have h3 : (fun i : Fin d => if i.1 < k + 1 then x i else x i + y i) =
        Function.update u ⟨k, hk⟩ (x ⟨k, hk⟩) := by
      funext i
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp [u]
      · have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
        have hiff : (i.1 < k + 1) ↔ (i.1 < k) := by omega
        simp [u, Function.update_of_ne hi, hiff]
    rw [h1, h2, h3, M.map_update_add, add_sub_cancel_right]

theorem topMultilinear_translate_multilinear {F : Type*} [CommRing F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {W : Type*} [AddCommGroup W] [Module F W]
    (M : MMap F V W) (y : ∀ i : Fin d, V i) :
    topMultilinear (fun x => M (x + y)) = M := by
  funext x
  unfold topMultilinear
  rw [dropPrefix_translate_multilinear M y d (le_refl d) x]
  congr 1; funext i; simp [i.2]

theorem isMultiaffine_translate_multilinear {F : Type*} [CommRing F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {W : Type*} [AddCommGroup W] [Module F W]
    (M : MMap F V W) (y : ∀ i : Fin d, V i) :
    IsMultiaffine (fun x => M (x + y)) := by
  intro i x v₁ v₂
  have hshift : ∀ v : V i, Function.update x i v + y = Function.update (x + y) i (v + y i) := by
    intro v; funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp only [hshift, zero_add]
  have h1 := M.map_update_add (x + y) i v₁ (y i)
  have h2 := M.map_update_add (x + y) i v₂ (y i)
  have h12 : M (Function.update (x + y) i (v₁ + v₂ + y i)) =
      M (Function.update (x + y) i v₁) + M (Function.update (x + y) i v₂) +
        M (Function.update (x + y) i (y i)) := by
    rw [M.map_update_add, M.map_update_add]
  rw [h12, h1, h2]
  abel

theorem dropPrefix_prod {d : ℕ} {V : Fin d → Type*} [∀ i, Zero (V i)]
    {W₁ W₂ : Type*} [Sub W₁] [Sub W₂]
    (A : (∀ j : Fin d, V j) → W₁) (B : (∀ j : Fin d, V j) → W₂) :
    ∀ (k : ℕ) (hk : k ≤ d) (x : ∀ j : Fin d, V j),
      dropPrefix k hk (fun z => (A z, B z)) x = (dropPrefix k hk A x, dropPrefix k hk B x)
  | 0, _, _ => rfl
  | k + 1, hk, x => by
    simp only [dropPrefix, dropCoord, dropPrefix_prod A B k (Nat.le_of_succ_le hk), Prod.mk_sub_mk]

/-- **Simultaneous Vanishing Subadditivity (`96X §5`):**
For any two `d`-linear maps `U, M` on the same domain,
`Pr[U = 0] * Pr[M = 0] ≤ Pr[U = 0 ∧ M = 0]`. -/
theorem zeroProb_mul_le_zeroProb_prod {F : Type*} [CommRing F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [DecidableEq W₁]
    [AddCommGroup W₂] [Module F W₂] [DecidableEq W₂]
    (U : MMap F V W₁) (M : MMap F V W₂) :
    zeroProb U * zeroProb M ≤ zeroProb (fun x => (U x, M x)) := by
  classical
  let Dom := ∀ i : Fin d, V i
  have hfixed : ∀ y : Dom,
      (Finset.univ.filter (fun x : Dom => (U x, M (x + y)) = (0 : W₁ × W₂))).card ≤
        (Finset.univ.filter (fun x : Dom => (U x, M x) = (0 : W₁ × W₂))).card := by
    intro y
    have hA : IsMultiaffine (fun x : Dom => (U x, M (x + y))) := by
      intro i x v₁ v₂
      have hU : IsMultiaffine (fun z => U (z + 0)) := isMultiaffine_translate_multilinear U 0
      have hM : IsMultiaffine (fun z => M (z + y)) := isMultiaffine_translate_multilinear M y
      ext
      · simp
      · exact hM i x v₁ v₂
    have htop : dropPrefix d (le_refl d) (fun x : Dom => (U x, M (x + y))) =
        fun x => (U x, M x) := by
      funext x
      rw [dropPrefix_prod]
      have hU0 : topMultilinear (fun z => U (z + 0)) = U := topMultilinear_translate_multilinear U 0
      have hU : dropPrefix d (le_refl d) (fun z => U z) x = U x := by
        have := congrFun hU0 x
        simp only [topMultilinear, add_zero] at this
        exact this
      have hM : dropPrefix d (le_refl d) (fun z => M (z + y)) x = M x :=
        congrFun (topMultilinear_translate_multilinear M y) x
      exact Prod.ext hU hM
    have hle := card_zero_le_card_zero_dropPrefix hA d (le_refl d)
    rw [htop] at hle
    exact hle
  -- Sum over all `y : Dom`
  have hsum_lhs : ∑ y : Dom,
      (Finset.univ.filter (fun x : Dom => (U x, M (x + y)) = (0 : W₁ × W₂))).card =
      (Finset.univ.filter (fun x : Dom => U x = 0)).card *
        (Finset.univ.filter (fun z : Dom => M z = 0)).card := by
    calc
      ∑ y : Dom, (Finset.univ.filter (fun x : Dom => (U x, M (x + y)) = (0 : W₁ × W₂))).card
        = ∑ y : Dom, ∑ x : Dom, if U x = 0 ∧ M (x + y) = 0 then 1 else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun x _ => by simp
      _ = ∑ x : Dom, ∑ y : Dom, if U x = 0 ∧ M (x + y) = 0 then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ Finset.univ.filter (fun x : Dom => U x = 0),
            ∑ y : Dom, if M (x + y) = 0 then 1 else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hUx : U x = 0
            · simp [hUx]
            · simp [hUx]
      _ = ∑ _x ∈ Finset.univ.filter (fun x : Dom => U x = 0),
            (Finset.univ.filter (fun z : Dom => M z = 0)).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.card_filter]
            exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      _ = (Finset.univ.filter (fun x : Dom => U x = 0)).card *
            (Finset.univ.filter (fun z : Dom => M z = 0)).card := by
            rw [Finset.sum_const, smul_eq_mul]
  have hnat : (Finset.univ.filter (fun x : Dom => U x = 0)).card *
      (Finset.univ.filter (fun z : Dom => M z = 0)).card ≤
      Fintype.card Dom * (Finset.univ.filter (fun x : Dom => (U x, M x) = (0 : W₁ × W₂))).card := by
    rw [← hsum_lhs]
    calc
      ∑ y : Dom, (Finset.univ.filter (fun x : Dom => (U x, M (x + y)) = (0 : W₁ × W₂))).card
        ≤ ∑ _y : Dom, (Finset.univ.filter (fun x : Dom => (U x, M x) = (0 : W₁ × W₂))).card :=
          Finset.sum_le_sum fun y _ => hfixed y
      _ = Fintype.card Dom *
            (Finset.univ.filter (fun x : Dom => (U x, M x) = (0 : W₁ × W₂))).card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hdom_pos : (0 : ℝ) < (Fintype.card Dom : ℝ) := by
    have : Nonempty Dom := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hreal : ((Finset.univ.filter (fun x : Dom => U x = 0)).card : ℝ) *
      ((Finset.univ.filter (fun z : Dom => M z = 0)).card : ℝ) ≤
      (Fintype.card Dom : ℝ) *
        ((Finset.univ.filter (fun x : Dom => (U x, M x) = (0 : W₁ × W₂))).card : ℝ) := by
    exact_mod_cast hnat
  unfold zeroProb
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hdom_pos hdom_pos) hdom_pos]
  nlinarith

/-- Analytic-rank subadditivity for pairs: `r(U, M) ≤ r(U) + r(M)`. -/
theorem analyticRank_prod_le {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d)
    {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [DecidableEq W₁]
    [AddCommGroup W₂] [Module F W₂] [DecidableEq W₂]
    (U : MMap F V W₁) (M : MMap F V W₂) :
    analyticRank F (fun x => (U x, M x)) ≤ analyticRank F U + analyticRank F M := by
  have hU := zeroProb_multilinear_pos hd U
  have hM := zeroProb_multilinear_pos hd M
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := card_field_real_gt_one F
  have hmul := zeroProb_mul_le_zeroProb_prod U M
  have hlog := Real.logb_le_logb_of_le hq (mul_pos hU hM) hmul
  rw [Real.logb_mul (ne_of_gt hU) (ne_of_gt hM)] at hlog
  unfold analyticRank
  linarith

/-- **Tuple Simultaneous Vanishing (`96X §5`):**
For any finite family `(U_k)_{k ∈ s}` of `d`-linear maps on `V`,
`∏_{k ∈ s} Pr[U_k = 0] ≤ Pr[∀ k ∈ s, U_k = 0]`. -/
theorem prod_zeroProb_le_zeroProb_tuple {F : Type*} [CommRing F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)] [∀ k, DecidableEq (W k)]
    (s : Finset ι) (U : ∀ k : ι, MMap F V (W k)) :
    ∏ k ∈ s, zeroProb (U k) ≤
      zeroProb (fun x : ∀ i : Fin d, V i => (fun k : s => U k.1 x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    unfold zeroProb
    have h1 : (Finset.univ.filter (fun x : ∀ i : Fin d, V i =>
        (fun k : (∅ : Finset ι) => U k.1 x) = 0)).card = Fintype.card (∀ i : Fin d, V i) := by
      rw [Finset.filter_true_of_mem]
      · exact Finset.card_univ
      · intro x _; funext ⟨k, hk⟩; exact False.elim (Finset.notMem_empty k hk)
    rw [h1]
    have : Nonempty (∀ i : Fin d, V i) := ⟨0⟩
    have hpos : (Fintype.card (∀ i : Fin d, V i) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    rw [div_self hpos]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    let Us : MMap F V (∀ k : s, W k.1) :=
      MultilinearMap.pi (fun k : s => U k.1)
    have hpair := zeroProb_mul_le_zeroProb_prod (U a) Us
    have hstep : zeroProb (U a) * ∏ k ∈ s, zeroProb (U k) ≤
        zeroProb (fun x => (U a x, Us x)) :=
      (mul_le_mul_of_nonneg_left ih (zeroProb_nonneg (U a))).trans hpair
    have heq : zeroProb (fun x => (U a x, Us x)) =
        zeroProb (fun x : ∀ i : Fin d, V i => (fun k : (insert a s : Finset ι) => U k.1 x)) := by
      unfold zeroProb
      congr 3
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk_eq_zero, funext_iff,
        Pi.zero_apply, Us, MultilinearMap.pi_apply]
      constructor
      · rintro ⟨ha0, hs0⟩ ⟨k, hk⟩
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact ha0
        · exact hs0 ⟨k, hks⟩
      · intro hall
        exact ⟨hall ⟨a, Finset.mem_insert_self a s⟩,
          fun ⟨k, hks⟩ => hall ⟨k, Finset.mem_insert_of_mem hks⟩⟩
    rwa [← heq]

/-- Tuple analytic-rank subadditivity: `r(tuple U) ≤ ∑_{k ∈ s} r(U_k)`. -/
theorem analyticRank_tuple_le {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d)
    {V : Fin d → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)] [∀ k, DecidableEq (W k)]
    (s : Finset ι) (U : ∀ k : ι, MMap F V (W k)) :
    analyticRank F (fun x : ∀ i : Fin d, V i => (fun k : s => U k.1 x)) ≤
      ∑ k ∈ s, analyticRank F (U k) := by
  have hprod_pos : 0 < ∏ k ∈ s, zeroProb (U k) :=
    Finset.prod_pos fun k _ => zeroProb_multilinear_pos hd (U k)
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := card_field_real_gt_one F
  have hle := prod_zeroProb_le_zeroProb_tuple s U
  have hlog := Real.logb_le_logb_of_le hq hprod_pos hle
  have hlog_prod : ∀ t : Finset ι, (∀ k ∈ t, zeroProb (U k) ≠ 0) →
      Real.logb (Fintype.card F : ℝ) (∏ k ∈ t, zeroProb (U k)) =
        ∑ k ∈ t, Real.logb (Fintype.card F : ℝ) (zeroProb (U k)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t hat ih =>
      intro hne
      rw [Finset.prod_insert hat, Finset.sum_insert hat, Real.logb_mul]
      · rw [ih (fun k hk => hne k (Finset.mem_insert_of_mem hk))]
      · exact hne a (Finset.mem_insert_self a t)
      · exact Finset.prod_ne_zero_iff.mpr fun k hk => hne k (Finset.mem_insert_of_mem hk)
  rw [hlog_prod s (fun k _ => ne_of_gt (zeroProb_multilinear_pos hd (U k)))] at hlog
  unfold analyticRank
  rw [Finset.sum_neg_distrib]
  linarith

/-! ### 1D. Linear Input Restriction, Output Projection, & Direct-Sum Additivity -/

/-- For a single `F`-linear map `L : V →ₗ[F] W`, `zeroProb L = 1 / |range L|`. -/
theorem zeroProb_linearMap_eq_inv_card_range {F V W : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (L : V →ₗ[F] W) :
    zeroProb L = ((Fintype.card L.range : ℝ))⁻¹ := by
  classical
  have hker : (Finset.univ.filter (fun v : V => L v = 0)).card = Fintype.card L.ker := by
    rw [Fintype.card_subtype]
    congr 1; ext v; simp [LinearMap.mem_ker]
  have hfin := LinearMap.finrank_range_add_finrank_ker L
  have hV : Fintype.card V = Fintype.card L.range * Fintype.card L.ker := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V),
      Module.card_eq_pow_finrank (K := F) (V := L.range),
      Module.card_eq_pow_finrank (K := F) (V := L.ker), ← pow_add, hfin]
  have hR_pos : (0 : ℝ) < (Fintype.card L.range : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < (Fintype.card L.ker : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold zeroProb
  rw [hker, hV, Nat.cast_mul, mul_comm (Fintype.card L.range : ℝ),
    div_mul_eq_div_div, div_self (ne_of_gt hK_pos), one_div]

/-- Single linear precomposition weakly increases zero probability: `Pr[L = 0] ≤ Pr[L ∘ φ = 0]`. -/
theorem zeroProb_linearMap_le_comp {F V' V W : Type*} [Field F] [Fintype F]
    [AddCommGroup V'] [Module F V'] [Fintype V']
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (L : V →ₗ[F] W) (φ : V' →ₗ[F] V) :
    zeroProb L ≤ zeroProb (L.comp φ) := by
  classical
  rw [zeroProb_linearMap_eq_inv_card_range L, zeroProb_linearMap_eq_inv_card_range (L.comp φ)]
  have hsub : (L.comp φ).range ≤ L.range := by
    rintro w ⟨v', rfl⟩
    exact ⟨φ v', rfl⟩
  have hcard : Fintype.card (L.comp φ).range ≤ Fintype.card L.range :=
    Fintype.card_le_of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
  have hpos : (0 : ℝ) < (Fintype.card (L.comp φ).range : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact inv_anti₀ hpos (by exact_mod_cast hcard)

/-- Replacing one coordinate `i` of a `d`-linear map by precomposition with `φ : V' →ₗ[F] V i`
weakly increases zero probability. -/
theorem zeroProb_le_comp_single_coord {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {V : Fin d → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module F (V j)] [∀ j, Fintype (V j)]
    {W : Type*} [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (M : MMap F V W) (i : Fin d)
    {V' : Type*} [AddCommGroup V'] [Module F V'] [Fintype V'] (φ : V' →ₗ[F] V i) :
    zeroProb M ≤ zeroProb (fun p : (∀ j : {j : Fin d // j ≠ i}, V j.1) × V' =>
      M (fun j => if h : j = i then h ▸ φ p.2 else p.1 ⟨j, h⟩)) := by
  classical
  let Rest := ∀ j : {j : Fin d // j ≠ i}, V j.1
  let merge : Rest → V i → (∀ j : Fin d, V j) := fun r v j =>
    if h : j = i then h ▸ v else r ⟨j, h⟩
  have hleft : zeroProb M = (∑ r : Rest, zeroProb (fun v : V i => M (merge r v))) /
      (Fintype.card Rest : ℝ) := by
    have hcard_dom : Fintype.card (∀ j : Fin d, V j) = Fintype.card Rest * Fintype.card (V i) := by
      let e : (∀ j : Fin d, V j) ≃ Rest × V i :=
        { toFun := fun x => (fun j => x j.1, x i)
          invFun := fun p => merge p.1 p.2
          left_inv := fun x => by
            funext j; by_cases h : j = i
            · subst h; simp [merge]
            · simp [merge, h]
          right_inv := fun p => by
            ext j
            · simp [merge, j.2]
            · simp [merge] }
      rw [Fintype.card_congr e, Fintype.card_prod]
    have hnum : (Finset.univ.filter (fun x : ∀ j : Fin d, V j => M x = 0)).card =
        ∑ r : Rest, (Finset.univ.filter (fun v : V i => M (merge r v) = 0)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨fun j => x j.1, x i⟩) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hmeq : merge (fun j => x j.1) (x i) = x := by
          funext j; by_cases h : j = i
          · subst h; simp [merge]
          · simp [merge, h]
        rw [hmeq]; exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h
        funext j
        by_cases hj : j = i
        · subst hj; exact eq_of_heq (Sigma.mk.inj h).2
        · exact congrFun (congrArg Sigma.fst h) ⟨j, hj⟩
      · intro p hp
        refine ⟨merge p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, ?_⟩
        refine Sigma.ext ?_ ?_
        · funext j; simp [merge, j.2]
        · simp [merge]
    unfold zeroProb
    rw [hnum, hcard_dom, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_div, div_div,
      mul_comm (Fintype.card (V i) : ℝ)]
  have hright : zeroProb (fun p : Rest × V' => M (merge p.1 (φ p.2))) =
      (∑ r : Rest, zeroProb (fun v' : V' => M (merge r (φ v')))) / (Fintype.card Rest : ℝ) := by
    have hnum : (Finset.univ.filter (fun p : Rest × V' => M (merge p.1 (φ p.2)) = 0)).card =
        ∑ r : Rest, (Finset.univ.filter (fun v' : V' => M (merge r (φ v')) = 0)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2)
      · intro q hq
        exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩, rfl⟩
    unfold zeroProb
    rw [hnum, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_div, div_div,
      mul_comm (Fintype.card V' : ℝ)]
  rw [hleft, hright]
  have hR_nonneg : (0 : ℝ) ≤ (Fintype.card Rest : ℝ) := Nat.cast_nonneg _
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) hR_nonneg
  let L : V i →ₗ[F] W := M.toLinearMap (merge r 0) i
  have hL_eq : ∀ v : V i, L v = M (merge r v) := by
    intro v
    change M (Function.update (merge r 0) i v) = M (merge r v)
    congr 1; funext j
    by_cases h : j = i
    · subst h; simp [merge]
    · simp [merge, h]
  have h1 : (fun v : V i => M (merge r v)) = L := funext fun v => (hL_eq v).symm
  have h2 : (fun v' : V' => M (merge r (φ v'))) = L.comp φ := funext fun v' => (hL_eq (φ v')).symm
  rw [h1, h2]
  exact zeroProb_linearMap_le_comp L φ

/-- **Linear Input Restriction Monotonicity (`96X §5`):**
Precomposing every leg `i` of a `d`-linear map `M` with an `F`-linear map `φ i : V' i →ₗ[F] V i`
weakly increases zero probability: `Pr[M = 0] ≤ Pr[M ∘ φ = 0]`. -/
theorem zeroProb_le_compLinearMap {F : Type*} [Field F] [Fintype F] :
    ∀ {d : ℕ} {V' V : Fin d → Type*}
      [∀ i, AddCommGroup (V' i)] [∀ i, Module F (V' i)] [∀ i, Fintype (V' i)]
      [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
      {W : Type*} [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
      (M : MMap F V W) (φ : ∀ i : Fin d, V' i →ₗ[F] V i),
      zeroProb M ≤ zeroProb (M.compLinearMap φ)
  | 0, V', V, _, _, _, _, _, _, W, _, _, _, _, M, φ => by
    have heq : zeroProb M = zeroProb (M.compLinearMap φ) := by
      let e : (∀ i : Fin 0, V i) ≃ (∀ i : Fin 0, V' i) :=
        { toFun := fun _ i => Fin.elim0 i
          invFun := fun _ i => Fin.elim0 i
          left_inv := fun x => funext fun i => Fin.elim0 i
          right_inv := fun y => funext fun i => Fin.elim0 i }
      unfold zeroProb
      rw [Fintype.card_congr e]
      congr 3
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change M (fun i => φ i (e x i)) = 0
        have : (fun i : Fin 0 => φ i (e x i)) = x := funext fun i => Fin.elim0 i
        rw [this]; exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro y hy
        refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
        have : e.symm y = (fun i : Fin 0 => φ i (y i)) := funext fun i => Fin.elim0 i
        rw [this]; exact (Finset.mem_filter.mp hy).2
    exact le_of_eq heq
  | d + 1, V', V, _, _, _, _, _, _, W, _, _, _, _, M, φ => by
    classical
    -- Step 1: replace coordinate `0` via `zeroProb_le_comp_single_coord`
    have hstep0 := zeroProb_le_comp_single_coord M 0 (φ 0)
    -- Re-index `({j // j ≠ 0} → V j) ≃ (Fin d → V ∘ Fin.succ)`
    let eTail : (∀ j : {j : Fin (d + 1) // j ≠ 0}, V j.1) ≃ (∀ i : Fin d, V i.succ) :=
      { toFun := fun r i => r ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun t j => by
          rcases j with ⟨j, hj⟩
          cases j using Fin.cases with
          | zero => exact False.elim (hj rfl)
          | succ i => exact t i
        left_inv := fun r => by
          funext j
          rcases j with ⟨j, hj⟩
          cases j using Fin.cases with
          | zero => exact False.elim (hj rfl)
          | succ i => rfl
        right_inv := fun t => by funext i; rfl }
    -- Curried `d`-linear map on the tail coordinates for a fixed `v₀ : V' 0`
    let slice : V' 0 → MMap F (fun i : Fin d => V i.succ) W := fun v₀ =>
      { toFun := fun t => M (Fin.cons (φ 0 v₀) t)
        map_update_add' := fun t i u₁ u₂ => by
          have hcons : ∀ u : V i.succ,
              Fin.cons (φ 0 v₀) (Function.update t i u) =
                Function.update (Fin.cons (φ 0 v₀) t) i.succ u := fun u => by
            funext j; cases j using Fin.cases with
            | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
            | succ k =>
              by_cases hk : k = i
              · subst hk; simp
              · simp [Function.update_of_ne hk, Function.update_of_ne (Fin.succ_inj.ne.mpr hk)]
          simp only [hcons, M.map_update_add]
        map_update_smul' := fun t i c u => by
          have hcons : ∀ w : V i.succ,
              Fin.cons (φ 0 v₀) (Function.update t i w) =
                Function.update (Fin.cons (φ 0 v₀) t) i.succ w := fun w => by
            funext j; cases j using Fin.cases with
            | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
            | succ k =>
              by_cases hk : k = i
              · subst hk; simp
              · simp [Function.update_of_ne hk, Function.update_of_ne (Fin.succ_inj.ne.mpr hk)]
          simp only [hcons, M.map_update_smul] }
    -- Step 2: express intermediate zeroProb as average over `v₀ : V' 0` of `zeroProb (slice v₀)`
    have hmid : zeroProb (fun p : (∀ j : {j : Fin (d + 1) // j ≠ 0}, V j.1) × V' 0 =>
        M (fun j => if h : j = 0 then h ▸ φ 0 p.2 else p.1 ⟨j, h⟩)) =
        (∑ v₀ : V' 0, zeroProb (slice v₀)) / (Fintype.card (V' 0) : ℝ) := by
      let eProd : ((∀ j : {j : Fin (d + 1) // j ≠ 0}, V j.1) × V' 0) ≃
          (V' 0 × (∀ i : Fin d, V i.succ)) :=
        { toFun := fun p => (p.2, eTail p.1)
          invFun := fun q => (eTail.symm q.2, q.1)
          left_inv := fun p => Prod.ext (eTail.symm_apply_apply p.1) rfl
          right_inv := fun q => Prod.ext rfl (eTail.apply_symm_apply q.2) }
      have harg : ∀ p : (∀ j : {j : Fin (d + 1) // j ≠ 0}, V j.1) × V' 0,
          (fun j : Fin (d + 1) => if h : j = 0 then h ▸ φ 0 p.2 else p.1 ⟨j, h⟩) =
            Fin.cons (φ 0 p.2) (eTail p.1) := by
        intro p; funext j
        cases j using Fin.cases with
        | zero => simp
        | succ i => simp [eTail]
      have hnum : (Finset.univ.filter (fun p : (∀ j : {j : Fin (d + 1) // j ≠ 0}, V j.1) × V' 0 =>
          M (fun j => if h : j = 0 then h ▸ φ 0 p.2 else p.1 ⟨j, h⟩) = 0)).card =
          ∑ v₀ : V' 0, (Finset.univ.filter (fun t : ∀ i : Fin d, V i.succ => slice v₀ t = 0)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.2, eTail p.1⟩) ?_ ?_ ?_
        · intro p hp
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          change M (Fin.cons (φ 0 p.2) (eTail p.1)) = 0
          rw [← harg p]; exact (Finset.mem_filter.mp hp).2
        · intro p₁ _ p₂ _ h
          exact Prod.ext (eTail.injective (eq_of_heq (Sigma.mk.inj h).2)) (congrArg Sigma.fst h)
        · intro q hq
          refine ⟨(eTail.symm q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [harg, eTail.apply_symm_apply]
            exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          · simp
      unfold zeroProb
      rw [hnum, Fintype.card_congr eProd, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul,
        ← Finset.sum_div, div_div, mul_comm (Fintype.card (V' 0) : ℝ)]
    -- Step 3: express final zeroProb as average over `v₀ : V' 0` of `zeroProb ((slice v₀).compLinearMap _)`
    have hfin : zeroProb (M.compLinearMap φ) =
        (∑ v₀ : V' 0, zeroProb ((slice v₀).compLinearMap (fun i : Fin d => φ i.succ))) /
          (Fintype.card (V' 0) : ℝ) := by
      let eCons : (∀ j : Fin (d + 1), V' j) ≃ (V' 0 × (∀ i : Fin d, V' i.succ)) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun q => Fin.cons q.1 q.2
          left_inv := fun x => by
            funext j; cases j using Fin.cases with
            | zero => simp
            | succ i => simp
          right_inv := fun q => Prod.ext (by simp) (by funext i; simp) }
      have harg : ∀ x : ∀ j : Fin (d + 1), V' j,
          (fun j : Fin (d + 1) => φ j (x j)) =
            Fin.cons (φ 0 (x 0)) (fun i : Fin d => φ i.succ (x i.succ)) := by
        intro x; funext j; cases j using Fin.cases with
        | zero => simp
        | succ i => simp
      have hnum : (Finset.univ.filter (fun x : ∀ j : Fin (d + 1), V' j =>
          (M.compLinearMap φ) x = 0)).card =
          ∑ v₀ : V' 0, (Finset.univ.filter (fun t : ∀ i : Fin d, V' i.succ =>
            ((slice v₀).compLinearMap (fun i : Fin d => φ i.succ)) t = 0)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun x _ => ⟨x 0, fun i => x i.succ⟩) ?_ ?_ ?_
        · intro x hx
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          change M (Fin.cons (φ 0 (x 0)) (fun i : Fin d => φ i.succ (x i.succ))) = 0
          rw [← harg x]; exact (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ h
          funext j; cases j using Fin.cases with
          | zero => exact congrArg Sigma.fst h
          | succ i => exact congrFun (eq_of_heq (Sigma.mk.inj h).2) i
        · intro q hq
          refine ⟨Fin.cons q.1 q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change M (fun j => φ j (Fin.cons q.1 q.2 j)) = 0
            rw [harg]; simp only [Fin.cons_zero, Fin.cons_succ]
            exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          · refine Sigma.ext (by simp) (heq_of_eq (by funext i; simp))
      unfold zeroProb
      rw [hnum, Fintype.card_congr eCons, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul,
        ← Finset.sum_div, div_div, mul_comm (Fintype.card (V' 0) : ℝ)]
    -- Step 4: combine `hstep0`, `hmid`, `hfin`, and the IH on `d`!
    calc
      zeroProb M
        ≤ (∑ v₀ : V' 0, zeroProb (slice v₀)) / (Fintype.card (V' 0) : ℝ) := hmid ▸ hstep0
      _ ≤ (∑ v₀ : V' 0, zeroProb ((slice v₀).compLinearMap (fun i : Fin d => φ i.succ))) /
            (Fintype.card (V' 0) : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun v₀ _ =>
              zeroProb_le_compLinearMap (slice v₀) (fun i : Fin d => φ i.succ))
            (Nat.cast_nonneg _)
      _ = zeroProb (M.compLinearMap φ) := hfin.symm

/-- Linear input restriction weakly decreases analytic rank: `r(M ∘ φ) ≤ r(M)`. -/
theorem analyticRank_compLinearMap_le {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d)
    {V' V : Fin d → Type*}
    [∀ i, AddCommGroup (V' i)] [∀ i, Module F (V' i)] [∀ i, Fintype (V' i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {W : Type*} [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (M : MMap F V W) (φ : ∀ i : Fin d, V' i →ₗ[F] V i) :
    analyticRank F (M.compLinearMap φ) ≤ analyticRank F M :=
  analyticRank_le_of_zeroProb_le (zeroProb_multilinear_pos hd M) (zeroProb_le_compLinearMap M φ)

/-- **Output Projection Monotonicity (`96X §5`):**
Postcomposing with any linear map `π : W →ₗ[F] W'` weakly increases zero probability and
weakly decreases analytic rank. -/
theorem zeroProb_le_compOutput {F : Type*} [CommSemiring F] {d : ℕ}
    {V : Fin d → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {W W' : Type*} [AddCommMonoid W] [Module F W] [DecidableEq W]
    [AddCommMonoid W'] [Module F W'] [DecidableEq W']
    (M : MMap F V W) (π : W →ₗ[F] W') :
    zeroProb M ≤ zeroProb (π.compMultilinearMap M) := by
  unfold zeroProb
  have hsub : Finset.univ.filter (fun x : ∀ i : Fin d, V i => M x = 0) ⊆
      Finset.univ.filter (fun x : ∀ i : Fin d, V i => (π.compMultilinearMap M) x = 0) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    simp [(Finset.mem_filter.mp hx).2]
  have hcard := Finset.card_le_card hsub
  gcongr

theorem analyticRank_compOutput_le {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d)
    {V : Fin d → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {W W' : Type*} [AddCommMonoid W] [Module F W] [DecidableEq W]
    [AddCommMonoid W'] [Module F W'] [DecidableEq W']
    (M : MMap F V W) (π : W →ₗ[F] W') :
    analyticRank F (π.compMultilinearMap M) ≤ analyticRank F M :=
  analyticRank_le_of_zeroProb_le (zeroProb_multilinear_pos hd M) (zeroProb_le_compOutput M π)

/-- **Direct-Sum Multiplicativity of Zero Probability & Additivity of Analytic Rank (`96X §6`):**
For independent maps `f₁ : α₁ → β₁` and `f₂ : α₂ → β₂`, the direct sum
`(x₁, x₂) ↦ (f₁ x₁, f₂ x₂)` satisfies `Pr[f₁ ⊕ f₂ = 0] = Pr[f₁ = 0] * Pr[f₂ = 0]`. -/
theorem zeroProb_directSum {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Zero β₁] [Zero β₂] [DecidableEq β₁] [DecidableEq β₂]
    (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) :
    zeroProb (fun p : α₁ × α₂ => (f₁ p.1, f₂ p.2)) = zeroProb f₁ * zeroProb f₂ := by
  classical
  have hfilt : (Finset.univ.filter (fun p : α₁ × α₂ => (f₁ p.1, f₂ p.2) = (0 : β₁ × β₂))) =
      (Finset.univ.filter (fun x₁ : α₁ => f₁ x₁ = 0)) ×ˢ
        (Finset.univ.filter (fun x₂ : α₂ => f₂ x₂ = 0)) := by
    ext ⟨x₁, x₂⟩
    simp
  unfold zeroProb
  rw [hfilt, Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem analyticRank_directSum {F : Type*} [Field F] [Fintype F]
    {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Zero β₁] [Zero β₂]
    [DecidableEq β₁] [DecidableEq β₂] (f₁ : α₁ → β₁) (f₂ : α₂ → β₂)
    (h₁ : 0 < zeroProb f₁) (h₂ : 0 < zeroProb f₂) :
    analyticRank F (fun p : α₁ × α₂ => (f₁ p.1, f₂ p.2)) =
      analyticRank F f₁ + analyticRank F f₂ := by
  unfold analyticRank
  rw [zeroProb_directSum, Real.logb_mul (ne_of_gt h₁) (ne_of_gt h₂)]
  ring

/-- Indexed direct sum of `t` maps has zero probability equal to the product of zero
probabilities, and analytic rank equal to the sum of analytic ranks. -/
theorem zeroProb_piDirectSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, Fintype (α k)] [∀ k, Zero (β k)] [∀ k, DecidableEq (β k)]
    (f : ∀ k : ι, α k → β k) :
    zeroProb (fun x : ∀ k : ι, α k => fun k : ι => f k (x k)) = ∏ k : ι, zeroProb (f k) := by
  classical
  have hfilt : (Finset.univ.filter (fun x : ∀ k : ι, α k => (fun k => f k (x k)) = 0)).card =
      ∏ k : ι, (Finset.univ.filter (fun x : α k => f k x = 0)).card := by
    have hset : Finset.univ.filter (fun x : ∀ k : ι, α k => (fun k => f k (x k)) = 0) =
        Fintype.piFinset (fun k => Finset.univ.filter (fun x : α k => f k x = 0)) := by
      ext x
      simp [Fintype.mem_piFinset, funext_iff]
    rw [hset]
    exact Fintype.card_piFinset _
  unfold zeroProb
  rw [hfilt, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

theorem analyticRank_piDirectSum {F : Type*} [Field F] [Fintype F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, Fintype (α k)] [∀ k, Zero (β k)] [∀ k, DecidableEq (β k)]
    (f : ∀ k : ι, α k → β k) (hf : ∀ k, 0 < zeroProb (f k)) :
    analyticRank F (fun x : ∀ k : ι, α k => fun k : ι => f k (x k)) =
      ∑ k : ι, analyticRank F (f k) := by
  unfold analyticRank
  rw [zeroProb_piDirectSum]
  have hlog : ∀ s : Finset ι,
      Real.logb (Fintype.card F : ℝ) (∏ k ∈ s, zeroProb (f k)) =
        ∑ k ∈ s, Real.logb (Fintype.card F : ℝ) (zeroProb (f k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Real.logb_mul (ne_of_gt (hf a)) (Finset.prod_ne_zero_iff.mpr fun k _ => ne_of_gt (hf k)),
        ih]
  rw [hlog Finset.univ, Finset.sum_neg_distrib]

end Part1_AnalyticAndPartitionRank

/-! ============================================================================================
## Part II (`96X §5.1`): Suffix-Priced Triangular Lifting, Square-Zero Ideal Algebra, & Master Ratio
============================================================================================ -/

section Part2_TriangularLiftingAndSquareZero

/-! ### 2A. Product-Grid Geometry (`B_i = 2 W^{d - 1 - i}`, `D_i = ∑_{j > i} B_j`) -/

/-- Grid side length `B_i = 2 W^{d - 1 - i}` (0-indexed `0 ≤ i < d`). -/
def gridB (W d i : ℕ) : ℕ :=
  2 * W ^ (d - 1 - i)

/-- Suffix degree sum `D_i = ∑_{j = i + 1}^{d - 1} B_j`. -/
def gridD (W d i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ioo i d, gridB W d j

theorem gridB_pos {W d i : ℕ} (hW : 1 ≤ W) : 0 < gridB W d i := by
  unfold gridB
  exact Nat.mul_pos (by decide) (Nat.pow_pos hW)

theorem gridD_last (W d : ℕ) : gridD W d (d - 1) = 0 := by
  unfold gridD
  have hemp : Finset.Ioo (d - 1) d = ∅ := by
    ext j; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
  rw [hemp, Finset.sum_empty]

/-- Exact geometric sum identity `(W - 1) * ∑_{k = 0}^{m - 1} W^k = W^m - 1`. -/
theorem geom_sum_nat_mul_sub_one (W m : ℕ) (hW : 1 ≤ W) :
    (W - 1) * ∑ k ∈ Finset.range m, W ^ k = W ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ W ^ m := Nat.one_le_pow m W hW
    have h2 : (W - 1) * W ^ m = W ^ (m + 1) - W ^ m := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    rw [h2]
    have h3 : W ^ m ≤ W ^ (m + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_left _ hW
    omega

/-- Exact suffix-degree sum: `(W - 1) * D_i = B_i - 2` for every `i < d` and `W ≥ 1`. -/
theorem gridD_mul_sub_one {W d i : ℕ} (hW : 1 ≤ W) (hi : i < d) :
    (W - 1) * gridD W d i = gridB W d i - 2 := by
  unfold gridD gridB
  have hsum : ∑ j ∈ Finset.Ioo i d, 2 * W ^ (d - 1 - j) =
      2 * ∑ k ∈ Finset.range (d - 1 - i), W ^ k := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j _ => d - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ioo] at hj
      rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Ioo] at hj₁ hj₂; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨d - 1 - k, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hsum, ← mul_assoc, mul_comm (W - 1) 2, mul_assoc, geom_sum_nat_mul_sub_one W (d - 1 - i) hW,
    Nat.mul_sub, mul_one]

/-- Total grid size identity: `(W - 1) * ∑_{i < d} B_i = 2 * (W^d - 1)`. -/
theorem gridB_sum_mul_sub_one {W d : ℕ} (hW : 1 ≤ W) :
    (W - 1) * ∑ i : Fin d, gridB W d i.1 = 2 * (W ^ d - 1) := by
  unfold gridB
  have hsum : ∑ i : Fin d, 2 * W ^ (d - 1 - i.1) = 2 * ∑ k ∈ Finset.range d, W ^ k := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun i _ => d - 1 - i.1) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_range]; omega
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨d - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  rw [hsum, ← mul_assoc, mul_comm (W - 1) 2, mul_assoc, geom_sum_nat_mul_sub_one W d hW]

/-- **Strict Suffix Ratio Bound (`96X §5.1`):**
For every `W ≥ 2` and `i < d`, `D_i / B_i < 1 / (W - 1)`. -/
theorem gridD_div_gridB_lt {W d i : ℕ} (hW : 2 ≤ W) (hi : i < d) :
    (gridD W d i : ℝ) / (gridB W d i : ℝ) < 1 / ((W : ℝ) - 1) := by
  have hB_pos : (0 : ℝ) < (gridB W d i : ℝ) := Nat.cast_pos.mpr (gridB_pos (by omega))
  have hWm1_pos : (0 : ℝ) < (W : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    linarith
  rw [div_lt_div_iff₀ hB_pos hWm1_pos, one_mul]
  have hnat := gridD_mul_sub_one (W := W) (d := d) (i := i) (by omega) hi
  have hB2 : 2 ≤ gridB W d i := by
    unfold gridB
    have : 1 ≤ W ^ (d - 1 - i) := Nat.one_le_pow _ W (by omega)
    omega
  have hlt_nat : (W - 1) * gridD W d i < gridB W d i := by omega
  have hlt_real : (((W - 1) * gridD W d i : ℕ) : ℝ) < (gridB W d i : ℝ) := by
    exact_mod_cast hlt_nat
  have hcast : (((W - 1) * gridD W d i : ℕ) : ℝ) = ((W : ℝ) - 1) * (gridD W d i : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ W), Nat.cast_one]
  linarith

/-- Grid expansion factor bound `((B_i + D_i) / B_i)^d ≤ a_i`, where `a_{d-1} = 1` and
`a_i = (W / (W - 1))^d` for `i < d - 1`. -/
theorem gridRatio_pow_le {W d i : ℕ} (hW : 2 ≤ W) (hi : i < d) :
    (((gridB W d i + gridD W d i : ℕ) : ℝ) / (gridB W d i : ℝ)) ^ d ≤
      if i = d - 1 then 1 else ((W : ℝ) / ((W : ℝ) - 1)) ^ d := by
  have hB_pos : (0 : ℝ) < (gridB W d i : ℝ) := Nat.cast_pos.mpr (gridB_pos (by omega))
  split_ifs with hlast
  · subst hlast
    rw [gridD_last, add_zero, div_self (ne_of_gt hB_pos), one_pow]
  · have hWm1_pos : (0 : ℝ) < (W : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
      linarith
    have hlt := gridD_div_gridB_lt hW hi
    have hbase : (((gridB W d i + gridD W d i : ℕ) : ℝ) / (gridB W d i : ℝ)) ≤
        (W : ℝ) / ((W : ℝ) - 1) := by
      rw [Nat.cast_add, add_div, div_self (ne_of_gt hB_pos)]
      have heq : (W : ℝ) / ((W : ℝ) - 1) = 1 + 1 / ((W : ℝ) - 1) := by
        field_simp [ne_of_gt hWm1_pos]; ring
      linarith
    exact pow_le_pow_left₀ (by positivity) hbase d

/-! ### 2B. Commuting `2^d`-Dimensional Square-Zero Algebra `SqZeroAlg F d` (`I^{d+1} = 0`) -/

/-- The `2^d`-dimensional commutative algebra `R[e_0, ..., e_{d-1}] / (e_0^2, ..., e_{d-1}^2)`
represented by coefficients indexed by subsets `S : Finset (Fin d)`. -/
@[ext]
structure SqZeroAlg (R : Type*) (d : ℕ) where
  coeff : Finset (Fin d) → R

namespace SqZeroAlg

section CommRingInstance

variable {R : Type*} [CommRing R] {d : ℕ}

instance : Zero (SqZeroAlg R d) := ⟨⟨fun _ => 0⟩⟩
instance : One (SqZeroAlg R d) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
instance : Add (SqZeroAlg R d) := ⟨fun a b => ⟨fun S => a.coeff S + b.coeff S⟩⟩
instance : Neg (SqZeroAlg R d) := ⟨fun a => ⟨fun S => -a.coeff S⟩⟩
instance : Sub (SqZeroAlg R d) := ⟨fun a b => ⟨fun S => a.coeff S - b.coeff S⟩⟩
instance : SMul R (SqZeroAlg R d) := ⟨fun c a => ⟨fun S => c * a.coeff S⟩⟩

/-- Subset-convolution multiplication corresponding to `e_A * e_B = [A ∩ B = ∅] e_{A ∪ B}`. -/
instance : Mul (SqZeroAlg R d) :=
  ⟨fun a b => ⟨fun S => ∑ T ∈ S.powerset, a.coeff T * b.coeff (S \ T)⟩⟩

@[simp] theorem zero_coeff (S : Finset (Fin d)) : (0 : SqZeroAlg R d).coeff S = 0 := rfl
@[simp] theorem one_coeff (S : Finset (Fin d)) :
    (1 : SqZeroAlg R d).coeff S = if S = ∅ then 1 else 0 := rfl
@[simp] theorem add_coeff (a b : SqZeroAlg R d) (S : Finset (Fin d)) :
    (a + b).coeff S = a.coeff S + b.coeff S := rfl
@[simp] theorem neg_coeff (a : SqZeroAlg R d) (S : Finset (Fin d)) :
    (-a).coeff S = -a.coeff S := rfl
@[simp] theorem sub_coeff (a b : SqZeroAlg R d) (S : Finset (Fin d)) :
    (a - b).coeff S = a.coeff S - b.coeff S := rfl
@[simp] theorem smul_coeff (c : R) (a : SqZeroAlg R d) (S : Finset (Fin d)) :
    (c • a).coeff S = c * a.coeff S := rfl
@[simp] theorem mul_coeff (a b : SqZeroAlg R d) (S : Finset (Fin d)) :
    (a * b).coeff S = ∑ T ∈ S.powerset, a.coeff T * b.coeff (S \ T) := rfl

instance : AddCommGroup (SqZeroAlg R d) where
  add_assoc a b c := by ext S; exact add_assoc _ _ _
  zero_add a := by ext S; exact zero_add _
  add_zero a := by ext S; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext S; exact neg_add_cancel _
  add_comm a b := by ext S; exact add_comm _ _
  sub_eq_add_neg a b := by ext S; exact sub_eq_add_neg _ _

theorem mul_comm_aux (a b : SqZeroAlg R d) : a * b = b * a := by
  ext S
  simp only [mul_coeff]
  refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := Finset.mem_powerset.mp hT₁
    have h2 := Finset.mem_powerset.mp hT₂
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
  · intro U hU
    have hUsub := Finset.mem_powerset.mp hU
    exact ⟨S \ U, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hUsub⟩
  · intro T hT
    have hTsub := Finset.mem_powerset.mp hT
    rw [Finset.sdiff_sdiff_eq_self hTsub, mul_comm]

theorem mul_assoc_aux (a b c : SqZeroAlg R d) : a * b * c = a * (b * c) := by
  ext S
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have h1 := Finset.mem_powerset.mp hp1
    have h2 := Finset.mem_powerset.mp hp2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (h2.trans h1),
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff h1 (le_refl _))⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨h11, h12⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨h21, h22⟩
    have h12' := Finset.mem_powerset.mp h12
    have h22' := Finset.mem_powerset.mp h22
    have hfst : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hsnd : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := eq_of_heq (Sigma.mk.inj heq).2
    have hp1_eq : p₁.1 = p₂.1 := by
      rw [← Finset.sdiff_union_of_subset h12', ← Finset.sdiff_union_of_subset h22', hsnd, hfst]
    exact Sigma.ext hp1_eq (heq_of_eq hfst)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    have h1 := Finset.mem_powerset.mp hq1
    have h2 := Finset.mem_powerset.mp hq2
    refine ⟨⟨q.1 ∪ q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset h1 (h2.trans Finset.sdiff_subset)),
      Finset.mem_powerset.mpr Finset.subset_union_left⟩, ?_⟩
    have hdisj : Disjoint q.1 q.2 := Disjoint.mono_right h2 disjoint_sdiff_self_right
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact Finset.union_sdiff_cancel_left hdisj
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have h1 := Finset.mem_powerset.mp hp1
    have h2 := Finset.mem_powerset.mp hp2
    have hsdiff : (S \ p.2) \ (p.1 \ p.2) = S \ p.1 := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxS, hxp2⟩, hnot⟩
        exact ⟨hxS, fun hxp1 => hnot ⟨hxp1, hxp2⟩⟩
      · rintro ⟨hxS, hxp1⟩
        exact ⟨⟨hxS, fun hxp2 => hxp1 (h2 hxp2)⟩, fun ⟨h, _⟩ => hxp1 h⟩
    rw [hsdiff, mul_assoc]

theorem one_mul_aux (a : SqZeroAlg R d) : (1 : SqZeroAlg R d) * a = a := by
  ext S
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT; simp [hT]
  · intro h; exact False.elim (h (Finset.mem_powerset.mpr (Finset.empty_subset S)))

instance : CommRing (SqZeroAlg R d) where
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one a := by rw [mul_comm_aux, one_mul_aux]
  left_distrib a b c := by
    ext S; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext S; simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext S; simp
  mul_zero a := by ext S; simp
  mul_comm := mul_comm_aux

instance : Module R (SqZeroAlg R d) where
  one_smul a := by ext S; exact one_mul _
  mul_smul c₁ c₂ a := by ext S; exact mul_assoc _ _ _
  smul_zero c := by ext S; exact mul_zero _
  smul_add c a b := by ext S; exact mul_add _ _ _
  add_smul c₁ c₂ a := by ext S; exact add_mul _ _ _
  zero_smul a := by ext S; exact zero_mul _

instance : Algebra R (SqZeroAlg R d) :=
  Algebra.ofModule
    (fun c a b => by
      ext S
      simp only [smul_coeff, mul_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring)
    (fun c a b => by
      ext S
      simp only [smul_coeff, mul_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring)

@[simp] theorem algebraMap_coeff (c : R) (S : Finset (Fin d)) :
    (algebraMap R (SqZeroAlg R d) c).coeff S = if S = ∅ then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp [smul_coeff, one_coeff]

/-- Standard basis element `e_S` indexed by a subset `S : Finset (Fin d)`. -/
def basisElem (S : Finset (Fin d)) : SqZeroAlg R d :=
  ⟨fun T => if T = S then 1 else 0⟩

/-- Generator `e_i = e_{ {i} }`. -/
def gen (i : Fin d) : SqZeroAlg R d := basisElem {i}

/-- Every generator is square-zero: `e_i * e_i = 0`. -/
@[simp] theorem gen_mul_self (i : Fin d) : gen (R := R) i * gen i = 0 := by
  ext S
  simp only [mul_coeff, gen, basisElem, zero_coeff]
  refine Finset.sum_eq_zero fun T hT => ?_
  by_cases h1 : T = {i}
  · subst h1
    have hne : S \ {i} ≠ {i} := fun h => by
      have hi : i ∈ S \ {i} := by rw [h]; exact Finset.mem_singleton_self i
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton_self i)
    simp [hne]
  · simp [h1]

/-- Linear equivalence `SqZeroAlg R d ≃ₗ[R] (Finset (Fin d) → R)`. -/
def toFunEquiv : SqZeroAlg R d ≃ₗ[R] (Finset (Fin d) → R) where
  toFun := coeff
  invFun := mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Dimension over a field: `dim_F (SqZeroAlg F d) = 2^d`. -/
theorem finrank_eq {F : Type*} [Field F] (d : ℕ) :
    Module.finrank F (SqZeroAlg F d) = 2 ^ d := by
  rw [(toFunEquiv (R := F) (d := d)).finrank_eq, Module.finrank_pi F, Fintype.card_finset,
    Fintype.card_fin]

/-- Exact binomial power formula `(a + e_i)^n = a^n + n a^{n - 1} e_i` in EVERY characteristic! -/
theorem algebraMap_add_gen_pow (a : R) (i : Fin d) :
    ∀ n : ℕ, (algebraMap R (SqZeroAlg R d) a + gen i) ^ n =
      algebraMap R (SqZeroAlg R d) (a ^ n) + ((n : R) * a ^ (n - 1)) • gen i
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, algebraMap_add_gen_pow a i n]
    have hmul : (algebraMap R (SqZeroAlg R d) (a ^ n) + ((n : R) * a ^ (n - 1)) • gen i) *
        (algebraMap R (SqZeroAlg R d) a + gen i) =
        algebraMap R (SqZeroAlg R d) (a ^ (n + 1)) +
          (((n + 1 : ℕ) : R) * a ^ n) • gen i := by
      have h1 : algebraMap R (SqZeroAlg R d) (a ^ n) * algebraMap R (SqZeroAlg R d) a =
          algebraMap R (SqZeroAlg R d) (a ^ (n + 1)) := by
        rw [← map_mul, pow_succ]
      have h2 : algebraMap R (SqZeroAlg R d) (a ^ n) * gen i = (a ^ n) • gen i :=
        (Algebra.smul_def (a ^ n) (gen i)).symm
      have h3 : (((n : R) * a ^ (n - 1)) • gen i) * algebraMap R (SqZeroAlg R d) a =
          ((n : R) * a ^ (n - 1) * a) • gen i := by
        have hmul_a : algebraMap R (SqZeroAlg R d) a * gen i = a • gen i :=
          (Algebra.smul_def a (gen i)).symm
        rw [smul_mul_assoc, mul_comm (gen i), hmul_a, smul_smul]
      have h4 : (((n : R) * a ^ (n - 1)) • (gen i : SqZeroAlg R d)) * gen i = 0 := by
        rw [smul_mul_assoc, gen_mul_self (R := R), smul_zero]
      have h5 : (a ^ n) • (gen i : SqZeroAlg R d) + ((n : R) * a ^ (n - 1) * a) • gen i =
          (((n + 1 : ℕ) : R) * a ^ n) • gen i := by
        rw [← add_smul]
        congr 1
        cases n with
        | zero => simp
        | succ m =>
          push_cast
          ring
      calc
        (algebraMap R (SqZeroAlg R d) (a ^ n) + ((n : R) * a ^ (n - 1)) • gen i) *
            (algebraMap R (SqZeroAlg R d) a + gen i)
          = algebraMap R (SqZeroAlg R d) (a ^ n) * algebraMap R (SqZeroAlg R d) a +
            algebraMap R (SqZeroAlg R d) (a ^ n) * gen i +
            (((n : R) * a ^ (n - 1)) • gen i) * algebraMap R (SqZeroAlg R d) a +
            (((n : R) * a ^ (n - 1)) • gen i) * gen i := by ring
        _ = algebraMap R (SqZeroAlg R d) (a ^ (n + 1)) +
            ((a ^ n) • gen i + ((n : R) * a ^ (n - 1) * a) • gen i) := by
              rw [h1, h2, h3, h4, add_zero, add_assoc]
        _ = algebraMap R (SqZeroAlg R d) (a ^ (n + 1)) +
            (((n + 1 : ℕ) : R) * a ^ n) • gen i := by rw [h5]
    exact hmul

/-- Positive ideal `I = {x ∈ SqZeroAlg R d | x.coeff ∅ = 0}`. -/
def posIdeal (R : Type*) [CommRing R] (d : ℕ) : Ideal (SqZeroAlg R d) where
  carrier := {x | x.coeff ∅ = 0}
  add_mem' ha hb := by change _ + _ = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' r x hx := by
    change (r * x).coeff ∅ = 0
    have hx' : x.coeff ∅ = 0 := hx
    simp [mul_coeff, hx']

theorem mem_posIdeal {x : SqZeroAlg R d} : x ∈ posIdeal R d ↔ x.coeff ∅ = 0 := Iff.rfl

/-- Subset-cardinality filtration is superadditive under multiplication. -/
theorem mul_coeff_eq_zero_of_card_lt {a b : SqZeroAlg R d} {k₁ k₂ : ℕ}
    (ha : ∀ S, S.card < k₁ → a.coeff S = 0)
    (hb : ∀ S, S.card < k₂ → b.coeff S = 0) :
    ∀ S, S.card < k₁ + k₂ → (a * b).coeff S = 0 := by
  intro S hS
  simp only [mul_coeff]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTsub := Finset.mem_powerset.mp hT
  have hcard : T.card + (S \ T).card = S.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hTsub]
  by_cases h1 : T.card < k₁
  · rw [ha T h1, zero_mul]
  · have h2 : (S \ T).card < k₂ := by omega
    rw [hb (S \ T) h2, mul_zero]

/-- Any product of `m` elements of `posIdeal R d` vanishes on all subsets of cardinality `< m`. -/
theorem prod_posIdeal_coeff_eq_zero {m : ℕ} (x : Fin m → posIdeal R d) :
    ∀ S : Finset (Fin d), S.card < m → (∏ k : Fin m, (x k).1).coeff S = 0 := by
  induction m with
  | zero => intro S hS; exact False.elim (Nat.not_lt_zero _ hS)
  | succ m ih =>
    intro S hS
    rw [Fin.prod_univ_castSucc]
    refine mul_coeff_eq_zero_of_card_lt (ih (fun k => x k.castSucc)) ?_ S hS
    intro T hT
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT0
    exact (x (Fin.last m)).2

/-- **Nilpotency `I^{d + 1} = 0` (`96X §5.1`):**
Any product of `d + 1` elements of the positive ideal `posIdeal R d` is identically zero. -/
theorem prod_posIdeal_succ_eq_zero (x : Fin (d + 1) → posIdeal R d) :
    ∏ k : Fin (d + 1), (x k).1 = 0 := by
  ext S
  have hcard : S.card < d + 1 :=
    Nat.lt_succ_of_le ((Finset.card_le_univ S).trans (by simp))
  exact prod_posIdeal_coeff_eq_zero x S hcard

/-- Exact product formula for `∏_{j : Fin d} (a_j + b_j e_j)` in `SqZeroAlg R d`. -/
theorem prod_add_smul_gen_coeff (a b : Fin d → R) (S : Finset (Fin d)) :
    (∏ j : Fin d, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff S =
      ∏ j : Fin d, if j ∈ S then b j else a j := by
  have hgen : ∀ (s : Finset (Fin d)) (S : Finset (Fin d)),
      (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff S =
        if S ⊆ s then ∏ j ∈ s, (if j ∈ S then b j else a j) else 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro S
      simp only [Finset.prod_empty, one_coeff, Finset.subset_empty]
    | @insert i s hi ih =>
      intro S
      rw [Finset.prod_insert hi, mul_coeff]
      -- Only `T = ∅` and `T = {i}` contribute to `(a_i + b_i e_i).coeff T`
      have hterm : ∀ T ∈ S.powerset,
          (algebraMap R (SqZeroAlg R d) (a i) + (b i) • gen i).coeff T =
            (if T = ∅ then a i else 0) + (if T = {i} then b i else 0) := by
        intro T _
        simp [add_coeff, algebraMap_coeff, smul_coeff, gen, basisElem]
      have hsum : ∑ T ∈ S.powerset,
          (algebraMap R (SqZeroAlg R d) (a i) + (b i) • gen i).coeff T *
            (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff (S \ T) =
          a i * (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff S +
          (if i ∈ S then
            b i * (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff (S.erase i)
          else 0) := by
        calc
          ∑ T ∈ S.powerset,
              (algebraMap R (SqZeroAlg R d) (a i) + (b i) • gen i).coeff T *
                (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff (S \ T)
            = ∑ T ∈ S.powerset,
                ((if T = ∅ then a i else 0) *
                  (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff (S \ T) +
                 (if T = {i} then b i else 0) *
                  (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff (S \ T)) := by
                refine Finset.sum_congr rfl fun T hT => by rw [hterm T hT, add_mul]
          _ = (∑ T ∈ S.powerset, (if T = ∅ then a i else 0) *
                  (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff (S \ T)) +
              (∑ T ∈ S.powerset, (if T = {i} then b i else 0) *
                  (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff (S \ T)) :=
                Finset.sum_add_distrib
          _ = a i * (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff S +
              (if i ∈ S then
                b i * (∏ j ∈ s, (algebraMap R (SqZeroAlg R d) (a j) + (b j) • gen j)).coeff (S.erase i)
              else 0) := by
                congr 1
                · rw [Finset.sum_eq_single ∅]
                  · simp
                  · intro T _ hT; simp [hT]
                  · intro h; exact False.elim (h (Finset.mem_powerset.mpr (Finset.empty_subset S)))
                · by_cases hiS : i ∈ S
                  · simp only [hiS, ↓reduceIte]
                    rw [Finset.sum_eq_single {i}]
                    · simp [Finset.sdiff_singleton_eq_erase]
                    · intro T _ hT; simp [hT]
                    · intro h
                      exact False.elim (h (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hiS)))
                  · simp only [hiS, ↓reduceIte]
                    refine Finset.sum_eq_zero fun T hT => ?_
                    have hne : T ≠ {i} := fun h =>
                      hiS (Finset.mem_powerset.mp hT (h ▸ Finset.mem_singleton_self i))
                    simp [hne]
      rw [hsum, ih S, ih (S.erase i)]
      by_cases hiS : i ∈ S
      · have hnot : ¬ S ⊆ s := fun h => hi (h hiS)
        have hiff : S.erase i ⊆ s ↔ S ⊆ insert i s := by
          constructor
          · intro h x hx
            by_cases hxi : x = i
            · subst hxi; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hxi, hx⟩))
          · intro h x hx
            rcases Finset.mem_erase.mp hx with ⟨hxi, hxS⟩
            rcases Finset.mem_insert.mp (h hxS) with rfl | hxs
            · exact False.elim (hxi rfl)
            · exact hxs
        simp only [hnot, hiS, hiff, ↓reduceIte, mul_zero, zero_add]
        split_ifs with hsub
        · rw [Finset.prod_insert hi]
          simp only [hiS, ↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [Finset.mem_erase, hji]
        · ring
      · have hiff : S ⊆ s ↔ S ⊆ insert i s := by
          constructor
          · intro h; exact h.trans (Finset.subset_insert i s)
          · intro h x hx
            rcases Finset.mem_insert.mp (h hx) with rfl | hxs
            · exact False.elim (hiS hx)
            · exact hxs
        simp only [hiS, hiff, ↓reduceIte, add_zero]
        split_ifs with hsub
        · rw [Finset.prod_insert hi]
          simp only [hiS, ↓reduceIte]
        · ring
  have h := hgen Finset.univ S
  simpa using h

end CommRingInstance

end SqZeroAlg

/-! ### 2C. Multivariate Polynomial Boxes, Grid Injection, Jet-Grid Injection, & Kernel Dimension -/

/-- Space of `d`-variate polynomials over `F` of individual degrees `< S`. -/
abbrev PolyBox (F : Type*) (d S : ℕ) := (Fin d → Fin S) → F

/-- Evaluation of a polynomial box `c : PolyBox F d S` at `x : Fin d → F`. -/
def evalPolyBox {F : Type*} [CommSemiring F] {d S : ℕ}
    (c : PolyBox F d S) (x : Fin d → F) : F :=
  ∑ α : Fin d → Fin S, c α * ∏ j : Fin d, x j ^ (α j).1

/-- Linear evaluation map `evalPolyBoxLin x : PolyBox F d S →ₗ[F] F`. -/
def evalPolyBoxLin {F : Type*} [CommSemiring F] {d S : ℕ} (x : Fin d → F) :
    PolyBox F d S →ₗ[F] F where
  toFun c := evalPolyBox c x
  map_add' c₁ c₂ := by
    simp only [evalPolyBox, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [evalPolyBox, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring

/-- Univariate root counting: a polynomial `p` of `natDegree < S` vanishing on a `Finset` `G`
of cardinality `S` is identically zero. -/
theorem polynomial_eq_zero_of_eval_on_finset {F : Type*} [Field F] {S : ℕ}
    (p : Polynomial F) (hdeg : ∀ k, S ≤ k → p.coeff k = 0)
    (G : Finset F) (hG : G.card = S) (hzero : ∀ a ∈ G, p.eval a = 0) : p = 0 := by
  by_contra hp
  have hdeg_lt : p.natDegree < S := by
    by_contra hge
    push Not at hge
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    exact hlc (hdeg p.natDegree hge)
  have hsub : G.val ⊆ p.roots := by
    intro a ha
    exact (Polynomial.mem_roots hp).mpr (hzero a ha)
  have hle : G.card ≤ p.roots.card := by
    have hnodup : G.val.Nodup := G.nodup
    exact Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
  have hroots := Polynomial.card_roots' p
  omega

/-- **Multivariate Grid Injection Theorem (`96X §5.1`):**
A `d`-variate polynomial of individual degrees `< S` vanishing on any product grid `∏ G_j`
with `|G_j| = S` is identically zero. -/
theorem evalPolyBox_injective_on_grid {F : Type*} [Field F] :
    ∀ {d S : ℕ} (c : PolyBox F d S) (G : Fin d → Finset F),
      (∀ j, (G j).card = S) →
      (∀ x : Fin d → F, (∀ j, x j ∈ G j) → evalPolyBox c x = 0) → c = 0
  | 0, S, c, _, _, hzero => by
    funext α
    have hα : α = fun j => Fin.elim0 j := funext fun j => Fin.elim0 j
    have hz := hzero (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    unfold evalPolyBox at hz
    have huniv : (Finset.univ : Finset (Fin 0 → Fin S)) = {fun j => Fin.elim0 j} := by
      ext β; simp [funext_iff]
    rw [huniv, Finset.sum_singleton] at hz
    simpa [hα] using hz
  | d + 1, S, c, G, hG, hzero => by
    -- Slice by the degree `k : Fin S` of variable `0`
    let sliceC : Fin S → PolyBox F d S := fun k β => c (Fin.cons k β)
    have hslice_eval : ∀ (k : Fin S) (x' : Fin d → F), (∀ j, x' j ∈ G j.succ) →
        evalPolyBox (sliceC k) x' = 0 := by
      intro k x' hx'
      -- Form univariate polynomial in `x₀` whose `r`-th coeff is `evalPolyBox (sliceC r) x'`
      let p : Polynomial F := ∑ r : Fin S, Polynomial.C (evalPolyBox (sliceC r) x') * Polynomial.X ^ r.1
      have hp_coeff : ∀ n, p.coeff n =
          if h : n < S then evalPolyBox (sliceC ⟨n, h⟩) x' else 0 := by
        intro n
        have hsumc : p.coeff n =
            ∑ r : Fin S, (Polynomial.C (evalPolyBox (sliceC r) x') * Polynomial.X ^ r.1).coeff n :=
          map_sum (Polynomial.lcoeff F n) _ _
        rw [hsumc]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hn
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp
          · intro r _ hr
            have hne : n ≠ r.1 := fun h => hr (Fin.ext h.symm)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · refine Finset.sum_eq_zero fun r _ => ?_
          have hne : n ≠ r.1 := by omega
          simp [hne]
      have hp_zero : ∀ a ∈ G 0, p.eval a = 0 := by
        intro a ha
        have heval : p.eval a = evalPolyBox c (Fin.cons a x') := by
          have hsume : p.eval a =
              ∑ r : Fin S, (Polynomial.C (evalPolyBox (sliceC r) x') * Polynomial.X ^ r.1).eval a :=
            map_sum (Polynomial.evalRingHom a) _ _
          rw [hsume]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            evalPolyBox, sliceC, Finset.sum_mul]
          let e : (Fin (d + 1) → Fin S) ≃ Fin S × (Fin d → Fin S) :=
            { toFun := fun α => (α 0, fun j => α j.succ)
              invFun := fun q => Fin.cons q.1 q.2
              left_inv := fun α => by
                funext j; cases j using Fin.cases with
                | zero => simp
                | succ i => simp
              right_inv := fun q => Prod.ext (by simp) (by funext i; simp) }
          rw [← Fintype.sum_prod_type']
          symm
          refine Fintype.sum_equiv e _ _ fun α => ?_
          have hcons : Fin.cons (e α).1 (e α).2 = α := e.left_inv α
          rw [hcons, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, e, Equiv.coe_fn_mk]
          ring
        rw [heval]
        refine hzero (Fin.cons a x') fun j => ?_
        cases j using Fin.cases with
        | zero => simpa using ha
        | succ i => simpa using hx' i
      have hp_eq0 : p = 0 :=
        polynomial_eq_zero_of_eval_on_finset p (fun n hn => by rw [hp_coeff]; simp [not_lt.mpr hn])
          (G 0) (hG 0) hp_zero
      have hck := congrArg (fun q : Polynomial F => q.coeff k.1) hp_eq0
      rw [hp_coeff, Polynomial.coeff_zero] at hck
      simpa [k.2] using hck
    funext α
    have hslice0 : sliceC (α 0) = 0 :=
      evalPolyBox_injective_on_grid (sliceC (α 0)) (fun j => G j.succ) (fun j => hG j.succ)
        (fun x' hx' => hslice_eval (α 0) x' hx')
    have hval := congrFun hslice0 (fun j => α j.succ)
    have hcons : Fin.cons (α 0) (fun j => α j.succ) = α := by
      funext j; cases j using Fin.cases with
      | zero => simp
      | succ i => simp
    simpa [sliceC, hcons] using hval

/-- Jet evaluation of `c : PolyBox F d S` at `x + e` in `SqZeroAlg F d`. -/
def evalPolyJet {F : Type*} [CommRing F] {d S : ℕ}
    (c : PolyBox F d S) (x : Fin d → F) : SqZeroAlg F d :=
  ∑ α : Fin d → Fin S, c α • ∏ j : Fin d, (algebraMap F (SqZeroAlg F d) (x j) + SqZeroAlg.gen j) ^ (α j).1

/-- Linear jet-evaluation map `evalPolyJetLin x : PolyBox F d S →ₗ[F] SqZeroAlg F d`. -/
def evalPolyJetLin {F : Type*} [CommRing F] {d S : ℕ} (x : Fin d → F) :
    PolyBox F d S →ₗ[F] SqZeroAlg F d where
  toFun c := evalPolyJet c x
  map_add' c₁ c₂ := by
    simp only [evalPolyJet, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [evalPolyJet, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Explicit coordinate-derivative formula for `evalPolyJet c x`. -/
theorem evalPolyJet_coeff {F : Type*} [CommRing F] {d S : ℕ}
    (c : PolyBox F d S) (x : Fin d → F) (T : Finset (Fin d)) :
    (evalPolyJet c x).coeff T =
      ∑ α : Fin d → Fin S, c α *
        ∏ j : Fin d, if j ∈ T then ((α j).1 : F) * x j ^ ((α j).1 - 1) else x j ^ (α j).1 := by
  unfold evalPolyJet
  have hsum_coeff : ∀ (s : Finset (Fin d → Fin S)) (g : (Fin d → Fin S) → SqZeroAlg F d),
      (∑ α ∈ s, g α).coeff T = ∑ α ∈ s, (g α).coeff T := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_coeff]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [SqZeroAlg.smul_coeff]
  congr 1
  have hpow : (∏ j : Fin d, (algebraMap F (SqZeroAlg F d) (x j) + SqZeroAlg.gen j) ^ (α j).1) =
      ∏ j : Fin d, (algebraMap F (SqZeroAlg F d) (x j ^ (α j).1) +
        (((α j).1 : F) * x j ^ ((α j).1 - 1)) • SqZeroAlg.gen j) :=
    Finset.prod_congr rfl fun j _ => SqZeroAlg.algebraMap_add_gen_pow (x j) j (α j).1
  rw [hpow, SqZeroAlg.prod_add_smul_gen_coeff]

/-- Univariate double-root divisibility in EVERY characteristic:
if `p.eval a = 0` and `p.derivative.eval a = 0`, then `(X - C a)^2 ∣ p`. -/
theorem sq_X_sub_C_dvd_of_eval_and_deriv {F : Type*} [Field F] (p : Polynomial F) (a : F)
    (h0 : p.eval a = 0) (h1 : p.derivative.eval a = 0) :
    (Polynomial.X - Polynomial.C a) ^ 2 ∣ p := by
  have hdvd1 : Polynomial.X - Polynomial.C a ∣ p := Polynomial.dvd_iff_isRoot.mpr h0
  rcases hdvd1 with ⟨q, rfl⟩
  have hderiv : (Polynomial.X - Polynomial.C a) * q.derivative + q =
      ((Polynomial.X - Polynomial.C a) * q).derivative := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_sub, add_comm]
  have hqa : q.eval a = 0 := by
    have := congrArg (Polynomial.eval a) hderiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, zero_add] at this
    exact this.trans h1
  rcases Polynomial.dvd_iff_isRoot.mpr hqa with ⟨r, rfl⟩
  exact ⟨r, by ring⟩

/-- Univariate double-root vanishing bound in EVERY characteristic: a polynomial `p` of degree
`< 2 * M` whose value and derivative both vanish on `M` distinct points is identically zero. -/
theorem polynomial_eq_zero_of_double_roots {F : Type*} [Field F] {M : ℕ}
    (p : Polynomial F) (hdeg : ∀ k, 2 * M ≤ k → p.coeff k = 0)
    (G : Finset F) (hG : G.card = M)
    (h0 : ∀ a ∈ G, p.eval a = 0) (h1 : ∀ a ∈ G, p.derivative.eval a = 0) : p = 0 := by
  by_contra hp
  have hdeg_lt : p.natDegree < 2 * M := by
    by_contra hge
    push Not at hge
    exact Polynomial.leadingCoeff_ne_zero.mpr hp (hdeg p.natDegree hge)
  -- Product `∏_{a ∈ G} (X - C a)^2` divides `p` by pairwise coprimality
  have hdvd_prod : (∏ a ∈ G, (Polynomial.X - Polynomial.C a) ^ 2) ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ (fun a ha => sq_X_sub_C_dvd_of_eval_and_deriv p a (h0 a ha) (h1 a ha))
    intro a _ b _ hab
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
      refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
      have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have : Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
          -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b) =
          Polynomial.C ((b - a)⁻¹ * (b - a)) := by
        simp only [map_mul, map_sub]
        ring
      rw [this, inv_mul_cancel₀ hne, map_one]
    exact (hcop.pow_left (m := 2)).pow_right (n := 2)
  have hprod_deg : (∏ a ∈ G, (Polynomial.X - Polynomial.C a) ^ 2).natDegree = 2 * G.card := by
    have hmonic : ∀ a ∈ G, ((Polynomial.X - Polynomial.C a) ^ 2).Monic := fun a _ =>
      (Polynomial.monic_X_sub_C a).pow 2
    rw [Polynomial.natDegree_prod_of_monic _ _ hmonic]
    have h2 : ∀ a ∈ G, ((Polynomial.X - Polynomial.C a) ^ 2).natDegree = 2 := fun a _ => by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle := Polynomial.natDegree_le_of_dvd hdvd_prod hp
  rw [hprod_deg, hG] at hle
  omega

/-- **Double-Root Jet-Grid Injection Theorem (`96X §5.1`):**
A `d`-variate polynomial of individual degrees `< 2 M` whose square-zero jet `p(x + e)` vanishes
on a grid `∏ G_j` of side `M` is identically zero (in EVERY characteristic!). -/
theorem evalPolyJet_injective_on_halfGrid {F : Type*} [Field F] :
    ∀ {d M : ℕ} (c : PolyBox F d (2 * M)) (G : Fin d → Finset F),
      (∀ j, (G j).card = M) →
      (∀ x : Fin d → F, (∀ j, x j ∈ G j) → evalPolyJet c x = 0) → c = 0
  | 0, M, c, _, _, hzero => by
    funext α
    have hα : α = fun j => Fin.elim0 j := funext fun j => Fin.elim0 j
    have hz := congrArg (fun z : SqZeroAlg F 0 => z.coeff ∅)
      (hzero (fun j => Fin.elim0 j) (fun j => Fin.elim0 j))
    rw [evalPolyJet_coeff, SqZeroAlg.zero_coeff] at hz
    have huniv : (Finset.univ : Finset (Fin 0 → Fin (2 * M))) = {fun j => Fin.elim0 j} := by
      ext β; simp [funext_iff]
    rw [huniv, Finset.sum_singleton] at hz
    simpa [hα] using hz
  | d + 1, M, c, G, hG, hzero => by
    let sliceC : Fin (2 * M) → PolyBox F d (2 * M) := fun k β => c (Fin.cons k β)
    have hslice_jet : ∀ (k : Fin (2 * M)) (x' : Fin d → F), (∀ j, x' j ∈ G j.succ) →
        evalPolyJet (sliceC k) x' = 0 := by
      intro k x' hx'
      ext T'
      rw [SqZeroAlg.zero_coeff]
      -- Build univariate polynomial in `x₀` whose `r`-th coefficient is `(evalPolyJet (sliceC r) x').coeff T'`
      let p : Polynomial F :=
        ∑ r : Fin (2 * M), Polynomial.C ((evalPolyJet (sliceC r) x').coeff T') * Polynomial.X ^ r.1
      have hp_coeff : ∀ n, p.coeff n =
          if h : n < 2 * M then (evalPolyJet (sliceC ⟨n, h⟩) x').coeff T' else 0 := by
        intro n
        have hsumc : p.coeff n =
            ∑ r : Fin (2 * M),
              (Polynomial.C ((evalPolyJet (sliceC r) x').coeff T') * Polynomial.X ^ r.1).coeff n :=
          map_sum (Polynomial.lcoeff F n) _ _
        rw [hsumc]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hn
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp
          · intro r _ hr
            have hne : n ≠ r.1 := fun h => hr (Fin.ext h.symm)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · refine Finset.sum_eq_zero fun r _ => ?_
          have hne : n ≠ r.1 := by omega
          simp [hne]
      let T0 : Finset (Fin (d + 1)) := T'.map ⟨Fin.succ, Fin.succ_injective d⟩
      let T1 : Finset (Fin (d + 1)) := insert 0 T0
      have h0_not_T0 : (0 : Fin (d + 1)) ∉ T0 := by
        simp [T0]
      have hsucc_T0 : ∀ j : Fin d, j.succ ∈ T0 ↔ j ∈ T' := by
        intro j; simp [T0]
      have hsucc_T1 : ∀ j : Fin d, j.succ ∈ T1 ↔ j ∈ T' := by
        intro j; simp [T1, T0, Fin.succ_ne_zero]
      let e : (Fin (d + 1) → Fin (2 * M)) ≃ Fin (2 * M) × (Fin d → Fin (2 * M)) :=
        { toFun := fun α => (α 0, fun j => α j.succ)
          invFun := fun q => Fin.cons q.1 q.2
          left_inv := fun α => by
            funext j; cases j using Fin.cases with | zero => simp | succ i => simp
          right_inv := fun q => Prod.ext (by simp) (by funext i; simp) }
      have hp_eval0 : ∀ a ∈ G 0, p.eval a = 0 := by
        intro a ha
        have heq : p.eval a = (evalPolyJet c (Fin.cons a x')).coeff T0 := by
          have hsume : p.eval a =
              ∑ r : Fin (2 * M),
                (Polynomial.C ((evalPolyJet (sliceC r) x').coeff T') * Polynomial.X ^ r.1).eval a :=
            map_sum (Polynomial.evalRingHom a) _ _
          rw [hsume]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            evalPolyJet_coeff, sliceC, Finset.sum_mul]
          rw [← Fintype.sum_prod_type']
          symm
          refine Fintype.sum_equiv e _ _ fun α => ?_
          have hcons : Fin.cons (e α).1 (e α).2 = α := e.left_inv α
          rw [hcons, Fin.prod_univ_succ]
          simp only [h0_not_T0, ↓reduceIte, Fin.cons_zero, Fin.cons_succ, hsucc_T0, e,
            Equiv.coe_fn_mk]
          ring
        rw [heq, hzero (Fin.cons a x') (fun j => by
          cases j using Fin.cases with
          | zero => simpa using ha
          | succ i => simpa using hx' i), SqZeroAlg.zero_coeff]
      have hp_eval1 : ∀ a ∈ G 0, p.derivative.eval a = 0 := by
        intro a ha
        have heq : p.derivative.eval a = (evalPolyJet c (Fin.cons a x')).coeff T1 := by
          have hdp : p.derivative = ∑ r : Fin (2 * M),
              Polynomial.C ((evalPolyJet (sliceC r) x').coeff T') *
                ((r.1 : F) • Polynomial.X ^ (r.1 - 1)) := by
            simp only [p, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp [Polynomial.smul_eq_C_mul]
          rw [hdp]
          have hsume : (∑ r : Fin (2 * M),
              Polynomial.C ((evalPolyJet (sliceC r) x').coeff T') *
                ((r.1 : F) • Polynomial.X ^ (r.1 - 1))).eval a =
              ∑ r : Fin (2 * M),
                (Polynomial.C ((evalPolyJet (sliceC r) x').coeff T') *
                  ((r.1 : F) • Polynomial.X ^ (r.1 - 1))).eval a :=
            map_sum (Polynomial.evalRingHom a) _ _
          rw [hsume]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_smul,
            Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, evalPolyJet_coeff, sliceC,
            Finset.sum_mul]
          rw [← Fintype.sum_prod_type']
          symm
          refine Fintype.sum_equiv e _ _ fun α => ?_
          have hcons : Fin.cons (e α).1 (e α).2 = α := e.left_inv α
          have h0T1 : (0 : Fin (d + 1)) ∈ T1 := Finset.mem_insert_self 0 T0
          rw [hcons, Fin.prod_univ_succ]
          simp only [h0T1, ↓reduceIte, Fin.cons_zero, Fin.cons_succ, hsucc_T1, e, Equiv.coe_fn_mk]
          ring
        rw [heq, hzero (Fin.cons a x') (fun j => by
          cases j using Fin.cases with
          | zero => simpa using ha
          | succ i => simpa using hx' i), SqZeroAlg.zero_coeff]
      have hp_eq0 : p = 0 :=
        polynomial_eq_zero_of_double_roots p
          (fun n hn => by rw [hp_coeff]; simp [not_lt.mpr hn]) (G 0) (hG 0) hp_eval0 hp_eval1
      have hck := congrArg (fun q : Polynomial F => q.coeff k.1) hp_eq0
      rw [hp_coeff, Polynomial.coeff_zero] at hck
      simpa [k.2] using hck
    funext α
    have hslice0 : sliceC (α 0) = 0 :=
      evalPolyJet_injective_on_halfGrid (sliceC (α 0)) (fun j => G j.succ) (fun j => hG j.succ)
        (fun x' hx' => hslice_jet (α 0) x' hx')
    have hval := congrFun hslice0 (fun j => α j.succ)
    have hcons : Fin.cons (α 0) (fun j => α j.succ) = α := by
      funext j; cases j using Fin.cases with | zero => simp | succ i => simp
    simpa [sliceC, hcons] using hval

/-- Convolution product of a polynomial box of individual degrees `< D + 1` with one of
individual degrees `< B`, landing in individual degrees `< B + D` (`B ≥ 1`). -/
def polyBoxMul {F : Type*} [CommSemiring F] {d B D : ℕ}
    (p : PolyBox F d (D + 1)) (q : PolyBox F d B) : PolyBox F d (B + D) :=
  fun γ => ∑ α : Fin d → Fin (D + 1), ∑ β : Fin d → Fin B,
    if (∀ j, (α j).1 + (β j).1 = (γ j).1) then p α * q β else 0

theorem evalPolyBox_polyBoxMul {F : Type*} [CommSemiring F] {d B D : ℕ}
    (p : PolyBox F d (D + 1)) (q : PolyBox F d B) (x : Fin d → F) :
    evalPolyBox (polyBoxMul p q) x = evalPolyBox p x * evalPolyBox q x := by
  classical
  unfold evalPolyBox polyBoxMul
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext α
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  let γ0 : Fin d → Fin (B + D) := fun j => ⟨(α j).1 + (β j).1, by omega⟩
  rw [Finset.sum_eq_single γ0]
  · have hcond : ∀ j : Fin d, (α j).1 + (β j).1 = (γ0 j).1 := fun _ => rfl
    simp only [hcond, implies_true, ↓reduceIte]
    have hprod : ∏ j : Fin d, x j ^ (γ0 j).1 =
        (∏ j : Fin d, x j ^ (α j).1) * ∏ j : Fin d, x j ^ (β j).1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => pow_add (x j) (α j).1 (β j).1
    rw [hprod]; ring
  · intro γ _ hne
    have hnot : ¬ ∀ j : Fin d, (α j).1 + (β j).1 = (γ j).1 := fun h =>
      hne (funext fun j => Fin.ext (h j).symm)
    simp [hnot]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Action of an `m × b` polynomial matrix `L` of individual degrees `≤ D` on `b`-tuples of
polynomials of individual degrees `< B`. -/
def polyMatMul {F : Type*} [CommSemiring F] {d m b B D : ℕ}
    (L : Fin m → Fin b → PolyBox F d (D + 1)) :
    (Fin b → PolyBox F d B) →ₗ[F] (Fin m → PolyBox F d (B + D)) where
  toFun u r := ∑ c : Fin b, polyBoxMul (L r c) (u c)
  map_add' u₁ u₂ := by
    funext r γ
    simp only [Pi.add_apply, Finset.sum_apply, polyBoxMul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> ring
  map_smul' s u := by
    funext r γ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply, polyBoxMul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> ring

/-- Pointwise matrix evaluation `L(x) : Matrix (Fin m) (Fin b) F`. -/
def evalPolyMat {F : Type*} [CommSemiring F] {d m b D : ℕ}
    (L : Fin m → Fin b → PolyBox F d (D + 1)) (x : Fin d → F) : Matrix (Fin m) (Fin b) F :=
  Matrix.of fun r c => evalPolyBox (L r c) x

/-- Pointwise evaluation compatibility `(L u)(x) = L(x) (u(x))`. -/
theorem evalPolyBox_polyMatMul {F : Type*} [CommSemiring F] {d m b B D : ℕ}
    (L : Fin m → Fin b → PolyBox F d (D + 1)) (u : Fin b → PolyBox F d B) (x : Fin d → F) :
    (fun r => evalPolyBox (polyMatMul L u r) x) =
      (evalPolyMat L x).mulVec (fun c => evalPolyBox (u c) x) := by
  funext r
  simp only [polyMatMul, LinearMap.coe_mk, AddHom.coe_mk, evalPolyMat, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  have hlin : evalPolyBox (∑ c : Fin b, polyBoxMul (L r c) (u c)) x =
      ∑ c : Fin b, evalPolyBox (polyBoxMul (L r c) (u c)) x :=
    map_sum (evalPolyBoxLin x) _ _
  rw [hlin]
  refine Finset.sum_congr rfl fun c _ => evalPolyBox_polyBoxMul (L r c) (u c) x

/-- Translation-averaged mean pointwise rank `ρ = E_α [rank L(α)]`. -/
noncomputable def meanPolyMatRank {F : Type*} [Field F] [Fintype F] {d m b D : ℕ}
    (L : Fin m → Fin b → PolyBox F d (D + 1)) : ℝ :=
  (∑ x : Fin d → F, ((evalPolyMat L x).rank : ℝ)) / (Fintype.card (Fin d → F) : ℝ)

/-- **Polynomial Matrix Range & Kernel Dimension Theorem (`96X §5.1`):**
Over a finite field `F` with `B + D ≤ |F|` and `B > 0`, the image of `polyMatMul L` has
dimension at most `(B + D)^d * ρ`, so its kernel `U = ker (polyMatMul L)` satisfies
`dim U ≥ B^d * (b - ((B + D) / B)^d * ρ)`. -/
theorem finrank_range_polyMatMul_le {F : Type*} [Field F] [Fintype F] {d m b B D : ℕ}
    (hF : B + D ≤ Fintype.card F) (L : Fin m → Fin b → PolyBox F d (D + 1)) :
    (Module.finrank F (polyMatMul (B := B) L).range : ℝ) ≤
      ((B + D : ℝ) ^ d) * meanPolyMatRank L := by
  classical
  -- Choose a base grid `G0 ⊆ F` of size `B + D`
  obtain ⟨G0, _, hG0_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
    (by simpa using hF)
  -- For every translation `t : Fin d → F`, evaluation on `t + G0^d` injects `range (polyMatMul L)`
  -- into `Π_{g ∈ G0^d} range (evalPolyMat L (t + g)).mulVecLin`
  have htrans : ∀ t : Fin d → F,
      Module.finrank F (polyMatMul (B := B) L).range ≤
        ∑ g : Fin d → G0, (evalPolyMat L (fun j => t j + (g j).1)).rank := by
    intro t
    let ev : (polyMatMul (B := B) L).range →ₗ[F]
        (∀ g : Fin d → G0, (evalPolyMat L (fun j => t j + (g j).1)).mulVecLin.range) :=
      { toFun := fun y g =>
          ⟨fun r => evalPolyBox (y.1 r) (fun j => t j + (g j).1), by
            rcases y.2 with ⟨u, hu⟩
            refine ⟨fun c => evalPolyBox (u c) (fun j => t j + (g j).1), ?_⟩
            rw [← hu]
            exact (evalPolyBox_polyMatMul L u (fun j => t j + (g j).1)).symm⟩
        map_add' := fun y₁ y₂ => by
          funext g; apply Subtype.ext; funext r
          exact (evalPolyBoxLin (fun j => t j + (g j).1)).map_add (y₁.1 r) (y₂.1 r)
        map_smul' := fun s y => by
          funext g; apply Subtype.ext; funext r
          exact (evalPolyBoxLin (fun j => t j + (g j).1)).map_smul s (y.1 r) }
    have hev_inj : Function.Injective ev := by
      intro y₁ y₂ heq
      apply Subtype.ext
      funext r
      have hdiff : y₁.1 r - y₂.1 r = 0 := by
        let Gshift : Fin d → Finset F := fun j => G0.image (fun a => t j + a)
        have hGshift : ∀ j, (Gshift j).card = B + D := fun j => by
          rw [Finset.card_image_of_injective _ (add_right_injective (t j)), hG0_card]
        refine evalPolyBox_injective_on_grid (y₁.1 r - y₂.1 r) Gshift hGshift fun x hx => ?_
        have hchoose : ∀ j, ∃ a : G0, t j + a.1 = x j := fun j => by
          rcases Finset.mem_image.mp (hx j) with ⟨a, ha, hta⟩
          exact ⟨⟨a, ha⟩, hta⟩
        choose g hg using hchoose
        have hx_eq : x = fun j => t j + (g j).1 := funext fun j => (hg j).symm
        rw [hx_eq]
        have hval : evalPolyBox (y₁.1 r) (fun j => t j + (g j).1) =
            evalPolyBox (y₂.1 r) (fun j => t j + (g j).1) :=
          congrFun (congrArg Subtype.val (congrFun heq g)) r
        have hlin : evalPolyBox (y₁.1 r - y₂.1 r) (fun j => t j + (g j).1) =
            evalPolyBox (y₁.1 r) (fun j => t j + (g j).1) -
              evalPolyBox (y₂.1 r) (fun j => t j + (g j).1) :=
          (evalPolyBoxLin _).map_sub (y₁.1 r) (y₂.1 r)
        rw [hlin, hval, sub_self]
      exact sub_eq_zero.mp hdiff
    calc
      Module.finrank F (polyMatMul (B := B) L).range
        ≤ Module.finrank F (∀ g : Fin d → G0,
            (evalPolyMat L (fun j => t j + (g j).1)).mulVecLin.range) :=
          LinearMap.finrank_le_finrank_of_injective hev_inj
      _ = ∑ g : Fin d → G0, (evalPolyMat L (fun j => t j + (g j).1)).rank := by
          rw [Module.finrank_pi_fintype F]; rfl
  -- Average `htrans` over all `t : Fin d → F`
  have hsum_nat : Fintype.card (Fin d → F) * Module.finrank F (polyMatMul (B := B) L).range ≤
      (B + D) ^ d * ∑ x : Fin d → F, (evalPolyMat L x).rank := by
    calc
      Fintype.card (Fin d → F) * Module.finrank F (polyMatMul (B := B) L).range
        = ∑ _t : Fin d → F, Module.finrank F (polyMatMul (B := B) L).range := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ t : Fin d → F, ∑ g : Fin d → G0, (evalPolyMat L (fun j => t j + (g j).1)).rank :=
            Finset.sum_le_sum fun t _ => htrans t
      _ = ∑ g : Fin d → G0, ∑ t : Fin d → F, (evalPolyMat L (fun j => t j + (g j).1)).rank :=
            Finset.sum_comm
      _ = ∑ _g : Fin d → G0, ∑ x : Fin d → F, (evalPolyMat L x).rank := by
            refine Finset.sum_congr rfl fun g _ => ?_
            exact Fintype.sum_equiv (Equiv.addRight (fun j => (g j).1)) _ _ (fun _ => rfl)
      _ = Fintype.card (Fin d → G0) * ∑ x : Fin d → F, (evalPolyMat L x).rank := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (B + D) ^ d * ∑ x : Fin d → F, (evalPolyMat L x).rank := by
            rw [Fintype.card_fun, Fintype.card_coe, hG0_card, Fintype.card_fin]
  have hdom_pos : (0 : ℝ) < (Fintype.card (Fin d → F) : ℝ) := by
    have : Nonempty (Fin d → F) := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hreal : (Fintype.card (Fin d → F) : ℝ) *
      (Module.finrank F (polyMatMul (B := B) L).range : ℝ) ≤
      ((B + D : ℝ) ^ d) * (∑ x : Fin d → F, ((evalPolyMat L x).rank : ℝ)) := by
    exact_mod_cast hsum_nat
  unfold meanPolyMatRank
  rw [mul_div_assoc', le_div_iff₀ hdom_pos]
  linarith

/-- **Polynomial Matrix Kernel Dimension Lower Bound (`96X §5.1`):**
`dim U ≥ B^d * (b - ((B + D) / B)^d * ρ)` where `U = ker (polyMatMul L)`. -/
theorem finrank_ker_polyMatMul_ge {F : Type*} [Field F] [Fintype F] {d m b B D : ℕ}
    (hB : 0 < B) (hF : B + D ≤ Fintype.card F)
    (L : Fin m → Fin b → PolyBox F d (D + 1)) :
    (B : ℝ) ^ d * ((b : ℝ) - (((B + D : ℝ) / (B : ℝ)) ^ d) * meanPolyMatRank L) ≤
      (Module.finrank F (polyMatMul (B := B) L).ker : ℝ) := by
  have hfin := LinearMap.finrank_range_add_finrank_ker (polyMatMul (B := B) L)
  have hdom_dim : Module.finrank F (Fin b → PolyBox F d B) = b * B ^ d := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    congr 1
    rw [Module.finrank_pi F, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hdom_dim] at hfin
  have hfinR : (Module.finrank F (polyMatMul (B := B) L).range : ℝ) +
      (Module.finrank F (polyMatMul (B := B) L).ker : ℝ) = (b : ℝ) * (B : ℝ) ^ d := by
    exact_mod_cast hfin
  have hrange := finrank_range_polyMatMul_le (B := B) hF L
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hpow : (B : ℝ) ^ d * (((B + D : ℝ) / (B : ℝ)) ^ d) = (B + D : ℝ) ^ d := by
    rw [div_pow, mul_div_cancel₀ _ (ne_of_gt (pow_pos hB_pos d))]
  have hcalc : (B : ℝ) ^ d * ((b : ℝ) - (((B + D : ℝ) / (B : ℝ)) ^ d) * meanPolyMatRank L) =
      (b : ℝ) * (B : ℝ) ^ d - ((B + D : ℝ) ^ d) * meanPolyMatRank L := by
    rw [mul_sub, mul_comm ((B : ℝ) ^ d) (b : ℝ), ← mul_assoc, hpow]
  linarith

/-- Mean evaluated dimension of a subspace `U ⊆ (Fin b → PolyBox F d B)` at uniform `α : Fin d → F`. -/
noncomputable def meanEvalDim {F : Type*} [Field F] [Fintype F] {d b B : ℕ}
    (U : Submodule F (Fin b → PolyBox F d B)) : ℝ :=
  (∑ x : Fin d → F,
    (Module.finrank F (U.map (LinearMap.pi fun c : Fin b =>
      (evalPolyBoxLin x).comp (LinearMap.proj c))) : ℝ)) / (Fintype.card (Fin d → F) : ℝ)

/-- Mean jet-evaluated dimension of a subspace `U ⊆ (Fin b → PolyBox F d S)` at `α + e`. -/
noncomputable def meanEvalJetDim {F : Type*} [Field F] [Fintype F] {d b S : ℕ}
    (U : Submodule F (Fin b → PolyBox F d S)) : ℝ :=
  (∑ x : Fin d → F,
    (Module.finrank F (U.map (LinearMap.pi fun c : Fin b =>
      (evalPolyJetLin x).comp (LinearMap.proj c))) : ℝ)) / (Fintype.card (Fin d → F) : ℝ)

/-- **Mean Ordinary Evaluated Dimension Bound (`96X §5.1`):**
For any subspace `U` of polynomial tuples of individual degrees `< B` (`0 < B ≤ |F|`),
`E_α [dim_F (eval_α U)] ≥ dim_F U / B^d`. -/
theorem meanEvalDim_ge {F : Type*} [Field F] [Fintype F] {d b B : ℕ}
    (hB : 0 < B) (hF : B ≤ Fintype.card F) (U : Submodule F (Fin b → PolyBox F d B)) :
    (Module.finrank F U : ℝ) / (B : ℝ) ^ d ≤ meanEvalDim U := by
  classical
  obtain ⟨G0, _, hG0_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
    (by simpa using hF)
  let evAt : (Fin d → F) → (Fin b → PolyBox F d B) →ₗ[F] (Fin b → F) :=
    fun x => LinearMap.pi fun c => (evalPolyBoxLin x).comp (LinearMap.proj c)
  have htrans : ∀ t : Fin d → F,
      Module.finrank F U ≤
        ∑ g : Fin d → G0, Module.finrank F (U.map (evAt (fun j => t j + (g j).1))) := by
    intro t
    let ev : U →ₗ[F] (∀ g : Fin d → G0, U.map (evAt (fun j => t j + (g j).1))) :=
      { toFun := fun u g => ⟨evAt (fun j => t j + (g j).1) u.1, Submodule.mem_map_of_mem u.2⟩
        map_add' := fun u₁ u₂ => by funext g; apply Subtype.ext; exact map_add _ _ _
        map_smul' := fun s u => by funext g; apply Subtype.ext; exact map_smul _ _ _ }
    have hinj : Function.Injective ev := by
      intro u₁ u₂ heq
      apply Subtype.ext; funext c
      have hdiff : u₁.1 c - u₂.1 c = 0 := by
        let Gshift : Fin d → Finset F := fun j => G0.image (fun a => t j + a)
        have hGshift : ∀ j, (Gshift j).card = B := fun j => by
          rw [Finset.card_image_of_injective _ (add_right_injective (t j)), hG0_card]
        refine evalPolyBox_injective_on_grid (u₁.1 c - u₂.1 c) Gshift hGshift fun x hx => ?_
        have hchoose : ∀ j, ∃ a : G0, t j + a.1 = x j := fun j => by
          rcases Finset.mem_image.mp (hx j) with ⟨a, ha, hta⟩
          exact ⟨⟨a, ha⟩, hta⟩
        choose g hg using hchoose
        have hx_eq : x = fun j => t j + (g j).1 := funext fun j => (hg j).symm
        rw [hx_eq]
        have hval := congrFun (congrArg Subtype.val (congrFun heq g)) c
        have hlin := (evalPolyBoxLin (fun j => t j + (g j).1)).map_sub (u₁.1 c) (u₂.1 c)
        exact hlin.trans (sub_eq_zero.mpr hval)
      exact sub_eq_zero.mp hdiff
    calc
      Module.finrank F U
        ≤ Module.finrank F (∀ g : Fin d → G0, U.map (evAt (fun j => t j + (g j).1))) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = ∑ g : Fin d → G0, Module.finrank F (U.map (evAt (fun j => t j + (g j).1))) :=
          Module.finrank_pi_fintype F
  have hsum_nat : Fintype.card (Fin d → F) * Module.finrank F U ≤
      B ^ d * ∑ x : Fin d → F, Module.finrank F (U.map (evAt x)) := by
    calc
      Fintype.card (Fin d → F) * Module.finrank F U
        = ∑ _t : Fin d → F, Module.finrank F U := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ t : Fin d → F, ∑ g : Fin d → G0,
            Module.finrank F (U.map (evAt (fun j => t j + (g j).1))) :=
            Finset.sum_le_sum fun t _ => htrans t
      _ = ∑ g : Fin d → G0, ∑ t : Fin d → F,
            Module.finrank F (U.map (evAt (fun j => t j + (g j).1))) := Finset.sum_comm
      _ = ∑ _g : Fin d → G0, ∑ x : Fin d → F, Module.finrank F (U.map (evAt x)) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            exact Fintype.sum_equiv (Equiv.addRight (fun j => (g j).1)) _ _ (fun _ => rfl)
      _ = B ^ d * ∑ x : Fin d → F, Module.finrank F (U.map (evAt x)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
              Fintype.card_coe, hG0_card, Fintype.card_fin]
  have hdom_pos : (0 : ℝ) < (Fintype.card (Fin d → F) : ℝ) := by
    have : Nonempty (Fin d → F) := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : (0 : ℝ) < (B : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hB) d
  have hreal : (Fintype.card (Fin d → F) : ℝ) * (Module.finrank F U : ℝ) ≤
      (B : ℝ) ^ d * ∑ x : Fin d → F, (Module.finrank F (U.map (evAt x)) : ℝ) := by
    exact_mod_cast hsum_nat
  unfold meanEvalDim
  rw [div_le_div_iff₀ hB_pos hdom_pos]
  linarith

/-- **Mean Jet-Evaluated Dimension Bound (`96X §5.1`):**
For any subspace `U` of polynomial tuples of individual degrees `< 2 M` (`0 < M ≤ |F|`),
`E_α [dim_F (evalJet_α U)] ≥ 2^d * (dim_F U / (2 M)^d)`. -/
theorem meanEvalJetDim_ge {F : Type*} [Field F] [Fintype F] {d b M : ℕ}
    (hM : 0 < M) (hF : M ≤ Fintype.card F) (U : Submodule F (Fin b → PolyBox F d (2 * M))) :
    (2 : ℝ) ^ d * ((Module.finrank F U : ℝ) / ((2 * M : ℕ) : ℝ) ^ d) ≤ meanEvalJetDim U := by
  classical
  obtain ⟨G0, _, hG0_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
    (by simpa using hF)
  let evAt : (Fin d → F) → (Fin b → PolyBox F d (2 * M)) →ₗ[F] (Fin b → SqZeroAlg F d) :=
    fun x => LinearMap.pi fun c => (evalPolyJetLin x).comp (LinearMap.proj c)
  have htrans : ∀ t : Fin d → F,
      Module.finrank F U ≤
        ∑ g : Fin d → G0, Module.finrank F (U.map (evAt (fun j => t j + (g j).1))) := by
    intro t
    let ev : U →ₗ[F] (∀ g : Fin d → G0, U.map (evAt (fun j => t j + (g j).1))) :=
      { toFun := fun u g => ⟨evAt (fun j => t j + (g j).1) u.1, Submodule.mem_map_of_mem u.2⟩
        map_add' := fun u₁ u₂ => by funext g; apply Subtype.ext; exact map_add _ _ _
        map_smul' := fun s u => by funext g; apply Subtype.ext; exact map_smul _ _ _ }
    have hinj : Function.Injective ev := by
      intro u₁ u₂ heq
      apply Subtype.ext; funext c
      have hdiff : u₁.1 c - u₂.1 c = 0 := by
        let Gshift : Fin d → Finset F := fun j => G0.image (fun a => t j + a)
        have hGshift : ∀ j, (Gshift j).card = M := fun j => by
          rw [Finset.card_image_of_injective _ (add_right_injective (t j)), hG0_card]
        refine evalPolyJet_injective_on_halfGrid (u₁.1 c - u₂.1 c) Gshift hGshift fun x hx => ?_
        have hchoose : ∀ j, ∃ a : G0, t j + a.1 = x j := fun j => by
          rcases Finset.mem_image.mp (hx j) with ⟨a, ha, hta⟩
          exact ⟨⟨a, ha⟩, hta⟩
        choose g hg using hchoose
        have hx_eq : x = fun j => t j + (g j).1 := funext fun j => (hg j).symm
        rw [hx_eq]
        have hval := congrFun (congrArg Subtype.val (congrFun heq g)) c
        have hlin := (evalPolyJetLin (fun j => t j + (g j).1)).map_sub (u₁.1 c) (u₂.1 c)
        exact hlin.trans (sub_eq_zero.mpr hval)
      exact sub_eq_zero.mp hdiff
    calc
      Module.finrank F U
        ≤ Module.finrank F (∀ g : Fin d → G0, U.map (evAt (fun j => t j + (g j).1))) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = ∑ g : Fin d → G0, Module.finrank F (U.map (evAt (fun j => t j + (g j).1))) :=
          Module.finrank_pi_fintype F
  have hsum_nat : Fintype.card (Fin d → F) * Module.finrank F U ≤
      M ^ d * ∑ x : Fin d → F, Module.finrank F (U.map (evAt x)) := by
    calc
      Fintype.card (Fin d → F) * Module.finrank F U
        = ∑ _t : Fin d → F, Module.finrank F U := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ t : Fin d → F, ∑ g : Fin d → G0,
            Module.finrank F (U.map (evAt (fun j => t j + (g j).1))) :=
            Finset.sum_le_sum fun t _ => htrans t
      _ = ∑ g : Fin d → G0, ∑ t : Fin d → F,
            Module.finrank F (U.map (evAt (fun j => t j + (g j).1))) := Finset.sum_comm
      _ = ∑ _g : Fin d → G0, ∑ x : Fin d → F, Module.finrank F (U.map (evAt x)) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            exact Fintype.sum_equiv (Equiv.addRight (fun j => (g j).1)) _ _ (fun _ => rfl)
      _ = M ^ d * ∑ x : Fin d → F, Module.finrank F (U.map (evAt x)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
              Fintype.card_coe, hG0_card, Fintype.card_fin]
  have hdom_pos : (0 : ℝ) < (Fintype.card (Fin d → F) : ℝ) := by
    have : Nonempty (Fin d → F) := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hM) d
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hreal : (Fintype.card (Fin d → F) : ℝ) * (Module.finrank F U : ℝ) ≤
      (M : ℝ) ^ d * ∑ x : Fin d → F, (Module.finrank F (U.map (evAt x)) : ℝ) := by
    exact_mod_cast hsum_nat
  have hsimp : (2 : ℝ) ^ d * ((Module.finrank F U : ℝ) / ((2 * M : ℕ) : ℝ) ^ d) =
      (Module.finrank F U : ℝ) / (M : ℝ) ^ d := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_div_assoc',
      mul_div_mul_left _ _ (ne_of_gt h2_pos)]
  rw [hsimp]
  unfold meanEvalJetDim
  rw [div_le_div_iff₀ hM_pos hdom_pos]
  linarith

/-! ### 2D. Displacement-Coordinate Inversion through Degree `d` on `SqZeroIdeal F d` -/

/-- Levelwise application of a linear map `L : (Fin n → F) →ₗ[F] (Fin n → F)` on ideal vectors
`Fin n → SqZeroAlg.posIdeal F d`. -/
def liftIdealLin {F : Type*} [CommRing F] {d n : ℕ} (L : (Fin n → F) →ₗ[F] (Fin n → F))
    (z : Fin n → SqZeroAlg.posIdeal F d) : Fin n → SqZeroAlg.posIdeal F d :=
  fun j =>
    ⟨⟨fun S => L (fun k => (z k).1.coeff S) j⟩, by
      rw [SqZeroAlg.mem_posIdeal]
      have h0 : (fun k : Fin n => (z k).1.coeff ∅) = 0 :=
        funext fun k => SqZeroAlg.mem_posIdeal.mp (z k).2
      change L (fun k => (z k).1.coeff ∅) j = 0
      rw [h0, map_zero, Pi.zero_apply]⟩

/-- A map `H` on ideal vectors is strictly higher-order if its degree-`S` coefficient depends
ONLY on input coefficients of strictly smaller subset cardinality `|T| < |S|`. -/
def IsStrictlyHigherOrder {F : Type*} [CommRing F] {d n : ℕ}
    (H : (Fin n → SqZeroAlg.posIdeal F d) → (Fin n → SqZeroAlg.posIdeal F d)) : Prop :=
  ∀ (z₁ z₂ : Fin n → SqZeroAlg.posIdeal F d) (j : Fin n) (S : Finset (Fin d)),
    (∀ (k : Fin n) (T : Finset (Fin d)), T.card < S.card →
      (z₁ k).1.coeff T = (z₂ k).1.coeff T) →
    (H z₁ j).1.coeff S = (H z₂ j).1.coeff S

/-- Every quadratic product `(z_a * z_b)` in the positive ideal `posIdeal F d` is strictly
higher-order (because `z_a.coeff ∅ = z_b.coeff ∅ = 0` forces every nonzero summand
`T ⊆ S` to satisfy `0 < |T| < |S|` and `0 < |S \ T| < |S|`). -/
theorem isStrictlyHigherOrder_mul {F : Type*} [CommRing F] {d n : ℕ} (a b : Fin n) :
    IsStrictlyHigherOrder (F := F) (d := d) (n := n)
      (fun z _ => ⟨(z a).1 * (z b).1, Ideal.mul_mem_left _ _ (z b).2⟩) := by
  intro z₁ z₂ _ S hagree
  simp only [SqZeroAlg.mul_coeff]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTsub := Finset.mem_powerset.mp hT
  have hcard : T.card + (S \ T).card = S.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hTsub]
  by_cases hT0 : T = ∅
  · subst hT0
    rw [SqZeroAlg.mem_posIdeal.mp (z₁ a).2, SqZeroAlg.mem_posIdeal.mp (z₂ a).2, zero_mul, zero_mul]
  · by_cases hST0 : S \ T = ∅
    · rw [hST0, SqZeroAlg.mem_posIdeal.mp (z₁ b).2, SqZeroAlg.mem_posIdeal.mp (z₂ b).2,
        mul_zero, mul_zero]
    · have hTpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
      have hSTpos : 0 < (S \ T).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hST0)
      rw [hagree a T (by omega), hagree b (S \ T) (by omega)]

/-- **Bijective Displacement-Coordinate Inversion (`96X §5.1`):**
Any perturbation `Φ(z) = L(z) + H(z)` of an invertible linear map `L : (Fin n → F) ≃ₗ[F] (Fin n → F)`
by a strictly higher-order ideal map `H` is BIJECTIVE on `Fin n → SqZeroAlg.posIdeal F d`,
solved recursively by subset cardinality `0, 1, ..., d` using `I^{d + 1} = 0`. -/
theorem sqZero_displacement_bijective {F : Type*} [CommRing F] {d n : ℕ}
    (L : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (H : (Fin n → SqZeroAlg.posIdeal F d) → (Fin n → SqZeroAlg.posIdeal F d))
    (hH : IsStrictlyHigherOrder H) :
    Function.Bijective (fun z : Fin n → SqZeroAlg.posIdeal F d =>
      fun j => liftIdealLin L.toLinearMap z j + H z j) := by
  have hinj : Function.Injective (fun z : Fin n → SqZeroAlg.posIdeal F d =>
      fun j => liftIdealLin L.toLinearMap z j + H z j) := by
    intro z₁ z₂ heq
    have hcard_eq : ∀ m : ℕ, ∀ (k : Fin n) (S : Finset (Fin d)), S.card = m →
        (z₁ k).1.coeff S = (z₂ k).1.coeff S := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro k S hSm
        have hH_eq : ∀ j : Fin n, (H z₁ j).1.coeff S = (H z₂ j).1.coeff S := fun j =>
          hH z₁ z₂ j S fun l T hTS => ih T.card (hSm ▸ hTS) l T rfl
        have hL_eq : L (fun l => (z₁ l).1.coeff S) = L (fun l => (z₂ l).1.coeff S) := by
          funext j
          have hj := congrArg (fun f : Fin n → SqZeroAlg.posIdeal F d => (f j).1.coeff S) heq
          change L (fun l => (z₁ l).1.coeff S) j + (H z₁ j).1.coeff S =
            L (fun l => (z₂ l).1.coeff S) j + (H z₂ j).1.coeff S at hj
          rw [hH_eq j] at hj
          exact add_right_cancel hj
        exact congrFun (L.injective hL_eq) k
    funext k
    exact Subtype.ext (SqZeroAlg.ext (funext fun S => hcard_eq S.card k S rfl))
  have hsurj : Function.Surjective (fun z : Fin n → SqZeroAlg.posIdeal F d =>
      fun j => liftIdealLin L.toLinearMap z j + H z j) := by
    intro y
    have hlayer : ∀ m : ℕ, ∃ z : Fin n → SqZeroAlg.posIdeal F d,
        ∀ (j : Fin n) (S : Finset (Fin d)), S.card ≤ m →
          (liftIdealLin L.toLinearMap z j + H z j).1.coeff S = (y j).1.coeff S := by
      intro m
      induction m with
      | zero =>
        refine ⟨0, fun j S hS => ?_⟩
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
        subst hS0
        change (liftIdealLin L.toLinearMap 0 j).1.coeff ∅ + (H 0 j).1.coeff ∅ = (y j).1.coeff ∅
        rw [SqZeroAlg.mem_posIdeal.mp (liftIdealLin L.toLinearMap 0 j).2,
          SqZeroAlg.mem_posIdeal.mp (H 0 j).2, SqZeroAlg.mem_posIdeal.mp (y j).2, add_zero]
      | succ m ih =>
        obtain ⟨zPrev, hzPrev⟩ := ih
        let zNext : Fin n → SqZeroAlg.posIdeal F d := fun k =>
          ⟨⟨fun S =>
            if S.card ≤ m then (zPrev k).1.coeff S
            else if S.card = m + 1 then
              L.symm (fun j => (y j).1.coeff S - (H zPrev j).1.coeff S) k
            else 0⟩, by
            rw [SqZeroAlg.mem_posIdeal]
            simp [SqZeroAlg.mem_posIdeal.mp (zPrev k).2]⟩
        have hagree : ∀ (k : Fin n) (T : Finset (Fin d)), T.card ≤ m →
            (zNext k).1.coeff T = (zPrev k).1.coeff T := fun k T hT => by
          simp [zNext, hT]
        refine ⟨zNext, fun j S hS => ?_⟩
        have hH_same : (H zNext j).1.coeff S = (H zPrev j).1.coeff S :=
          hH zNext zPrev j S fun k T hTS => hagree k T (by omega)
        by_cases hle : S.card ≤ m
        · have hL_same : (liftIdealLin L.toLinearMap zNext j).1.coeff S =
              (liftIdealLin L.toLinearMap zPrev j).1.coeff S :=
            congrArg (fun v : Fin n → F => L v j) (funext fun k => hagree k S hle)
          change (liftIdealLin L.toLinearMap zNext j).1.coeff S + (H zNext j).1.coeff S =
            (y j).1.coeff S
          rw [hL_same, hH_same]
          exact hzPrev j S hle
        · have hEq : S.card = m + 1 := by omega
          have hL_val : (liftIdealLin L.toLinearMap zNext j).1.coeff S =
              (y j).1.coeff S - (H zPrev j).1.coeff S := by
            change L (fun k => (zNext k).1.coeff S) j = _
            have hvec : (fun k : Fin n => (zNext k).1.coeff S) =
                L.symm (fun l => (y l).1.coeff S - (H zPrev l).1.coeff S) := by
              funext k; simp [zNext, hEq]
            rw [hvec, L.apply_symm_apply]
          change (liftIdealLin L.toLinearMap zNext j).1.coeff S + (H zNext j).1.coeff S =
            (y j).1.coeff S
          rw [hL_val, hH_same, sub_add_cancel]
    obtain ⟨z, hz⟩ := hlayer d
    refine ⟨z, funext fun j => Subtype.ext (SqZeroAlg.ext (funext fun S => ?_))⟩
    exact hz j S ((Finset.card_le_univ S).trans (by simp))
  exact ⟨hinj, hsurj⟩

/-! ### 2E. Discrete Base-`Q` Shannon Entropy (Concavity, Chain Rule, & Conditioning) -/

/-- Base-`Q` Shannon entropy `H_Q(p) = (∑ x, -p(x) ln p(x)) / ln Q`. -/
noncomputable def entropyBase {α : Type*} [Fintype α] (Q : ℝ) (p : α → ℝ) : ℝ :=
  (∑ x : α, Real.negMulLog (p x)) / Real.log Q

/-- Uniform maximality of Shannon entropy (`96X §5.1`): any probability distribution supported on
a nonempty finite set `S` satisfies `H_Q(p) ≤ log_Q |S|` (by concavity of `-x log x`). -/
theorem entropyBase_le_logb_card {α : Type*} [Fintype α] {Q : ℝ} (hQ : 1 < Q)
    (p : α → ℝ) (S : Finset α) (hS : S.Nonempty)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x ∈ S, p x = 1)
    (hsupp : ∀ x, x ∉ S → p x = 0) :
    entropyBase Q p ≤ Real.logb Q (S.card : ℝ) := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hsum_restrict : ∑ x : α, Real.negMulLog (p x) = ∑ x ∈ S, Real.negMulLog (p x) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    rw [hsupp x hx, Real.negMulLog_zero]
  -- Apply Jensen's inequality to `Real.concaveOn_negMulLog` with uniform weights `1 / |S|`
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := p)
    (fun _ _ => inv_nonneg.mpr (le_of_lt hScard_pos))
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hScard_pos)])
    (fun x _ => Set.mem_Ici.mpr (hnonneg x))
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hjensen
  have hmul : ∑ x ∈ S, Real.negMulLog (p x) ≤ (S.card : ℝ) * Real.negMulLog (S.card : ℝ)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hjensen (le_of_lt hScard_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hScard_pos), one_mul] at this
  have hval : (S.card : ℝ) * Real.negMulLog (S.card : ℝ)⁻¹ = Real.log (S.card : ℝ) := by
    rw [Real.negMulLog, Real.log_inv]
    have hne : (S.card : ℝ) ≠ 0 := ne_of_gt hScard_pos
    field_simp [hne]
  rw [hval] at hmul
  unfold entropyBase Real.logb
  rw [hsum_restrict]
  exact div_le_div_of_nonneg_right hmul (le_of_lt hlogQ_pos)

/-- Uniform distribution on a nonempty `S : Finset α` attains exact entropy `log_Q |S|`. -/
theorem entropyBase_uniform {α : Type*} [Fintype α] [DecidableEq α] {Q : ℝ}
    (S : Finset α) (hS : S.Nonempty) :
    entropyBase Q (fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0) = Real.logb Q (S.card : ℝ) := by
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  unfold entropyBase Real.logb
  congr 1
  have hsum : ∑ x : α, Real.negMulLog (if x ∈ S then (S.card : ℝ)⁻¹ else 0) =
      ∑ _x ∈ S, Real.negMulLog (S.card : ℝ)⁻¹ := by
    have hzero : ∀ x : α, x ∉ S → Real.negMulLog (if x ∈ S then (S.card : ℝ)⁻¹ else 0) = 0 := by
      intro x hx; simp [hx]
    calc
      ∑ x : α, Real.negMulLog (if x ∈ S then (S.card : ℝ)⁻¹ else 0)
        = ∑ x ∈ S, Real.negMulLog (if x ∈ S then (S.card : ℝ)⁻¹ else 0) := by
            symm; exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hzero x hx
      _ = ∑ _x ∈ S, Real.negMulLog (S.card : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun x hx => by simp [hx]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  have hne : (S.card : ℝ) ≠ 0 := ne_of_gt hScard_pos
  field_simp [hne]

/-- Conditional entropy `H_Q(Y | X)` of a joint distribution `p : α × β → ℝ`. -/
noncomputable def condEntropyBase {α β : Type*} [Fintype α] [Fintype β]
    (Q : ℝ) (p : α × β → ℝ) : ℝ :=
  ∑ x : α, (∑ y : β, p (x, y)) *
    entropyBase Q (fun y => if (∑ y' : β, p (x, y')) = 0 then 0 else p (x, y) / ∑ y' : β, p (x, y'))

/-- **Chain Rule for Base-`Q` Shannon Entropy (`96X §5.1`):**
`H_Q(X, Y) = H_Q(X) + H_Q(Y | X)`. -/
theorem entropyBase_chain_rule {α β : Type*} [Fintype α] [Fintype β] {Q : ℝ}
    (p : α × β → ℝ) (hnonneg : ∀ z, 0 ≤ p z) :
    entropyBase Q p =
      entropyBase Q (fun x : α => ∑ y : β, p (x, y)) + condEntropyBase Q p := by
  unfold condEntropyBase
  unfold entropyBase
  simp only [mul_div_assoc', ← Finset.sum_div, ← add_div]
  congr 1
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  set px : ℝ := ∑ y : β, p (x, y)
  by_cases hpx : px = 0
  · have hall : ∀ y : β, p (x, y) = 0 := fun y =>
      le_antisymm (by
        have hle : p (x, y) ≤ ∑ y' : β, p (x, y') :=
          Finset.single_le_sum (fun y' _ => hnonneg (x, y')) (Finset.mem_univ y)
        linarith) (hnonneg (x, y))
    simp [hpx, hall]
  · have hpx_pos : 0 < px := lt_of_le_of_ne
      (Finset.sum_nonneg fun y _ => hnonneg (x, y)) (Ne.symm hpx)
    rw [Finset.mul_sum]
    have hsplit : ∑ y : β, Real.negMulLog (p (x, y)) =
        ∑ y : β, (p (x, y) * (-Real.log px) + px * Real.negMulLog (p (x, y) / px)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hpy : p (x, y) = 0
      · simp [hpy]
      · have hpy_pos : 0 < p (x, y) := lt_of_le_of_ne (hnonneg (x, y)) (Ne.symm hpy)
        simp only [Real.negMulLog]
        rw [Real.log_div (ne_of_gt hpy_pos) (ne_of_gt hpx_pos)]
        field_simp [ne_of_gt hpx_pos]
        ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hfirst : px * (-Real.log px) = Real.negMulLog px := by
      simp [Real.negMulLog]
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by simp [hpx]

/-- **Conditioning Reduces Entropy (`96X §5.1`):**
For any joint probability distribution `p` on `α × β`, `H_Q(Y | X) ≤ H_Q(Y)`. -/
theorem condEntropyBase_le_marginal {α β : Type*} [Fintype α] [Fintype β] {Q : ℝ} (hQ : 1 < Q)
    (p : α × β → ℝ) (hnonneg : ∀ z, 0 ≤ p z) (hsum : ∑ z : α × β, p z = 1) :
    condEntropyBase Q p ≤ entropyBase Q (fun y : β => ∑ x : α, p (x, y)) := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  unfold condEntropyBase entropyBase
  simp only [mul_div_assoc', ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hlogQ_pos)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  let w : α → ℝ := fun x => ∑ y' : β, p (x, y')
  let q : α → ℝ := fun x => if w x = 0 then 0 else p (x, y) / w x
  have hw_nonneg : ∀ x ∈ (Finset.univ : Finset α), 0 ≤ w x := fun x _ =>
    Finset.sum_nonneg fun y' _ => hnonneg (x, y')
  have hw_sum : ∑ x : α, w x = 1 := by
    rw [← Fintype.sum_prod_type]
    exact hsum
  have hq_nonneg : ∀ x ∈ (Finset.univ : Finset α), q x ∈ Set.Ici (0 : ℝ) := fun x _ => by
    dsimp only [q]
    split_ifs
    · exact le_refl 0
    · exact div_nonneg (hnonneg (x, y)) (hw_nonneg x (Finset.mem_univ x))
  have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nonneg hw_sum hq_nonneg
  have hq_avg : ∑ x : α, w x • q x = ∑ x : α, p (x, y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [smul_eq_mul, q]
    split_ifs with hwx
    · have hpy0 : p (x, y) = 0 := le_antisymm (by
        have hle : p (x, y) ≤ w x := Finset.single_le_sum (fun y' _ => hnonneg (x, y')) (Finset.mem_univ y)
        linarith) (hnonneg (x, y))
      rw [hpy0, mul_zero]
    · exact mul_div_cancel₀ _ hwx
  rw [hq_avg] at hjensen
  simpa [smul_eq_mul, w, q] using hjensen

/-! ### 2F. Suffix-Priced Deficit Recurrence & Master Ratio Inequality (3) -/

/-- Geometric sum identity `(a - 1) * ∑_{k = 0}^{m - 1} a^k = a^m - 1` over `ℝ`. -/
theorem geom_sum_real_mul_sub_one (a : ℝ) (m : ℕ) :
    (a - 1) * ∑ k ∈ Finset.range m, a ^ k = a ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- **Suffix-Priced Deficit Recurrence (`96X §5.1`):**
Starting at deficit `Δ_d = r` and stepping backwards from `i = d - 1` down to `0` with
`a_{d-1} = 1`, `a_i = a ≥ 1` (`i < d - 1`), `ρ_i ≤ Δ_{i+1}`, and
`Δ_i - Δ_{i+1} ≤ (a_i - 1) * ρ_i`, we obtain:
1. `ρ_i ≤ a^{max(d - 2 - i, 0)} * r` (in 0-indexed `i : Fin d`, matching `a^{max(d - 1 - i_1, 0)} r`),
2. `∑_i (a_i - 1) * ρ_i ≤ (a^{d - 1} - 1) * r`. -/
theorem suffixDeficit_bounds {d : ℕ} (hd : 1 ≤ d) {a r : ℝ} (ha : 1 ≤ a)
    (Δ : Fin (d + 1) → ℝ) (ρ : Fin d → ℝ)
    (hΔ_end : Δ ⟨d, Nat.lt_succ_self d⟩ = r)
    (hρ_le : ∀ i : Fin d, ρ i ≤ Δ i.succ)
    (hstep : ∀ i : Fin d,
      Δ i.castSucc - Δ i.succ ≤ ((if i.1 = d - 1 then 1 else a) - 1) * ρ i) :
    (∀ i : Fin d, ρ i ≤ a ^ (d - 2 - i.1) * r) ∧
      (∑ i : Fin d, ((if i.1 = d - 1 then 1 else a) - 1) * ρ i ≤ (a ^ (d - 1) - 1) * r) := by
  -- Downward induction on `k = d - j` proving `Δ ⟨j, _⟩ ≤ a ^ (d - 1 - j) * r` for `0 ≤ j ≤ d`
  have hΔ_bound : ∀ (k : ℕ) (hk : k ≤ d),
      Δ ⟨d - k, by omega⟩ ≤ a ^ (k - 1) * r := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.zero_sub, pow_zero, one_mul]
      exact le_of_eq hΔ_end
    | succ k ih =>
      intro hk
      have hk' : k ≤ d := Nat.le_of_succ_le hk
      let idx : Fin d := ⟨d - (k + 1), by omega⟩
      have hsucc : idx.succ = ⟨d - k, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      have hcast : idx.castSucc = ⟨d - (k + 1), by omega⟩ := Fin.ext rfl
      have hs := hstep idx
      rw [hcast, hsucc] at hs
      have hρi := hρ_le idx
      rw [hsucc] at hρi
      have hprev := ih hk'
      cases k with
      | zero =>
        have hlast : idx.1 = d - 1 := rfl
        simp only [hlast, ↓reduceIte, sub_self, zero_mul] at hs
        have hprev' : Δ ⟨d - 0, by omega⟩ ≤ r := by
          simpa [Nat.zero_sub, pow_zero, one_mul] using hprev
        simp only [Nat.sub_self, pow_zero, one_mul]
        linarith
      | succ k' =>
        have hnotlast : idx.1 ≠ d - 1 := by dsimp [idx]; omega
        simp only [hnotlast, ↓reduceIte] at hs
        have hmul : (a - 1) * ρ idx ≤ (a - 1) * Δ ⟨d - (k' + 1), by omega⟩ :=
          mul_le_mul_of_nonneg_left hρi (by linarith)
        have hle1 : Δ ⟨d - (k' + 2), by omega⟩ ≤ a * Δ ⟨d - (k' + 1), by omega⟩ := by linarith
        have ha_nonneg : 0 ≤ a := by linarith
        have hle2 : a * Δ ⟨d - (k' + 1), by omega⟩ ≤ a * (a ^ k' * r) :=
          mul_le_mul_of_nonneg_left hprev ha_nonneg
        have hpow : a * (a ^ k' * r) = a ^ (k' + 1) * r := by rw [pow_succ']; ring
        simpa [Nat.succ_sub_one, hpow] using hle1.trans hle2
  -- Extract `ρ i ≤ a ^ (d - 2 - i.1) * r`
  have hρ_bound : ∀ i : Fin d, ρ i ≤ a ^ (d - 2 - i.1) * r := by
    intro i
    have hbi := hΔ_bound (d - (i.1 + 1)) (by omega)
    have heq : (⟨d - (d - (i.1 + 1)), by omega⟩ : Fin (d + 1)) = i.succ :=
      Fin.ext (by simp; omega)
    rw [heq] at hbi
    have hexp : d - (i.1 + 1) - 1 = d - 2 - i.1 := by omega
    rw [hexp] at hbi
    exact (hρ_le i).trans hbi
  refine ⟨hρ_bound, ?_⟩
  -- Sum `(a_i - 1) * ρ_i` over `i : Fin d`
  calc
    ∑ i : Fin d, ((if i.1 = d - 1 then 1 else a) - 1) * ρ i
      ≤ ∑ i : Fin d, ((if i.1 = d - 1 then 1 else a) - 1) * (a ^ (d - 2 - i.1) * r) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · simp
          · exact mul_le_mul_of_nonneg_left (hρ_bound i) (by linarith)
    _ = ((a - 1) * ∑ k ∈ Finset.range (d - 1), a ^ k) * r := by
          -- Drop `i = d - 1` (zero term) and reindex `i ↦ d - 2 - i`
          rw [Finset.mul_sum, Finset.sum_mul]
          let lastF : Fin d := ⟨d - 1, by omega⟩
          have hdrop : ∑ i : Fin d,
              ((if i.1 = d - 1 then 1 else a) - 1) * (a ^ (d - 2 - i.1) * r) =
              ∑ i ∈ Finset.univ.erase lastF, (a - 1) * a ^ (d - 2 - i.1) * r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastF)]
            have hlast0 : ((if lastF.1 = d - 1 then 1 else a) - 1) *
                (a ^ (d - 2 - lastF.1) * r) = 0 := by simp [lastF]
            rw [hlast0, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i.1 ≠ d - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            simp only [hne, ↓reduceIte]; ring
          rw [hdrop]
          refine Finset.sum_bij (fun i _ => d - 2 - i.1) ?_ ?_ ?_ ?_
          · intro i hi
            have hne : i.1 ≠ d - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            rw [Finset.mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 : i₁.1 ≠ d - 1 := fun h => (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
            have h2 : i₂.1 ≠ d - 1 := fun h => (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
            exact Fin.ext (by omega)
          · intro k hk
            rw [Finset.mem_range] at hk
            refine ⟨⟨d - 2 - k, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp [lastF] at this; omega, Finset.mem_univ _⟩,
              by dsimp; omega⟩
          · intro _ _; ring
    _ = (a ^ (d - 1) - 1) * r := by rw [geom_sum_real_mul_sub_one a (d - 1)]

/-- **Conditional Entropy Comparison Inequality (`96X §5.1`):**
From `H(p_hat | u) ≥ N (n - ρ) - δ r`, `H(p | u) ≤ n - ρ`, and
`H(p_hat | u) - H(p | u) ≤ (N - 1)(n - ρ) - (N - 1) E[b'] - E[t]`, we conclude
`(N - 1) E[b'] + E[t] ≤ δ r`. -/
theorem entropy_comparison_bound {N n ρ δ r H_hat H_p Eb' Et : ℝ}
    (hHat : N * (n - ρ) - δ * r ≤ H_hat)
    (hP : H_p ≤ n - ρ)
    (hUpper : H_hat - H_p ≤ (N - 1) * (n - ρ) - (N - 1) * Eb' - Et) :
    (N - 1) * Eb' + Et ≤ δ * r := by
  linarith

/-- The master lifting ratio of `96X §5.1` equation (3):
`masterRatio d W = (∑_{i = 0}^{d - 1} (2^{d - i} - 1) a^{d - 2 - i}) / (1 - 2^d (a^{d - 1} - 1))`
where `a = (W / (W - 1))^d`. -/
noncomputable def masterRatio (d W : ℕ) : ℝ :=
  let a : ℝ := ((W : ℝ) / ((W : ℝ) - 1)) ^ d
  let δ : ℝ := (2 : ℝ) ^ d * (a ^ (d - 1) - 1)
  (∑ i : Fin d, ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) * a ^ (d - 2 - i.1)) / (1 - δ)

/-- **Master Ratio Inequality (3) (`96X §5.1`):**
For any extremal ratio `C ≥ 1` attaining `P = C * r` (`r > 0`) on a `d`-linear map whose
triangular lifting satisfies `ρ_i ≤ a^{d - 2 - i} r`, `(2^d - 1) E[b'] + E[t] ≤ δ r` (`δ < 1`),
and partition budget `C r ≤ ∑_i (2^{d - i} - 1) ρ_i + (2^d - 1) E[b'] + C E[t]`,
we have `C ≤ masterRatio d W`. -/
theorem masterRatio_ineq {d W : ℕ} {C r Eb' Et : ℝ} (ρ : Fin d → ℝ)
    (hC : 1 ≤ C) (hr : 0 < r) (hEb' : 0 ≤ Eb')
    (hδ_lt : (2 : ℝ) ^ d * ((((W : ℝ) / ((W : ℝ) - 1)) ^ d) ^ (d - 1) - 1) < 1)
    (hρ : ∀ i : Fin d, ρ i ≤ (((W : ℝ) / ((W : ℝ) - 1)) ^ d) ^ (d - 2 - i.1) * r)
    (hcomp : ((2 : ℝ) ^ d - 1) * Eb' + Et ≤
      ((2 : ℝ) ^ d * ((((W : ℝ) / ((W : ℝ) - 1)) ^ d) ^ (d - 1) - 1)) * r)
    (hbudget : C * r ≤
      (∑ i : Fin d, ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) * ρ i) + ((2 : ℝ) ^ d - 1) * Eb' + C * Et) :
    C ≤ masterRatio d W := by
  set a : ℝ := ((W : ℝ) / ((W : ℝ) - 1)) ^ d
  set δ : ℝ := (2 : ℝ) ^ d * (a ^ (d - 1) - 1)
  set S : ℝ := ∑ i : Fin d, ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) * a ^ (d - 2 - i.1)
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hN1_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ d - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    linarith
  have hsum_le : ∑ i : Fin d, ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) * ρ i ≤ S * r := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcoeff : (0 : ℝ) ≤ ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (hρ i) hcoeff
    linarith
  have hextra_le : ((2 : ℝ) ^ d - 1) * Eb' + C * Et ≤ C * (δ * r) := by
    have h1 : ((2 : ℝ) ^ d - 1) * Eb' ≤ C * (((2 : ℝ) ^ d - 1) * Eb') :=
      le_mul_of_one_le_left (mul_nonneg hN1_nonneg hEb') hC
    have h2 : C * (((2 : ℝ) ^ d - 1) * Eb' + Et) ≤ C * (δ * r) :=
      mul_le_mul_of_nonneg_left hcomp (by linarith)
    linarith
  have hCr : C * r ≤ S * r + C * (δ * r) := by linarith
  have hfac : (1 - δ) * C * r ≤ S * r := by linarith
  have hcancel : (1 - δ) * C ≤ S := le_of_mul_le_mul_right hfac hr
  unfold masterRatio
  change C ≤ S / (1 - δ)
  rw [le_div_iff₀ h1mδ_pos]
  linarith

end Part2_TriangularLiftingAndSquareZero

/-! ============================================================================================
## Part III (`96X §§5.2–5.3`): Extension Descent, Hermite Jets, `< 87,676`, & All-Arity `9^d` Bounds
============================================================================================ -/

section Part3_ExtensionDescentAndHermiteJets

/-! ### 3A. Field-Extension Multiplication Rank `R(s, m)` & Extension Descent -/

/-- A rank-`R` multiplication formula for multiplying `s` elements of an `F`-algebra `E`:
`∏_{j : Fin s} x_j = ∑_{k : Fin R} (∏_{j : Fin s} λ k j (x_j)) • w k`. -/
def HasMulDecomp (F E : Type*) [CommSemiring F] [CommSemiring E] [Algebra F E]
    (s R : ℕ) : Prop :=
  ∃ (lam : Fin R → Fin s → (E →ₗ[F] F)) (w : Fin R → E),
    ∀ x : Fin s → E, ∏ j : Fin s, x j = ∑ k : Fin R, (∏ j : Fin s, lam k j (x j)) • w k

/-- Coordinate `d`-linear map over `R` induced by a tensor table `T : (∀ i, Fin (n i)) → Fin out → R`. -/
def coordMMap (R : Type*) [CommSemiring R] {d out : ℕ} {n : Fin d → ℕ}
    (T : (∀ i : Fin d, Fin (n i)) → Fin out → R) :
    MMap R (fun i : Fin d => Fin (n i) → R) (Fin out → R) where
  toFun x c := ∑ α : ∀ i : Fin d, Fin (n i), T α c * ∏ i : Fin d, x i (α i)
  map_update_add' x i v₁ v₂ := by
    funext c
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hprod : ∀ v : Fin (n i) → R,
        ∏ j : Fin d, Function.update x i v j (α j) =
          v (α i) * ∏ j ∈ Finset.univ.erase i, x j (α j) := fun v => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hprod (v₁ + v₂), hprod v₁, hprod v₂, Pi.add_apply]
    ring
  map_update_smul' x i s v := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hprod : ∀ u : Fin (n i) → R,
        ∏ j : Fin d, Function.update x i u j (α j) =
          u (α i) * ∏ j ∈ Finset.univ.erase i, x j (α j) := fun u => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hprod (s • v), hprod v, Pi.smul_apply, smul_eq_mul]
    ring

/-- Base-change extension of a coordinate tensor `T` from `F` to an `F`-algebra `E`. -/
def extendTensor (F E : Type*) [CommSemiring F] [CommSemiring E] [Algebra F E]
    {d out : ℕ} {n : Fin d → ℕ}
    (T : (∀ i : Fin d, Fin (n i)) → Fin out → F) :
    (∀ i : Fin d, Fin (n i)) → Fin out → E :=
  fun α c => algebraMap F E (T α c)

/-- **Extension Descent — Analytic Rank Bound (`96X §5.2`):**
For a degree-`m` finite field extension `E / F` with an `s`-factor multiplication formula of
rank `R`, extending a `d`-linear map (`d ≥ 1`) to `E` satisfies:
`zeroProb_F(M)^R ≤ zeroProb_E(M_ext)` and `analyticRank E M_ext ≤ (R / m) * analyticRank F M`. -/
theorem zeroProb_pow_le_zeroProb_extend {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq F] [DecidableEq E]
    {d out R : ℕ} {n : Fin d → ℕ}
    (T : (∀ i : Fin d, Fin (n i)) → Fin out → F)
    (hmul : HasMulDecomp F E d R) :
    zeroProb (coordMMap F T) ^ R ≤ zeroProb (coordMMap E (extendTensor F E T)) := by
  classical
  obtain ⟨lam, w, hlam⟩ := hmul
  -- For each `k : Fin R`, form the linear restriction `G_k(x) = M_F (fun i a => lam k i (x i a))`
  let φ : Fin R → ∀ i : Fin d, (Fin (n i) → E) →ₗ[F] (Fin (n i) → F) := fun k i =>
    { toFun := fun v a => lam k i (v a)
      map_add' := fun v₁ v₂ => funext fun a => (lam k i).map_add (v₁ a) (v₂ a)
      map_smul' := fun s v => funext fun a => (lam k i).map_smul s (v a) }
  let G : Fin R → MMap F (fun i : Fin d => Fin (n i) → E) (Fin out → F) := fun k =>
    (coordMMap F T).compLinearMap (φ k)
  -- Key expansion identity: `M_ext x c = ∑ k, (G k x c) • w k`
  have hexpand : ∀ (x : ∀ i : Fin d, Fin (n i) → E) (c : Fin out),
      coordMMap E (extendTensor F E T) x c = ∑ k : Fin R, (G k x c) • w k := by
    intro x c
    change ∑ α : ∀ i : Fin d, Fin (n i), algebraMap F E (T α c) * ∏ i : Fin d, x i (α i) =
      ∑ k : Fin R, (∑ α : ∀ i : Fin d, Fin (n i), T α c * ∏ i : Fin d, lam k i (x i (α i))) • w k
    calc
      ∑ α : ∀ i : Fin d, Fin (n i), algebraMap F E (T α c) * ∏ i : Fin d, x i (α i)
        = ∑ α : ∀ i : Fin d, Fin (n i),
            algebraMap F E (T α c) * ∑ k : Fin R, (∏ i : Fin d, lam k i (x i (α i))) • w k := by
            refine Finset.sum_congr rfl fun α _ => by rw [hlam (fun i => x i (α i))]
      _ = ∑ α : ∀ i : Fin d, Fin (n i), ∑ k : Fin R,
            (T α c * ∏ i : Fin d, lam k i (x i (α i))) • w k := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Algebra.smul_def, smul_smul]
      _ = ∑ k : Fin R, ∑ α : ∀ i : Fin d, Fin (n i),
            (T α c * ∏ i : Fin d, lam k i (x i (α i))) • w k := Finset.sum_comm
      _ = ∑ k : Fin R,
            (∑ α : ∀ i : Fin d, Fin (n i), T α c * ∏ i : Fin d, lam k i (x i (α i))) • w k := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_smul.symm
  -- Simultaneous vanishing of all `G k` forces `M_ext x = 0`
  have hsub : Finset.univ.filter (fun x : ∀ i : Fin d, Fin (n i) → E =>
      (fun k : (Finset.univ : Finset (Fin R)) => G k.1 x) = 0) ⊆
      Finset.univ.filter (fun x : ∀ i : Fin d, Fin (n i) → E =>
        coordMMap E (extendTensor F E T) x = 0) := by
    intro x hx
    have hG0 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, funext fun c => ?_⟩
    rw [hexpand x c]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : G k x = 0 := congrFun hG0 ⟨k, Finset.mem_univ k⟩
    rw [hk, Pi.zero_apply, zero_smul]
  have hstep1 : zeroProb (coordMMap F T) ^ R ≤ ∏ k : Fin R, zeroProb (G k) := by
    have : zeroProb (coordMMap F T) ^ R = ∏ _k : Fin R, zeroProb (coordMMap F T) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [this]
    have hle_fin : ∀ s : Finset (Fin R),
        ∏ _k ∈ s, zeroProb (coordMMap F T) ≤ ∏ k ∈ s, zeroProb (G k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (zeroProb_le_compLinearMap (coordMMap F T) (φ a)) ih
          (Finset.prod_nonneg fun _ _ => zeroProb_nonneg _) (zeroProb_nonneg _)
    exact hle_fin Finset.univ
  have hstep2 := prod_zeroProb_le_zeroProb_tuple (Finset.univ : Finset (Fin R)) G
  have hstep3 : zeroProb (fun x : ∀ i : Fin d, Fin (n i) → E =>
      (fun k : (Finset.univ : Finset (Fin R)) => G k.1 x)) ≤
      zeroProb (coordMMap E (extendTensor F E T)) := by
    unfold zeroProb
    have hcard := Finset.card_le_card hsub
    gcongr
  exact hstep1.trans (hstep2.trans hstep3)

theorem analyticRank_extend_le {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq F] [DecidableEq E]
    {d out R m : ℕ} (hd : 1 ≤ d) (hm : Module.finrank F E = m) (hm_pos : 1 ≤ m)
    {n : Fin d → ℕ} (T : (∀ i : Fin d, Fin (n i)) → Fin out → F)
    (hmul : HasMulDecomp F E d R) :
    analyticRank E (coordMMap E (extendTensor F E T)) ≤
      (R : ℝ) * analyticRank F (coordMMap F T) / (m : ℝ) := by
  have hcardE : (Fintype.card E : ℝ) = (Fintype.card F : ℝ) ^ m := by
    have hnat : Fintype.card E = Fintype.card F ^ m := by
      rw [← hm]; exact Module.card_eq_pow_finrank
    exact_mod_cast hnat
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := card_field_real_gt_one F
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hz_pos : 0 < zeroProb (coordMMap F T) := zeroProb_multilinear_pos hd (coordMMap F T)
  have hz_ext_pos : 0 < zeroProb (coordMMap E (extendTensor F E T)) :=
    zeroProb_multilinear_pos hd (coordMMap E (extendTensor F E T))
  have hpow_le := zeroProb_pow_le_zeroProb_extend T hmul
  have hlog_le : Real.log (zeroProb (coordMMap F T) ^ R) ≤
      Real.log (zeroProb (coordMMap E (extendTensor F E T))) :=
    Real.log_le_log (pow_pos hz_pos R) hpow_le
  rw [Real.log_pow] at hlog_le
  unfold analyticRank Real.logb
  rw [hcardE, Real.log_pow]
  have hden_pos : 0 < (m : ℝ) * Real.log (Fintype.card F : ℝ) := mul_pos hm_rpos hlogq_pos
  have hdiv : ((R : ℝ) * Real.log (zeroProb (coordMMap F T))) /
      ((m : ℝ) * Real.log (Fintype.card F : ℝ)) ≤
      Real.log (zeroProb (coordMMap E (extendTensor F E T))) /
      ((m : ℝ) * Real.log (Fintype.card F : ℝ)) :=
    div_le_div_of_nonneg_right hlog_le (le_of_lt hden_pos)
  have hrew : (R : ℝ) * -(Real.log (zeroProb (coordMMap F T)) / Real.log (Fintype.card F : ℝ)) / (m : ℝ) =
      -((R : ℝ) * Real.log (zeroProb (coordMMap F T)) / ((m : ℝ) * Real.log (Fintype.card F : ℝ))) := by
    ring
  rw [hrew]
  linarith

/-- **Partition-Rank Restriction Back (`96X §5.2`):**
Restricting a size-`P'` partition decomposition of `M_ext` over a degree-`m` extension `E / F`
back to the base field `F` expands each term by at most `m` (expanding its scalar factor in an
`F`-basis of `E` and projecting outputs back via an `F`-linear section `π : E →ₗ[F] F`),
yielding `HasPartitionRank M (m * P')`. -/
theorem hasPartitionRank_restrict_of_extend {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d out P' m : ℕ} (hm : Module.finrank F E = m) (hm_pos : 1 ≤ m) {n : Fin d → ℕ}
    (T : (∀ i : Fin d, Fin (n i)) → Fin out → F)
    (hP' : HasPartitionRank (coordMMap E (extendTensor F E T)) P') :
    HasPartitionRank (coordMMap F T) (m * P') := by
  classical
  obtain ⟨t, ht⟩ := hP'
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  let B : Module.Basis (Fin m) F E := (Module.finBasis F E).reindex (finCongr hm)
  -- Obtain an `F`-linear left inverse `π : E →ₗ[F] F` to `algebraMap F E`
  have hinj : (Algebra.linearMap F E).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap F E).injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E) hinj
  have hπ_alg : ∀ c : F, π (algebraMap F E c) = c := fun c =>
    congrArg (fun f : F →ₗ[F] F => f c) hπ
  -- Embedding of base vectors `(Fin k → F) →ₗ[F] (Fin k → E)`
  let emb : ∀ i : Fin d, (Fin (n i) → F) →ₗ[F] (Fin (n i) → E) := fun i =>
    { toFun := fun v a => algebraMap F E (v a)
      map_add' := fun v₁ v₂ => funext fun a => map_add _ _ _
      map_smul' := fun s v => funext fun a => by
        simp [Algebra.smul_def] }
  -- Reindex `Fin (m * P') ≃ Fin P' × Fin m`
  let eIdx : Fin (m * P') ≃ Fin P' × Fin m :=
    (finProdFinEquiv (m := m) (n := P')).symm.trans (Equiv.prodComm (Fin m) (Fin P'))
  -- For each `(k, l) : Fin P' × Fin m`, build the restricted `F`-partition term
  let mkTerm : Fin P' → Fin m → PartitionTerm F (fun i => Fin (n i) → F) (Fin out → F) :=
    fun k l =>
      let scF : MMap F (fun i : (t k).S => Fin (n i.1) → F) F :=
        ((B.coord l).compMultilinearMap
          (((t k).scalar.restrictScalars F).compLinearMap (fun i => emb i.1)))
      let projL : (Fin out → E) →ₗ[F] (Fin out → F) :=
        { toFun := fun w c => π (B l * w c)
          map_add' := fun w₁ w₂ => funext fun c => by rw [Pi.add_apply, mul_add, map_add]; rfl
          map_smul' := fun s w => funext fun c => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have : B l * (s • w c) = s • (B l * w c) := by rw [mul_smul_comm]
            rw [this, map_smul, smul_eq_mul] }
      let vecF : MMap F (fun i : {i : Fin d // i ∉ (t k).S} => Fin (n i.1) → F) (Fin out → F) :=
        projL.compMultilinearMap
          (((t k).vec.restrictScalars F).compLinearMap (fun i => emb i.1))
      { S := (t k).S
        S_nonempty := (t k).S_nonempty
        scalar := scF
        vec := vecF }
  refine ⟨fun idx => mkTerm (eIdx idx).1 (eIdx idx).2, ?_⟩
  ext x c
  -- Compute `coordMMap E (extendTensor F E T) (fun i => emb i (x i)) c` in two ways
  have hext_val : coordMMap E (extendTensor F E T) (fun i => emb i (x i)) c =
      algebraMap F E (coordMMap F T x c) := by
    change ∑ α : ∀ i : Fin d, Fin (n i), algebraMap F E (T α c) * ∏ i : Fin d, algebraMap F E (x i (α i)) =
      algebraMap F E (∑ α : ∀ i : Fin d, Fin (n i), T α c * ∏ i : Fin d, x i (α i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => by rw [map_mul, map_prod]
  have hbase : coordMMap F T x c = π (coordMMap E (extendTensor F E T) (fun i => emb i (x i)) c) := by
    rw [hext_val, hπ_alg]
  rw [hbase, ht, sum_apply, Finset.sum_apply, map_sum]
  -- Match LHS `∑ k, π ((t k) (emb x) c)` with RHS `∑ idx, (mkTerm (eIdx idx).1 (eIdx idx).2) x c`
  rw [sum_apply, Finset.sum_apply]
  symm
  rw [Fintype.sum_equiv eIdx _ (fun p : Fin P' × Fin m => (mkTerm p.1 p.2).toMultilinearMap x c)
    (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ∑ l : Fin m, (B.repr ((t k).scalar (fun i => emb i.1 (x i.1))) l) *
      π (B l * (t k).vec (fun i => emb i.1 (x i.1)) c) =
    π (((t k).scalar (fun i => emb i.1 (x i.1))) * (t k).vec (fun i => emb i.1 (x i.1)) c)
  have hexp : (t k).scalar (fun i => emb i.1 (x i.1)) =
      ∑ l : Fin m, (B.repr ((t k).scalar (fun i => emb i.1 (x i.1))) l) • B l :=
    (B.sum_repr _).symm
  conv_rhs => rw [hexp, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul]

/-- **Extension Descent Scalar-`m` Cancellation Theorem (`96X §5.2`):**
Combining `analyticRank_extend_le` (`r' ≤ R r / m`) with `hasPartitionRank_restrict_of_extend`
(`P ≤ m P'`), the extension degree `m` cancels cleanly:
if `P' ≤ C_ext * r'`, then `P ≤ (R * C_ext) * r`. -/
theorem extension_descent_ratio {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq F] [DecidableEq E]
    {d out R m P' : ℕ} (hd : 1 ≤ d) (hm : Module.finrank F E = m) (hm_pos : 1 ≤ m)
    {n : Fin d → ℕ} (T : (∀ i : Fin d, Fin (n i)) → Fin out → F)
    (hmul : HasMulDecomp F E d R)
    (hP' : HasPartitionRank (coordMMap E (extendTensor F E T)) P')
    {C_ext : ℝ} (hC_nonneg : 0 ≤ C_ext)
    (hbound : (P' : ℝ) ≤ C_ext * analyticRank E (coordMMap E (extendTensor F E T))) :
    (partitionRank (coordMMap F T) : ℝ) ≤
      (R : ℝ) * C_ext * analyticRank F (coordMMap F T) := by
  have hP_le : partitionRank (coordMMap F T) ≤ m * P' :=
    partitionRank_le_of_hasPartitionRank (hasPartitionRank_restrict_of_extend hm hm_pos T hP')
  have hP_real : (partitionRank (coordMMap F T) : ℝ) ≤ (m : ℝ) * (P' : ℝ) := by
    exact_mod_cast hP_le
  have hr_le := analyticRank_extend_le hd hm hm_pos T hmul
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (P' : ℝ) ≤ C_ext * ((R : ℝ) * analyticRank F (coordMMap F T) / (m : ℝ)) :=
    hbound.trans (mul_le_mul_of_nonneg_left hr_le hC_nonneg)
  have h2 : (m : ℝ) * (P' : ℝ) ≤
      (m : ℝ) * (C_ext * ((R : ℝ) * analyticRank F (coordMMap F T) / (m : ℝ))) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
  have h3 : (m : ℝ) * (C_ext * ((R : ℝ) * analyticRank F (coordMMap F T) / (m : ℝ))) =
      (R : ℝ) * C_ext * analyticRank F (coordMMap F T) := by
    field_simp [hm_ne]
  linarith

/-! ### 3B. Algebraic & Arithmetic Place Counts (`cardMonicIrred F k`, `places k`, & `q ≥ 3` Dominance) -/

/-- Exact finite-field monic irreducible polynomials of degree `d` over `F`. -/
abbrev MonicIrred (F : Type*) [Field F] (d : ℕ) :=
  {f : Polynomial F // f.Monic ∧ Irreducible f ∧ f.natDegree = d}

/-- Every `MonicIrred F d` is finite over a finite field `F` (injecting into its `< d` coefficients). -/
noncomputable instance instFintypeMonicIrred {F : Type*} [Field F] [Fintype F] (d : ℕ) :
    Fintype (MonicIrred F d) := by
  classical
  let toCoeff : MonicIrred F d → (Fin d → F) := fun f i => f.1.coeff i.1
  have hinj : Function.Injective toCoeff := by
    intro f₁ f₂ heq
    apply Subtype.ext
    ext n
    by_cases hn : n < d
    · exact congrFun heq ⟨n, hn⟩
    · by_cases hne : n = d
      · subst hne
        have h1 : f₁.1.coeff n = 1 := by convert f₁.2.1.coeff_natDegree; exact f₁.2.2.2.symm
        have h2 : f₂.1.coeff n = 1 := by convert f₂.2.1.coeff_natDegree; exact f₂.2.2.2.symm
        rw [h1, h2]
      · have hgt : d < n := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [f₁.2.2.2]; exact hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [f₂.2.2.2]; exact hgt)]
  exact Fintype.ofInjective toCoeff hinj

/-- Exact count of finite monic irreducible polynomials of degree `d` over a finite field `F`. -/
noncomputable def cardMonicIrred (F : Type*) [Field F] [Fintype F] (d : ℕ) : ℕ :=
  Fintype.card (MonicIrred F d)

/-- Exact binary projective-line place count (`places 1 = 3` including `∞`;
for `k ≥ 2`, `k * places k = 2^k + 1 - ∑_{i ∣ k, i < k} i * places i`). -/
def places : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | k + 2 =>
      let n := k + 2
      let used := ∑ i ∈ (n.divisors.erase n).attach, i.1 * places i.1
      (2 ^ n + 1 - used) / n
termination_by k => k
decreasing_by
  have hdvd : i.1 ∣ k + 2 := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase i.2)
  have hne : i.1 ≠ k + 2 := (Finset.mem_erase.mp i.2).1
  have hle : i.1 ≤ k + 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Exact finite-irreducible count `I_q(k)` defined recursively for any `q ≥ 2`. -/
def irredCount (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let n := k + 1
      let used := ∑ i ∈ (n.divisors.erase n).attach, i.1 * irredCount q i.1
      (q ^ n - used) / n
termination_by k => k
decreasing_by
  have hdvd : i.1 ∣ k + 1 := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase i.2)
  have hne : i.1 ≠ k + 1 := (Finset.mem_erase.mp i.2).1
  have hle : i.1 ≤ k + 1 := Nat.le_of_dvd (by omega) hdvd
  omega

theorem places_succ_succ (m : ℕ) :
    places (m + 2) = (2 ^ (m + 2) + 1 - ∑ i ∈ (m + 2).divisors.erase (m + 2), i * places i) / (m + 2) := by
  rw [places]
  congr 2
  exact Finset.sum_attach _ (fun i => i * places i)

theorem irredCount_succ (q m : ℕ) :
    irredCount q (m + 1) = (q ^ (m + 1) - ∑ i ∈ (m + 1).divisors.erase (m + 1), i * irredCount q i) / (m + 1) := by
  rw [irredCount]
  congr 2
  exact Finset.sum_attach _ (fun i => i * irredCount q i)

/-- `places k` agrees with `irredCount 2 k` for all `k ≥ 2` (and `places 1 = 3 = irredCount 2 1 + 1`). -/
theorem places_eq_irredCount_two : ∀ k : ℕ, 2 ≤ k → places k = irredCount 2 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [places_succ_succ, irredCount_succ]
    have h1_mem : 1 ∈ (m + 2).divisors.erase (m + 2) :=
      Finset.mem_erase.mpr ⟨by omega, Nat.one_mem_divisors.mpr (by omega)⟩
    have hsum : ∑ i ∈ (m + 2).divisors.erase (m + 2), i * places i =
        1 + ∑ i ∈ (m + 2).divisors.erase (m + 2), i * irredCount 2 i := by
      rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h1_mem]
      have hp1 : places 1 = 3 := by rw [places]
      have hi1 : irredCount 2 1 = 2 := by rw [irredCount_succ]; simp
      have hrest : ∑ x ∈ ((m + 2).divisors.erase (m + 2)).erase 1, x * places x =
          ∑ x ∈ ((m + 2).divisors.erase (m + 2)).erase 1, x * irredCount 2 x := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1_ne : i ≠ 1 := (Finset.mem_erase.mp hi).1
        have hi_mem := Finset.mem_of_mem_erase hi
        have hi_ne : i ≠ m + 2 := (Finset.mem_erase.mp hi_mem).1
        have hdvd : i ∣ m + 2 := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hi_mem)
        have hi_pos : 0 < i := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hi_lt : i < m + 2 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hi_ne
        rw [ih i hi_lt (by omega)]
      rw [hp1, hi1, hrest]
      ring
    rw [hsum]
    have hsub : 2 ^ (m + 2) + 1 - (1 + ∑ i ∈ (m + 2).divisors.erase (m + 2), i * irredCount 2 i) =
        2 ^ (m + 2) - ∑ i ∈ (m + 2).divisors.erase (m + 2), i * irredCount 2 i := by omega
    rw [hsub]

/-- **Gauss's Necklace Identity (`96X §5.2`):**
Over EVERY finite field `F` of cardinality `q`, and every `k ≥ 1`:
`∑_{d ∣ k} d * cardMonicIrred F d = q ^ k`. -/
theorem sum_divisors_mul_cardMonicIrred (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, d * cardMonicIrred F d = Fintype.card F ^ k := by
  classical
  set q := Fintype.card F with hq_def
  have hq_gt1 : 1 < q := card_field_gt_one F
  let P : Polynomial F := Polynomial.X ^ (q ^ k) - Polynomial.X
  let E := P.SplittingField
  obtain ⟨p, hp_char⟩ := CharP.exists F
  have : CharP F p := hp_char
  obtain ⟨r, hp_prime, hq_eq⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have hq_pow : q = p ^ (r : ℕ) := by rw [hq_def, hq_eq]
  have hP_deg : P.natDegree = q ^ k := by
    have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ (q ^ k) : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      have : 2 ≤ q ^ k := le_trans (by omega : 2 ≤ q) (Nat.le_self_pow (by omega) q)
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP_ne0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg
    have : 0 < q ^ k := pow_pos (by omega) k
    omega
  have hP_deriv : P.derivative = -1 := by
    have hq_zero : ((q ^ k : ℕ) : F) = 0 := by
      have hdiv : p ∣ q ^ k := by
        rw [hq_pow, ← pow_mul]
        exact dvd_pow_self p (mul_ne_zero r.ne_zero (by omega))
      exact (CharP.cast_eq_zero_iff F p (q ^ k)).mpr hdiv
    simp [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow, hq_zero]
  have hP_sep : P.Separable := by
    rw [Polynomial.Separable]
    exact ⟨0, -1, by rw [hP_deriv]; ring⟩
  have hP_map_splits : (P.map (algebraMap F E)).Splits := Polynomial.SplittingField.splits P
  have hP_map_sep : (P.map (algebraMap F E)).Separable := hP_sep.map
  have hP_roots_card : (P.map (algebraMap F E)).roots.card = q ^ k := by
    rw [Polynomial.splits_iff_card_roots.mp hP_map_splits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, hP_deg]
  have hP_roots_nodup : (P.map (algebraMap F E)).roots.Nodup :=
    Polynomial.nodup_roots hP_map_sep
  let RootSet : Finset E := (P.map (algebraMap F E)).roots.toFinset
  have hRootSet_card : RootSet.card = q ^ k := by
    rw [Multiset.toFinset_card_of_nodup hP_roots_nodup, hP_roots_card]
  have hmem_RootSet : ∀ x : E, x ∈ RootSet ↔ x ^ (q ^ k) = x := by
    intro x
    have hPmap_ne : P.map (algebraMap F E) ≠ 0 := Polynomial.map_ne_zero hP_ne0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPmap_ne, Polynomial.IsRoot]
    simp [P, sub_eq_zero]
  let Ksub : Subfield E :=
    { carrier := {y : E | y ^ (q ^ k) = y}
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ (q ^ k) = a * b; rw [mul_pow, ha, hb]
      one_mem' := by change (1 : E) ^ (q ^ k) = 1; exact one_pow _
      add_mem' := fun {a b} ha hb => by
        change (a + b) ^ (q ^ k) = a + b
        have hpow : q ^ k = p ^ ((r : ℕ) * k) := by rw [hq_pow, ← pow_mul]
        rw [hpow, add_pow_char_pow, ← hpow, ha, hb]
      zero_mem' := by
        change (0 : E) ^ (q ^ k) = 0
        exact zero_pow (pow_ne_zero k (by omega))
      neg_mem' := fun {a} ha => by
        change (-a) ^ (q ^ k) = -a
        have hpow : q ^ k = p ^ ((r : ℕ) * k) := by rw [hq_pow, ← pow_mul]
        have h0 : (a + (-a)) ^ (q ^ k) = a ^ (q ^ k) + (-a) ^ (q ^ k) := by
          rw [hpow, add_pow_char_pow, ← hpow]
        rw [add_neg_cancel, zero_pow (pow_ne_zero k (by omega)), ha] at h0
        exact eq_neg_of_add_eq_zero_right h0.symm
      inv_mem' := fun {a} ha => by
        change a⁻¹ ^ (q ^ k) = a⁻¹
        rw [inv_pow, ha] }
  let eKsub : RootSet ≃ Ksub :=
    { toFun := fun y => ⟨y.1, (hmem_RootSet y.1).mp y.2⟩
      invFun := fun y => ⟨y.1, (hmem_RootSet y.1).mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype Ksub := Fintype.ofEquiv RootSet eKsub
  have hKsub_card : Fintype.card Ksub = q ^ k := by
    rw [Fintype.card_congr eKsub.symm, Fintype.card_coe, hRootSet_card]
  have hroot_minpoly : ∀ x ∈ RootSet,
      (minpoly F x).Monic ∧ Irreducible (minpoly F x) ∧ (minpoly F x).natDegree ∣ k := by
    intro x hx
    have hax : Polynomial.aeval x P = 0 := by
      have hxk : x ^ (q ^ k) = x := (hmem_RootSet x).mp hx
      simp [P, hxk]
    have hint : IsIntegral F x := ⟨P, by
      have hlt : (Polynomial.X : Polynomial F).degree < (Polynomial.X ^ (q ^ k) : Polynomial F).degree := by
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        have : 1 < q ^ k := one_lt_pow₀ hq_gt1 (by omega)
        exact_mod_cast this
      exact Polynomial.monic_of_degree_le (q ^ k)
        (by rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow])
        (by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self]
          have h1 : (1 : ℕ) < q ^ k := one_lt_pow₀ hq_gt1 (by omega)
          have hne : (1 : ℕ) ≠ q ^ k := by omega
          simp [Polynomial.coeff_X, hne]), hax⟩
    have hmon := minpoly.monic hint
    have hirr := minpoly.irreducible hint
    have hF_in_Ksub : ∀ c : F, algebraMap F E c ∈ Ksub := fun c => by
      change (algebraMap F E c) ^ (q ^ k) = algebraMap F E c
      rw [← map_pow]
      have hcq : ∀ m : ℕ, c ^ (q ^ m) = c := fun m => by
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ, pow_mul, ihm, hq_def, FiniteField.pow_card]
      rw [hcq k]
    let algFK : F →+* Ksub :=
      { toFun := fun c => ⟨algebraMap F E c, hF_in_Ksub c⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have : Fact (Irreducible (minpoly F x)) := ⟨hirr⟩
    let pbAdj := AdjoinRoot.powerBasis (minpoly.ne_zero hint)
    let : Fintype (AdjoinRoot (minpoly F x)) :=
      Fintype.ofEquiv _ pbAdj.basis.equivFun.symm.toEquiv
    let liftK : AdjoinRoot (minpoly F x) →+* Ksub :=
      AdjoinRoot.lift algFK ⟨x, (hmem_RootSet x).mp hx⟩ (by
        apply Subtype.ext
        have : ∀ g : Polynomial F, (Polynomial.eval₂ algFK ⟨x, (hmem_RootSet x).mp hx⟩ g).1 =
            Polynomial.aeval x g := fun g => by
          induction g using Polynomial.induction_on' with
          | add g₁ g₂ h₁ h₂ => simp [h₁, h₂]
          | monomial n a => simp [algFK]
        rw [this, minpoly.aeval]; rfl)
    let : Algebra (AdjoinRoot (minpoly F x)) Ksub := liftK.toAlgebra
    have hcard_adj : Fintype.card (AdjoinRoot (minpoly F x)) = q ^ (minpoly F x).natDegree := by
      have hfin : Module.finrank F (AdjoinRoot (minpoly F x)) = (minpoly F x).natDegree := by
        rw [pbAdj.finrank, AdjoinRoot.powerBasis_dim]
      rw [Module.card_eq_pow_finrank (K := F), hfin]
    have hcard_Ksub_pow : Fintype.card Ksub =
        Fintype.card (AdjoinRoot (minpoly F x)) ^ Module.finrank (AdjoinRoot (minpoly F x)) Ksub :=
      Module.card_eq_pow_finrank
    rw [hKsub_card, hcard_adj, ← pow_mul] at hcard_Ksub_pow
    have heq_exp : k = (minpoly F x).natDegree * Module.finrank (AdjoinRoot (minpoly F x)) Ksub :=
      Nat.pow_right_injective hq_gt1 hcard_Ksub_pow
    exact ⟨hmon, hirr, ⟨Module.finrank (AdjoinRoot (minpoly F x)) Ksub, heq_exp⟩⟩
  have hirred_dvd_P : ∀ (d : ℕ) (hd : d ∈ k.divisors) (f : MonicIrred F d), f.1 ∣ P := by
    intro d hd f
    have hdvd_k : d ∣ k := Nat.dvd_of_mem_divisors hd
    obtain ⟨t, ht⟩ := hdvd_k
    have : Fact (Irreducible f.1) := ⟨f.2.2.1⟩
    let K := AdjoinRoot f.1
    let pbK := AdjoinRoot.powerBasis f.2.1.ne_zero
    have hfinK : Module.finrank F K = d := by
      rw [pbK.finrank, AdjoinRoot.powerBasis_dim, f.2.2.2]
    let : Fintype K := Fintype.ofEquiv _ pbK.basis.equivFun.symm.toEquiv
    have hcardK : Fintype.card K = q ^ d := by
      rw [Module.card_eq_pow_finrank (K := F), hfinK]
    have hpow_root : (AdjoinRoot.root f.1) ^ (q ^ k) = AdjoinRoot.root f.1 := by
      have hstep : ∀ m : ℕ, (AdjoinRoot.root f.1) ^ ((q ^ d) ^ m) = AdjoinRoot.root f.1 := fun m => by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_mul, ihm, ← hcardK, FiniteField.pow_card]
      rw [ht, pow_mul]
      exact hstep t
    have haeval : Polynomial.aeval (AdjoinRoot.root f.1) P = 0 := by
      simp [P, hpow_root]
    have hmin : minpoly F (AdjoinRoot.root f.1) = f.1 := by
      have hfroot : Polynomial.aeval (AdjoinRoot.root f.1) f.1 = 0 := AdjoinRoot.eval₂_root f.1
      have hdiv1 : minpoly F (AdjoinRoot.root f.1) ∣ f.1 := minpoly.dvd F (AdjoinRoot.root f.1) hfroot
      have hint_r : IsIntegral F (AdjoinRoot.root f.1) := ⟨f.1, f.2.1, hfroot⟩
      exact Polynomial.eq_of_monic_of_associated (minpoly.monic hint_r) f.2.1
        ((minpoly.irreducible hint_r).associated_of_dvd f.2.2.1 hdiv1)
    rw [← hmin]
    exact minpoly.dvd F (AdjoinRoot.root f.1) haeval
  have hfiber_card : ∀ (d : ℕ) (hd : d ∈ k.divisors) (f : MonicIrred F d),
      (RootSet.filter (fun x => minpoly F x = f.1)).card = d := by
    intro d hd f
    have hdvdP := hirred_dvd_P d hd f
    have hdvd_map : f.1.map (algebraMap F E) ∣ P.map (algebraMap F E) :=
      Polynomial.map_dvd (algebraMap F E) hdvdP
    have hf_splits : (f.1.map (algebraMap F E)).Splits :=
      Polynomial.Splits.of_dvd hP_map_splits (Polynomial.map_ne_zero hP_ne0) hdvd_map
    have hf_sep : (f.1.map (algebraMap F E)).Separable :=
      (PerfectField.separable_of_irreducible f.2.2.1).map
    have hf_roots_card : (f.1.map (algebraMap F E)).roots.card = d := by
      rw [Polynomial.splits_iff_card_roots.mp hf_splits,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, f.2.2.2]
    have hf_nodup : (f.1.map (algebraMap F E)).roots.Nodup := Polynomial.nodup_roots hf_sep
    have hset_eq : RootSet.filter (fun x => minpoly F x = f.1) =
        (f.1.map (algebraMap F E)).roots.toFinset := by
      ext x
      rw [Finset.mem_filter]
      conv_rhs =>
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero f.2.1.ne_zero),
          Polynomial.IsRoot]
      constructor
      · rintro ⟨_, hmin⟩
        rw [← hmin, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact minpoly.aeval F x
      · intro hroot
        have hfx : Polynomial.aeval x f.1 = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hroot
        have hxRoot : x ∈ RootSet := by
          have hPx : Polynomial.aeval x P = 0 := by
            rcases hdvdP with ⟨g, hg⟩
            have h1 : Polynomial.aeval x P = Polynomial.aeval x (f.1 * g) :=
              congrArg (Polynomial.aeval x) hg
            rw [h1, map_mul, hfx, zero_mul]
          have hxk : x ^ (q ^ k) = x := by
            simp only [P, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at hPx
            exact hPx
          exact (hmem_RootSet x).mpr hxk
        have hdiv : minpoly F x ∣ f.1 := minpoly.dvd F x hfx
        obtain ⟨hmon_m, hirr_m, _⟩ := hroot_minpoly x hxRoot
        have hmin_eq : minpoly F x = f.1 :=
          Polynomial.eq_of_monic_of_associated hmon_m f.2.1 (hirr_m.associated_of_dvd f.2.2.1 hdiv)
        exact ⟨hxRoot, hmin_eq⟩
    rw [hset_eq, Multiset.toFinset_card_of_nodup hf_nodup, hf_roots_card]
  have hpart : RootSet.card =
      ∑ d ∈ k.divisors, ∑ f : MonicIrred F d, (RootSet.filter (fun x => minpoly F x = f.1)).card := by
    have h1 : RootSet.card =
        ∑ d ∈ k.divisors, (RootSet.filter (fun x => (minpoly F x).natDegree = d)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hx
          obtain ⟨_, _, hdvd⟩ := hroot_minpoly x hx
          exact ⟨(minpoly F x).natDegree, Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      · intro d₁ _ d₂ _ hne
        exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
    rw [h1]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hdeg⟩
        obtain ⟨hmon, hirr, _⟩ := hroot_minpoly x hx
        exact ⟨⟨minpoly F x, hmon, hirr, hdeg⟩, hx, rfl⟩
      · rintro ⟨f, hx, hmin⟩
        exact ⟨hx, by rw [hmin, f.2.2.2]⟩
    · intro f₁ _ f₂ _ hne
      exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (Subtype.ext (h1.symm.trans h2))
  rw [← hRootSet_card, hpart]
  refine Finset.sum_congr rfl fun d hd => ?_
  calc
    d * cardMonicIrred F d
      = ∑ _f : MonicIrred F d, d := by
          unfold cardMonicIrred
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = ∑ f : MonicIrred F d, (RootSet.filter (fun x => minpoly F x = f.1)).card :=
          Finset.sum_congr rfl fun f _ => (hfiber_card d hd f).symm

/-- Exact equality `cardMonicIrred F k = irredCount (Fintype.card F) k` for every finite field `F`
and every `k ≥ 1`. -/
theorem cardMonicIrred_eq_irredCount (F : Type*) [Field F] [Fintype F] :
    ∀ k : ℕ, 1 ≤ k → cardMonicIrred F k = irredCount (Fintype.card F) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [irredCount_succ]
    have hgauss := sum_divisors_mul_cardMonicIrred F hk
    have hmem : m + 1 ∈ (m + 1).divisors := Nat.mem_divisors_self (m + 1) (by omega)
    rw [← Finset.add_sum_erase _ _ hmem] at hgauss
    have hprev : ∑ i ∈ (m + 1).divisors.erase (m + 1), i * cardMonicIrred F i =
        ∑ i ∈ (m + 1).divisors.erase (m + 1), i * irredCount (Fintype.card F) i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdvd : i ∣ m + 1 := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hi)
      have hne : i ≠ m + 1 := (Finset.mem_erase.mp hi).1
      have hlt : i < m + 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
      have hpos : 1 ≤ i := Nat.pos_of_dvd_of_pos hdvd (by omega)
      rw [ih i hlt hpos]
    rw [hprev] at hgauss
    have hsub : (m + 1) * cardMonicIrred F (m + 1) =
        Fintype.card F ^ (m + 1) - ∑ i ∈ (m + 1).divisors.erase (m + 1), i * irredCount (Fintype.card F) i := by
      omega
    rw [← hsub, Nat.mul_div_cancel_left _ (by omega)]

/-- Exact divisibility for `places k` (`k ≥ 2`): `k * places k + ∑_{i ∣ k, i < k} i * places i = 2^k + 1`. -/
theorem mul_places_add_used_eq {k : ℕ} (hk : 2 ≤ k) :
    k * places k + ∑ i ∈ k.divisors.erase k, i * places i = 2 ^ k + 1 := by
  have hgauss := sum_divisors_mul_cardMonicIrred (ZMod 2) (by omega : 1 ≤ k)
  rw [ZMod.card] at hgauss
  have hmem : k ∈ k.divisors := Nat.mem_divisors_self k (by omega)
  rw [← Finset.add_sum_erase _ _ hmem] at hgauss
  have h1_mem : 1 ∈ k.divisors.erase k := Finset.mem_erase.mpr ⟨by omega, Nat.one_mem_divisors.mpr (by omega)⟩
  have heq_k : cardMonicIrred (ZMod 2) k = places k := by
    rw [cardMonicIrred_eq_irredCount (ZMod 2) k (by omega), ZMod.card, places_eq_irredCount_two k hk]
  have hsum : ∑ i ∈ k.divisors.erase k, i * places i =
      1 + ∑ i ∈ k.divisors.erase k, i * cardMonicIrred (ZMod 2) i := by
    rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h1_mem]
    have hp1 : places 1 = 3 := by rw [places]
    have hc1 : cardMonicIrred (ZMod 2) 1 = 2 := by
      rw [cardMonicIrred_eq_irredCount (ZMod 2) 1 (le_refl 1), ZMod.card, irredCount]
      simp
    have hrest : ∑ i ∈ (k.divisors.erase k).erase 1, i * places i =
        ∑ i ∈ (k.divisors.erase k).erase 1, i * cardMonicIrred (ZMod 2) i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
      have hdvd : i ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      have hipos : 1 ≤ i := Nat.pos_of_dvd_of_pos hdvd (by omega)
      rw [cardMonicIrred_eq_irredCount (ZMod 2) i hipos, ZMod.card,
        places_eq_irredCount_two i (by omega)]
    rw [hp1, hc1, hrest]; ring
  rw [heq_k] at hgauss
  omega

/-- Geometric sum bound `∑_{i = 1}^m 2^i = 2^(m + 1) - 2`. -/
theorem sum_two_pow_Icc (m : ℕ) : ∑ i ∈ Finset.Icc 1 m, 2 ^ i = 2 ^ (m + 1) - 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hle : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ']
    omega

/-- **Binary Place Count Lower Bound (`96X §5.2`):**
For every `k ≥ 2`, `k * places k ≥ 2^(k - 1)`. -/
theorem mul_places_ge_pow {k : ℕ} (hk : 2 ≤ k) : 2 ^ (k - 1) ≤ k * places k := by
  have hgauss := sum_divisors_mul_cardMonicIrred (ZMod 2) (by omega : 1 ≤ k)
  rw [ZMod.card] at hgauss
  have hmem : k ∈ k.divisors := Nat.mem_divisors_self k (by omega)
  rw [← Finset.add_sum_erase _ _ hmem] at hgauss
  have hk_eq : cardMonicIrred (ZMod 2) k = places k := by
    rw [cardMonicIrred_eq_irredCount (ZMod 2) k (by omega), ZMod.card, places_eq_irredCount_two k hk]
  rw [hk_eq] at hgauss
  by_cases h2 : k = 2
  · subst h2
    have h1 : (2 : ℕ).divisors.erase 2 = {1} := by decide
    have hc1 : cardMonicIrred (ZMod 2) 1 = 2 := by
      rw [cardMonicIrred_eq_irredCount (ZMod 2) 1 (le_refl 1), ZMod.card, irredCount]; simp
    rw [h1, Finset.sum_singleton, one_mul, hc1] at hgauss
    omega
  · by_cases h3 : k = 3
    · subst h3
      have h1 : (3 : ℕ).divisors.erase 3 = {1} := by decide
      have hc1 : cardMonicIrred (ZMod 2) 1 = 2 := by
        rw [cardMonicIrred_eq_irredCount (ZMod 2) 1 (le_refl 1), ZMod.card, irredCount]; simp
      rw [h1, Finset.sum_singleton, one_mul, hc1] at hgauss
      omega
    · have hk4 : 4 ≤ k := by omega
      -- Every proper divisor `i` of `k` satisfies `1 ≤ i ≤ k / 2` and `i * I_2(i) ≤ 2^i`!
      have hsub : k.divisors.erase k ⊆ Finset.Icc 1 (k / 2) := by
        intro i hi
        have hne : i ≠ k := (Finset.mem_erase.mp hi).1
        have hdvd : i ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hi)
        obtain ⟨t, ht⟩ := hdvd
        have ht2 : 2 ≤ t := by
          by_contra ht1
          push Not at ht1
          have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with rfl | rfl <;> omega
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_dvd_of_pos ⟨t, ht⟩ (by omega), by
          rw [Nat.le_div_iff_mul_le (by omega)]
          have : i * 2 ≤ i * t := Nat.mul_le_mul_left i ht2
          omega⟩
      have hterm_le : ∀ i ∈ k.divisors.erase k, i * cardMonicIrred (ZMod 2) i ≤ 2 ^ i := by
        intro i hi
        have hdvd : i ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hi)
        have hipos : 1 ≤ i := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hg := sum_divisors_mul_cardMonicIrred (ZMod 2) hipos
        rw [ZMod.card] at hg
        exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self i (by omega))).trans (le_of_eq hg)
      have hused_le : ∑ i ∈ k.divisors.erase k, i * cardMonicIrred (ZMod 2) i ≤ 2 ^ (k - 1) - 2 := by
        calc
          ∑ i ∈ k.divisors.erase k, i * cardMonicIrred (ZMod 2) i
            ≤ ∑ i ∈ k.divisors.erase k, 2 ^ i := Finset.sum_le_sum hterm_le
          _ ≤ ∑ i ∈ Finset.Icc 1 (k / 2), 2 ^ i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
          _ = 2 ^ (k / 2 + 1) - 2 := sum_two_pow_Icc (k / 2)
          _ ≤ 2 ^ (k - 1) - 2 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 2
      have hpow_split : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
        omega
      omega

/-- **Finite-Field Place Dominance (`96X §5.2`):**
Every finite field `F` has at least as many places of every degree `k ≥ 1` as `𝔽₂`:
- for `k = 1`: `cardMonicIrred F 1 + 1 ≥ 3 = places 1` (including `∞`),
- for `k ≥ 2`: `cardMonicIrred F k ≥ places k`. -/
theorem cardMonicIrred_ge_places (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k) :
    places k ≤ cardMonicIrred F k := by
  set q := Fintype.card F with hq_def
  have hq2 : 2 ≤ q := card_field_gt_one F
  by_cases hqeq : q = 2
  · rw [cardMonicIrred_eq_irredCount F k (by omega), ← hq_def, hqeq, places_eq_irredCount_two k hk]
  · have hq3 : 3 ≤ q := by omega
    have hgaussF := sum_divisors_mul_cardMonicIrred F (by omega : 1 ≤ k)
    rw [← hq_def] at hgaussF
    have hmem : k ∈ k.divisors := Nat.mem_divisors_self k (by omega)
    rw [← Finset.add_sum_erase _ _ hmem] at hgaussF
    have hplaces_le_pow : k * places k ≤ 2 ^ k := by
      have hg2 := sum_divisors_mul_cardMonicIrred (ZMod 2) (by omega : 1 ≤ k)
      rw [ZMod.card] at hg2
      have hle := Finset.single_le_sum (f := fun d => d * cardMonicIrred (ZMod 2) d)
        (fun _ _ => Nat.zero_le _) hmem
      rw [cardMonicIrred_eq_irredCount (ZMod 2) k (by omega), ZMod.card,
        ← places_eq_irredCount_two k hk] at hle
      exact hle.trans (le_of_eq hg2)
    have hmul_le : k * places k ≤ k * cardMonicIrred F k := by
      by_cases h2 : k = 2
      · subst h2
        have hd : (2 : ℕ).divisors.erase 2 = {1} := by decide
        have hc1 : cardMonicIrred F 1 = q := by
          have hg1 := sum_divisors_mul_cardMonicIrred F (le_refl 1)
          simpa [hq_def] using hg1
        rw [hd, Finset.sum_singleton, one_mul, hc1] at hgaussF
        have hqsq : 2 ^ 2 + q ≤ q ^ 2 := by nlinarith
        omega
      · by_cases h3 : k = 3
        · subst h3
          have hd : (3 : ℕ).divisors.erase 3 = {1} := by decide
          have hc1 : cardMonicIrred F 1 = q := by
            have hg1 := sum_divisors_mul_cardMonicIrred F (le_refl 1)
            simpa [hq_def] using hg1
          rw [hd, Finset.sum_singleton, one_mul, hc1] at hgaussF
          have hqsq : 9 ≤ q ^ 2 := by nlinarith
          have hqcu : 2 ^ 3 + q ≤ q ^ 3 := by
            have : q ^ 3 = q * q ^ 2 := by ring
            nlinarith
          omega
        · have hk4 : 4 ≤ k := by omega
          have hsub : k.divisors.erase k ⊆ Finset.Icc 1 (k / 2) := by
            intro i hi
            have hne : i ≠ k := (Finset.mem_erase.mp hi).1
            have hdvd : i ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hi)
            obtain ⟨t, ht⟩ := hdvd
            have ht2 : 2 ≤ t := by
              by_contra ht1; push Not at ht1
              have : t = 0 ∨ t = 1 := by omega
              rcases this with rfl | rfl <;> omega
            rw [Finset.mem_Icc]
            exact ⟨Nat.pos_of_dvd_of_pos ⟨t, ht⟩ (by omega), by
              rw [Nat.le_div_iff_mul_le (by omega)]
              have : i * 2 ≤ i * t := Nat.mul_le_mul_left i ht2
              omega⟩
          have hterm_le : ∀ i ∈ k.divisors.erase k, i * cardMonicIrred F i ≤ q ^ i := by
            intro i hi
            have hdvd : i ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hi)
            have hipos : 1 ≤ i := Nat.pos_of_dvd_of_pos hdvd (by omega)
            have hg := sum_divisors_mul_cardMonicIrred F hipos
            rw [← hq_def] at hg
            exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Nat.mem_divisors_self i (by omega))).trans (le_of_eq hg)
          have hgeom : (q - 1) * ∑ i ∈ Finset.Icc 1 (k / 2), q ^ i ≤ q ^ (k / 2 + 1) := by
            have hsub_rng : Finset.Icc 1 (k / 2) ⊆ Finset.range (k / 2 + 1) := by
              intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
            calc
              (q - 1) * ∑ i ∈ Finset.Icc 1 (k / 2), q ^ i
                ≤ (q - 1) * ∑ i ∈ Finset.range (k / 2 + 1), q ^ i :=
                    Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng
                      fun _ _ _ => Nat.zero_le _)
              _ = q ^ (k / 2 + 1) - 1 := geom_sum_nat_mul_sub_one q (k / 2 + 1) (by omega)
              _ ≤ q ^ (k / 2 + 1) := Nat.sub_le _ _
          have hused_le : ∑ i ∈ k.divisors.erase k, i * cardMonicIrred F i ≤ q ^ (k - 1) := by
            have h1 : ∑ i ∈ k.divisors.erase k, i * cardMonicIrred F i ≤
                ∑ i ∈ Finset.Icc 1 (k / 2), q ^ i :=
              (Finset.sum_le_sum hterm_le).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
            have h2 : ∑ i ∈ Finset.Icc 1 (k / 2), q ^ i ≤ q ^ (k / 2 + 1) := by
              have hq1 : 1 ≤ q - 1 := by omega
              exact (Nat.le_mul_of_pos_left _ hq1).trans hgeom
            exact h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) (by omega)))
          have hpow_ge : 2 ^ k + q ^ (k - 1) ≤ q ^ k := by
            have hsplit : q ^ k = q * q ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            have h2split : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            have h2le : 2 ^ (k - 1) ≤ q ^ (k - 1) := Nat.pow_le_pow_left (by omega) (k - 1)
            have h3le : 3 * q ^ (k - 1) ≤ q * q ^ (k - 1) := Nat.mul_le_mul_right _ hq3
            omega
          omega
    exact Nat.le_of_mul_le_mul_left hmul_le (by omega)

theorem cardMonicIrred_one_add_one_ge_places (F : Type*) [Field F] [Fintype F] :
    places 1 ≤ cardMonicIrred F 1 + 1 := by
  have h1 : cardMonicIrred F 1 = Fintype.card F := by
    have hg := sum_divisors_mul_cardMonicIrred F (le_refl 1)
    simpa using hg
  have hq := card_field_gt_one F
  rw [places, h1]
  omega

/-- Exact value table for `places 1..6` (used directly in the 4-factor Hermite jet schedule). -/
theorem places_small_values :
    places 1 = 3 ∧ places 2 = 1 ∧ places 3 = 2 ∧ places 4 = 3 ∧ places 5 = 6 ∧ places 6 = 9 := by
  have h1 : places 1 = 3 := by rw [places]
  have h2 : places 2 = 1 := by
    have h := mul_places_add_used_eq (k := 2) (by omega)
    have hd : (2 : ℕ).divisors.erase 2 = {1} := by decide
    rw [hd, Finset.sum_singleton, one_mul, h1] at h; omega
  have h3 : places 3 = 2 := by
    have h := mul_places_add_used_eq (k := 3) (by omega)
    have hd : (3 : ℕ).divisors.erase 3 = {1} := by decide
    rw [hd, Finset.sum_singleton, one_mul, h1] at h; omega
  have h4 : places 4 = 3 := by
    have h := mul_places_add_used_eq (k := 4) (by omega)
    have hd : (4 : ℕ).divisors.erase 4 = {1, 2} := by decide
    rw [hd, Finset.sum_pair (by decide), one_mul, h1, h2] at h; omega
  have h5 : places 5 = 6 := by
    have h := mul_places_add_used_eq (k := 5) (by omega)
    have hd : (5 : ℕ).divisors.erase 5 = {1} := by decide
    rw [hd, Finset.sum_singleton, one_mul, h1] at h; omega
  have h6 : places 6 = 9 := by
    have h := mul_places_add_used_eq (k := 6) (by omega)
    have hd : (6 : ℕ).divisors.erase 6 = {1, 2, 3} := by decide
    rw [hd, Finset.sum_insert (by decide), Finset.sum_pair (by decide), one_mul, h1, h2, h3] at h
    omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### 3C. Algebraic Soundness of Every Multiplication-Rank Rule & Hermite Jet Interpolation -/

/-- `HasMulDecomp` is monotone in `R`: padding with zeros raises rank from `R` to `R'`. -/
theorem hasMulDecomp_mono {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {s R R' : ℕ} (h : HasMulDecomp F E s R) (hle : R ≤ R') : HasMulDecomp F E s R' := by
  obtain ⟨lam, w, hlam⟩ := h
  refine ⟨fun k => if hk : k.1 < R then lam ⟨k.1, hk⟩ else 0,
    fun k => if hk : k.1 < R then w ⟨k.1, hk⟩ else 0, fun x => ?_⟩
  rw [hlam x]
  symm
  have hlt_of_ne : ∀ (k : Fin R'),
      (∏ j : Fin s, (if hk : k.1 < R then lam ⟨k.1, hk⟩ else 0) j (x j)) •
        (if hk : k.1 < R then w ⟨k.1, hk⟩ else 0) ≠ 0 → k.1 < R := by
    intro k hk
    by_contra hge
    exact hk (by simp [hge])
  refine Finset.sum_bij_ne_zero (fun k _ hk => ⟨k.1, hlt_of_ne k hk⟩) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro k₁ _ _ k₂ _ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro r _ hr
    refine ⟨⟨r.1, Nat.lt_of_lt_of_le r.2 hle⟩, Finset.mem_univ _, ?_, by simp⟩
    simpa [r.2] using hr
  · intro k _ hk
    have hlt := hlt_of_ne k hk
    simp [hlt]

/-- Rule 1 (`s = 1`): `R(1, m) ≤ m` via any `F`-basis of `E`. -/
theorem hasMulDecomp_one_factor {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (hm_pos : 1 ≤ m) (hm : Module.finrank F E = m) : HasMulDecomp F E 1 m := by
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  let B : Module.Basis (Fin m) F E := (Module.finBasis F E).reindex (finCongr hm)
  refine ⟨fun k _ => B.coord k, fun k => B k, fun x => ?_⟩
  simp only [Fin.prod_univ_one]
  exact (B.sum_repr (x 0)).symm

/-- Rule 2 (`m = 1`): `R(s, 1) ≤ 1` for any `s` and degree-1 extension `E / F`. -/
theorem hasMulDecomp_one_deg {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hm : Module.finrank F E = 1) (s : ℕ) : HasMulDecomp F E s 1 := by
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have hsurj : Function.Surjective (Algebra.linearMap F E) := by
    have hinj := (algebraMap F E).injective
    have hfin : Module.finrank F (Algebra.linearMap F E).range = Module.finrank F E := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, hm]
    have htop := Submodule.eq_top_of_finrank_eq hfin
    intro y
    have hy : y ∈ (Algebra.linearMap F E).range := htop.symm ▸ Submodule.mem_top
    exact hy
  let eFE : F ≃ₗ[F] E := LinearEquiv.ofBijective (Algebra.linearMap F E)
    ⟨(algebraMap F E).injective, hsurj⟩
  refine ⟨fun _ _ => eFE.symm.toLinearMap, fun _ => 1, fun x => ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Algebra.smul_def,
    mul_one, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (eFE.apply_symm_apply (x j)).symm

/-- Rule 3 (Trivial basis expansion): `R(s, m) ≤ m ^ s`. -/
theorem hasMulDecomp_trivial {F E : Type*} [Field F] [Field E] [Algebra F E] {s m : ℕ}
    (hm_pos : 1 ≤ m) (hm : Module.finrank F E = m) : HasMulDecomp F E s (m ^ s) := by
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  let B : Module.Basis (Fin m) F E := (Module.finBasis F E).reindex (finCongr hm)
  let eIdx : Fin (m ^ s) ≃ (Fin s → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun k j => B.coord (eIdx k j), fun k => ∏ j : Fin s, B (eIdx k j), fun x => ?_⟩
  change ∏ j : Fin s, x j = ∑ k : Fin (m ^ s), (∏ j : Fin s, B.repr (x j) (eIdx k j)) • ∏ j : Fin s, B (eIdx k j)
  rw [Fintype.sum_equiv eIdx _ (fun α : Fin s → Fin m =>
    (∏ j : Fin s, B.repr (x j) (α j)) • ∏ j : Fin s, B (α j)) (fun _ => rfl)]
  have hexp : ∀ j : Fin s, x j = ∑ i : Fin m, (B.repr (x j) i) • B i :=
    fun j => (B.sum_repr (x j)).symm
  conv_lhs =>
    arg 2; ext j
    rw [hexp j]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]

/-- Rule 4 (Karatsuba `R(2, 2) ≤ 3`): ANY degree-2 extension `E / F` multiplies two elements
in rank 3 over `F`. -/
theorem hasMulDecomp_karatsuba {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hm : Module.finrank F E = 2) : HasMulDecomp F E 2 3 := by
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  let B : Module.Basis (Fin 2) F E := (Module.finBasis F E).reindex (finCongr hm)
  let lam : Fin 3 → Fin 2 → (E →ₗ[F] F) := fun k _ =>
    match k with
    | ⟨0, _⟩ => B.coord 0
    | ⟨1, _⟩ => B.coord 1
    | ⟨2, _⟩ => B.coord 0 + B.coord 1
  let w : Fin 3 → E := fun k =>
    match k with
    | ⟨0, _⟩ => B 0 * B 0 - B 0 * B 1
    | ⟨1, _⟩ => B 1 * B 1 - B 0 * B 1
    | ⟨2, _⟩ => B 0 * B 1
  refine ⟨lam, w, fun x => ?_⟩
  have hx0 : x 0 = (B.repr (x 0) 0) • B 0 + (B.repr (x 0) 1) • B 1 := by
    have := (B.sum_repr (x 0)).symm; rwa [Fin.sum_univ_two] at this
  have hx1 : x 1 = (B.repr (x 1) 0) • B 0 + (B.repr (x 1) 1) • B 1 := by
    have := (B.sum_repr (x 1)).symm; rwa [Fin.sum_univ_two] at this
  rw [Fin.prod_univ_two, Fin.sum_univ_three]
  simp only [Fin.prod_univ_two, lam, w, LinearMap.add_apply, Module.Basis.coord_apply]
  conv_lhs => rw [hx0, hx1]
  simp only [Algebra.smul_def, map_add, map_mul]
  ring

/-- Rule 5 (Two-group factor split): `R(a + b, m) ≤ R(a, m) * R(b, m)`. -/
theorem hasMulDecomp_split {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {a b r₁ r₂ : ℕ} (h₁ : HasMulDecomp F E a r₁) (h₂ : HasMulDecomp F E b r₂) :
    HasMulDecomp F E (a + b) (r₁ * r₂) := by
  obtain ⟨lam₁, w₁, hlam₁⟩ := h₁
  obtain ⟨lam₂, w₂, hlam₂⟩ := h₂
  let eIdx : Fin (r₁ * r₂) ≃ Fin r₁ × Fin r₂ := finProdFinEquiv.symm
  let lam : Fin (r₁ * r₂) → Fin (a + b) → (E →ₗ[F] F) := fun k j =>
    if hj : j.1 < a then lam₁ (eIdx k).1 ⟨j.1, hj⟩
    else lam₂ (eIdx k).2 ⟨j.1 - a, by omega⟩
  let w : Fin (r₁ * r₂) → E := fun k => w₁ (eIdx k).1 * w₂ (eIdx k).2
  refine ⟨lam, w, fun x => ?_⟩
  rw [Fin.prod_univ_add, hlam₁ (fun j => x (Fin.castAdd b j)),
    hlam₂ (fun j => x (Fin.natAdd a j)), Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv eIdx _ _ fun k => ?_
  rw [Fin.prod_univ_add]
  have hL : (∏ i : Fin a, lam k (Fin.castAdd b i) (x (Fin.castAdd b i))) =
      ∏ i : Fin a, lam₁ (eIdx k).1 i (x (Fin.castAdd b i)) := by
    refine Finset.prod_congr rfl fun i _ => by simp [lam, i.2]
  have hR : (∏ i : Fin b, lam k (Fin.natAdd a i) (x (Fin.natAdd a i))) =
      ∏ i : Fin b, lam₂ (eIdx k).2 i (x (Fin.natAdd a i)) := by
    refine Finset.prod_congr rfl fun i _ => by
      have hnot : ¬ (a + i.1 < a) := by omega
      simp [lam, hnot]
  rw [hL, hR]
  change ((∏ i : Fin a, lam₁ (eIdx k).1 i (x (Fin.castAdd b i))) *
      (∏ i : Fin b, lam₂ (eIdx k).2 i (x (Fin.natAdd a i)))) • (w₁ (eIdx k).1 * w₂ (eIdx k).2) =
    (∏ i : Fin a, lam₁ (eIdx k).1 i (x (Fin.castAdd b i))) • w₁ (eIdx k).1 *
      (∏ i : Fin b, lam₂ (eIdx k).2 i (x (Fin.natAdd a i))) • w₂ (eIdx k).2
  rw [smul_mul_smul_comm]

/-- Rule 6 (Tower composition): `F ⊆ K ⊆ E` multiplies multiplication-rank bounds:
`HasMulDecomp F K s r₁ → HasMulDecomp K E s r₂ → HasMulDecomp F E s (r₁ * r₂)`. -/
theorem hasMulDecomp_tower {F K E : Type*} [CommSemiring F] [CommSemiring K] [CommSemiring E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    {s r₁ r₂ : ℕ} (h₁ : HasMulDecomp F K s r₁) (h₂ : HasMulDecomp K E s r₂) :
    HasMulDecomp F E s (r₁ * r₂) := by
  obtain ⟨lam₁, u, hlam₁⟩ := h₁
  obtain ⟨lam₂, v, hlam₂⟩ := h₂
  let eIdx : Fin (r₁ * r₂) ≃ Fin r₁ × Fin r₂ := finProdFinEquiv.symm
  let lam : Fin (r₁ * r₂) → Fin s → (E →ₗ[F] F) := fun k j =>
    (lam₁ (eIdx k).1 j).comp ((lam₂ (eIdx k).2 j).restrictScalars F)
  let w : Fin (r₁ * r₂) → E := fun k => u (eIdx k).1 • v (eIdx k).2
  refine ⟨lam, w, fun x => ?_⟩
  rw [hlam₂ x]
  symm
  change ∑ k : Fin (r₁ * r₂),
      (∏ j : Fin s, lam₁ (eIdx k).1 j (lam₂ (eIdx k).2 j (x j))) • (u (eIdx k).1 • v (eIdx k).2) = _
  rw [Fintype.sum_equiv eIdx _ (fun p : Fin r₁ × Fin r₂ =>
    (∏ j : Fin s, lam₁ p.1 j (lam₂ p.2 j (x j))) • (u p.1 • v p.2)) (fun _ => rfl),
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hlam₁ (fun j => lam₂ b j (x j)), Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_assoc]

/-- Top coefficient of a product of `k` linear polynomials `∏ (a_j + b_j X)` is `∏ b_j`,
and all coefficients of degree `> k` vanish. -/
theorem coeff_prod_linear_top {R : Type*} [CommSemiring R] :
    ∀ (k : ℕ) (a b : Fin k → R),
      (∏ j : Fin k, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff k =
        ∏ j : Fin k, b j ∧
      ∀ n, k < n → (∏ j : Fin k, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff n = 0 := by
  intro k
  induction k with
  | zero =>
    intro a b
    refine ⟨by simp, fun n hn => by
      rw [Fin.prod_univ_zero, Polynomial.coeff_one]
      exact ite_eq_right_iff.mpr fun h => False.elim (by omega)⟩
  | succ k ih =>
    intro a b
    obtain ⟨htop, hgt⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
    set P := ∏ i : Fin k, (Polynomial.C (a i.succ) + Polynomial.C (b i.succ) * Polynomial.X)
    have hsplit : ∏ j : Fin (k + 1), (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X) =
        Polynomial.C (a 0) * P + Polynomial.C (b 0) * (Polynomial.X * P) := by
      rw [Fin.prod_univ_succ, add_mul, mul_assoc]
    constructor
    · rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, hgt (k + 1) (by omega), htop, mul_zero, zero_add, Fin.prod_univ_succ]
    · intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, hgt (m + 1) (by omega), hgt m (by omega), mul_zero, mul_zero, add_zero]

/-- Quadratic extension 4-factor multiplication over any field `K` with `|K| ≥ 4` costs at most `5`
(evaluating the degree-`≤ 4` product of 4 linear polynomials at 4 distinct points in `K` plus `∞`). -/
theorem hasMulDecomp_quad_four {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    (hK : 4 ≤ Fintype.card K) (hm : Module.finrank K E = 2) : HasMulDecomp K E 4 5 := by
  classical
  have : Module.Finite K E := Module.finite_of_finrank_pos (by omega)
  -- Pick 4 distinct elements `α : Fin 4 → K`
  obtain ⟨G, _, hGcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset K))
    (by simpa using hK)
  let eG : Fin 4 ≃ G := (Fintype.equivFinOfCardEq (by simp [hGcard])).symm
  let α : Fin 4 → K := fun r => (eG r).1
  have hα_inj : Function.Injective α := fun r₁ r₂ h => eG.injective (Subtype.ext h)
  -- Pick a `K`-basis `{1, γ}` of `E` (`γ ∉ range (algebraMap K E)`)
  have hnot_top : (Algebra.linearMap K E).range ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank K (Algebra.linearMap K E).range = 1 := by
      rw [LinearMap.finrank_range_of_inj (algebraMap K E).injective, Module.finrank_self]
    rw [htop, finrank_top, hm] at h1; omega
  obtain ⟨γ, hγ⟩ : ∃ γ : E, γ ∉ (Algebra.linearMap K E).range := by
    by_contra hall; push Not at hall
    exact hnot_top (Submodule.eq_top_iff'.mpr hall)
  -- `{1, γ}` is linearly independent over `K`, hence a basis of the 2-dim space `E`!
  let pair : Fin 2 → E := ![1, γ]
  have hli : LinearIndependent K pair := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hmem : γ ∈ (Algebra.linearMap K E).range := by
        refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
        change algebraMap K E (-(c 1)⁻¹ * c 0) = γ
        have hγeq : c 1 • γ = -(c 0 • (1 : E)) := eq_neg_of_add_eq_zero_right hc
        have hstep : γ = (c 1)⁻¹ • (-(c 0 • (1 : E))) := by
          rw [← hγeq, inv_smul_smul₀ h1]
        rw [hstep, smul_neg, smul_smul, Algebra.smul_def, mul_one, ← map_neg]
        congr 1; ring
      exact hγ hmem
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hc
      exact (algebraMap K E).injective (by simpa using hc)
    intro i; fin_cases i <;> assumption
  let B : Module.Basis (Fin 2) K E :=
    Module.Basis.mk hli (by
      have hfin : Module.finrank K (Submodule.span K (Set.range pair)) = Module.finrank K E := by
        rw [finrank_span_eq_card hli, Fintype.card_fin, hm]
      exact (Submodule.eq_top_of_finrank_eq hfin).ge)
  -- The linear map `eval5 : (Fin 5 → K) →ₗ[K] (Fin 5 → K)` sending coefficients `(c₀,c₁,c₂,c₃,c₄)`
  -- of a degree-≤ 4 polynomial to `(p(α 0), p(α 1), p(α 2), p(α 3), c₄)` is injective!
  let eval5 : (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
    { toFun := fun c r =>
        if hr : r.1 < 4 then ∑ t : Fin 5, c t * α ⟨r.1, hr⟩ ^ t.1 else c 4
      map_add' := fun c₁ c₂ => funext fun r => by
        simp only [Pi.add_apply]
        split_ifs
        · simp [add_mul, Finset.sum_add_distrib]
        · rfl
      map_smul' := fun s c => funext fun r => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · simp [Finset.mul_sum, mul_assoc]
        · rfl }
  have heval5_inj : eval5.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro c₁ c₂ heq
    have hdiff : eval5 (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
    set c := c₁ - c₂
    have hc4 : c 4 = 0 := by
      have := congrFun hdiff 4
      simpa [eval5] using this
    let p : Polynomial K := ∑ t : Fin 5, Polynomial.C (c t) * Polynomial.X ^ t.1
    have hp_coeff : ∀ n, p.coeff n = if h : n < 5 then c ⟨n, h⟩ else 0 := by
      intro n
      have hsumc : p.coeff n = ∑ t : Fin 5, (Polynomial.C (c t) * Polynomial.X ^ t.1).coeff n :=
        map_sum (Polynomial.lcoeff K n) (fun t : Fin 5 => Polynomial.C (c t) * Polynomial.X ^ t.1) Finset.univ
      rw [hsumc]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hn
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp
        · intro t _ ht; have : n ≠ t.1 := fun h => ht (Fin.ext h.symm); simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · refine Finset.sum_eq_zero fun t _ => ?_
        have : n ≠ t.1 := by omega
        simp [this]
    have hp_deg : ∀ n, 4 ≤ n → p.coeff n = 0 := fun n hn => by
      rw [hp_coeff]
      split_ifs with hn5
      · have hidx : (⟨n, hn5⟩ : Fin 5) = 4 := Fin.ext (by show n = 4; omega)
        rw [hidx, hc4]
      · rfl
    have hp_zero : ∀ a ∈ G, p.eval a = 0 := fun a ha => by
      let r : Fin 4 := eG.symm ⟨a, ha⟩
      have har : α r = a := by simp [α, r]
      have hsume : p.eval a = ∑ t : Fin 5, c t * a ^ t.1 := by
        have h1 : ∀ S : Finset (Fin 5),
            (∑ t ∈ S, Polynomial.C (c t) * Polynomial.X ^ t.1).eval a = ∑ t ∈ S, c t * a ^ t.1 :=
          fun S => Finset.induction_on S (by simp)
            (fun t S ht ih => by simp [Finset.sum_insert ht, ih])
        exact h1 Finset.univ
      rw [hsume, ← har]
      have hr4 : (⟨r.1, by omega⟩ : Fin 5).1 < 4 := r.2
      have h0 := congrFun hdiff ⟨r.1, by omega⟩
      simpa [eval5, hr4] using h0
    have hp0 := polynomial_eq_zero_of_eval_on_finset p hp_deg G hGcard hp_zero
    have hc0 : c = 0 := funext fun t => by
      have := congrArg (fun q : Polynomial K => q.coeff t.1) hp0
      rw [hp_coeff, Polynomial.coeff_zero] at this
      simpa [t.2] using this
    exact sub_eq_zero.mp hc0
  obtain ⟨inv5, hinv5⟩ := LinearMap.exists_leftInverse_of_injective eval5 heval5_inj
  -- Build the 5 scalar functionals `lam k j` and output vectors `w k`!
  let lam : Fin 5 → Fin 4 → (E →ₗ[K] K) := fun k _ =>
    if hk : k.1 < 4 then B.coord 0 + (α ⟨k.1, hk⟩) • B.coord 1
    else B.coord 1
  let evalGamma : (Fin 5 → K) →ₗ[K] E :=
    { toFun := fun c => ∑ t : Fin 5, c t • γ ^ t.1
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by simp [Finset.smul_sum, mul_smul] }
  let w : Fin 5 → E := fun k => evalGamma (inv5 (Pi.single k 1))
  refine ⟨lam, w, fun x => ?_⟩
  -- Write each `x j = a_j + b_j γ` via polynomial `Q_j(X) = a_j + b_j X`, product `Q = ∏ Q_j` of degree ≤ 4
  let Q : Fin 4 → Polynomial K := fun j =>
    Polynomial.C (B.repr (x j) 0) + Polynomial.C (B.repr (x j) 1) * Polynomial.X
  let Pprod : Polynomial K := ∏ j : Fin 4, Q j
  have hQ_eval_γ : ∀ j : Fin 4, Polynomial.aeval γ (Q j) = x j := fun j => by
    have hsum := (B.sum_repr (x j)).symm
    rw [Fin.sum_univ_two] at hsum
    have hB0 : B 0 = 1 := by simp [B, pair]
    have hB1 : B 1 = γ := by simp [B, pair]
    rw [hB0, hB1] at hsum
    conv_rhs => rw [hsum]
    simp only [Q, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def, mul_one]
  have hP_eval_γ : Polynomial.aeval γ Pprod = ∏ j : Fin 4, x j := by
    simp only [Pprod, map_prod, hQ_eval_γ]
  have hP_deg_le : Pprod.natDegree ≤ 4 := by
    have hQ_deg : ∀ j : Fin 4, (Q j).natDegree ≤ 1 := fun j => by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    exact (Polynomial.natDegree_prod_le Finset.univ Q).trans
      ((Finset.sum_le_sum fun j _ => hQ_deg j).trans (by simp))
  let coeffs : Fin 5 → K := fun t => Pprod.coeff t.1
  have hP_eq_sum : evalGamma coeffs = ∏ j : Fin 4, x j := by
    rw [← hP_eval_γ]
    change ∑ t : Fin 5, Pprod.coeff t.1 • γ ^ t.1 = Polynomial.aeval γ Pprod
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP_deg_le),
      Fin.sum_univ_eq_sum_range (fun t => Pprod.coeff t • γ ^ t) 5]
  have heval5_coeffs : eval5 coeffs = fun k : Fin 5 => ∏ j : Fin 4, lam k j (x j) := by
    funext k
    by_cases hk : k.1 < 4
    · simp only [eval5, LinearMap.coe_mk, AddHom.coe_mk, hk, ↓reduceDIte, coeffs, lam,
        LinearMap.add_apply, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
      have h1 : ∑ t : Fin 5, Pprod.coeff t.1 * α ⟨k.1, hk⟩ ^ t.1 = Pprod.eval (α ⟨k.1, hk⟩) := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg_le),
          Fin.sum_univ_eq_sum_range (fun t => Pprod.coeff t * α ⟨k.1, hk⟩ ^ t) 5]
      rw [h1, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun j _ => by simp [Q]; ring
    · have hk4 : k = 4 := Fin.ext (by omega)
      subst hk4
      simp only [eval5, LinearMap.coe_mk, AddHom.coe_mk, coeffs, lam]
      change Pprod.coeff 4 = ∏ j : Fin 4, B.repr (x j) 1
      exact (coeff_prod_linear_top 4 (fun j => B.repr (x j) 0) (fun j => B.repr (x j) 1)).1
  -- Reconstruct `coeffs = inv5 (eval5 coeffs) = ∑ k, (∏ j, lam k j (x j)) • inv5 (Pi.single k 1)`!
  have hrecon : coeffs = ∑ k : Fin 5, (∏ j : Fin 4, lam k j (x j)) • inv5 (Pi.single k 1) := by
    have h1 : coeffs = inv5 (eval5 coeffs) :=
      (congrArg (fun f : (Fin 5 → K) →ₗ[K] (Fin 5 → K) => f coeffs) hinv5).symm
    have h2 : eval5 coeffs = ∑ k : Fin 5, (∏ j : Fin 4, lam k j (x j)) • Pi.single k (1 : K) := by
      rw [heval5_coeffs]
      funext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun k _ => map_smul inv5 _ _
  rw [← hP_eq_sum, hrecon, map_sum]
  refine Finset.sum_congr rfl fun k _ => map_smul evalGamma _ _

/-- Rule 6B (Degree-2 tower for 4 factors): for `m ≥ 2` and `[E : F] = 2 * m`,
if every degree-`m` extension `K / F` has `HasMulDecomp F K 4 r`, then `HasMulDecomp F E 4 (5 * r)`. -/
theorem hasMulDecomp_tower_quad_four.{u, v} {F : Type u} {E : Type v} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {m r : ℕ} (hm2 : 2 ≤ m)
    (hfin : Module.finrank F E = 2 * m)
    (hK : ∀ (K : Type v) [Field K] [Fintype K] [Algebra F K],
      Module.finrank F K = m → HasMulDecomp F K 4 r) :
    HasMulDecomp F E 4 (5 * r) := by
  classical
  set q := Fintype.card F with hq_def
  have hq2 : 2 ≤ q := card_field_gt_one F
  obtain ⟨p, hp_char⟩ := CharP.exists F
  have : CharP F p := hp_char
  obtain ⟨e, hp_prime, hq_eq⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have hq_pow : q = p ^ (e : ℕ) := by rw [hq_def, hq_eq]
  -- Construct intermediate subfield `K = {x ∈ E | x^(q^m) = x}`!
  let K : IntermediateField F E :=
    { carrier := {x : E | x ^ (q ^ m) = x}
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ (q ^ m) = a * b; rw [mul_pow, ha, hb]
      one_mem' := by change (1 : E) ^ (q ^ m) = 1; exact one_pow _
      add_mem' := fun {a b} ha hb => by
        change (a + b) ^ (q ^ m) = a + b
        have hpow : q ^ m = p ^ ((e : ℕ) * m) := by rw [hq_pow, ← pow_mul]
        rw [hpow, add_pow_char_pow, ← hpow, ha, hb]
      zero_mem' := by change (0 : E) ^ (q ^ m) = 0; exact zero_pow (pow_ne_zero m (by omega))
      inv_mem' := fun {a} ha => by change a⁻¹ ^ (q ^ m) = a⁻¹; rw [inv_pow, ha]
      algebraMap_mem' := fun c => by
        change (algebraMap F E c) ^ (q ^ m) = algebraMap F E c
        rw [← map_pow]
        have hcq : ∀ t : ℕ, c ^ (q ^ t) = c := fun t => by
          induction t with
          | zero => simp
          | succ t iht => rw [pow_succ, pow_mul, iht, hq_def, FiniteField.pow_card]
        rw [hcq m] }
  -- Prove `|K| = q^m` using cyclic unit group `Eˣ` (`|Eˣ| = q^{2m} - 1 = (q^m - 1)(q^m + 1)`)!
  have hcardE : Fintype.card E = q ^ (2 * m) := by
    rw [Module.card_eq_pow_finrank (K := F), hfin]
  have hcardK : Fintype.card K = q ^ m := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hord_g : orderOf g = q ^ (2 * m) - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hcardE]
    -- Every nonzero `x ∈ K` is a root of `X^(q^m) - X`, and all `q^m - 1` powers `(g^(q^m + 1))^t` are distinct in `K`!
    let P : Polynomial E := Polynomial.X ^ (q ^ m) - Polynomial.X
    have hP_deg : P.natDegree = q ^ m := by
      have hlt : (Polynomial.X : Polynomial E).natDegree < (Polynomial.X ^ (q ^ m) : Polynomial E).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        have : 2 ≤ q ^ m := le_trans hq2 (Nat.le_self_pow (by omega) q)
        omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hP_ne0 : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg
      have : 0 < q ^ m := pow_pos (by omega) m; omega
    have hle : Fintype.card K ≤ q ^ m := by
      have hsub : (Finset.univ.image (fun y : K => y.1)).val ⊆ P.roots := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        have hy : y.1 ^ (q ^ m) = y.1 := y.2
        exact (Polynomial.mem_roots hP_ne0).mpr (by simp [P, hy])
      have hcard_le : (Finset.univ.image (fun y : K => y.1)).card ≤ P.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at hcard_le
      exact hcard_le.trans (Polynomial.card_roots' P |>.trans (le_of_eq hP_deg))
    -- Lower bound `q^m ≤ |K|`: `0` plus `q^m - 1` distinct powers `u^j` (`u = g^(q^m + 1)`)
    let u : Eˣ := g ^ (q ^ m + 1)
    have hprod_qm : (q ^ m + 1) * (q ^ m - 1) = q ^ (2 * m) - 1 := by
      have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
      have hsq : q ^ (2 * m) = q ^ m * q ^ m := by rw [two_mul, pow_add]
      rw [hsq]
      zify [h1, show 1 ≤ q ^ m * q ^ m from Nat.mul_pos h1 h1]
      ring
    have hpow1 : u ^ (q ^ m - 1) = 1 := by
      dsimp only [u]
      rw [← pow_mul, hprod_qm, ← hord_g, pow_orderOf_eq_one]
    have hu_pow : u ^ (q ^ m) = u := by
      have hq1 : q ^ m = (q ^ m - 1) + 1 := by
        have : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega); omega
      rw [hq1, pow_succ, hpow1, one_mul]
    let fpow : Fin (q ^ m - 1) → K := fun j =>
      ⟨(u ^ j.1 : Eˣ).1, by
        change ((u ^ j.1 : Eˣ) : E) ^ (q ^ m) = _
        have hunit : (u ^ j.1) ^ (q ^ m) = u ^ j.1 := by
          rw [← pow_mul, mul_comm j.1, pow_mul, hu_pow]
        exact_mod_cast congrArg Units.val hunit⟩
    have hfpow_inj : Function.Injective fpow := by
      intro j₁ j₂ heq
      have hu : u ^ j₁.1 = u ^ j₂.1 := Units.ext (congrArg Subtype.val heq)
      have hord_pow : orderOf u = q ^ m - 1 := by
        dsimp only [u]
        rw [orderOf_pow, hord_g, ← hprod_qm, mul_comm (q ^ m + 1),
          Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (by positivity)]
      have hsub_eq : ∀ {a b : ℕ}, a < q ^ m - 1 → b < q ^ m - 1 → a ≤ b →
          u ^ a = u ^ b → a = b := by
        intro a b ha hb hab hpow
        have h1 : u ^ (b - a) = 1 := by
          have : u ^ a * u ^ (b - a) = u ^ a * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hab, hpow, mul_one]
          exact mul_left_cancel this
        have hdvd : q ^ m - 1 ∣ b - a := by rw [← hord_pow]; exact orderOf_dvd_of_pow_eq_one h1
        rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
        · omega
        · have := Nat.le_of_dvd hpos hdvd; omega
      exact Fin.ext ((le_total j₁.1 j₂.1).elim
        (fun h => hsub_eq j₁.2 j₂.2 h hu)
        (fun h => (hsub_eq j₂.2 j₁.2 h hu.symm).symm))
    have hzero_not : ∀ j : Fin (q ^ m - 1), fpow j ≠ 0 := fun j h =>
      Units.ne_zero (u ^ j.1) (by simpa [fpow] using congrArg Subtype.val h)
    have hge : q ^ m ≤ Fintype.card K := by
      have hcard_img : (insert (0 : K) (Finset.univ.image fpow)).card = q ^ m := by
        rw [Finset.card_insert_of_notMem (by simp [hzero_not]),
          Finset.card_image_of_injective _ hfpow_inj, Finset.card_univ, Fintype.card_fin]
        have : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega); omega
      rw [← hcard_img]
      exact Finset.card_le_univ _
    exact le_antisymm hle hge
  have hfinFK : Module.finrank F K = m := by
    have h1 := Module.card_eq_pow_finrank (K := F) (V := K)
    rw [hcardK] at h1
    exact Nat.pow_right_injective hq2 h1.symm
  have hfinKE : Module.finrank K E = 2 := by
    have hmul := Module.finrank_mul_finrank F K E
    rw [hfinFK, hfin] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by rw [hmul, mul_comm])
  have hcardK4 : 4 ≤ Fintype.card K := by
    rw [hcardK]
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ q ^ m := (Nat.pow_le_pow_left hq2 2).trans (Nat.pow_le_pow_right (by omega) hm2)
  have h1 : HasMulDecomp F K 4 r := hK (↥K) hfinFK
  have h2 : HasMulDecomp K E 4 5 := hasMulDecomp_quad_four hcardK4 hfinKE
  have hprod := hasMulDecomp_tower h1 h2
  rwa [mul_comm] at hprod

/-- Weak-composition cardinality: `|{a : Fin s → ℕ | ∑ i, a i = l}| = Nat.choose (s + l - 1) l`
for every `s ≥ 1` and `l : ℕ`. -/
def weakComps (s l : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s => Finset.range (l + 1)).filter (fun a => ∑ i : Fin s, a i = l)

theorem card_weakComps : ∀ s l : ℕ, 1 ≤ s → (weakComps s l).card = Nat.choose (s + l - 1) l := by
  intro s
  induction s with
  | zero => intro _ h; omega
  | succ s ih =>
    intro l _
    cases s with
    | zero =>
      have h1 : weakComps 1 l = {fun _ => l} := by
        ext a
        simp only [weakComps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Fin.sum_univ_one, Finset.mem_singleton, funext_iff]
        constructor
        · rintro ⟨_, hsum⟩ i; fin_cases i; exact hsum
        · intro h; exact ⟨fun i => by rw [h i]; omega, h 0⟩
      rw [h1, Finset.card_singleton]; simp
    | succ s' =>
      -- Split by the value `c = a 0 ∈ {0, ..., l}`, reducing to `weakComps (s' + 1) (l - c)`!
      have hpart : (weakComps (s' + 2) l).card =
          ∑ c ∈ Finset.range (l + 1), (weakComps (s' + 1) (l - c)).card := by
        have hbi : weakComps (s' + 2) l =
            (Finset.range (l + 1)).biUnion fun c =>
              (weakComps (s' + 1) (l - c)).image (fun b => Fin.cons c b) := by
          ext a
          simp only [weakComps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨hbound, hsum⟩
            have hc_le : a 0 ≤ l := by
              have := Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ (0 : Fin (s' + 2)))
              omega
            refine ⟨a 0, by omega, fun i => a i.succ, ⟨fun i => ?_, ?_⟩, ?_⟩
            · dsimp only
              have hsum_succ : a 0 + ∑ i : Fin (s' + 1), a i.succ = l := by
                rwa [Fin.sum_univ_succ] at hsum
              have hi_le := Finset.single_le_sum (fun j _ => Nat.zero_le (a j.succ)) (Finset.mem_univ i)
              omega
            · dsimp only
              rw [Fin.sum_univ_succ] at hsum; omega
            · funext j; cases j using Fin.cases with | zero => simp | succ i => simp
          · rintro ⟨c, hc, b, ⟨hb_rng, hb_sum⟩, rfl⟩
            refine ⟨fun j => ?_, ?_⟩
            · cases j using Fin.cases with
              | zero => simpa using hc
              | succ i => have := hb_rng i; simp; omega
            · rw [Fin.sum_univ_succ, Fin.cons_zero]
              simp only [Fin.cons_succ, hb_sum]
              omega
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun c _ => Finset.card_image_of_injective _ fun b₁ b₂ h => by
            funext i; have := congrFun h i.succ; simpa using this
        · intro c₁ _ c₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          rcases Finset.mem_image.mp ha₁ with ⟨b₁, _, rfl⟩
          rcases Finset.mem_image.mp ha₂ with ⟨b₂, _, heq⟩
          have := congrFun heq 0; simp at this; exact hne this.symm
      rw [hpart]
      have hrew : ∑ c ∈ Finset.range (l + 1), (weakComps (s' + 1) (l - c)).card =
          ∑ r ∈ Finset.range (l + 1), Nat.choose (s' + r) r := by
        refine Finset.sum_bij (fun c _ => l - c) ?_ ?_ ?_ ?_
        · intro c hc; rw [Finset.mem_range] at hc ⊢; omega
        · intro c₁ hc₁ c₂ hc₂ heq; rw [Finset.mem_range] at hc₁ hc₂; omega
        · intro r hr; rw [Finset.mem_range] at hr; exact ⟨l - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro c _; rw [ih (l - c) (by omega)]; congr 1; omega
      rw [hrew]
      -- Hockey-stick identity: `∑_{r = 0}^l C(s' + r, r) = C(s' + 1 + l, l)`
      have hhock : ∀ n m : ℕ, ∑ r ∈ Finset.range (m + 1), Nat.choose (n + r) r =
          Nat.choose (n + m + 1) m := fun n m => by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, show n + (m + 1) = n + m + 1 by omega]
          conv_rhs => rw [Nat.choose_succ_succ]
      rw [hhock s' l]
      congr 1; omega

/-- Hockey-stick sum of jet layer costs:
`∑_{h = 1}^H C(s + h - 2, h - 1) = C(s + H - 1, H - 1)` for `s ≥ 1, H ≥ 1`. -/
theorem sum_jet_layer_choose {s H : ℕ} (hs : 1 ≤ s) (hH : 1 ≤ H) :
    ∑ l ∈ Finset.range H, Nat.choose (s + l - 1) l = Nat.choose (s + H - 1) (H - 1) := by
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  induction H' with
  | zero => simp
  | succ H' ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : s + (H' + 1) - 1 = s + H' := by omega
    have h2 : s + (H' + 1 + 1) - 1 = (s + H') + 1 := by omega
    rw [h1, h2, Nat.succ_sub_one, Nat.succ_sub_one, Nat.choose_succ_succ, add_comm]

/-- General product-coefficient expansion over any commutative semiring:
`(∏_{j : Fin k} P j).coeff n = ∑_{b ∈ weakComps k n} ∏_{j : Fin k} (P j).coeff (b j)`. -/
theorem coeff_prod_eq_sum_weakComps {R : Type*} [CommSemiring R] :
    ∀ (k : ℕ) (P : Fin k → Polynomial R) (n : ℕ),
      (∏ j : Fin k, P j).coeff n = ∑ b ∈ weakComps k n, ∏ j : Fin k, (P j).coeff (b j) := by
  intro k
  induction k with
  | zero =>
    intro P n
    cases n with
    | zero =>
      have h1 : weakComps 0 0 = {fun j => Fin.elim0 j} := by
        ext b; simp [weakComps, funext_iff]
      rw [Fin.prod_univ_zero, h1, Finset.sum_singleton, Fin.prod_univ_zero]
      simp
    | succ n =>
      have h0 : weakComps 0 (n + 1) = ∅ := by
        ext b; simp [weakComps]
      rw [Fin.prod_univ_zero, h0, Finset.sum_empty, Polynomial.coeff_one]
      simp
  | succ k ihk =>
    intro P n
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (P 0).coeff a * (∏ i : Fin k, P i.succ).coeff b)]
    simp only [ihk (fun i => P i.succ), Finset.mul_sum]
    have hsig : (Finset.range (n + 1)).sum
        (fun x => (weakComps k (n - x)).sum (fun i => (P 0).coeff x * ∏ j : Fin k, (P j.succ).coeff (i j))) =
        ((Finset.range (n + 1)).sigma fun x => weakComps k (n - x)).sum
          (fun p => (P 0).coeff p.1 * ∏ j : Fin k, (P j.succ).coeff (p.2 j)) :=
      Finset.sum_sigma' (Finset.range (n + 1)) (fun x => weakComps k (n - x))
        (fun x i => (P 0).coeff x * ∏ j : Fin k, (P j.succ).coeff (i j))
    change (Finset.range (n + 1)).sum
        (fun x => (weakComps k (n - x)).sum (fun i => (P 0).coeff x * ∏ j : Fin k, (P j.succ).coeff (i j))) = _
    rw [hsig]
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hpi, hsum⟩
      rw [Finset.mem_range] at hp1
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
      · cases j using Fin.cases with
        | zero => simp [Finset.mem_range]; omega
        | succ i =>
          have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hpi i)
          simp [Finset.mem_range]; omega
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, hsum]; omega
    · intro p₁ _ p₂ _ heq
      have h0 := congrFun heq 0; simp at h0
      refine Sigma.ext h0 (heq_of_eq ?_)
      funext i; have hi := congrFun heq i.succ; simpa using hi
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hsum⟩
      have hb0 : b 0 ≤ n := by
        have := Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ (0 : Fin (k + 1)))
        omega
      refine ⟨⟨b 0, fun i => b i.succ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩⟩, ?_⟩
      · dsimp only
        rw [Fin.sum_univ_succ] at hsum
        have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (b j.succ)) (Finset.mem_univ i)
        rw [Finset.mem_range]; omega
      · dsimp only
        rw [Fin.sum_univ_succ] at hsum; omega
      · funext j; cases j using Fin.cases with | zero => simp | succ i => simp
    · intro p _; rw [Fin.prod_univ_succ]; simp

/-- **Separable Irreducible Power Divisibility (`96X §5.2`):**
For a monic irreducible polynomial `p ∈ F[X]` over a finite field `F` with root
`α = AdjoinRoot.root p ∈ K = AdjoinRoot p`, if `((X - C α)^h)` divides `Q.map (AdjoinRoot.of p)`
in `K[X]`, then `p^h ∣ Q` in `F[X]`. -/
theorem pow_dvd_of_map_X_sub_root_pow_dvd {F : Type*} [Field F] [Fintype F]
    {p : Polynomial F} (hmon : p.Monic) (hirr : Irreducible p) :
    ∀ (h : ℕ) (Q : Polynomial F),
      (Polynomial.X - Polynomial.C (AdjoinRoot.root p)) ^ h ∣ Q.map (AdjoinRoot.of p) →
      p ^ h ∣ Q := by
  have : Fact (Irreducible p) := ⟨hirr⟩
  let α : AdjoinRoot p := AdjoinRoot.root p
  have hroot_p : Polynomial.aeval α p = 0 := AdjoinRoot.eval₂_root p
  intro h
  induction h with
  | zero => intro Q _; simp
  | succ h ih =>
    intro Q hdvd
    -- First `(X - C α) ∣ Q.map (AdjoinRoot.of p)`, so `Q(α) = 0`, so `p ∣ Q`!
    have hdvd1 : Polynomial.X - Polynomial.C α ∣ Q.map (AdjoinRoot.of p) :=
      (dvd_pow_self _ (Nat.succ_ne_zero h)).trans hdvd
    have hQα : Polynomial.aeval α Q = 0 := by
      have hroot := Polynomial.dvd_iff_isRoot.mp hdvd1
      rw [Polynomial.IsRoot, Polynomial.eval_map] at hroot
      exact hroot
    have hp_dvd_Q : p ∣ Q := by
      have hint : IsIntegral F α := ⟨p, hmon, hroot_p⟩
      have hmin : minpoly F α = p :=
        Polynomial.eq_of_monic_of_associated (minpoly.monic hint) hmon
          ((minpoly.irreducible hint).associated_of_dvd hirr (minpoly.dvd F α hroot_p))
      rw [← hmin]; exact minpoly.dvd F α hQα
    rcases hp_dvd_Q with ⟨Q', rfl⟩
    -- Write `p.map = (X - C α) * R` with `R(α) = p'(α) ≠ 0` by separability!
    have hp_root : Polynomial.X - Polynomial.C α ∣ p.map (AdjoinRoot.of p) :=
      Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact hroot_p)
    rcases hp_root with ⟨R, hR⟩
    have hRα_ne : R.eval α ≠ 0 := by
      have hsep : p.Separable := PerfectField.separable_of_irreducible hirr
      have hdp_ne : Polynomial.aeval α p.derivative ≠ 0 :=
        hsep.aeval_derivative_ne_zero hroot_p
      have hderiv := congrArg Polynomial.derivative hR
      rw [Polynomial.derivative_map, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul] at hderiv
      have heval := congrArg (Polynomial.eval α) hderiv
      simp only [Polynomial.eval_map, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at heval
      rw [← heval]
      exact hdp_ne
    -- Cancel one factor `(X - C α)` from `(X - C α)^(h + 1) ∣ (X - C α) * R * Q'.map`!
    rw [Polynomial.map_mul, hR, pow_succ', mul_assoc] at hdvd
    have hXα_ne : Polynomial.X - Polynomial.C α ≠ 0 := Polynomial.X_sub_C_ne_zero α
    have hdvd' : (Polynomial.X - Polynomial.C α) ^ h ∣ R * Q'.map (AdjoinRoot.of p) :=
      (mul_dvd_mul_iff_left hXα_ne).mp hdvd
    -- Since `R(α) ≠ 0`, `X - C α` is coprime to `R`, hence `(X - C α)^h` is coprime to `R`!
    have hcop1 : IsCoprime (Polynomial.X - Polynomial.C α) R := by
      set c := R.eval α with hc_def
      have hc_ne : c ≠ 0 := hRα_ne
      have hdivR : Polynomial.X - Polynomial.C α ∣ R - Polynomial.C c :=
        Polynomial.dvd_iff_isRoot.mpr (by simp [hc_def])
      rcases hdivR with ⟨S, hS⟩
      refine ⟨-Polynomial.C c⁻¹ * S, Polynomial.C c⁻¹, ?_⟩
      have hR_eq : R = (Polynomial.X - Polynomial.C α) * S + Polynomial.C c :=
        eq_add_of_sub_eq hS
      calc
        -Polynomial.C c⁻¹ * S * (Polynomial.X - Polynomial.C α) + Polynomial.C c⁻¹ * R
          = -Polynomial.C c⁻¹ * S * (Polynomial.X - Polynomial.C α) +
            Polynomial.C c⁻¹ * ((Polynomial.X - Polynomial.C α) * S + Polynomial.C c) := by
              rw [hR_eq]
        _ = Polynomial.C (c⁻¹ * c) := by simp only [map_mul]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hc_ne, map_one]
    have hcop_h : IsCoprime ((Polynomial.X - Polynomial.C α) ^ h) R := hcop1.pow_left
    have hdvd_Q' : (Polynomial.X - Polynomial.C α) ^ h ∣ Q'.map (AdjoinRoot.of p) :=
      hcop_h.dvd_of_dvd_mul_left hdvd'
    obtain ⟨U, hU⟩ := ih Q' hdvd_Q'
    exact ⟨U, by rw [hU, pow_succ', mul_assoc]⟩

/-- Transport `HasMulDecomp` across an `F`-algebra isomorphism `E₁ ≃ₐ[F] E₂`. -/
theorem hasMulDecomp_of_algEquiv {F E₁ E₂ : Type*} [CommSemiring F] [CommSemiring E₁] [CommSemiring E₂]
    [Algebra F E₁] [Algebra F E₂] {s R : ℕ} (e : E₁ ≃ₐ[F] E₂) (h : HasMulDecomp F E₁ s R) :
    HasMulDecomp F E₂ s R := by
  obtain ⟨lam, w, hlam⟩ := h
  refine ⟨fun k j => (lam k j).comp e.symm.toLinearMap, fun k => e (w k), fun x => ?_⟩
  have h1 := hlam (fun j => e.symm (x j))
  have h2 := congrArg e h1
  rw [map_prod, map_sum] at h2
  have hlhs : ∏ j : Fin s, e (e.symm (x j)) = ∏ j : Fin s, x j :=
    Finset.prod_congr rfl fun j _ => e.apply_symm_apply (x j)
  rw [hlhs] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun k _ => by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_smul]

/-- Every finite field extension `E / F` is `F`-algebra isomorphic to `AdjoinRoot p`
for a monic irreducible `p ∈ F[X]` (in the same universe as `F`). -/
theorem exists_algEquiv_adjoinRoot.{u, v} {F : Type u} {E : Type v} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] :
    ∃ (p : Polynomial F) (_ : Fact (Irreducible p)),
      Nonempty (AdjoinRoot p ≃ₐ[F] E) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  let γ : E := g.1
  have hint : IsIntegral F γ := Algebra.IsIntegral.isIntegral γ
  let p := minpoly F γ
  have hirr : Irreducible p := minpoly.irreducible hint
  have hfact : Fact (Irreducible p) := ⟨hirr⟩
  let φRing : AdjoinRoot p →+* E :=
    AdjoinRoot.lift (algebraMap F E) γ (by simpa [Polynomial.aeval_def] using minpoly.aeval F γ)
  let φ : AdjoinRoot p →ₐ[F] E :=
    { toRingHom := φRing
      commutes' := fun c => AdjoinRoot.lift_of _ }
  have hsurj : Function.Surjective φ := by
    intro y
    by_cases hy0 : y = 0
    · exact ⟨0, by rw [hy0, map_zero]⟩
    · let yu : Eˣ := Units.mk0 y hy0
      obtain ⟨n, hn⟩ := hg yu
      have hord_pos : 0 < orderOf g := orderOf_pos g
      let k : ℕ := (n % (orderOf g : ℤ)).toNat
      have hgn : g ^ n = g ^ k := by
        have hmod := Int.emod_nonneg n (Int.natCast_pos.mpr hord_pos).ne'
        have hdiv := Int.mul_ediv_add_emod n (orderOf g : ℤ)
        have hzk : (k : ℤ) = n % (orderOf g : ℤ) := Int.toNat_of_nonneg hmod
        rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul,
          ← hzk, zpow_natCast]
      have hy_eq : y = γ ^ k := by
        have := congrArg Units.val (hn.symm.trans hgn)
        simpa [yu, γ] using this
      refine ⟨AdjoinRoot.root p ^ k, ?_⟩
      rw [map_pow]
      have hlift_r : φRing (AdjoinRoot.root p) = γ := AdjoinRoot.lift_root _
      change (φRing (AdjoinRoot.root p)) ^ k = y
      rw [hlift_r, hy_eq]
  exact ⟨p, hfact, ⟨AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩⟩⟩

/-- **Hermite Jet Interpolation Theorem (`96X §5.2`):**
Given `s ≥ 1, m ≥ 1`, finite field `F`, degree-`m` extension `E / F`, a finite list of
degree-`k` distinct monic irreducibles with jet orders `h ≥ 1` and multiplication-rank bounds
`r_k`, plus an optional jet order `h_inf` at `∞` such that
`h_inf + ∑ k * h ≥ s * (m - 1) + 1`, we obtain `HasMulDecomp F E s totalCost` where each
finite place `(k, h)` contributes `Nat.choose (s + h - 1) (h - 1) * r_k` and `∞` contributes
`if h_inf = 0 then 0 else Nat.choose (s + h_inf - 1) (h_inf - 1)`. -/
theorem hasMulDecomp_hermite_places {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {s m : ℕ} (hs : 1 ≤ s) (hm_pos : 1 ≤ m)
    (hfin : Module.finrank F E = m)
    {t : ℕ} (p : Fin t → Polynomial F) (hmon : ∀ r, (p r).Monic)
    (hirr : ∀ r, Irreducible (p r)) (hdist : Function.Injective p)
    (hord : Fin t → ℕ) (hord_pos : ∀ r, 1 ≤ hord r)
    (rk : Fin t → ℕ)
    (hrk : ∀ r : Fin t, HasMulDecomp F (AdjoinRoot (p r)) s (rk r))
    (h_inf : ℕ)
    (hlen : s * (m - 1) + 1 ≤ h_inf + ∑ r : Fin t, (p r).natDegree * hord r) :
    HasMulDecomp F E s
      ((if h_inf = 0 then 0 else Nat.choose (s + h_inf - 1) (h_inf - 1)) +
        ∑ r : Fin t, Nat.choose (s + hord r - 1) (hord r - 1) * rk r) := by
  classical
  -- Step 1: Primitive power basis `{1, γ, ..., γ^{m-1}}` of `E / F` via `exists_algEquiv_adjoinRoot`
  obtain ⟨q_min, hq_fact, ⟨eAdj⟩⟩ := exists_algEquiv_adjoinRoot (F := F) (E := E)
  have hq_ne : q_min ≠ 0 := hq_fact.out.ne_zero
  let pb := (AdjoinRoot.powerBasis hq_ne).map eAdj
  let γ : E := pb.gen
  have hpb_dim : pb.dim = m := by rw [← pb.finrank, hfin]
  let B : Module.Basis (Fin m) F E := pb.basis.reindex (finCongr hpb_dim)
  have hBi : ∀ i : Fin m, B i = γ ^ i.1 := fun i => by
    simp [B, γ]
  -- Lift `x ∈ E` linearly to a degree-`< m` polynomial `liftP x ∈ F[X]` with `aeval γ (liftP x) = x`
  let liftP : E →ₗ[F] Polynomial F :=
    { toFun := fun x => ∑ i : Fin m, Polynomial.C (B.repr x i) * Polynomial.X ^ i.1
      map_add' := fun x₁ x₂ => by
        simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.smul_eq_C_mul, mul_assoc] }
  have hliftP_eval : ∀ x : E, Polynomial.aeval γ (liftP x) = x := fun x => by
    have hsum := (B.sum_repr x).symm
    simp only [liftP, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X]
    conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun i _ => by rw [hBi i, Algebra.smul_def]
  have hliftP_deg : ∀ x : E, (liftP x).natDegree ≤ m - 1 := fun x => by
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
  -- Set `M = s * (m - 1) + 1`, the space of target polynomials `F[X]_{< M}` represented by `Fin M → F`
  set M := s * (m - 1) + 1
  let toPoly : (Fin M → F) →ₗ[F] Polynomial F :=
    { toFun := fun c => ∑ i : Fin M, Polynomial.C (c i) * Polynomial.X ^ i.1
      map_add' := fun c₁ c₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.smul_eq_C_mul, mul_assoc] }
  have htoPoly_coeff : ∀ (c : Fin M → F) (n : ℕ),
      (toPoly c).coeff n = if h : n < M then c ⟨n, h⟩ else 0 := by
    intro c n
    have hsumc : (toPoly c).coeff n =
        ∑ i : Fin M, (Polynomial.C (c i) * Polynomial.X ^ i.1).coeff n :=
      map_sum (Polynomial.lcoeff F n) (fun i : Fin M => Polynomial.C (c i) * Polynomial.X ^ i.1) Finset.univ
    rw [hsumc]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hn
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro i _ hi; have : n ≠ i.1 := fun h => hi (Fin.ext h.symm); simp [this]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun i _ => ?_
      have : n ≠ i.1 := by omega
      simp [this]
  -- Define the joint Hermite jet linear map `J : (Fin M → F) →ₗ[F] (Fin h_inf → F) × (∀ r, Fin (hord r) → AdjoinRoot (p r))`
  let shiftAt : ∀ r : Fin t, Polynomial F → Polynomial (AdjoinRoot (p r)) := fun r Q =>
    (Q.map (AdjoinRoot.of (p r))).comp (Polynomial.C (AdjoinRoot.root (p r)) + Polynomial.X)
  have shiftAt_add : ∀ r Q₁ Q₂, shiftAt r (Q₁ + Q₂) = shiftAt r Q₁ + shiftAt r Q₂ := fun r Q₁ Q₂ => by
    simp only [shiftAt, Polynomial.map_add, Polynomial.add_comp]
  have shiftAt_mul : ∀ r Q₁ Q₂, shiftAt r (Q₁ * Q₂) = shiftAt r Q₁ * shiftAt r Q₂ := fun r Q₁ Q₂ => by
    simp only [shiftAt, Polynomial.map_mul, Polynomial.mul_comp]
  have shiftAt_prod : ∀ (S : Finset (Fin s)) (r : Fin t) (f : Fin s → Polynomial F),
      shiftAt r (∏ i ∈ S, f i) = ∏ i ∈ S, shiftAt r (f i) := by
    intro S r f
    induction S using Finset.induction_on with
    | empty => simp [shiftAt]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, shiftAt_mul, ih]
  have shiftAt_C : ∀ r c, shiftAt r (Polynomial.C c) = Polynomial.C (AdjoinRoot.of (p r) c) := fun r c => by
    simp only [shiftAt, Polynomial.map_C, Polynomial.C_comp]
  let J_inf : (Fin M → F) →ₗ[F] (Fin h_inf → F) :=
    { toFun := fun c l => if hl : l.1 < M then c ⟨M - 1 - l.1, by omega⟩ else 0
      map_add' := fun c₁ c₂ => funext fun l => by
        simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a c => funext fun l => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  let J_fin : ∀ r : Fin t, (Fin M → F) →ₗ[F] (Fin (hord r) → AdjoinRoot (p r)) := fun r =>
    { toFun := fun c l => (shiftAt r (toPoly c)).coeff l.1
      map_add' := fun c₁ c₂ => funext fun l => by
        simp only [Pi.add_apply, map_add, shiftAt_add, Polynomial.coeff_add]
      map_smul' := fun a c => funext fun l => by
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul]
        rw [Polynomial.smul_eq_C_mul, shiftAt_mul, shiftAt_C, Polynomial.coeff_C_mul]
        exact (Algebra.smul_def a _).symm }
  let J : (Fin M → F) →ₗ[F] (Fin h_inf → F) × (∀ r : Fin t, Fin (hord r) → AdjoinRoot (p r)) :=
    LinearMap.prod J_inf (LinearMap.pi J_fin)
  -- Step 2: Prove `J` is INJECTIVE via Chinese Remainder + `pow_dvd_of_map_X_sub_root_pow_dvd`!
  have hJ_inj : J.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro c₁ c₂ heq
    have hdiff : J (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
    set c := c₁ - c₂
    set Q := toPoly c
    -- First: `J_inf c = 0` means `Q.coeff (M - 1 - l) = 0` for all `l < h_inf`, so `Q.natDegree < M - h_inf`!
    have hQ_top : ∀ n : ℕ, M - h_inf ≤ n → Q.coeff n = 0 := by
      intro n hn
      rw [htoPoly_coeff]
      split_ifs with hnM
      · let l : Fin h_inf := ⟨M - 1 - n, by omega⟩
        have h0 := congrFun (congrArg Prod.fst hdiff) l
        have hlM : l.1 < M := by dsimp [l]; omega
        have hidx : (⟨M - 1 - l.1, by omega⟩ : Fin M) = ⟨n, hnM⟩ := Fin.ext (by dsimp [l]; omega)
        simpa [J, J_inf, hlM, hidx] using h0
      · rfl
    -- Second: for each `r : Fin t`, `J_fin r c = 0` implies `p r ^ hord r ∣ Q`!
    have hQ_dvd : ∀ r : Fin t, p r ^ hord r ∣ Q := by
      intro r
      have h0 : ∀ l : Fin (hord r), (shiftAt r Q).coeff l.1 = 0 := fun l =>
        congrFun (congrFun (congrArg Prod.snd hdiff) r) l
      -- Vanishing of first `hord r` coefficients of `Q.map(α + X)` means `X^(hord r) ∣ Q.map(α + X)`!
      have hXdvd : Polynomial.X ^ hord r ∣ shiftAt r Q := by
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd
        exact h0 ⟨d, hd⟩
      rcases hXdvd with ⟨U, hU⟩
      -- Compose back with `X - C α`: `(X - C α)^(hord r) ∣ Q.map`!
      have hback : (Polynomial.X - Polynomial.C (AdjoinRoot.root (p r))) ^ hord r ∣
          Q.map (AdjoinRoot.of (p r)) := by
        refine ⟨U.comp (Polynomial.X - Polynomial.C (AdjoinRoot.root (p r))), ?_⟩
        have hcomp := congrArg (fun f : Polynomial (AdjoinRoot (p r)) =>
          f.comp (Polynomial.X - Polynomial.C (AdjoinRoot.root (p r)))) hU
        dsimp only [shiftAt] at hcomp
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
          add_sub_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.X_comp] at hcomp
        exact hcomp
      exact pow_dvd_of_map_X_sub_root_pow_dvd (hmon r) (hirr r) (hord r) Q hback
    -- Pairwise coprimality of `p r ^ hord r` gives `(∏ r, p r ^ hord r) ∣ Q`!
    have hprod_dvd : (∏ r : Fin t, p r ^ hord r) ∣ Q := by
      refine Finset.prod_dvd_of_coprime ?_ (fun r _ => hQ_dvd r)
      intro r₁ _ r₂ _ hne
      have hcop1 : IsCoprime (p r₁) (p r₂) := by
        refine (hirr r₁).coprime_iff_not_dvd.mpr fun hdvd => hne (hdist ?_)
        exact Polynomial.eq_of_monic_of_associated (hmon r₁) (hmon r₂)
          ((hirr r₁).associated_of_dvd (hirr r₂) hdvd)
      exact (hcop1.pow_left).pow_right
    have hQ0 : Q = 0 := by
      by_contra hQne
      have hprod_deg : (∏ r : Fin t, p r ^ hord r).natDegree =
          ∑ r : Fin t, (p r).natDegree * hord r := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => (hmon r).pow (hord r))]
        refine Finset.sum_congr rfl fun r _ => by rw [Polynomial.natDegree_pow, mul_comm]
      have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hQne
      rw [hprod_deg] at hle
      have hQ_lt : Q.natDegree < M - h_inf := by
        by_contra hge; push Not at hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hQne (hQ_top Q.natDegree hge)
      omega
    have hc0 : c = 0 := funext fun i => by
      have := congrArg (fun f : Polynomial F => f.coeff i.1) hQ0
      rw [htoPoly_coeff, Polynomial.coeff_zero] at this
      simpa [i.2] using this
    exact sub_eq_zero.mp hc0
  -- Step 3: Left inverse `Ψ` to `J`, composed with evaluation at `γ`!
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective J hJ_inj
  let evalγ : (Fin M → F) →ₗ[F] E :=
    { toFun := fun c => Polynomial.aeval γ (toPoly c)
      map_add' := fun c₁ c₂ => by rw [map_add, map_add]
      map_smul' := fun a c => by
        rw [map_smul, Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C, Algebra.smul_def]
        rfl }
  let recov : (Fin h_inf → F) × (∀ r : Fin t, Fin (hord r) → AdjoinRoot (p r)) →ₗ[F] E :=
    evalγ.comp Ψ
  have hsum_decomp : ∀ (S : Finset (Fin t)) (f : Fin t → (Fin s → E) → E) (cnt : Fin t → ℕ),
      (∀ i ∈ S, ∃ (lam : Fin (cnt i) → Fin s → (E →ₗ[F] F)) (w : Fin (cnt i) → E),
        ∀ x : Fin s → E, f i x = ∑ k : Fin (cnt i), (∏ j : Fin s, lam k j (x j)) • w k) →
      ∃ (lam : Fin (∑ i ∈ S, cnt i) → Fin s → (E →ₗ[F] F)) (w : Fin (∑ i ∈ S, cnt i) → E),
        ∀ x : Fin s → E, ∑ i ∈ S, f i x =
          ∑ k : Fin (∑ i ∈ S, cnt i), (∏ j : Fin s, lam k j (x j)) • w k := by
    intro S f cnt hdecomp
    choose lamI wI hI using hdecomp
    let eSig : Fin (∑ i ∈ S, cnt i) ≃ Σ i : S, Fin (cnt i.1) :=
      (Fintype.equivFinOfCardEq (by simp [Finset.sum_attach S cnt])).symm
    refine ⟨fun k => lamI (eSig k).1.1 (eSig k).1.2 (eSig k).2,
      fun k => wI (eSig k).1.1 (eSig k).1.2 (eSig k).2, fun x => ?_⟩
    rw [Fintype.sum_equiv eSig _ (fun p : Σ i : S, Fin (cnt i.1) =>
      (∏ j : Fin s, lamI p.1.1 p.1.2 p.2 j (x j)) • wI p.1.1 p.1.2 p.2) (fun _ => rfl),
      Fintype.sum_sigma, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun i _ => hI i.1 i.2 x
  -- Component 0 (`∞`): `x ↦ recov (fun l => coeff (∏ liftP (x j)) (M - 1 - l), 0)`
  have hcomp_inf : ∃ (lam : Fin (if h_inf = 0 then 0 else Nat.choose (s + h_inf - 1) (h_inf - 1)) →
        Fin s → (E →ₗ[F] F))
      (w : Fin (if h_inf = 0 then 0 else Nat.choose (s + h_inf - 1) (h_inf - 1)) → E),
      ∀ x : Fin s → E,
        recov (J_inf (fun i => (∏ j : Fin s, liftP (x j)).coeff i.1), 0) =
          ∑ k, (∏ j : Fin s, lam k j (x j)) • w k := by
    by_cases h0 : h_inf = 0
    · subst h0
      refine ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun x => ?_⟩
      have harg : J_inf (fun i => (∏ j : Fin s, liftP (x j)).coeff i.1) = 0 :=
        funext fun l => Fin.elim0 l
      rw [harg]
      change recov 0 = 0
      exact map_zero recov
    · have hif : (if h_inf = 0 then 0 else Nat.choose (s + h_inf - 1) (h_inf - 1)) =
          Nat.choose (s + h_inf - 1) (h_inf - 1) := by simp [h0]
      rw [hif]
      have hpos : 1 ≤ h_inf := Nat.pos_of_ne_zero h0
      let revCoeff : ℕ → (E →ₗ[F] F) := fun t =>
        if ht : t < m then (Polynomial.lcoeff F (m - 1 - t)).comp liftP else 0
      have hrev_prod : ∀ (x : Fin s → E) (l : ℕ) (hl : l < M),
          (∏ j : Fin s, liftP (x j)).coeff (M - 1 - l) =
            ∑ a ∈ weakComps s l, ∏ j : Fin s, revCoeff (a j) (x j) := by
        intro x l hl
        rw [coeff_prod_eq_sum_weakComps s (fun j => liftP (x j)) (M - 1 - l)]
        -- Biject nonzero terms `b_j < m` with `a_j = m - 1 - b_j` (`∑ a_j = s*(m-1) - (M-1-l) = l`)!
        symm
        refine Finset.sum_bij_ne_zero (fun a _ _ j => m - 1 - a j) ?_ ?_ ?_ ?_
        · intro a ha hne
          rcases Finset.mem_filter.mp ha with ⟨_, hsum⟩
          have halt : ∀ j : Fin s, a j < m := by
            intro j
            by_contra hge
            have h0 : revCoeff (a j) (x j) = 0 := by simp [revCoeff, hge]
            exact hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
          have hsum_sub : ∑ j : Fin s, (m - 1 - a j) = M - 1 - l := by
            have hadd : ∑ j : Fin s, (m - 1 - a j) + ∑ j : Fin s, a j = ∑ _j : Fin s, (m - 1) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by have := halt j; omega
            rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
            dsimp only [M]; omega
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, hsum_sub⟩
          have hle := Finset.single_le_sum (fun i _ => Nat.zero_le (m - 1 - a i)) (Finset.mem_univ j)
          rw [Finset.mem_range]; omega
        · intro a₁ _ hne₁ a₂ _ hne₂ heq
          have halt₁ : ∀ j : Fin s, a₁ j < m := fun j => by
            by_contra hge; exact hne₁ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [revCoeff, hge]))
          have halt₂ : ∀ j : Fin s, a₂ j < m := fun j => by
            by_contra hge; exact hne₂ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [revCoeff, hge]))
          funext j
          have hj := congrFun heq j
          have h1 := halt₁ j; have h2 := halt₂ j; omega
        · intro b hb hne
          rcases Finset.mem_filter.mp hb with ⟨_, hsum⟩
          have hblt : ∀ j : Fin s, b j < m := fun j => by
            by_contra hge
            have h0 : (liftP (x j)).coeff (b j) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hliftP_deg (x j)) (by omega))
            exact hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
          let a : Fin s → ℕ := fun j => m - 1 - b j
          have ha_sum : ∑ j : Fin s, a j = l := by
            have hadd : ∑ j : Fin s, a j + ∑ j : Fin s, b j = ∑ _j : Fin s, (m - 1) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by have := hblt j; dsimp [a]; omega
            rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
            dsimp only [M] at hadd; omega
          refine ⟨a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ha_sum⟩, ?_, ?_⟩
          · have hle := Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ j)
            rw [Finset.mem_range]; omega
          · intro h0
            apply hne
            rw [← h0]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hlt : a j < m := by have := hblt j; dsimp [a]; omega
            have hinv : m - 1 - a j = b j := by have := hblt j; dsimp [a]; omega
            simp [revCoeff, hlt, hinv]
          · funext j; have := hblt j; dsimp [a]; omega
        · intro a _ hne
          refine Finset.prod_congr rfl fun j _ => ?_
          have hlt : a j < m := by
            by_contra hge; exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [revCoeff, hge]))
          simp [revCoeff, hlt]
      have hcard_inf : ∑ l : Fin h_inf, (weakComps s l.1).card =
          Nat.choose (s + h_inf - 1) (h_inf - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun l => (weakComps s l).card)]
        rw [Finset.sum_congr rfl fun l _ => card_weakComps s l hs]
        exact sum_jet_layer_choose hs hpos
      let eInf : Fin (Nat.choose (s + h_inf - 1) (h_inf - 1)) ≃ Σ l : Fin h_inf, weakComps s l.1 :=
        (Fintype.equivFinOfCardEq (by simp [hcard_inf])).symm
      refine ⟨fun k j => revCoeff ((eInf k).2.1 j),
        fun k => if (eInf k).1.1 < M then recov (Pi.single (eInf k).1 1, 0) else 0, fun x => ?_⟩
      have hdecomp_inf : (J_inf (fun i => (∏ j : Fin s, liftP (x j)).coeff i.1),
          (0 : ∀ r : Fin t, Fin (hord r) → AdjoinRoot (p r))) =
          ∑ l : Fin h_inf, (J_inf (fun i => (∏ j : Fin s, liftP (x j)).coeff i.1) l) •
            (Pi.single l (1 : F), (0 : ∀ r : Fin t, Fin (hord r) → AdjoinRoot (p r))) := by
        ext l
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum, Finset.sum_apply]
      rw [hdecomp_inf, map_sum]
      symm
      rw [Fintype.sum_equiv eInf _ (fun q : Σ l : Fin h_inf, weakComps s l.1 =>
        (∏ j : Fin s, revCoeff (q.2.1 j) (x j)) •
          (if q.1.1 < M then recov (Pi.single q.1 1, 0) else 0)) (fun _ => rfl),
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul]
      by_cases hlM : l.1 < M
      · simp only [hlM, ↓reduceIte, J_inf, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte]
        rw [hrev_prod x l.1 hlM, Finset.sum_smul, ← Finset.sum_attach (weakComps s l.1)]
        rfl
      · simp [hlM, J_inf]
  -- Component `r : Fin t` (finite place `p r` of jet order `hord r`):
  have hcomp_fin : ∀ r ∈ (Finset.univ : Finset (Fin t)),
      ∃ (lam : Fin (Nat.choose (s + hord r - 1) (hord r - 1) * rk r) → Fin s → (E →ₗ[F] F))
        (w : Fin (Nat.choose (s + hord r - 1) (hord r - 1) * rk r) → E),
        ∀ x : Fin s → E,
          recov (0, Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
              r (J_fin r (fun i => (∏ j : Fin s, liftP (x j)).coeff i.1))) =
            ∑ k, (∏ j : Fin s, lam k j (x j)) • w k := by
    intro r _
    obtain ⟨lamK, wK, hlamK⟩ := hrk r
    let hasseMap : ℕ → (E →ₗ[F] AdjoinRoot (p r)) := fun a =>
      { toFun := fun x => (shiftAt r (liftP x)).coeff a
        map_add' := fun x₁ x₂ => by rw [map_add, shiftAt_add, Polynomial.coeff_add]
        map_smul' := fun c x => by
          rw [map_smul, Polynomial.smul_eq_C_mul, shiftAt_mul, shiftAt_C, Polynomial.coeff_C_mul]
          exact (Algebra.smul_def c _).symm }
    have hhasse_prod : ∀ (x : Fin s → E) (l : ℕ),
        (shiftAt r (∏ j : Fin s, liftP (x j))).coeff l =
          ∑ a ∈ weakComps s l, ∏ j : Fin s, hasseMap (a j) (x j) := by
      intro x l
      rw [shiftAt_prod Finset.univ r (fun j => liftP (x j))]
      exact coeff_prod_eq_sum_weakComps s (fun j => shiftAt r (liftP (x j))) l
    have hcard_r : ∑ l : Fin (hord r), (weakComps s l.1).card =
        Nat.choose (s + hord r - 1) (hord r - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => (weakComps s l).card)]
      rw [Finset.sum_congr rfl fun l _ => card_weakComps s l hs]
      exact sum_jet_layer_choose hs (hord_pos r)
    let eR : Fin (Nat.choose (s + hord r - 1) (hord r - 1) * rk r) ≃
        (Σ l : Fin (hord r), weakComps s l.1) × Fin (rk r) :=
      (finProdFinEquiv.symm).trans
        (Equiv.prodCongr (Fintype.equivFinOfCardEq (by simp [hcard_r])).symm (Equiv.refl _))
    refine ⟨fun k j => (lamK (eR k).2 j).comp (hasseMap ((eR k).1.2.1 j)),
      fun k => recov (0, Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
        r (Pi.single (eR k).1.1 (wK (eR k).2))), fun x => ?_⟩
    have hdeg_prod : (∏ j : Fin s, liftP (x j)).natDegree < M := by
      have hle : (∏ j : Fin s, liftP (x j)).natDegree ≤ s * (m - 1) :=
        (Polynomial.natDegree_prod_le Finset.univ (fun j => liftP (x j))).trans
          ((Finset.sum_le_sum fun j _ => hliftP_deg (x j)).trans (by simp))
      dsimp [M]; omega
    have htoP : toPoly (fun i => (∏ j : Fin s, liftP (x j)).coeff i.1) = ∏ j : Fin s, liftP (x j) := by
      ext n
      rw [htoPoly_coeff]
      split_ifs with hn
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hdecomp_r : ((0 : Fin h_inf → F),
        Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
          r (J_fin r (fun i => (∏ j : Fin s, liftP (x j)).coeff i.1))) =
        ∑ l : Fin (hord r),
          ((0 : Fin h_inf → F),
            Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
              r (Pi.single l ((shiftAt r (∏ j : Fin s, liftP (x j))).coeff l.1))) := by
      ext
      · simp [Prod.fst_sum, Finset.sum_apply]
      · rename_i r' l'
        simp only [Prod.snd_sum, Finset.sum_apply, J_fin, LinearMap.coe_mk,
          AddHom.coe_mk, htoP]
        by_cases hrr : r' = r
        · subst hrr
          rw [Finset.sum_eq_single l']
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp [hrr]
    rw [hdecomp_r, map_sum]
    symm
    simp only [LinearMap.comp_apply]
    rw [Fintype.sum_equiv eR _ (fun q : (Σ l : Fin (hord r), weakComps s l.1) × Fin (rk r) =>
      (∏ j : Fin s, lamK q.2 j (hasseMap (q.1.2.1 j) (x j))) •
        recov (0, Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
          r (Pi.single q.1.1 (wK q.2)))) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hhasse_prod x l.1]
    have hsplit_a : ((0 : Fin h_inf → F),
        Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
          r (Pi.single l (∑ a ∈ weakComps s l.1, ∏ j : Fin s, hasseMap (a j) (x j)))) =
        ∑ a ∈ weakComps s l.1, ((0 : Fin h_inf → F),
          Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
            r (Pi.single l (∏ j : Fin s, hasseMap (a j) (x j)))) := by
      ext
      · simp [Prod.fst_sum]
      · rename_i r' l'
        simp only [Prod.snd_sum]
        by_cases hrr : r' = r
        · subst hrr
          by_cases hll : l' = l
          · subst hll; simp
          · simp [hll]
        · simp [hrr]
    rw [hsplit_a, map_sum, ← Finset.sum_attach (weakComps s l.1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hlamK (fun j => hasseMap (a.1 j) (x j))]
    have hsplit_k : ((0 : Fin h_inf → F),
        Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
          r (Pi.single l (∑ k : Fin (rk r),
            (∏ j : Fin s, lamK k j (hasseMap (a.1 j) (x j))) • wK k))) =
        ∑ k : Fin (rk r), (∏ j : Fin s, lamK k j (hasseMap (a.1 j) (x j))) •
          ((0 : Fin h_inf → F),
            Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
              r (Pi.single l (wK k))) := by
      ext
      · simp [Prod.fst_sum]
      · rename_i r' l'
        simp only [Prod.snd_sum]
        by_cases hrr : r' = r
        · subst hrr
          by_cases hll : l' = l
          · subst hll; simp
          · simp [hll]
        · simp [hrr]
    rw [hsplit_k, map_sum]
    refine Finset.sum_congr rfl fun k _ => (map_smul recov _ _).symm
  -- Combine Component 0 (`∞`) with the sum of all finite components `r : Fin t`!
  set N0 := if h_inf = 0 then 0 else Nat.choose (s + h_inf - 1) (h_inf - 1)
  set NF := ∑ r : Fin t, Nat.choose (s + hord r - 1) (hord r - 1) * rk r
  obtain ⟨lam0, w0, h0⟩ := hcomp_inf
  have hF_ex := hsum_decomp Finset.univ
    (fun r x => recov (0, Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r'))
      r (J_fin r (fun i => (∏ j : Fin s, liftP (x j)).coeff i.1))))
    (fun r => Nat.choose (s + hord r - 1) (hord r - 1) * rk r) hcomp_fin
  rcases hF_ex with ⟨lamF, wF, hF⟩
  refine ⟨fun k => if hk : k.1 < N0 then lam0 ⟨k.1, hk⟩ else lamF ⟨k.1 - N0, by omega⟩,
    fun k => if hk : k.1 < N0 then w0 ⟨k.1, hk⟩ else wF ⟨k.1 - N0, by omega⟩, fun x => ?_⟩
  have hdeg_prod : (∏ j : Fin s, liftP (x j)).natDegree < M := by
    have hle : (∏ j : Fin s, liftP (x j)).natDegree ≤ s * (m - 1) :=
      (Polynomial.natDegree_prod_le Finset.univ (fun j => liftP (x j))).trans
        ((Finset.sum_le_sum fun j _ => hliftP_deg (x j)).trans (by simp))
    dsimp [M]; omega
  let cP : Fin M → F := fun i => (∏ j : Fin s, liftP (x j)).coeff i.1
  have htoP : toPoly cP = ∏ j : Fin s, liftP (x j) := by
    ext n; rw [htoPoly_coeff]
    split_ifs with hn
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hprod_eq : ∏ j : Fin s, x j = recov (J cP) := by
    have h1 : Ψ (J cP) = cP :=
      congrArg (fun f : (Fin M → F) →ₗ[F] (Fin M → F) => f cP) hΨ
    change ∏ j : Fin s, x j = evalγ (Ψ (J cP))
    rw [h1]
    change ∏ j : Fin s, x j = Polynomial.aeval γ (toPoly cP)
    rw [htoP, map_prod]
    exact Finset.prod_congr rfl fun j _ => (hliftP_eval (x j)).symm
  have hJ_split : J cP = (J_inf cP, 0) +
      ∑ r : Fin t, ((0 : Fin h_inf → F),
        Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r')) r (J_fin r cP)) := by
    ext
    · simp [J, Prod.fst_sum]
    · rename_i r' l'
      change J_fin r' cP l' = (0 : Fin (hord r') → AdjoinRoot (p r')) l' +
        (∑ r : Fin t, ((0 : Fin h_inf → F),
          Pi.single (M := fun r' : Fin t => Fin (hord r') → AdjoinRoot (p r')) r (J_fin r cP))).2 r' l'
      rw [Pi.zero_apply, zero_add, Prod.snd_sum, Finset.sum_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single r']
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hprod_eq, hJ_split, map_add, map_sum, h0 x, hF x, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.1 < N0 := k.2
    have hkeq : (⟨k.1, hk⟩ : Fin N0) = k := Fin.ext rfl
    dsimp only
    simp only [Fin.val_castAdd, hk, ↓reduceDIte, hkeq]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk2 : k.1 < NF := k.2
    have hnot : ¬ (N0 + k.1 < N0) := by omega
    have hsub : (⟨N0 + k.1 - N0, by omega⟩ : Fin NF) = k := Fin.ext (by dsimp only; omega)
    dsimp only
    simp only [Fin.val_natAdd, hnot, ↓reduceDIte, hsub]

/-- Abstract layer-specification validity for Hermite jet interpolation:
each item `(k, r_k, takes)` specifies degree `k ≥ 1`, valid rank `r_k` at `(s, k)`, and a
nonincreasing list `takes = [t_1, t_2, ..., t_H]` with `t_1 ≤ places k`. -/
def ValidTakes (cap : ℕ) : List ℕ → Prop
  | [] => True
  | t :: rest => t ≤ cap ∧ ValidTakes t rest

/-- Total degree length contributed by layer counts `takes` at degree `k`: `k * ∑ takes`. -/
def takesLen (takes : List ℕ) : ℕ :=
  takes.foldl (· + ·) 0

/-- Total jet-layer cost contributed by `takes` at arity `s` and base cost `term`:
`∑_{h = 1}^H t_h * C(s + h - 2, h - 1) * term`. -/
def takesCostGo (s term : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | h, t :: rest => t * Nat.choose (s + h - 2) (h - 1) * term + takesCostGo s term (h + 1) rest

/-- **Inductive Valid Multiplication-Rank Certificate (`96X §§5.2–5.3`):**
Every derivation `ValidMulBound s m R` is proved algebraically sound (`validMulBound_sound`),
implying `HasMulDecomp F E s R` for EVERY finite field `F` and EVERY degree-`m` extension `E / F`. -/
inductive ValidMulBound : ℕ → ℕ → ℕ → Prop
  | mono {s m R R' : ℕ} : ValidMulBound s m R → R ≤ R' → ValidMulBound s m R'
  | one_factor (m : ℕ) : 1 ≤ m → ValidMulBound 1 m m
  | one_deg (s : ℕ) : 1 ≤ s → ValidMulBound s 1 1
  | trivial (s m : ℕ) : 1 ≤ s → 1 ≤ m → ValidMulBound s m (m ^ s)
  | karatsuba : ValidMulBound 2 2 3
  | split {a b m r₁ r₂ : ℕ} : 1 ≤ a → 1 ≤ b →
      ValidMulBound a m r₁ → ValidMulBound b m r₂ → ValidMulBound (a + b) m (r₁ * r₂)
  | tower_quad_four {m r : ℕ} : 2 ≤ m → ValidMulBound 4 m r → ValidMulBound 4 (2 * m) (5 * r)
  | hermite_layers {s m : ℕ} (items : List (ℕ × ℕ × List ℕ)) :
      1 ≤ s → 1 ≤ m →
      (items.map Prod.fst).Nodup →
      (∀ it ∈ items, 1 ≤ it.1) →
      (∀ it ∈ items, ValidMulBound s it.1 it.2.1) →
      (∀ it ∈ items, ValidTakes (places it.1) it.2.2) →
      s * (m - 1) + 1 ≤ (items.map fun it => it.1 * takesLen it.2.2).sum →
      ValidMulBound s m (items.map fun it => takesCostGo s it.2.1 1 it.2.2).sum

/-- Converting a nonincreasing layer-count list `takes = [t_1, ..., t_H]` (`t_1 ≤ cap`) into
per-place jet multiplicities `ord j = #{h | j < t_h}` preserves both total length and total
Hermite jet cost (by the hockey-stick identity `sum_jet_layer_choose`). -/
theorem takes_to_place_orders {s term cap : ℕ} (hs : 1 ≤ s) (takes : List ℕ)
    (hvalid : ValidTakes cap takes) :
    let ord : Fin cap → ℕ := fun j => (takes.filter (fun t => j.1 < t)).length
    ∑ j : Fin cap, ord j = takesLen takes ∧
      ∑ j : Fin cap, (if ord j = 0 then 0 else Nat.choose (s + ord j - 1) (ord j - 1) * term) =
        takesCostGo s term 1 takes := by
  have hgen : ∀ (h0 : ℕ) (_ : 1 ≤ h0) (cap : ℕ) (ts : List ℕ), ValidTakes cap ts →
      let ord : Fin cap → ℕ := fun j => (ts.filter (fun t => j.1 < t)).length
      (∑ j : Fin cap, ord j = ts.foldl (· + ·) 0) ∧
      (∑ j : Fin cap, ∑ l ∈ Finset.range (ord j), Nat.choose (s + (h0 + l) - 2) (h0 + l - 1) * term =
        takesCostGo s term h0 ts) := by
    intro h0 hh0 cap ts
    induction ts generalizing h0 cap with
    | nil => intro _; simp [takesCostGo]
    | cons t rest ih =>
      intro hval
      rcases hval with ⟨ht_le, hrest⟩
      have ih_t := ih (h0 + 1) (by omega) t hrest
      have hall_le : ∀ x ∈ rest, x ≤ t := by
        clear ih ih_t ht_le
        induction rest generalizing t with
        | nil => intro _ hx; exact False.elim (List.not_mem_nil hx)
        | cons u us ihu =>
          intro x hx
          rcases hrest with ⟨hu, hus⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hu
          · exact (ihu u hus x hx').trans hu
      have hord_cons : ∀ j : Fin cap,
          ((t :: rest).filter (fun u => j.1 < u)).length =
            if j.1 < t then 1 + (rest.filter (fun u => j.1 < u)).length else 0 := by
        intro j
        by_cases hj : j.1 < t
        · simp [hj, add_comm]
        · have hnil : rest.filter (fun u => j.1 < u) = [] := by
            rw [List.filter_eq_nil_iff]
            intro u hu; simp; have := hall_le u hu; omega
          simp [hj, hnil]
      constructor
      · have hfold : ∀ (init : ℕ) (L : List ℕ), L.foldl (· + ·) init = init + L.foldl (· + ·) 0 := by
          intro init L; induction L generalizing init with
          | nil => simp
          | cons a as iha =>
            simp only [List.foldl_cons, zero_add]
            rw [iha (init + a), iha a]; omega
        simp only [List.foldl_cons, zero_add]
        rw [hfold t rest]
        have hsum_split : ∑ j : Fin cap, ((t :: rest).filter (fun u => j.1 < u)).length =
            ∑ j : Fin t, (1 + (rest.filter (fun u => j.1 < u)).length) := by
          refine Finset.sum_bij_ne_zero (fun j _ hj => ⟨j.1, by
            by_contra hge; rw [hord_cons j] at hj; simp only [hge, ↓reduceIte] at hj; exact hj rfl⟩) ?_ ?_ ?_ ?_
          · intro _ _ _; exact Finset.mem_univ _
          · intro j₁ _ _ j₂ _ _ heq; exact Fin.ext (congrArg (fun x : Fin t => x.1) heq)
          · intro j _ _
            refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 ht_le⟩, Finset.mem_univ _, ?_, by simp⟩
            rw [hord_cons]; simp [j.2]
          · intro j _ hj
            have hlt : j.1 < t := by
              by_contra hge; rw [hord_cons j] at hj; simp only [hge, ↓reduceIte] at hj; exact hj rfl
            exact (hord_cons j).trans (by simp [hlt])
        rw [hsum_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, ih_t.1]
      · simp only [takesCostGo]
        have hsum_split : ∑ j : Fin cap,
            ∑ l ∈ Finset.range (((t :: rest).filter (fun u => j.1 < u)).length),
              Nat.choose (s + (h0 + l) - 2) (h0 + l - 1) * term =
            ∑ j : Fin t, (Nat.choose (s + h0 - 2) (h0 - 1) * term +
              ∑ l ∈ Finset.range ((rest.filter (fun u => j.1 < u)).length),
                Nat.choose (s + (h0 + 1 + l) - 2) (h0 + 1 + l - 1) * term) := by
          refine Finset.sum_bij_ne_zero (fun j _ hj => ⟨j.1, by
            by_contra hge; rw [hord_cons j] at hj; simp only [hge, ↓reduceIte] at hj; simp at hj⟩) ?_ ?_ ?_ ?_
          · intro _ _ _; exact Finset.mem_univ _
          · intro j₁ _ _ j₂ _ _ heq; exact Fin.ext (congrArg (fun x : Fin t => x.1) heq)
          · intro j _ hj
            refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 ht_le⟩, Finset.mem_univ _, ?_, by simp⟩
            intro h0'
            rw [hord_cons] at h0'
            simp only [j.2, ↓reduceIte] at h0'
            rw [add_comm, Finset.sum_range_succ'] at h0'
            simp only [add_zero] at h0'
            have hrew : ∑ k ∈ Finset.range (List.filter (fun u => decide (j.1 < u)) rest).length,
                Nat.choose (s + (h0 + (k + 1)) - 2) (h0 + (k + 1) - 1) * term =
                ∑ k ∈ Finset.range (List.filter (fun u => decide (j.1 < u)) rest).length,
                Nat.choose (s + (h0 + 1 + k) - 2) (h0 + 1 + k - 1) * term := by
              refine Finset.sum_congr rfl fun k _ => by congr 2 <;> omega
            rw [add_comm, hrew] at h0'
            exact hj h0'
          · intro j _ hj
            have hlt : j.1 < t := by
              by_contra hge; rw [hord_cons j] at hj; simp only [hge, ↓reduceIte] at hj; simp at hj
            have hord_eq : ((t :: rest).filter (fun u => j.1 < u)).length =
                1 + (rest.filter (fun u => j.1 < u)).length := (hord_cons j).trans (by simp [hlt])
            conv_lhs => rw [hord_eq, add_comm, Finset.sum_range_succ']
            simp only [add_zero]
            conv_lhs => rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by congr 2 <;> omega
        rw [hsum_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, ih_t.2]
        ring
  have h1 := hgen 1 (le_refl 1) cap takes hvalid
  refine ⟨h1.1, ?_⟩
  rw [← h1.2]
  refine Finset.sum_congr rfl fun j _ => ?_
  set ord := (takes.filter (fun t => j.1 < t)).length with hord_def
  change (if ord = 0 then 0 else Nat.choose (s + ord - 1) (ord - 1) * term) =
    ∑ l ∈ Finset.range ord, Nat.choose (s + (1 + l) - 2) (1 + l - 1) * term
  by_cases h0 : ord = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 1 ≤ ord := Nat.pos_of_ne_zero h0
    rw [← sum_jet_layer_choose hs hpos, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by congr 2 <;> omega

/-- Same-universe algebraic soundness of `ValidMulBound` (both `F` and `E` in `Type u`,
so intermediate fields `K ⊆ E` and `AdjoinRoot p` stay in `Type u`). -/
theorem validMulBound_sound_same_univ.{u} {s m R : ℕ} (h : ValidMulBound s m R) :
    ∀ (F E : Type u) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E],
      Module.finrank F E = m → HasMulDecomp F E s R := by
  induction h with
  | mono _ hle ih =>
    intro F E _ _ _ _ _ hfin
    exact hasMulDecomp_mono (ih F E hfin) hle
  | one_factor m hm_pos =>
    intro F E _ _ _ _ _ hfin
    exact hasMulDecomp_one_factor hm_pos hfin
  | one_deg s _ =>
    intro F E _ _ _ _ _ hfin
    exact hasMulDecomp_one_deg hfin s
  | trivial s m _ hm_pos =>
    intro F E _ _ _ _ _ hfin
    exact hasMulDecomp_trivial hm_pos hfin
  | karatsuba =>
    intro F E _ _ _ _ _ hfin
    exact hasMulDecomp_karatsuba hfin
  | split _ _ _ _ ih₁ ih₂ =>
    intro F E _ _ _ _ _ hfin
    exact hasMulDecomp_split (ih₁ F E hfin) (ih₂ F E hfin)
  | tower_quad_four hm2 _ ih =>
    intro F E _ _ _ _ _ hfin
    exact hasMulDecomp_tower_quad_four hm2 hfin (fun K _ _ _ hK => ih F K hK)
  | @hermite_layers s m items hs hm_pos hnodup hdeg_pos _ htakes hlen ih =>
    intro F E _ _ _ _ _ hfin
    classical
    let ordOf : (it : ℕ × ℕ × List ℕ) → Fin (places it.1) → ℕ :=
      fun it j => (it.2.2.filter (fun t => j.1 < t)).length
    let item1Opt := items.find? (fun it => it.1 == 1)
    let h_inf : ℕ :=
      match item1Opt with
      | none => 0
      | some it => (it.2.2.filter (fun t => 0 < t)).length
    have hex_pick : ∀ it ∈ items,
        ∃ φ : {j : Fin (places it.1) // it.1 = 1 → j.1 ≠ 0} → MonicIrred F it.1,
          Function.Injective φ := by
      intro it hit
      have hk1 : 1 ≤ it.1 := hdeg_pos it hit
      by_cases h1 : it.1 = 1
      · have hcard_dom : Fintype.card {j : Fin (places it.1) // it.1 = 1 → j.1 ≠ 0} = 2 := by
          rw [h1, places]
          have : Fintype.card {j : Fin 3 // (1 : ℕ) = 1 → j.1 ≠ 0} = 2 := by decide
          exact this
        have hcard_cod : 2 ≤ Fintype.card (MonicIrred F it.1) := by
          have := cardMonicIrred_one_add_one_ge_places F
          rw [places] at this
          rw [h1]; change 2 ≤ cardMonicIrred F 1; omega
        obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (by omega :
          Fintype.card {j : Fin (places it.1) // it.1 = 1 → j.1 ≠ 0} ≤ Fintype.card (MonicIrred F it.1))
        exact ⟨emb, emb.injective⟩
      · have hk2 : 2 ≤ it.1 := by omega
        have hcard_dom : Fintype.card {j : Fin (places it.1) // it.1 = 1 → j.1 ≠ 0} ≤ places it.1 := by
          calc
            Fintype.card {j : Fin (places it.1) // it.1 = 1 → j.1 ≠ 0}
              ≤ Fintype.card (Fin (places it.1)) := Fintype.card_subtype_le _
            _ = places it.1 := Fintype.card_fin _
        have hcard_cod : places it.1 ≤ Fintype.card (MonicIrred F it.1) :=
          cardMonicIrred_ge_places F hk2
        obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (hcard_dom.trans hcard_cod)
        exact ⟨emb, emb.injective⟩
    choose pickPlace hpick_inj using hex_pick
    let Slot := Σ (idx : Fin items.length),
      {j : Fin (places (items.get idx).1) //
        ((items.get idx).1 = 1 → j.1 ≠ 0) ∧ 1 ≤ ordOf (items.get idx) j}
    let t := Fintype.card Slot
    let eSlot : Fin t ≃ Slot := (Fintype.equivFin Slot).symm
    let pFun : Fin t → Polynomial F := fun r =>
      let sl := eSlot r
      let it := items.get sl.1
      (pickPlace it (List.get_mem items sl.1) ⟨sl.2.1, sl.2.2.1⟩).1
    have hp_mon : ∀ r, (pFun r).Monic := fun r =>
      (pickPlace _ (List.get_mem items (eSlot r).1) _).2.1
    have hp_irr : ∀ r, Irreducible (pFun r) := fun r =>
      (pickPlace _ (List.get_mem items (eSlot r).1) _).2.2.1
    have hp_deg : ∀ r, (pFun r).natDegree = (items.get (eSlot r).1).1 := fun r =>
      (pickPlace _ (List.get_mem items (eSlot r).1) _).2.2.2
    have hp_dist : Function.Injective pFun := by
      intro r₁ r₂ heq
      have hdeg_eq : (items.get (eSlot r₁).1).1 = (items.get (eSlot r₂).1).1 := by
        rw [← hp_deg r₁, ← hp_deg r₂, heq]
      have hidx_eq : (eSlot r₁).1 = (eSlot r₂).1 := by
        have hmap : (items.map Prod.fst).get ⟨(eSlot r₁).1.1, by simp⟩ =
            (items.map Prod.fst).get ⟨(eSlot r₂).1.1, by simp⟩ := by
          simpa using hdeg_eq
        have hnod := List.nodup_iff_injective_get.mp hnodup hmap
        exact Fin.ext (congrArg (fun x : Fin (items.map Prod.fst).length => x.1) hnod)
      apply eSlot.injective
      rcases h1 : eSlot r₁ with ⟨i₁, j₁⟩
      rcases h2 : eSlot r₂ with ⟨i₂, j₂⟩
      rw [h1, h2] at hidx_eq
      subst hidx_eq
      have hp_eq : pickPlace (items.get i₁) (List.get_mem items i₁) ⟨j₁.1, j₁.2.1⟩ =
          pickPlace (items.get i₁) (List.get_mem items i₁) ⟨j₂.1, j₂.2.1⟩ := by
        apply Subtype.ext
        dsimp only [pFun] at heq
        rw [h1, h2] at heq
        exact heq
      have hj_eq : j₁ = j₂ := Subtype.ext (congrArg
        (fun x : {j : Fin (places (items.get i₁).1) // (items.get i₁).1 = 1 → j.1 ≠ 0} => x.1)
        (hpick_inj _ _ hp_eq))
      subst hj_eq
      rfl
    let hordFun : Fin t → ℕ := fun r => ordOf (items.get (eSlot r).1) (eSlot r).2.1
    have hord_pos : ∀ r, 1 ≤ hordFun r := fun r => (eSlot r).2.2.2
    let rkFun : Fin t → ℕ := fun r => (items.get (eSlot r).1).2.1
    have hrk_ok : ∀ r : Fin t, HasMulDecomp F (AdjoinRoot (pFun r)) s (rkFun r) := by
      intro r
      have : Fact (Irreducible (pFun r)) := ⟨hp_irr r⟩
      let it := items.get (eSlot r).1
      have hit : it ∈ items := List.get_mem items (eSlot r).1
      let pb := AdjoinRoot.powerBasis (hp_mon r).ne_zero
      let : Fintype (AdjoinRoot (pFun r)) := Fintype.ofEquiv _ pb.basis.equivFun.symm.toEquiv
      have hfinK : Module.finrank F (AdjoinRoot (pFun r)) = it.1 := by
        rw [pb.finrank, AdjoinRoot.powerBasis_dim, hp_deg r]
      exact ih it hit F (AdjoinRoot (pFun r)) hfinK
    have hlist_sum : ∀ (L : List (ℕ × ℕ × List ℕ)) (f : (ℕ × ℕ × List ℕ) → ℕ),
        (L.map f).sum = ∑ idx : Fin L.length, f (L.get idx) := by
      intro L f
      induction L with
      | nil => simp
      | cons a as ihL =>
        rw [List.map_cons, List.sum_cons, ihL]
        symm
        exact Fin.sum_univ_succ (fun idx : Fin (as.length + 1) => f ((a :: as).get idx))
    have hfind_spec : ∀ idx : Fin items.length, (items.get idx).1 = 1 →
        item1Opt = some (items.get idx) := by
      intro idx h1
      cases hf : item1Opt with
      | none =>
        have hfalse := List.find?_eq_none.mp hf (items.get idx) (List.get_mem items idx)
        have h1b : ((items.get idx).1 == 1) = true := beq_iff_eq.mpr h1
        exact False.elim (hfalse h1b)
      | some it' =>
        have hmem' := List.mem_of_find?_eq_some hf
        have h1' : it'.1 = 1 := by simpa using List.find?_some hf
        obtain ⟨idx', rfl⟩ := List.mem_iff_get.mp hmem'
        have hmap : (items.map Prod.fst).get ⟨idx'.1, by simp⟩ =
            (items.map Prod.fst).get ⟨idx.1, by simp⟩ := by
          simpa using h1'.trans h1.symm
        have heq_idx : idx' = idx := Fin.ext (congrArg
          (fun x : Fin (items.map Prod.fst).length => x.1)
          (List.nodup_iff_injective_get.mp hnodup hmap))
        subst heq_idx; rfl
    have hfind_none : item1Opt = none → ∀ idx : Fin items.length, (items.get idx).1 ≠ 1 := by
      intro hnone idx h1
      have hsp := hfind_spec idx h1
      rw [hnone] at hsp
      cases hsp
    have hlen_eq : h_inf + ∑ r : Fin t, (pFun r).natDegree * hordFun r =
        (items.map fun it => it.1 * takesLen it.2.2).sum := by
      rw [Fintype.sum_equiv eSlot _ (fun sl : Slot =>
        (items.get sl.1).1 * ordOf (items.get sl.1) sl.2.1) (fun r => by simp [hp_deg, hordFun]),
        Fintype.sum_sigma, hlist_sum]
      have hitem_len : ∀ idx : Fin items.length,
          (if h1 : (items.get idx).1 = 1 then ordOf (items.get idx) ⟨0, by rw [h1, places]; omega⟩ else 0) +
            ∑ j : {j : Fin (places (items.get idx).1) //
              ((items.get idx).1 = 1 → j.1 ≠ 0) ∧ 1 ≤ ordOf (items.get idx) j},
              (items.get idx).1 * ordOf (items.get idx) j.1 =
            (items.get idx).1 * takesLen (items.get idx).2.2 := by
        intro idx
        set it := items.get idx
        have htk := (takes_to_place_orders (term := it.2.1) hs it.2.2 (htakes it (List.get_mem items idx))).1
        rw [← htk, Finset.mul_sum]
        by_cases hk1 : it.1 = 1
        · simp only [hk1, ↓reduceDIte, one_mul]
          let j0 : Fin (places it.1) := ⟨0, by rw [hk1, places]; omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          congr 1
          symm
          refine Finset.sum_bij_ne_zero (fun j hj hne => ⟨j, ⟨fun _ h0 =>
            (Finset.mem_erase.mp hj).1 (Fin.ext h0), Nat.pos_of_ne_zero hne⟩⟩) ?_ ?_ ?_ ?_
          · intro _ _ _; exact Finset.mem_univ _
          · intro j₁ _ _ j₂ _ _ h; exact congrArg Subtype.val h
          · intro j _ _
            refine ⟨j.1, Finset.mem_erase.mpr ⟨fun h => j.2.1 hk1 (congrArg Fin.val h), Finset.mem_univ _⟩,
              Nat.ne_of_gt j.2.2, rfl⟩
          · intro _ _ _; rfl
        · simp only [hk1, ↓reduceDIte, zero_add]
          symm
          refine Finset.sum_bij_ne_zero (fun j _ hne => ⟨j, ⟨fun h1 => False.elim (hk1 h1),
            Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)⟩⟩) ?_ ?_ ?_ ?_
          · intro _ _ _; exact Finset.mem_univ _
          · intro j₁ _ _ j₂ _ _ h; exact congrArg Subtype.val h
          · intro j _ _
            refine ⟨j.1, Finset.mem_univ _,
              mul_ne_zero (Nat.ne_of_gt (hdeg_pos it (List.get_mem items idx))) (Nat.ne_of_gt j.2.2), rfl⟩
          · intro _ _ _; rfl
      have hinf_sum : h_inf =
          ∑ idx : Fin items.length,
            if h1 : (items.get idx).1 = 1 then ordOf (items.get idx) ⟨0, by rw [h1, places]; omega⟩ else 0 := by
        cases hf : item1Opt with
        | none =>
          have hno := hfind_none hf
          dsimp only [h_inf]; rw [hf]; symm
          exact Finset.sum_eq_zero fun idx _ => by simp only [hno idx, ↓reduceDIte]
        | some it' =>
          have hmem' := List.mem_of_find?_eq_some hf
          have h1' : it'.1 = 1 := by simpa using List.find?_some hf
          obtain ⟨idx0, rfl⟩ := List.mem_iff_get.mp hmem'
          rw [Finset.sum_eq_single idx0]
          · dsimp only [h_inf, ordOf]; rw [hf]; simp only [h1', ↓reduceDIte]
          · intro idx _ hne
            have hne1 : (items.get idx).1 ≠ 1 := fun h1 => by
              have hmap : (items.map Prod.fst).get ⟨idx.1, by simp⟩ =
                  (items.map Prod.fst).get ⟨idx0.1, by simp⟩ := by simpa using h1.trans h1'.symm
              exact hne (Fin.ext (congrArg
                (fun x : Fin (items.map Prod.fst).length => x.1)
                (List.nodup_iff_injective_get.mp hnodup hmap)))
            simp only [hne1, ↓reduceDIte]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hinf_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun idx _ => hitem_len idx
    have hcost_le :
        (if h_inf = 0 then 0 else Nat.choose (s + h_inf - 1) (h_inf - 1)) +
          ∑ r : Fin t, Nat.choose (s + hordFun r - 1) (hordFun r - 1) * rkFun r ≤
          (items.map fun it => takesCostGo s it.2.1 1 it.2.2).sum := by
      rw [Fintype.sum_equiv eSlot _ (fun sl : Slot =>
        Nat.choose (s + ordOf (items.get sl.1) sl.2.1 - 1) (ordOf (items.get sl.1) sl.2.1 - 1) *
          (items.get sl.1).2.1) (fun r => rfl),
        Fintype.sum_sigma, hlist_sum]
      have hrk1_pos : ∀ idx : Fin items.length, (items.get idx).1 = 1 → 1 ≤ (items.get idx).2.1 := by
        intro idx h1
        obtain ⟨lam, w, hlam⟩ := ih (items.get idx) (List.get_mem items idx) F F
          (by rw [h1]; exact Module.finrank_self F)
        by_contra h0
        have hR0 : (items.get idx).2.1 = 0 := by omega
        have heq1 := hlam (fun _ => (1 : F))
        rw [Finset.prod_const_one] at heq1
        have hsum0 : ∑ k : Fin (items.get idx).2.1, (∏ j : Fin s, lam k j 1) • w k = 0 := by
          refine Finset.sum_eq_zero fun k _ => False.elim (by have := k.2; omega)
        exact one_ne_zero (heq1.trans hsum0)
      have hitem_cost : ∀ idx : Fin items.length,
          (if h1 : (items.get idx).1 = 1 then
            let o0 := ordOf (items.get idx) ⟨0, by rw [h1, places]; omega⟩
            if o0 = 0 then 0 else Nat.choose (s + o0 - 1) (o0 - 1)
          else 0) +
            ∑ j : {j : Fin (places (items.get idx).1) //
              ((items.get idx).1 = 1 → j.1 ≠ 0) ∧ 1 ≤ ordOf (items.get idx) j},
              Nat.choose (s + ordOf (items.get idx) j.1 - 1) (ordOf (items.get idx) j.1 - 1) *
                (items.get idx).2.1 ≤
            takesCostGo s (items.get idx).2.1 1 (items.get idx).2.2 := by
        intro idx
        set it := items.get idx
        have htk := (takes_to_place_orders (term := it.2.1) hs it.2.2 (htakes it (List.get_mem items idx))).2
        change ∑ j : Fin (places it.1),
            (if ordOf it j = 0 then 0 else Nat.choose (s + ordOf it j - 1) (ordOf it j - 1) * it.2.1) =
          takesCostGo s it.2.1 1 it.2.2 at htk
        rw [← htk]
        by_cases hk1 : it.1 = 1
        · simp only [hk1, ↓reduceDIte]
          let j0 : Fin (places it.1) := ⟨0, by rw [hk1, places]; omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          refine Nat.add_le_add ?_ (le_of_eq ?_)
          · set o0 := ordOf it ⟨0, by rw [hk1, places]; omega⟩
            by_cases h0 : o0 = 0
            · simp [h0]
            · simp only [h0, ↓reduceIte]
              exact Nat.le_mul_of_pos_right _ (hrk1_pos idx hk1)
          · symm
            refine Finset.sum_bij_ne_zero (fun j hj hne => ⟨j, ⟨fun _ h0 =>
              (Finset.mem_erase.mp hj).1 (Fin.ext h0), by
                by_contra hle; have h0 : ordOf it j = 0 := by omega
                simp only [h0, ↓reduceIte] at hne; exact hne rfl⟩⟩) ?_ ?_ ?_ ?_
            · intro _ _ _; exact Finset.mem_univ _
            · intro j₁ _ _ j₂ _ _ h; exact congrArg Subtype.val h
            · intro j _ hne
              refine ⟨j.1, Finset.mem_erase.mpr ⟨fun h => j.2.1 hk1 (congrArg Fin.val h), Finset.mem_univ _⟩,
                ?_, rfl⟩
              have hpos : ordOf it j.1 ≠ 0 := Nat.ne_of_gt j.2.2
              simpa only [hpos, ↓reduceIte] using hne
            · intro j _ hne
              have hpos : ordOf it j ≠ 0 := by
                intro h0; simp only [h0, ↓reduceIte] at hne; exact hne rfl
              simp only [hpos, ↓reduceIte]
        · simp only [hk1, ↓reduceDIte, zero_add]
          refine le_of_eq ?_
          symm
          refine Finset.sum_bij_ne_zero (fun j _ hne => ⟨j, ⟨fun h1 => False.elim (hk1 h1), by
            by_contra hle; have h0 : ordOf it j = 0 := by omega
            simp only [h0, ↓reduceIte] at hne; exact hne rfl⟩⟩) ?_ ?_ ?_ ?_
          · intro _ _ _; exact Finset.mem_univ _
          · intro j₁ _ _ j₂ _ _ h; exact congrArg Subtype.val h
          · intro j _ hne
            refine ⟨j.1, Finset.mem_univ _, ?_, rfl⟩
            have hpos : ordOf it j.1 ≠ 0 := Nat.ne_of_gt j.2.2
            simpa only [hpos, ↓reduceIte] using hne
          · intro j _ hne
            have hpos : ordOf it j ≠ 0 := by
              intro h0; simp only [h0, ↓reduceIte] at hne; exact hne rfl
            simp only [hpos, ↓reduceIte]
      have hinf_cost : (if h_inf = 0 then 0 else Nat.choose (s + h_inf - 1) (h_inf - 1)) =
          ∑ idx : Fin items.length,
            if h1 : (items.get idx).1 = 1 then
              let o0 := ordOf (items.get idx) ⟨0, by rw [h1, places]; omega⟩
              if o0 = 0 then 0 else Nat.choose (s + o0 - 1) (o0 - 1)
            else 0 := by
        cases hf : item1Opt with
        | none =>
          have hno := hfind_none hf
          have hinf0 : h_inf = 0 := by dsimp only [h_inf]; rw [hf]
          rw [hinf0]; simp only [↓reduceIte]; symm
          exact Finset.sum_eq_zero fun idx _ => by simp only [hno idx, ↓reduceDIte]
        | some it' =>
          have hmem' := List.mem_of_find?_eq_some hf
          have h1' : it'.1 = 1 := by simpa using List.find?_some hf
          obtain ⟨idx0, rfl⟩ := List.mem_iff_get.mp hmem'
          rw [Finset.sum_eq_single idx0]
          · have hinf_eq : h_inf = ordOf (items.get idx0) ⟨0, by rw [h1', places]; omega⟩ := by
              dsimp only [h_inf, ordOf]; rw [hf]
            rw [hinf_eq]; simp only [h1', ↓reduceDIte]
          · intro idx _ hne
            have hne1 : (items.get idx).1 ≠ 1 := fun h1 => by
              have hmap : (items.map Prod.fst).get ⟨idx.1, by simp⟩ =
                  (items.map Prod.fst).get ⟨idx0.1, by simp⟩ := by simpa using h1.trans h1'.symm
              exact hne (Fin.ext (congrArg
                (fun x : Fin (items.map Prod.fst).length => x.1)
                (List.nodup_iff_injective_get.mp hnodup hmap)))
            simp only [hne1, ↓reduceDIte]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hinf_cost, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun idx _ => hitem_cost idx
    exact hasMulDecomp_mono
      (hasMulDecomp_hermite_places hs hm_pos hfin pFun hp_mon hp_irr hp_dist hordFun hord_pos
        rkFun hrk_ok h_inf (hlen_eq ▸ hlen)) hcost_le

/-- **Master Algebraic Soundness of `ValidMulBound` (`96X §§5.2–5.3`):**
Every `ValidMulBound s m R` guarantees an actual rank-`R` multiplication formula
`HasMulDecomp F E s R` over EVERY finite field `F` and EVERY degree-`m` extension `E / F`
(in arbitrary universes)! -/
theorem validMulBound_sound.{u, v} {s m R : ℕ} (h : ValidMulBound s m R) :
    ∀ {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E],
      Module.finrank F E = m → HasMulDecomp F E s R := by
  intro F E _ _ _ _ _ hfin
  classical
  obtain ⟨p, hfact, ⟨e⟩⟩ := exists_algEquiv_adjoinRoot (F := F) (E := E)
  let pb := AdjoinRoot.powerBasis hfact.out.ne_zero
  let : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ pb.basis.equivFun.symm.toEquiv
  have hfinA : Module.finrank F (AdjoinRoot p) = m := by
    rw [e.toLinearEquiv.finrank_eq, hfin]
  exact hasMulDecomp_of_algEquiv e (validMulBound_sound_same_univ h F (AdjoinRoot p) hfinA)

/-! ### 3D. Certified Four-Factor Hermite Jet Schedule (`R(4, 31) ≤ 2720`) & Five-Leg `< 87,676` -/

theorem validMulBound_4_1 : ValidMulBound 4 1 1 :=
  ValidMulBound.one_deg 4 (by omega)

/-- `R(4, 2) ≤ 9` by pairing two Karatsuba products (`3 * 3 = 9`). -/
theorem validMulBound_4_2 : ValidMulBound 4 2 9 :=
  ValidMulBound.split (a := 2) (b := 2) (by omega) (by omega)
    ValidMulBound.karatsuba ValidMulBound.karatsuba

/-- `R(4, 3) ≤ 34`: rational lengths `[3, 2, 2]` (layers `[3, 3, 1]`) and one quadratic place `[1]`. -/
theorem validMulBound_4_3 : ValidMulBound 4 3 34 := by
  have hp := places_small_values
  have h := ValidMulBound.hermite_layers (s := 4) (m := 3)
    [(1, 1, [3, 3, 1]), (2, 9, [1])]
    (by omega) (by omega) (by decide)
    (fun it hit => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hit; rcases hit with rfl | rfl <;> omega)
    (fun it hit => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact validMulBound_4_1
      · exact validMulBound_4_2)
    (fun it hit => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · simp [ValidTakes, hp.1]
      · simp [ValidTakes, hp.2.1])
    (by decide)
  convert h using 1
  decide

/-- `R(4, 4) ≤ 45`: degree-2 tower over quadratic extension (`5 * 9 = 45`). -/
theorem validMulBound_4_4 : ValidMulBound 4 4 45 :=
  ValidMulBound.tower_quad_four (m := 2) (r := 9) (by omega) validMulBound_4_2

/-- `R(4, 5) ≤ 122`: rational lengths `[3, 3, 3]` (layers `[3, 3, 3]`), quadratic `[1]`, two cubics `[1, 1]`. -/
theorem validMulBound_4_5 : ValidMulBound 4 5 122 := by
  have hp := places_small_values
  have h := ValidMulBound.hermite_layers (s := 4) (m := 5)
    [(1, 1, [3, 3, 3]), (2, 9, [1]), (3, 34, [2])]
    (by omega) (by omega) (by decide)
    (fun it hit => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hit; rcases hit with rfl | rfl | rfl <;> omega)
    (fun it hit => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl
      · exact validMulBound_4_1
      · exact validMulBound_4_2
      · exact validMulBound_4_3)
    (fun it hit => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl
      · simp [ValidTakes, hp.1]
      · simp [ValidTakes, hp.2.1]
      · simp [ValidTakes, hp.2.2.1])
    (by decide)
  convert h using 1
  decide

/-- `R(4, 6) ≤ 170`: degree-2 tower over cubic extension (`5 * 34 = 170`). -/
theorem validMulBound_4_6 : ValidMulBound 4 6 170 :=
  ValidMulBound.tower_quad_four (m := 3) (r := 34) (by omega) validMulBound_4_3

/-- **Four-Factor Degree-31 Hermite Jet Schedule (`96X §5.2`):**
`R(4, 31) ≤ 2720` using rational lengths `[5, 5, 5]`, quadratic `[2]`, and `2, 3, 6, 9` simple
places of degrees `3, 4, 5, 6` (total Hermite length `121 = 4 * 30 + 1`). -/
theorem validMulBound_4_31 : ValidMulBound 4 31 2720 := by
  have hp := places_small_values
  have h := ValidMulBound.hermite_layers (s := 4) (m := 31)
    [(1, 1, [3, 3, 3, 3, 3]), (2, 9, [1, 1]), (3, 34, [2]),
     (4, 45, [3]), (5, 122, [6]), (6, 170, [9])]
    (by omega) (by omega) (by decide)
    (fun it hit => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun it hit => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
      · exact validMulBound_4_1
      · exact validMulBound_4_2
      · exact validMulBound_4_3
      · exact validMulBound_4_4
      · exact validMulBound_4_5
      · exact validMulBound_4_6)
    (fun it hit => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ValidTakes, hp.1]
      · simp [ValidTakes, hp.2.1]
      · simp [ValidTakes, hp.2.2.1]
      · simp [ValidTakes, hp.2.2.2.1]
      · simp [ValidTakes, hp.2.2.2.2.1]
      · simp [ValidTakes, hp.2.2.2.2.2])
    (by decide)
  convert h using 1
  decide

/-- At `d = 4, W = 1023`, the total product-grid size is `2,143,293,440 ≤ 2^31`, fitting in
the degree-31 extension of every finite field `𝔽_q` (`q ≥ 2`). -/
theorem five_leg_grid_fits : ∑ i : Fin 4, gridB 1023 4 i.1 ≤ 2 ^ 31 := by
  decide

/-- Explicit rational formula for `masterRatio 4 W = (4 + 7 a + 15 a^2) / (17 - 16 a^3)`
with `a = (W / (W - 1))^4`. -/
theorem masterRatio_four_eq (W : ℕ) :
    let a : ℝ := ((W : ℝ) / ((W : ℝ) - 1)) ^ 4
    masterRatio 4 W = (4 + 7 * a + 15 * a ^ 2) / (17 - 16 * a ^ 3) := by
  intro a
  unfold masterRatio
  dsimp only
  rw [Fin.sum_univ_four]
  norm_num
  ring

/-- **Five-Leg Headline Constant (`96X §5.2`):**
Exact rational certification of `2720 * (4 + 7 a + 15 a^2) / (17 - 16 a^3) < 87676`
at `a = (1023 / 1022)^4` (with `17 - 16 a^3 > 0`), yielding `P ≤ 87676 r` for all 5-leg tensors! -/
theorem five_leg_master_lt_87676 :
    let a : ℝ := ((1023 : ℝ) / 1022) ^ 4
    0 < 17 - 16 * a ^ 3 ∧
    (2720 : ℝ) * masterRatio 4 1023 < 87676 := by
  intro a
  have hmr : masterRatio 4 1023 = (4 + 7 * a + 15 * a ^ 2) / (17 - 16 * a ^ 3) := by
    have h := masterRatio_four_eq 1023
    dsimp only at h
    have h1022 : ((1023 : ℕ) : ℝ) - 1 = 1022 := by norm_num
    have h1023 : ((1023 : ℕ) : ℝ) = 1023 := by norm_num
    rw [h1022, h1023] at h
    exact h
  have hden : (0 : ℝ) < 17 - 16 * a ^ 3 := by
    dsimp only [a]; norm_num
  refine ⟨hden, ?_⟩
  rw [hmr, mul_div_assoc', div_lt_iff₀ hden]
  dsimp only [a]
  norm_num

/-- Combined 5-leg (`d = 4`) extension-descent theorem: over ANY finite field `F` and degree-31
extension `E / F`, `HasMulDecomp F E 4 2720` holds, the grid fits `≤ 2^31 ≤ |E|`, and
`(2720 : ℝ) * masterRatio 4 1023 < 87676`. -/
theorem five_leg_bound_87676 :
    ∃ R : ℕ, ValidMulBound 4 31 R ∧
      (∑ i : Fin 4, gridB 1023 4 i.1 ≤ 2 ^ 31) ∧
      (R : ℝ) * masterRatio 4 1023 < 87676 :=
  ⟨2720, validMulBound_4_31, five_leg_grid_fits, five_leg_master_lt_87676.2⟩


/-! ### 3E. All-Arity Parameter Bounds, Pure-Kernel Small-Arity Certificate, & Closed Induction (`96X §5.3`) -/

/-- All-arity grid-width parameter `W(d) = 1 + 4 d² · 2^d` (`96X §5.3`). -/
def allArityW (d : ℕ) : ℕ :=
  1 + 4 * d * d * 2 ^ d

/-- All-arity extension degree `E(d) = ⌈log₂(4 · W(d)^{d-1})⌉` (`96X §5.3`). -/
def allArityE (d : ℕ) : ℕ :=
  Nat.clog 2 (4 * allArityW d ^ (d - 1))

theorem allArityW_ge_two {d : ℕ} (hd : 2 ≤ d) : 2 ≤ allArityW d := by
  unfold allArityW
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
  have h2 : 4 ≤ d * d := by nlinarith
  nlinarith

theorem allArityE_pos {d : ℕ} (hd : 2 ≤ d) : 1 ≤ allArityE d := by
  unfold allArityE
  have hW : 2 ≤ allArityW d := allArityW_ge_two hd
  have hpow : 1 ≤ allArityW d ^ (d - 1) := Nat.one_le_pow (d - 1) _ (by omega)
  have hgt : 1 < 4 * allArityW d ^ (d - 1) := by omega
  exact Nat.clog_pos (by omega) hgt

/-- For every `d ≥ 2`, the product-grid size `∑_{i < d} gridB (allArityW d) d i` fits inside
the degree-`allArityE d` extension of every finite field (`≤ 2^{E(d)} ≤ q^{E(d)}`). -/
theorem allArity_grid_fits {d : ℕ} (hd : 2 ≤ d) :
    ∑ i : Fin d, gridB (allArityW d) d i.1 ≤ 2 ^ allArityE d := by
  set W := allArityW d
  have hW2 : 2 ≤ W := allArityW_ge_two hd
  have hsum_eq : ∑ i : Fin d, gridB W d i.1 = 2 * ∑ j ∈ Finset.range d, W ^ j := by
    unfold gridB
    rw [← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => W ^ (d - 1 - i)) d]
    refine Finset.sum_bij (fun i _ => d - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨d - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hgeom : (W - 1) * ∑ j ∈ Finset.range d, W ^ j = W ^ d - 1 :=
    geom_sum_nat_mul_sub_one W d (by omega)
  have hsum_le : ∑ j ∈ Finset.range d, W ^ j ≤ 2 * W ^ (d - 1) := by
    have hmul : (W - 1) * ∑ j ∈ Finset.range d, W ^ j ≤ (W - 1) * (2 * W ^ (d - 1)) := by
      rw [hgeom]
      have hpow : W ^ d = W * W ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hWle : W ≤ 2 * (W - 1) := by omega
      have hstep : W * W ^ (d - 1) ≤ (2 * (W - 1)) * W ^ (d - 1) :=
        Nat.mul_le_mul_right _ hWle
      have hre : (2 * (W - 1)) * W ^ (d - 1) = (W - 1) * (2 * W ^ (d - 1)) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hle4 : ∑ i : Fin d, gridB W d i.1 ≤ 4 * W ^ (d - 1) := by
    rw [hsum_eq]; omega
  exact hle4.trans (Nat.le_pow_clog (by omega) _)

/-- Upper bound `allArityE d ≤ 8 d²` for all `d ≥ 2` (`96X §5.3`). -/
theorem allArityE_le_eight_sq {d : ℕ} (hd : 2 ≤ d) : allArityE d ≤ 8 * d ^ 2 := by
  unfold allArityE
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  have hd_le : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hW_le : allArityW d ≤ 2 ^ (3 * d + 3) := by
    unfold allArityW
    have h1 : 4 * d * d * 2 ^ d ≤ 2 ^ (3 * d + 2) := by
      calc
        4 * d * d * 2 ^ d = 2 ^ 2 * d * d * 2 ^ d := by ring
        _ ≤ 2 ^ 2 * 2 ^ d * 2 ^ d * 2 ^ d := by gcongr
        _ = 2 ^ (3 * d + 2) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h2 : 1 ≤ 2 ^ (3 * d + 2) := Nat.one_le_pow _ 2 (by omega)
    have h3 : 2 ^ (3 * d + 2) + 2 ^ (3 * d + 2) = 2 ^ (3 * d + 3) := by
      rw [show 3 * d + 3 = (3 * d + 2) + 1 by omega, pow_succ]; ring
    omega
  have hexp : 2 + (3 * d + 3) * (d - 1) ≤ 8 * d ^ 2 := by
    have hmul : (3 * d + 3) * (d - 1) ≤ (3 * d + 3) * d := Nat.mul_le_mul_left _ (Nat.sub_le d 1)
    nlinarith
  calc
    4 * allArityW d ^ (d - 1)
      ≤ 2 ^ 2 * (2 ^ (3 * d + 3)) ^ (d - 1) := by
          have : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [this]; gcongr
    _ = 2 ^ (2 + (3 * d + 3) * (d - 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (8 * d ^ 2) := Nat.pow_le_pow_right (by omega) hexp

/-- **All-Arity Master Ratio Bound (`96X §5.3`):**
At `W = allArityW d = 1 + 4 d² N` (`N = 2^d`), we have `a^{d-1} ≤ 4N/(4N-1)`,
`1 - δ ≥ (3N - 1)/(4N - 1) > 0`, and `masterRatio d (allArityW d) ≤ 3 · 2^d` for every `d ≥ 2`. -/
theorem allArity_masterRatio_le_three_N {d : ℕ} (hd : 2 ≤ d) :
    let a : ℝ := ((allArityW d : ℝ) / ((allArityW d : ℝ) - 1)) ^ d
    0 < 1 - (2 : ℝ) ^ d * (a ^ (d - 1) - 1) ∧
    masterRatio d (allArityW d) ≤ 3 * (2 : ℝ) ^ d := by
  intro a
  set N : ℝ := (2 : ℝ) ^ d
  have hN_ge4 : (4 : ℝ) ≤ N := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at this; exact this
  have hN_pos : (0 : ℝ) < N := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_eq : (allArityW d : ℝ) = 1 + 4 * (d : ℝ) ^ 2 * N := by
    unfold allArityW; push_cast [N]; ring
  have hWm1_pos : (0 : ℝ) < (allArityW d : ℝ) - 1 := by
    rw [hW_eq, add_sub_cancel_left]; positivity
  have hratio_eq : (allArityW d : ℝ) / ((allArityW d : ℝ) - 1) = 1 + 1 / (4 * (d : ℝ) ^ 2 * N) := by
    rw [hW_eq]
    have hden : (4 : ℝ) * (d : ℝ) ^ 2 * N ≠ 0 := by positivity
    field_simp [hden]; ring
  have hratio_ge1 : (1 : ℝ) ≤ (allArityW d : ℝ) / ((allArityW d : ℝ) - 1) := by
    rw [hratio_eq]; have : (0 : ℝ) ≤ 1 / (4 * (d : ℝ) ^ 2 * N) := by positivity
    linarith
  have ha_ge1 : (1 : ℝ) ≤ a := one_le_pow₀ hratio_ge1
  -- Exponential bound: `a^(d-1) ≤ exp(1 / (4 N)) ≤ 4N / (4N - 1)`
  have ha_pow_le : a ^ (d - 1) ≤ (4 * N) / (4 * N - 1) := by
    have h1 : (allArityW d : ℝ) / ((allArityW d : ℝ) - 1) ≤ Real.exp (1 / (4 * (d : ℝ) ^ 2 * N)) := by
      rw [hratio_eq, add_comm]
      exact Real.add_one_le_exp _
    have h2 : a ^ (d - 1) ≤ Real.exp (((d * (d - 1) : ℕ) : ℝ) * (1 / (4 * (d : ℝ) ^ 2 * N))) := by
      have hpow_nonneg : (0 : ℝ) ≤ (allArityW d : ℝ) / ((allArityW d : ℝ) - 1) := by linarith
      calc
        a ^ (d - 1) = ((allArityW d : ℝ) / ((allArityW d : ℝ) - 1)) ^ (d * (d - 1)) := by
          dsimp only [a]; rw [← pow_mul]
        _ ≤ (Real.exp (1 / (4 * (d : ℝ) ^ 2 * N))) ^ (d * (d - 1)) :=
          pow_le_pow_left₀ hpow_nonneg h1 (d * (d - 1))
        _ = Real.exp (((d * (d - 1) : ℕ) : ℝ) * (1 / (4 * (d : ℝ) ^ 2 * N))) := by
          rw [← Real.exp_nat_mul]
    have h3 : (((d * (d - 1) : ℕ) : ℝ) * (1 / (4 * (d : ℝ) ^ 2 * N))) ≤ 1 / (4 * N) := by
      have hnat : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
      have hreal : ((d * (d - 1) : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
        have : ((d * (d - 1) : ℕ) : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [sq] using this
      have hden : (0 : ℝ) < 4 * (d : ℝ) ^ 2 * N := by positivity
      calc
        ((d * (d - 1) : ℕ) : ℝ) * (1 / (4 * (d : ℝ) ^ 2 * N))
          ≤ (d : ℝ) ^ 2 * (1 / (4 * (d : ℝ) ^ 2 * N)) :=
            mul_le_mul_of_nonneg_right hreal (by positivity)
        _ = 1 / (4 * N) := by
            have hd2 : (d : ℝ) ^ 2 ≠ 0 := by positivity
            have h4N : (4 : ℝ) * N ≠ 0 := by positivity
            field_simp [hd2, h4N]
    have h4 : Real.exp (1 / (4 * N)) ≤ (4 * N) / (4 * N - 1) := by
      have hexp_neg : 1 - 1 / (4 * N) ≤ Real.exp (-(1 / (4 * N))) := by
        have := Real.add_one_le_exp (-(1 / (4 * N)))
        linarith
      have hpos_lhs : (0 : ℝ) < 1 - 1 / (4 * N) := by
        have : 1 / (4 * N) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      rw [Real.exp_neg] at hexp_neg
      have hinv := inv_anti₀ hpos_lhs hexp_neg
      rw [inv_inv] at hinv
      have hsimp : (1 - 1 / (4 * N))⁻¹ = (4 * N) / (4 * N - 1) := by
        have h4N : (4 : ℝ) * N ≠ 0 := by positivity
        have h4Nm1 : (4 : ℝ) * N - 1 ≠ 0 := by linarith
        field_simp [h4N, h4Nm1]
      rwa [hsimp] at hinv
    exact h2.trans ((Real.exp_le_exp.mpr h3).trans h4)
  have h4Nm1_pos : (0 : ℝ) < 4 * N - 1 := by linarith
  have hδ_le : N * (a ^ (d - 1) - 1) ≤ N / (4 * N - 1) := by
    have hsub : a ^ (d - 1) - 1 ≤ 1 / (4 * N - 1) := by
      have hrew : (4 * N) / (4 * N - 1) - 1 = 1 / (4 * N - 1) := by
        field_simp [h4Nm1_pos.ne']; ring
      linarith
    calc
      N * (a ^ (d - 1) - 1) ≤ N * (1 / (4 * N - 1)) :=
        mul_le_mul_of_nonneg_left hsub (le_of_lt hN_pos)
      _ = N / (4 * N - 1) := by ring
  have hden_ge : (3 * N - 1) / (4 * N - 1) ≤ 1 - N * (a ^ (d - 1) - 1) := by
    have hrew : 1 - N / (4 * N - 1) = (3 * N - 1) / (4 * N - 1) := by
      have hne : (4 * N - 1 : ℝ) ≠ 0 := h4Nm1_pos.ne'
      rw [eq_div_iff hne, sub_mul, one_mul, div_mul_cancel₀ _ hne]; ring
    linarith
  have h3Nm1_pos : (0 : ℝ) < 3 * N - 1 := by linarith
  have hden_pos : (0 : ℝ) < 1 - N * (a ^ (d - 1) - 1) :=
    lt_of_lt_of_le (div_pos h3Nm1_pos h4Nm1_pos) hden_ge
  refine ⟨hden_pos, ?_⟩
  -- Numerator bound: `∑_{i < d} (2^(d - i) - 1) * a^(d - 2 - i) ≤ (2 * N) * a^(d - 1)`
  have hnum_le : (∑ i : Fin d, ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) * a ^ (d - 2 - i.1)) ≤
      (2 * N) * ((4 * N) / (4 * N - 1)) := by
    have hterm : ∀ i : Fin d, ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) * a ^ (d - 2 - i.1) ≤
        ((2 ^ (d - i.1) : ℕ) : ℝ) * a ^ (d - 1) := fun i => by
      have h1 : ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) ≤ ((2 ^ (d - i.1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le _ 1
      have h2 : a ^ (d - 2 - i.1) ≤ a ^ (d - 1) := pow_le_pow_right₀ ha_ge1 (by omega)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hsum_pow : (∑ i : Fin d, ((2 ^ (d - i.1) : ℕ) : ℝ)) ≤ 2 * N := by
      have hnat : ∑ i : Fin d, 2 ^ (d - i.1) ≤ 2 * 2 ^ d := by
        have hbij : ∑ i : Fin d, 2 ^ (d - i.1) = 2 * ∑ j ∈ Finset.range d, 2 ^ j := by
          rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ (d - i)) d, Finset.mul_sum]
          refine Finset.sum_bij (fun i _ => d - 1 - i) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨d - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_range] at hi
            rw [show d - i = (d - 1 - i) + 1 by omega, pow_succ']
        rw [hbij]
        have hg := geom_sum_nat_mul_sub_one 2 d (by omega)
        simp only [show 2 - 1 = 1 by decide, one_mul] at hg
        omega
      have hcast : (∑ i : Fin d, ((2 ^ (d - i.1) : ℕ) : ℝ)) = ((∑ i : Fin d, 2 ^ (d - i.1) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      have hreal : ((∑ i : Fin d, 2 ^ (d - i.1) : ℕ) : ℝ) ≤ ((2 * 2 ^ d : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [N] using hreal
    calc
      (∑ i : Fin d, ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) * a ^ (d - 2 - i.1))
        ≤ ∑ i : Fin d, ((2 ^ (d - i.1) : ℕ) : ℝ) * a ^ (d - 1) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin d, ((2 ^ (d - i.1) : ℕ) : ℝ)) * a ^ (d - 1) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 * N) * ((4 * N) / (4 * N - 1)) :=
          mul_le_mul hsum_pow ha_pow_le (by positivity) (by positivity)
  unfold masterRatio
  dsimp only
  rw [div_le_iff₀ hden_pos]
  calc
    (∑ i : Fin d, ((2 ^ (d - i.1) - 1 : ℕ) : ℝ) * a ^ (d - 2 - i.1))
      ≤ (2 * N) * ((4 * N) / (4 * N - 1)) := hnum_le
    _ ≤ (3 * N) * ((3 * N - 1) / (4 * N - 1)) := by
        rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right h4Nm1_pos]
        nlinarith
    _ ≤ (3 * N) * (1 - N * (a ^ (d - 1) - 1)) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-! #### Pure-Kernel Small-Arity Certificate Infrastructure (Pure Kernel Reduction!) -/

/-- Simple balanced binary tree for `O(log n)` ground-literal kernel lookups. -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

/-- Indexed lookup into a depth-`d` binary tree (`leaf` short-circuits). -/
def BTree.get {α : Type} : ℕ → BTree α → ℕ → α
  | _, BTree.leaf v, _ => v
  | 0, BTree.node l _, _ => BTree.get 0 l 0
  | d + 1, BTree.node l r, idx =>
      let half := 1 <<< d
      if idx < half then BTree.get d l idx else BTree.get d r (idx - half)

/-- Concrete multiplication-rank derivation rule verified in the pure Lean 4 kernel. -/
inductive MulRule where
  | unused
  | oneFactor
  | oneDeg
  | trivial
  | karatsuba
  | split (a : ℕ)
  | towerQuad
  | hermite (items : List (ℕ × List ℕ))

def certPlacesTree : BTree ℕ :=
  BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (3))) (BTree.node (BTree.leaf (1)) (BTree.leaf (2)))) (BTree.node (BTree.node (BTree.leaf (3)) (BTree.leaf (6))) (BTree.node (BTree.leaf (9)) (BTree.leaf (18))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (30)) (BTree.leaf (56))) (BTree.node (BTree.leaf (99)) (BTree.leaf (186)))) (BTree.node (BTree.node (BTree.leaf (335)) (BTree.leaf (630))) (BTree.node (BTree.leaf (1161)) (BTree.leaf (2182)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (4080)) (BTree.leaf (7710))) (BTree.node (BTree.leaf (14532)) (BTree.leaf (27594)))) (BTree.node (BTree.node (BTree.leaf (52377)) (BTree.leaf (99858))) (BTree.node (BTree.leaf (190557)) (BTree.leaf (364722))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (698870)) (BTree.leaf (1342176))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))

def certCoreValTree : BTree (BTree ℕ) :=
  BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (2)) (BTree.leaf (3)))) (BTree.node (BTree.node (BTree.leaf (4)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (13))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (17))) (BTree.node (BTree.leaf (18)) (BTree.leaf (19)))) (BTree.node (BTree.node (BTree.leaf (20)) (BTree.leaf (21))) (BTree.node (BTree.leaf (22)) (BTree.leaf (23))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (24)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (3)) (BTree.leaf (6)))) (BTree.node (BTree.node (BTree.leaf (10)) (BTree.leaf (0))) (BTree.node (BTree.leaf (18)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (34))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (54))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (87))) (BTree.node (BTree.leaf (87)) (BTree.leaf (87)))) (BTree.node (BTree.node (BTree.leaf (105)) (BTree.leaf (105))) (BTree.node (BTree.leaf (105)) (BTree.leaf (123))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (123)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (6)) (BTree.leaf (18)))) (BTree.node (BTree.node (BTree.leaf (30)) (BTree.leaf (54))) (BTree.node (BTree.leaf (72)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (264))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (372))) (BTree.node (BTree.leaf (426)) (BTree.leaf (480)))) (BTree.node (BTree.node (BTree.leaf (480)) (BTree.leaf (534))) (BTree.node (BTree.leaf (534)) (BTree.leaf (606))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (9)) (BTree.leaf (34)))) (BTree.node (BTree.node (BTree.leaf (45)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (225)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (803))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (1478)))) (BTree.node (BTree.node (BTree.leaf (1703)) (BTree.leaf (1703))) (BTree.node (BTree.leaf (1928)) (BTree.leaf (1928))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (18)) (BTree.leaf (81)))) (BTree.node (BTree.node (BTree.leaf (180)) (BTree.leaf (438))) (BTree.node (BTree.leaf (618)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1626))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (3378))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (6288)))) (BTree.node (BTree.node (BTree.leaf (6906)) (BTree.leaf (7524))) (BTree.node (BTree.leaf (8142)) (BTree.leaf (8760))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (27)) (BTree.leaf (204)))) (BTree.node (BTree.node (BTree.leaf (450)) (BTree.leaf (1299))) (BTree.node (BTree.leaf (2199)) (BTree.leaf (2577))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (5931))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (13893))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (27087)))) (BTree.node (BTree.node (BTree.leaf (29286)) (BTree.leaf (31485))) (BTree.node (BTree.leaf (34062)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (36639)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (54)) (BTree.leaf (486)))) (BTree.node (BTree.node (BTree.leaf (1350)) (BTree.leaf (3744))) (BTree.node (BTree.leaf (6444)) (BTree.leaf (11574))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (26550)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (47466))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (92574)))) (BTree.node (BTree.node (BTree.leaf (99378)) (BTree.leaf (110952))) (BTree.node (BTree.leaf (122526)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (145674)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (81)) (BTree.leaf (1156)))) (BTree.node (BTree.node (BTree.leaf (2025)) (BTree.leaf (8576))) (BTree.node (BTree.leaf (15893)) (BTree.leaf (33045))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (69065)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (136069))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (392061)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (162)) (BTree.leaf (2754)))) (BTree.node (BTree.node (BTree.leaf (8100)) (BTree.leaf (37434))) (BTree.node (BTree.leaf (60168)) (BTree.leaf (147906))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (467550)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (648054))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (1912296)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (243)) (BTree.leaf (6561)))) (BTree.node (BTree.node (BTree.leaf (20250)) (BTree.leaf (100569))) (BTree.node (BTree.leaf (248823)) (BTree.leaf (449961))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (1506924)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (2502216))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (7601733)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (486)) (BTree.leaf (16524)))) (BTree.node (BTree.node (BTree.leaf (60750)) (BTree.leaf (290334))) (BTree.node (BTree.leaf (770286)) (BTree.leaf (1641288))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (2724480))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (6853044)) (BTree.leaf (8393616))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (30547374)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (35471238)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (729)) (BTree.leaf (39304)))) (BTree.node (BTree.node (BTree.leaf (91125)) (BTree.leaf (645068))) (BTree.node (BTree.leaf (2086368)) (BTree.leaf (4021572))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (5403644)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (20091512)) (BTree.leaf (24264248))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (82770653)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (98856941)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (1458)) (BTree.leaf (93636)))) (BTree.node (BTree.node (BTree.leaf (364500)) (BTree.leaf (2632192))) (BTree.node (BTree.leaf (8656240)) (BTree.leaf (16552816))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (96619872)) (BTree.leaf (113932352))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (387433648)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (2187)) (BTree.leaf (223074)))) (BTree.node (BTree.node (BTree.leaf (911250)) (BTree.leaf (10241664))) (BTree.node (BTree.leaf (34948707)) (BTree.leaf (57763554))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (459352137))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (1545941649)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (4374)) (BTree.leaf (531441)))) (BTree.node (BTree.node (BTree.leaf (2733750)) (BTree.leaf (30611211))) (BTree.node (BTree.leaf (102414492)) (BTree.leaf (205011081))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (318986082)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1766321703))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (5889482244)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (6561)) (BTree.leaf (1336336)))) (BTree.node (BTree.node (BTree.leaf (4100625)) (BTree.leaf (73547776))) (BTree.node (BTree.leaf (252587449)) (BTree.leaf (569925685))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (784139545)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (5042253572))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (17297622712)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (13122)) (BTree.leaf (3183624)))) (BTree.node (BTree.node (BTree.leaf (16402500)) (BTree.leaf (273621339))) (BTree.node (BTree.leaf (956250024)) (BTree.leaf (2039768973))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (3346907796)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (21522690873))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (71062523856)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (19683)) (BTree.leaf (7584516)))) (BTree.node (BTree.node (BTree.leaf (41006250)) (BTree.leaf (814691178))) (BTree.node (BTree.leaf (3618044262)) (BTree.leaf (6800230296))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (12184239465)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (80444957463))) (BTree.node (BTree.leaf (94045418055)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (271809216162)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (39366)) (BTree.leaf (18068994)))) (BTree.node (BTree.node (BTree.leaf (123018750)) (BTree.leaf (2415134592))) (BTree.node (BTree.leaf (12242155398)) (BTree.leaf (23062349592))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (48944180454)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (297165911616))) (BTree.node (BTree.leaf (366352960392)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (1098145121256)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1342866023526)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (59049)) (BTree.leaf (43046721)))) (BTree.node (BTree.node (BTree.leaf (184528125)) (BTree.leaf (5532103168))) (BTree.node (BTree.leaf (29300822087)) (BTree.leaf (51429234759))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (119067187772)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (775365220440))) (BTree.node (BTree.leaf (878223689958)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (2860509029844)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (3455844968704)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (118098)) (BTree.leaf (108243216)))) (BTree.node (BTree.node (BTree.leaf (738112500)) (BTree.leaf (22573678592))) (BTree.node (BTree.leaf (123097677808)) (BTree.leaf (220700264286))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (606425538584)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (3454411661814))) (BTree.node (BTree.leaf (4116512454672)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (14025108298968)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (17663661530472)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (177147)) (BTree.leaf (257873544)))) (BTree.node (BTree.node (BTree.leaf (1845281250)) (BTree.leaf (64873843692))) (BTree.node (BTree.leaf (414829120950)) (BTree.leaf (739934665290))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1895451052770)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (12408350686200))) (BTree.node (BTree.leaf (14628154682070)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (49597881600132)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (60970587916752)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (354294)) (BTree.leaf (614345796)))) (BTree.node (BTree.node (BTree.leaf (5535843750)) (BTree.leaf (187285172712))) (BTree.node (BTree.leaf (1325163836346)) (BTree.leaf (2325393136152))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (7966189266936)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (41458295946258))) (BTree.node (BTree.leaf (0)) (BTree.leaf (57736047899322)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (204059095579542)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (243890041914222)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (531441)) (BTree.leaf (1463588514)))) (BTree.node (BTree.node (BTree.leaf (8303765625)) (BTree.leaf (416112724624))) (BTree.node (BTree.leaf (3028193051600)) (BTree.leaf (6340989668244))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (18900537185444)) (BTree.leaf (31013309391844))) (BTree.node (BTree.leaf (48937788761988)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (112347685444428))) (BTree.node (BTree.leaf (0)) (BTree.leaf (156734613122136)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (539786042565521)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (1062882)) (BTree.leaf (3486784401)))) (BTree.node (BTree.node (BTree.leaf (33215062500)) (BTree.leaf (1697942829056))) (BTree.node (BTree.leaf (12808367412442)) (BTree.leaf (28313274746208))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (92355111808418)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (519137945600274))) (BTree.node (BTree.leaf (0)) (BTree.leaf (717330868823730)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (2669265130816104)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (1594323)) (BTree.leaf (8767700496)))) (BTree.node (BTree.node (BTree.leaf (83037656250)) (BTree.leaf (6606569713152))) (BTree.node (BTree.leaf (44314065422742)) (BTree.leaf (126606370499658))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (317841001455384)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (2227085335966590))) (BTree.node (BTree.leaf (0)) (BTree.leaf (3251367470113818)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (10467041561931258)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (3188646)) (BTree.leaf (20887757064)))) (BTree.node (BTree.node (BTree.leaf (249112968750)) (BTree.leaf (19746312657348))) (BTree.node (BTree.leaf (132865981029168)) (BTree.leaf (506192594952912))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1037656519069584)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (8766980781288156))) (BTree.node (BTree.leaf (0)) (BTree.leaf (13430545523046300)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (37550432020973100)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (44814027654460188)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (4782969)) (BTree.leaf (49762009476)))) (BTree.node (BTree.node (BTree.leaf (373669453125)) (BTree.leaf (47443316768768))) (BTree.node (BTree.leaf (340371007962181)) (BTree.leaf (1114004101678533))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (2928430238939018)) (BTree.leaf (4289914270787742))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (21728173073007657))) (BTree.node (BTree.leaf (0)) (BTree.leaf (36419377223933618)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (106701702958470050)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (130185062363015382)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (9565938)) (BTree.leaf (118550669634)))) (BTree.node (BTree.node (BTree.leaf (1494677812500)) (BTree.leaf (176504369906052))) (BTree.node (BTree.leaf (1291980946777848)) (BTree.leaf (5157678120248052))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (10915981113250044)) (BTree.leaf (17375885847139284))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (106246451207251728))) (BTree.node (BTree.leaf (131878636236601812)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (207611776370653092)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (484840064015918928))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (533028989244572496)) (BTree.leaf (602532532633129632))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (14348907)) (BTree.leaf (282429536481)))) (BTree.node (BTree.node (BTree.leaf (3736694531250)) (BTree.leaf (525531208810104))) (BTree.node (BTree.leaf (4271968689625410)) (BTree.leaf (16340730375064788))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (39998996362652280)) (BTree.leaf (71494671668870778))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (349287088044972174))) (BTree.node (BTree.leaf (443882705630790894)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (762592731697309614)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (1865557987738705890))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (2080042002745318224)) (BTree.leaf (2294526017751930558))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (28697814)) (BTree.leaf (710183740176)))) (BTree.node (BTree.node (BTree.leaf (11210083593750)) (BTree.leaf (1557926040992256))) (BTree.node (BTree.leaf (12923429260604016)) (BTree.leaf (66474053208254328))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (131091199511274408)) (BTree.leaf (295967665490912544))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1504439638635261600))) (BTree.node (BTree.leaf (1837522154891345760)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (2816322767557766616)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (7015291018280728176))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (8199161680244378352)) (BTree.leaf (9087064676717115984))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (43046721)) (BTree.leaf (1691908322184)))) (BTree.node (BTree.node (BTree.leaf (16815125390625)) (BTree.leaf (3568582726375424))) (BTree.node (BTree.leaf (33884335903870677)) (BTree.leaf (182421261034130820))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (351842940553484205)) (BTree.leaf (968471159855335202))) (BTree.node (BTree.leaf (1749373460180110410)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (4303271114657941890))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (8011876741206669855)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (22179876611817184574))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (86093442)) (BTree.leaf (4030722767556)))) (BTree.node (BTree.node (BTree.leaf (67260501562500)) (BTree.leaf (14561557701984256))) (BTree.node (BTree.leaf (169516603133738106)) (BTree.leaf (821428120058040654))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1838527738860469290)) (BTree.leaf (4716044208933643890))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (20481513602265502956))) (BTree.node (BTree.leaf (26818524938904951480)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (41526746849788705800)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (118903171768540417320))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (129140163)) (BTree.leaf (9602604240354)))) (BTree.node (BTree.node (BTree.leaf (168151253906250)) (BTree.leaf (41848040602711056))) (BTree.node (BTree.leaf (549190663255002951)) (BTree.leaf (2853198052112738484))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (6383793162776411970)) (BTree.leaf (16755597395674272324))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (70514362239484815036))) (BTree.node (BTree.leaf (102433328053366874886)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (153503673355578170646)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (455979629230417704636))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (523002018813114793932)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (258280326)) (BTree.leaf (22876792454961)))) (BTree.node (BTree.node (BTree.leaf (504453761718750)) (BTree.leaf (120811671790984416))) (BTree.node (BTree.leaf (2010440502120773736)) (BTree.leaf (9351735925341070944))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (28027920273900896850)) (BTree.leaf (60928780022987232150))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (285315867226928302842))) (BTree.node (BTree.leaf (397427548322531890242)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (649678830787639961892)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (1888514721981969393546))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (2132229842073918322146)) (BTree.leaf (2375944962165867250746))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (387420489)) (BTree.leaf (57524882954256)))) (BTree.node (BTree.node (BTree.leaf (756680642578125)) (BTree.leaf (268421003047754432))) (BTree.node (BTree.leaf (4644385924195763310)) (BTree.leaf (25500746502099359568))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (75056891240065841112)) (BTree.leaf (158536574400480157992))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (817219938656366793984))) (BTree.node (BTree.leaf (1192504394856695999544)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1868016416017288569552)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (5325684928708874958117))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (5959831226310795590085)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (774840978)) (BTree.leaf (137044574096904)))) (BTree.node (BTree.node (BTree.leaf (3026722570312500)) (BTree.leaf (1095288584853495808))) (BTree.node (BTree.leaf (20479442807068506408)) (BTree.leaf (104903757366541332507))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (390330948029424035012)) (BTree.leaf (762241173320824079610))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (4207426942781324867354))) (BTree.node (BTree.leaf (6159081682928445042414)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (11623714955340381532582))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (28143968065102937256036))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (31192932758386233574476)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (1162261467)) (BTree.leaf (326488544172036)))) (BTree.node (BTree.node (BTree.leaf (7566806425781250)) (BTree.leaf (4261686711723534336))) (BTree.node (BTree.leaf (67894398384216641130)) (BTree.leaf (349730640308248058664))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1436353461624692693250)) (BTree.leaf (2974246765352822355561))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (17393793853512174435117))) (BTree.node (BTree.leaf (23139207700010945208117)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (44684509624381335606867))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (110675836934425025391276))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (122572823995836314813520)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (2324522934)) (BTree.leaf (777810943468674)))) (BTree.node (BTree.node (BTree.leaf (22700419277343750)) (BTree.leaf (12737714413250159664))) (BTree.node (BTree.leaf (205392061238779626288)) (BTree.leaf (1186078991261095868328))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (4889897530996978526400)) (BTree.leaf (11687785632475787324160))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (62959582332031183605000))) (BTree.node (BTree.leaf (87409069987016076237000)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (160757532951970754133000))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (440181083248568268656220))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (3486784401)) (BTree.leaf (1853020188851841)))) (BTree.node (BTree.node (BTree.leaf (34050628916015625)) (BTree.leaf (30604165461395636224))) (BTree.node (BTree.leaf (538523750520216669561)) (BTree.leaf (2644966187896333788081))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (14146539003957406696329)) (BTree.leaf (30016336131335409424815))) (BTree.node (BTree.leaf (43241167070817078365220)) (BTree.leaf (59110964198195081093706)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (177413057255878946881296))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (460343837335027080807876))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (1223175521498949127092423))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (6973568802)) (BTree.leaf (4659515519294736)))) (BTree.node (BTree.node (BTree.leaf (136202515664062500)) (BTree.leaf (113857320886557151536))) (BTree.node (BTree.leaf (2038752722664090893736)) (BTree.leaf (11350445703338037517074))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (58986075846726920760336)) (BTree.leaf (133311938651283227907294))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (855896017162956407471880))) (BTree.node (BTree.leaf (1150826396396591011273560)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (2035617534097494822678600))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (5600431814626785440902968))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (10460353203)) (BTree.leaf (11100610501849224)))) (BTree.node (BTree.node (BTree.leaf (340506289160156250)) (BTree.leaf (339003365804716167072))) (BTree.node (BTree.leaf (8431202112608813463171)) (BTree.leaf (38054273607521498815110))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (216140336701067816908320)) (BTree.leaf (478306778986849583837907))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (3210508359340516681293567))) (BTree.node (BTree.leaf (4291210042845855765835167)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (7771702324578218374846671))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (21164292136210006722308067))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (23555826031144254641497602)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (20920706406)) (BTree.leaf (26445572077934916)))) (BTree.node (BTree.node (BTree.leaf (1021518867480468750)) (BTree.leaf (1004968235410792593408))) (BTree.node (BTree.leaf (26100629566048928303622)) (BTree.leaf (119593189506128457907368))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (708370173691900887142752)) (BTree.leaf (1594126497648903352585182))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (11790590146182399456278136))) (BTree.node (BTree.leaf (15332441014641903891991896)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (28378560578136908643844020))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (74608229009955105868814298))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (82578861498199622631740208)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (31381059609)) (BTree.leaf (63002686420962594)))) (BTree.node (BTree.node (BTree.leaf (1532278301220703125)) (BTree.leaf (2301978522137542008832))) (BTree.node (BTree.leaf (70695194131086856631136)) (BTree.leaf (326112246252514203293196))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1901233994664191603443020)) (BTree.leaf (4507757132630173272030195))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (32978723737128984085100094))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (85243247149380293062881117))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (215968203995655317951756772))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (238506989658806184311907747)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (282429536481)) (BTree.leaf (2142091338312728196)))) (BTree.node (BTree.node (BTree.leaf (68952523554931640625)) (BTree.leaf (173149799594008855941376))) (BTree.node (BTree.leaf (8558757967017803529332973)) (BTree.leaf (40208149972777153182043536))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (275893963317071152673386725)) (BTree.leaf (678730981856711646695248203))) (BTree.node (BTree.leaf (1018333919808349948397721579)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (5984425259515630696518682629))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (18824281690002747431121255939)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (36471287218277250245197709217))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (2541865828329)) (BTree.leaf (72831105502632758664)))) (BTree.node (BTree.node (BTree.leaf (3102863559971923828125)) (BTree.leaf (19741767805851560267743232))) (BTree.node (BTree.leaf (992838897855461041433242899)) (BTree.leaf (7063888499125016211206606052))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (41892949469134337445571141260)) (BTree.leaf (133044438544427083580829976248))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1150773093158358706918559497302))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (3845271833385059395893250493118)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (7570516112629017736156489828062))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (8368782743895580237641469685550)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (22876792454961)) (BTree.leaf (2476257587089513794576)))) (BTree.node (BTree.node (BTree.leaf (139628860198736572265625)) (BTree.leaf (1484932681318219948553240576))) (BTree.node (BTree.leaf (102608310542181589636387933200)) (BTree.leaf (1156731331485465312672695680080))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (6650020581367090963518409912020)) (BTree.leaf (18403364450708324194377217458564))) (BTree.node (BTree.leaf (61654362808326016901522243357745)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (201304795017034927135408851510165))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (665842264795367680101587093840301)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (1236346562767325730127280835055785))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (205891132094649)) (BTree.leaf (79766443076872509863361)))) (BTree.node (BTree.node (BTree.leaf (6283298708943145751953125)) (BTree.leaf (111693394924508104684391533568))) (BTree.node (BTree.leaf (11533245565729581732583930866537)) (BTree.leaf (136028587006937854742641505107479))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1030347506474046456530042421210690)) (BTree.leaf (4114022566078661794990815655511031))) (BTree.node (BTree.leaf (11372322678046682387116180744651701)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (35070315326949750887307156432497571))) (BTree.node (BTree.leaf (42290387237922329272063582834761711)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (150814498556236728531319889093154837)) (BTree.leaf (175498633952708699301264783026221023)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (295356396518821064976862797756194567))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (436048512851426150141420654491556739))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (1853020188851841)) (BTree.leaf (2712059064613665335354274)))) (BTree.node (BTree.node (BTree.leaf (282748441902441558837890625)) (BTree.leaf (12734782674985054278792591179776))) (BTree.node (BTree.leaf (1148148219646339449271790740438329)) (BTree.leaf (16771703270305370955147627991399764))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (123793454817322620167870165184482025)) (BTree.leaf (680108312962422442813118386456934064))) (BTree.node (BTree.leaf (1684974264965222077192267784069742987)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (4656017180580964961221151748497311587))) (BTree.node (BTree.leaf (8427939109845045035790354176335427982)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (32231730063529830534249497702328120222)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (57748944132788897350266436701081393630))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (150094635296999121)) (BTree.leaf (3135140278693397127669540744)))) (BTree.node (BTree.node (BTree.leaf (572565594852444156646728515625)) (BTree.leaf (72049834877162594072551077775642624))) (BTree.node (BTree.leaf (18247519654839272867276570237786362797)) (BTree.leaf (254959463556585198187149010278604670784))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (4977359881806931500918939666439332983445)) (BTree.leaf (19337891652515412571427283355038259869690))) (BTree.node (BTree.leaf (49835010256748257291423598795810322539052)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (259718372620386375231733646561014219048611))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (1187937171941126178660243247602850692793731)))) (BTree.node (BTree.node (BTree.leaf (1358054955707999778595278579338280137327973)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (2556896899013818388763112708159838367196806)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (12157665459056928801)) (BTree.leaf (3433683820292512484657849089281)))) (BTree.node (BTree.node (BTree.leaf (1159445329576199417209625244140625)) (BTree.leaf (617899383906546406766198043003911143424))) (BTree.node (BTree.leaf (290007829874360563679626530789138663932721)) (BTree.leaf (6995846135114864093283151493949635017662561))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (97071343334433417496641534946834576144178625)) (BTree.leaf (570749235560680466935749293224186426109552016))) (BTree.node (BTree.leaf (1781446332913908225932932685401285816659537390)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (10667053139635064246630679230718219033879407169))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (52431415520420906670385316002167561106127895993)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (95489834102308585284212207317014899743828000653))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (109741404765619851091675668800225186277104299773)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (984770902183611232881)) (BTree.leaf (3969338496258144432264473547208836)))) (BTree.node (BTree.node (BTree.leaf (2347876792391803819849491119384765625)) (BTree.leaf (5299105116382541984426914416801541966004224))) (BTree.node (BTree.leaf (3476814460939955729659807400084567016114776400)) (BTree.leaf (106349197155860464029452911021229517611539894416))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (2339762796089387858563352242675929251818509644100)) (BTree.leaf (17648804116563657541082851799225831135415940582002))) (BTree.node (BTree.leaf (44033947160312901114136838756425685236142037082380)) (BTree.leaf (116908566203931023910102285948162668284952337574662)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (557319176431249014627388609083024760834255988097816)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (1940600698922667172949528985094946563101273332308434)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (3085483325090802601917086792762014379240966296450314))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (3481788849533618711944318341569845546366244630191734)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (79766443076872509863361)) (BTree.leaf (4588555301674414963697731420573414416)))) (BTree.node (BTree.node (BTree.leaf (4754450504593402735195219516754150390625)) (BTree.leaf (29980853099445429373784941303630385655148773376))) (BTree.node (BTree.leaf (38904239941927656010922402084011040238538709978733)) (BTree.leaf (1616695324233339384174250992910722377405864999383296))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (43555853164201675532135963108924382973505211943915125)) (BTree.leaf (460675745732175834525137287304638067224714339774729209))) (BTree.node (BTree.leaf (1037003972232238903404028811502475341564438238402253241)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (11392845683111492242310905298616503718386703082167482244))) (BTree.node (BTree.leaf (16460278886165426422087415458967522457858560819689503543)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (60698689717829918256729752662089888240078404707518658188)) (BTree.leaf (71068729440152307290770040777114641655722787091541190598))) (BTree.node (BTree.leaf (0)) (BTree.leaf (90771804912564846455446588195661673145447113621184002177))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (100104840662654996586082847499183951219527057766804281346)) (BTree.leaf (110474880384977385620123135614208704635171440150826813756))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (6461081889226673298932241)) (BTree.leaf (5025500200087761392746829147017032118434)))) (BTree.node (BTree.node (BTree.leaf (9627762271801640538770319521427154541015625)) (BTree.leaf (257115796180844002309579656619934187378555880472576))) (BTree.node (BTree.leaf (618305085397056236981589736321187462511095717692003569)) (BTree.leaf (44360588063388071665700678660374489123893007755729412884))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1751248937007893368842735879198210339256399525372333986225)) (BTree.leaf (12490933623096163688614803839677044958392484378550847960492))) (BTree.node (BTree.leaf (62784728951888779615592123401923109180585630279124603279355)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (605008163133560509108211654097708927766056860341079391100740)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (4257693132620574045811097198434774767643923067363375775356242))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (6204019730129126213894453023894391152242077606016238477016247)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (523347633027360537213511521)) (BTree.leaf (5809478231301452170015334493951689128909704)))) (BTree.node (BTree.node (BTree.leaf (19496218600398322091009897030889987945556640625)) (BTree.leaf (2205025068046918163806955135172555590958495230932811776))) (BTree.node (BTree.leaf (9826722722215414774348405679352632341688844241279012722117)) (BTree.leaf (674359160391355392166476509701326210120578510358882628125504))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (34153866882263912140006726990368751104250123948830171636118125)) (BTree.leaf (338683823105594899096254870498052265440342440405877483056942096))) (BTree.node (BTree.leaf (1715866448018227856708648682192341299155896654585863902913816473)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (14485085273161717796286875936397770567024942247387148453306355823))) (BTree.node (BTree.leaf (18549291150428856585441934382374397752309051532257678249989660975)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (142046780742760755546009890840818811347625241757326926284526235045))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (208347719104013015878653107787355668707029308431761395075504908778)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (42391158275216203514294433201)) (BTree.leaf (6362685441135942358474828762538534230890216321)))) (BTree.node (BTree.node (BTree.leaf (39479842665806602234295041487552225589752197265625)) (BTree.leaf (12475414469762132840129214045275554237599841363558870810624))) (BTree.node (BTree.leaf (117809549069924515442150191697583591508030928095226854371622800)) (BTree.leaf (10251448347661988715299343067424149083817202863779337367635252224))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (823229022373732478039345977152281873364278554177510268649521440500)) (BTree.leaf (12516281149403856542817457265419949515036234281132889480057400124096))) (BTree.node (BTree.leaf (50748681338443777013438097850229205759856247418026092234027050603108)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (857284682057014647471669746323350423653268391191817110645444933329688)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (5120173914486291916600469965742603707481193174306008858303717183990760))) (BTree.node (BTree.leaf (5729158090547617240761727139945354176599468143322321965112041791228056)) (BTree.leaf (6613924198320883909738941655853229854810394101175126970731393599102844))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (8025329759474257712731076296767365349466316480884352246338400278871484)) (BTree.leaf (9507141999746976173201899055641472721522017878403870729907538871771484))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (1))) (BTree.node (BTree.leaf (3433683820292512484657849089281)) (BTree.leaf (7355264369953149366396902049494545570909090067076)))) (BTree.node (BTree.node (BTree.leaf (79946681398258369524447459012293256819248199462890625)) (BTree.leaf (106989154492680051236948139652283153141656239533880876071911424))) (BTree.node (BTree.leaf (1318244334277058936519449454834879197282395375269457126739052312241)) (BTree.leaf (281290030587171874994118242852453682138515309462753968793548059255696))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (15324819455608497033837680581547720636336356390876280986601867548100625)) (BTree.leaf (355882267789551393319809850281569392115815405731178945972889451614525160))) (BTree.node (BTree.leaf (1814107227124430904604888824027823111728786683854115636542691436160338810)) (BTree.leaf (6910578071342886172170201367980769159437066017062483415227222382393277372)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (20786149705443015982432890064078456094232486757450785379909769184458413542))) (BTree.node (BTree.leaf (38085318400382229154149705815210324703027556875268382616640968886241371812)) (BTree.leaf (0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (228522105979644523821774154999027349879488575206232988773989049566875102332)) (BTree.leaf (259907336224730725747073724830037081742705433094747612234549674305385182332))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (300987777885809556986959214466751019821376858649603888428872276833139361148)) (BTree.leaf (381648797655636686880734309940519195774655749627140199529090788593895464592))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))) (BTree.node (BTree.node (BTree.leaf (0)) (BTree.leaf (0))) (BTree.node (BTree.leaf (0)) (BTree.leaf (0)))))))) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0))) (BTree.node (BTree.leaf (BTree.leaf 0)) (BTree.leaf (BTree.leaf 0)))))))))

def certCoreRuleTree : BTree (BTree MulRule) :=
  BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.oneFactor)) (BTree.leaf (MulRule.oneFactor)))) (BTree.node (BTree.node (BTree.leaf (MulRule.oneFactor)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneFactor))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneFactor))) (BTree.node (BTree.leaf (MulRule.oneFactor)) (BTree.leaf (MulRule.oneFactor)))) (BTree.node (BTree.node (BTree.leaf (MulRule.oneFactor)) (BTree.leaf (MulRule.oneFactor))) (BTree.node (BTree.leaf (MulRule.oneFactor)) (BTree.leaf (MulRule.oneFactor))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.oneFactor)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.karatsuba)) (BTree.leaf (MulRule.hermite [(1, [3]), (2, [1])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 2]), (2, [1])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3]), (2, [1]), (3, [1])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3]), (2, [1]), (3, [2]), (4, [1])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3]), (2, [1]), (3, [2]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (6, [1])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (6, [1])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (6, [1])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (6, [2])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (6, [2])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (6, [2])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (6, [3])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (6, [3])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 1)))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 2]), (2, [1])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1]), (3, [1])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1]), (3, [2])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [1])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [3])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [4])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [5])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [6])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [6])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [1])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 1]), (2, [1])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.towerQuad)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.towerQuad)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (8, [2])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (8, [5])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (8, [6])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (8, [6])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (8, [7])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (8, [7])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3]), (2, [1])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [1])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [1])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [5])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [4])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [6])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [7])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [8])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 2)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [1])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [2])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [1])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [7])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [8])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [9])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [9]), (7, [1])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [9]), (7, [2])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 2)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [1])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [1])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3]), (5, [5])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [2])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [9])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [9])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [9]), (7, [1])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [9]), (7, [2])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [9]), (7, [4])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [2])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [2])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 1]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [6]), (6, [4])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [3])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 1]), (2, [1, 1, 1]), (3, [2]), (4, [3])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [2])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [2])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [5])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [5])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 5)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3]), (2, [1, 1]), (3, [2]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [1])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [3])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [2])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [6])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [8])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 2)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [1])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [4])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6]), (6, [7])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [11])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [14])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 1]), (2, [1, 1, 1]), (3, [2]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [2])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1]), (3, [2]), (4, [3]), (5, [5])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 1]), (4, [3]), (5, [6])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [7])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [13])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [17])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 2]), (2, [1, 1, 1]), (3, [2]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [1])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [4])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [6])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [8])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [16])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 1]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.split 6)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [4])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6]), (6, [9])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [18])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 5)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 1]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.split 7)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [5])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 1]), (5, [6])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [1])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [2])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [2])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [4])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1]), (2, [1, 1, 1, 1]), (3, [2, 2]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [4])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [6])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3]), (5, [3])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 1]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [5])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [7])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [8])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.split 7))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 2]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [1])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [6])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [9])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [9])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [14])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 5)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [2])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [1])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [8])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [10])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [12])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [17])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [2])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [2])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [9])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [12])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [12])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [18])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 10))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [3])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [2])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [10])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [13])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [15])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18]), (8, [21])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.split 11))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [4])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [4])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [11])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [9]), (7, [18])])))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [14])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [19])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [4])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [8])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [1])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [11])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18])])))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [16])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 5)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2]), (4, [3, 3]), (5, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [5])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [11])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18])])))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [18])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [4])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 1]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [3])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [12])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 1]), (6, [9]), (7, [18])])))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [20])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [4])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [2])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6]), (6, [6])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [13])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 4]), (6, [9]), (7, [18])])))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [22])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [29])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [15])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [1])])))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [25])])) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [1])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [4])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [17])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 4]), (6, [9]), (7, [18])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [6])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 1]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [2])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [6])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 5)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6])])) (BTree.leaf (MulRule.split 6))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [6])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [1])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [18])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [6])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [2])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [5])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [8])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.split 7))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [2])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [7])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9]), (7, [2])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 3]), (6, [9]), (7, [18])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 2]), (5, [6, 6]), (6, [9]), (7, [18])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [7])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [4])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [8])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [11])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2]), (4, [3, 3]), (5, [6])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [3])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [8])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 5]), (6, [9])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [2])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [16])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [9])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [7])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3]), (5, [6])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [3])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6]), (6, [9])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 5]), (6, [9])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [17])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [3])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [11])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [9])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 10))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 1]), (5, [6])])) (BTree.leaf (MulRule.split 10))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 1]), (4, [3, 3, 3]), (5, [6]), (6, [9])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 1]), (5, [6, 6]), (6, [9])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [5])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [13])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [11])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [15])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 5)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.split 11))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 2]), (5, [6])])) (BTree.leaf (MulRule.split 12))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6, 1]), (6, [9])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [2])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [6])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [15])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [13])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [17])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [21])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2]), (4, [3, 3, 3]), (5, [6])])) (BTree.leaf (MulRule.split 12))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6]), (6, [9])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [1])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [3])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [8])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [17])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [14])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [18])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.split 9)) (BTree.leaf (MulRule.split 17))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 2]), (6, [9])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [2])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [4])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [9])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [23])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [17])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [21])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 18))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [3])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [6])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [10])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [25])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [19])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [23])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 19))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 4]), (6, [9])])) (BTree.leaf (MulRule.split 11))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [7])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [12])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [27])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [22])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 5)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 20))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [6])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [11])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [17])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [7])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [27])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [24])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.split 9)) (BTree.leaf (MulRule.split 20))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 12)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [7])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [9])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [14])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [29])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [20])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))))))) (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.split 10)) (BTree.leaf (MulRule.split 20))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 12)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [7])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [10])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [15])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [28])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [33])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 1)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 3)) (BTree.leaf (MulRule.split 7))) (BTree.node (BTree.leaf (MulRule.split 11)) (BTree.leaf (MulRule.split 20))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 12)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [8])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [12])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [17])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [2])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [31])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [36])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 2)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 12)) (BTree.leaf (MulRule.split 20))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 12)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [9])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [13])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [1])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [30])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9]), (7, [18]), (8, [30]), (9, [35])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 16)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [12])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [18])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [6])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [32])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 20)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 20)) (BTree.leaf (MulRule.split 24))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6]), (6, [9]), (7, [18]), (8, [23])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [13])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [41])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [47])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 24)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 24)) (BTree.leaf (MulRule.split 28))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9]), (7, [18]), (8, [3])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9]), (7, [18]), (8, [24])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [19])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [50])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 20)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.split 28)) (BTree.leaf (MulRule.split 20))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 28)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9]), (7, [18])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [1])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [24])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 2]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [26])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [32])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 5]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [56])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [56]), (10, [12])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 4)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 4)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.split 20))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.split 28))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [3])])) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [27])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [5])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [40])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9]), (7, [18, 9]), (8, [30]), (9, [56])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 12))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.split 28))) (BTree.node (BTree.leaf (MulRule.split 24)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [3])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [51])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9]), (7, [18, 4]), (8, [30]), (9, [56])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [18])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 20)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 20))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 16)) (BTree.leaf (MulRule.split 24))) (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9]), (7, [18]), (8, [30]), (9, [12])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 7]), (7, [18, 18]), (8, [30]), (9, [56])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [22])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [30])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 24)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 24)) (BTree.leaf (MulRule.split 28))) (BTree.node (BTree.leaf (MulRule.split 40)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9]), (7, [18, 3]), (8, [30])])))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9]), (7, [18, 18]), (8, [30]), (9, [17])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [13])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [39])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [48])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 24))) (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.split 48))) (BTree.node (BTree.leaf (MulRule.split 48)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [12])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [23])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [28])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [38])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [57])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [66])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [76])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 24)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.split 48))) (BTree.node (BTree.leaf (MulRule.split 48)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [35])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [54])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [85])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 16)) (BTree.leaf (MulRule.split 56))) (BTree.node (BTree.leaf (MulRule.split 48)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [34])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [46])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [70])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9, 7]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [99])])) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 40)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 24))) (BTree.node (BTree.leaf (MulRule.split 24)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 24)) (BTree.leaf (MulRule.split 56))) (BTree.node (BTree.leaf (MulRule.split 24)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [2])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [86])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [98])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9, 9]), (7, [18, 18, 7]), (8, [30]), (9, [56]), (10, [99])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9, 9]), (7, [18, 18, 18]), (8, [30, 6]), (9, [56]), (10, [99])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9, 9]), (7, [18, 18, 18]), (8, [30, 21]), (9, [56]), (10, [99])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.oneDeg))) (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8)))) (BTree.node (BTree.node (BTree.leaf (MulRule.split 8)) (BTree.leaf (MulRule.split 8))) (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.split 24))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.split 56))) (BTree.node (BTree.leaf (MulRule.split 32)) (BTree.leaf (MulRule.split 40)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [55])]))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9, 9]), (7, [18, 18]), (8, [30]), (9, [56]), (10, [7])])) (BTree.leaf (MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9, 9]), (7, [18, 18]), (8, [30, 12]), (9, [56]), (10, [99])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9, 9]), (7, [18, 18]), (8, [30, 28]), (9, [56]), (10, [99])]))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9, 9]), (7, [18, 18, 16]), (8, [30, 30]), (9, [56]), (10, [99])])) (BTree.leaf (MulRule.hermite [(1, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (2, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), (4, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]), (5, [6, 6, 6, 6]), (6, [9, 9, 9, 9]), (7, [18, 18, 18]), (8, [30, 30]), (9, [56]), (10, [99]), (11, [11])]))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused))) (BTree.node (BTree.leaf (MulRule.unused)) (BTree.leaf (MulRule.unused)))))))) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))) (BTree.node (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused))) (BTree.node (BTree.leaf (BTree.leaf MulRule.unused)) (BTree.leaf (BTree.leaf MulRule.unused)))))))))

def certIndList : List (ℕ × List ℕ × ℕ × ℕ) := [
  (128, [128], 13, 385),
  (129, [128, 1], 13, 388),
  (130, [128, 2], 13, 391),
  (131, [128, 3], 13, 394),
  (132, [128, 4], 13, 397),
  (133, [128, 5], 13, 400),
  (134, [128, 6], 13, 403),
  (135, [128, 7], 13, 406),
  (136, [128, 8], 13, 409),
  (137, [128, 9], 13, 412),
  (138, [128, 10], 13, 415),
  (139, [128, 11], 13, 418),
  (140, [128, 12], 13, 421),
  (141, [128, 13], 13, 424),
  (142, [128, 14], 13, 427),
  (143, [128, 15], 13, 430),
  (144, [128, 16], 13, 433),
  (145, [128, 17], 13, 436),
  (146, [128, 18], 13, 439),
  (147, [128, 19], 13, 442),
  (148, [128, 20], 13, 445),
  (149, [128, 21], 13, 448),
  (150, [128, 22], 13, 451),
  (151, [128, 23], 13, 454),
  (152, [128, 24], 13, 457),
  (153, [128, 25], 13, 460),
  (154, [128, 26], 13, 463),
  (155, [128, 27], 13, 466),
  (156, [128, 28], 13, 469),
  (157, [128, 29], 13, 472),
  (158, [128, 30], 13, 475),
  (159, [128, 31], 13, 478),
  (160, [128, 32], 13, 481),
  (161, [128, 33], 13, 484),
  (162, [128, 34], 13, 487),
  (163, [128, 35], 13, 490),
  (164, [128, 36], 13, 493),
  (165, [128, 37], 13, 496),
  (166, [128, 38], 13, 499),
  (167, [128, 39], 13, 502),
  (168, [128, 40], 13, 505),
  (169, [128, 41], 13, 508),
  (170, [128, 42], 13, 511),
  (171, [128, 43], 13, 514),
  (172, [128, 44], 13, 517),
  (173, [37, 64, 72], 13, 520),
  (174, [30, 64, 80], 13, 523),
  (175, [39, 64, 72], 13, 526),
  (176, [128, 48], 13, 529),
  (177, [41, 64, 72], 13, 532),
  (178, [34, 64, 80], 13, 535),
  (179, [35, 64, 80], 13, 538),
  (180, [128, 52], 13, 541),
  (181, [37, 64, 80], 13, 544),
  (182, [38, 64, 80], 13, 547),
  (183, [39, 64, 80], 13, 550),
  (184, [128, 56], 13, 553),
  (185, [41, 64, 80], 13, 556),
  (186, [26, 64, 96], 13, 559),
  (187, [43, 64, 80], 13, 562),
  (188, [128, 60], 13, 565),
  (189, [29, 64, 96], 13, 568),
  (190, [30, 64, 96], 13, 571),
  (191, [31, 64, 96], 13, 574),
  (192, [128, 64], 13, 577),
  (193, [33, 64, 96], 13, 580),
  (194, [34, 64, 96], 13, 583),
  (195, [35, 64, 96], 13, 586),
  (196, [36, 64, 96], 13, 589),
  (197, [37, 64, 96], 13, 592),
  (198, [38, 64, 96], 13, 595),
  (199, [39, 64, 96], 13, 598),
  (200, [128, 72], 13, 601),
  (201, [41, 64, 96], 13, 604),
  (202, [42, 64, 96], 13, 607),
  (203, [43, 64, 96], 13, 610),
  (204, [60, 64, 80], 13, 613),
  (205, [37, 72, 96], 13, 616),
  (206, [30, 64, 112], 13, 619),
  (207, [39, 72, 96], 13, 622),
  (208, [128, 80], 13, 625),
  (209, [41, 72, 96], 13, 628),
  (210, [34, 64, 112], 14, 586),
  (211, [35, 64, 112], 14, 588),
  (212, [36, 64, 112], 14, 591),
  (213, [37, 64, 112], 14, 594),
  (214, [38, 64, 112], 14, 597),
  (215, [39, 64, 112], 14, 599),
  (216, [128, 88], 14, 602),
  (217, [41, 64, 112], 14, 605),
  (218, [42, 64, 112], 14, 608),
  (219, [43, 64, 112], 14, 611),
  (220, [60, 64, 96], 14, 613),
  (221, [29, 96, 96], 14, 616),
  (222, [30, 96, 96], 14, 619),
  (223, [31, 96, 96], 14, 622),
  (224, [128, 96], 14, 625),
  (225, [33, 96, 96], 14, 627),
  (226, [34, 96, 96], 14, 630),
  (227, [35, 96, 96], 14, 633),
  (228, [36, 96, 96], 14, 636),
  (229, [37, 96, 96], 14, 638),
  (230, [38, 96, 96], 14, 641),
  (231, [39, 96, 96], 14, 644),
  (232, [128, 104], 14, 647),
  (233, [41, 96, 96], 14, 650),
  (234, [42, 96, 96], 14, 652),
  (235, [43, 96, 96], 14, 655),
  (236, [60, 64, 112], 14, 658),
  (237, [37, 96, 104], 14, 661),
  (238, [30, 96, 112], 14, 664),
  (239, [39, 96, 104], 14, 666),
  (240, [128, 112], 14, 669),
  (241, [41, 96, 104], 14, 672),
  (242, [34, 96, 112], 14, 675),
  (243, [35, 96, 112], 14, 677),
  (244, [36, 96, 112], 14, 680),
  (245, [37, 96, 112], 14, 683),
  (246, [38, 96, 112], 14, 686),
  (247, [39, 96, 112], 14, 689),
  (248, [128, 120], 14, 691),
  (249, [41, 96, 112], 14, 694),
  (250, [42, 96, 112], 14, 697),
  (251, [43, 96, 112], 14, 700),
  (252, [60, 96, 96], 14, 703),
  (253, [37, 96, 120], 14, 705),
  (254, [30, 96, 128], 14, 708),
  (255, [31, 96, 128], 14, 711)
]

def certRootList : List (ℕ × ℕ × Bool × List ℕ × ℕ × ℕ) := [
  (2, 9, true, [2], 0, 0),
  (3, 19, true, [3], 0, 0),
  (4, 33, false, [4], 8, 17),
  (5, 49, false, [5], 9, 27),
  (6, 68, false, [6], 9, 45),
  (7, 90, false, [7], 10, 63),
  (8, 115, false, [8], 10, 92),
  (9, 141, false, [9], 11, 115),
  (10, 170, false, [10], 11, 154),
  (11, 202, false, [11], 12, 185),
  (12, 235, false, [12], 12, 235),
  (13, 271, false, [13], 12, 293),
  (14, 309, false, [14], 13, 332),
  (15, 350, false, [15], 13, 403),
  (16, 393, false, [16], 13, 483),
  (17, 437, false, [17], 13, 571),
  (18, 484, false, [18], 14, 622),
  (19, 533, false, [19], 14, 723),
  (20, 585, false, [20], 14, 835),
  (21, 638, false, [21], 14, 956),
  (22, 694, false, [22], 14, 1090),
  (23, 752, false, [23], 15, 1152),
  (24, 811, false, [24], 15, 1297),
  (25, 873, false, [25], 15, 1454),
  (26, 938, false, [26], 15, 1625),
  (27, 1004, false, [27], 15, 1806),
  (28, 1072, false, [28], 15, 2000),
  (29, 1143, false, [29], 16, 2070),
  (30, 1215, false, [30], 16, 2277),
  (31, 1290, false, [31], 16, 2498),
  (32, 1367, false, [32], 16, 2733),
  (33, 1445, false, [33], 16, 2979),
  (34, 1526, false, [34], 16, 3241),
  (35, 1609, false, [35], 16, 3518),
  (36, 1694, false, [36], 16, 3810),
  (37, 1782, false, [37], 17, 3877),
  (38, 1871, false, [38], 17, 4181),
  (39, 1962, false, [39], 17, 4499),
  (40, 2056, false, [40], 17, 4836),
  (41, 2151, false, [41], 17, 5186),
  (42, 2249, false, [42], 17, 5554),
  (43, 2348, false, [43], 17, 5937),
  (44, 2450, false, [44], 17, 6339),
  (45, 2554, false, [44, 1], 17, 6758),
  (46, 2660, false, [44, 2], 17, 7195),
  (47, 2768, false, [44, 3], 17, 7650),
  (48, 2877, false, [48], 18, 7670),
  (49, 2990, false, [48, 1], 18, 8137),
  (50, 3104, false, [48, 2], 18, 8620),
  (51, 3220, false, [48, 3], 18, 9121),
  (52, 3338, false, [52], 18, 9641),
  (53, 3458, false, [52, 1], 18, 10179),
  (54, 3581, false, [52, 2], 18, 10741),
  (55, 3705, false, [52, 3], 18, 11318),
  (56, 3831, false, [56], 18, 11916),
  (57, 3960, false, [56, 1], 18, 12537),
  (58, 4090, false, [56, 2], 18, 13176),
  (59, 4223, false, [56, 3], 18, 13839),
  (60, 4358, false, [60], 18, 14524),
  (61, 4494, false, [60, 1], 19, 14425),
  (62, 4633, false, [60, 2], 19, 15115),
  (63, 4774, false, [60, 3], 19, 15827),
  (64, 4917, false, [64], 19, 16560),
  (65, 5061, false, [64, 1], 19, 17311),
  (66, 5208, false, [64, 2], 19, 18088),
  (67, 5357, false, [64, 3], 19, 18887),
  (68, 5508, false, [64, 4], 19, 19710),
  (69, 5661, false, [64, 5], 19, 20555),
  (70, 5816, false, [64, 6], 19, 21424),
  (71, 5973, false, [64, 7], 19, 22317),
  (72, 6133, false, [72], 19, 23238),
  (73, 6294, false, [72, 1], 19, 24179),
  (74, 6457, false, [72, 2], 19, 25145),
  (75, 6622, false, [72, 3], 19, 26136),
  (76, 6790, false, [72, 4], 19, 27157),
  (77, 6959, false, [72, 5], 20, 26789),
  (78, 7130, false, [72, 6], 20, 27804),
  (79, 7304, false, [72, 7], 20, 28847),
  (80, 7479, false, [80], 20, 29913),
  (81, 7657, false, [80, 1], 20, 31007),
  (82, 7836, false, [80, 2], 20, 32124),
  (83, 8018, false, [80, 3], 20, 33271),
  (84, 8202, false, [80, 4], 20, 34445),
  (85, 8387, false, [80, 5], 20, 35641),
  (86, 8575, false, [80, 6], 20, 36869),
  (87, 8765, false, [80, 7], 20, 38124),
  (88, 8956, false, [88], 20, 39403),
  (89, 9150, false, [88, 1], 20, 40714),
  (90, 9346, false, [88, 2], 20, 42053),
  (91, 9544, false, [88, 3], 20, 43421),
  (92, 9744, false, [88, 4], 20, 44818),
  (93, 9946, false, [88, 5], 20, 46245),
  (94, 10150, false, [88, 6], 20, 47701),
  (95, 10356, false, [88, 7], 20, 49187),
  (96, 10564, false, [96], 20, 50703),
  (97, 10774, false, [96, 1], 20, 52250),
  (98, 10986, false, [96, 2], 21, 51264),
  (99, 11200, false, [96, 3], 21, 52796),
  (100, 11416, false, [96, 4], 21, 54358),
  (101, 11634, false, [96, 5], 21, 55950),
  (102, 11854, false, [96, 6], 21, 57572),
  (103, 12077, false, [96, 7], 21, 59230),
  (104, 12301, false, [104], 21, 60915),
  (105, 12527, false, [104, 1], 21, 62631),
  (106, 12755, false, [104, 2], 21, 64378),
  (107, 12986, false, [104, 3], 21, 66162),
  (108, 13218, false, [104, 4], 21, 67974),
  (109, 13452, false, [104, 5], 21, 69818),
  (110, 13689, false, [104, 6], 21, 71700),
  (111, 13927, false, [104, 7], 21, 73609),
  (112, 14168, false, [112], 21, 75558),
  (113, 14410, false, [112, 1], 21, 77535),
  (114, 14655, false, [112, 2], 21, 79551),
  (115, 14901, false, [112, 3], 21, 81596),
  (116, 15150, false, [112, 4], 21, 83681),
  (117, 15400, false, [112, 5], 21, 85795),
  (118, 15653, false, [112, 6], 21, 87950),
  (119, 15908, false, [112, 7], 21, 90140),
  (120, 16164, false, [120], 21, 92361),
  (121, 16423, false, [120, 1], 21, 94623),
  (122, 16684, false, [120, 2], 21, 96921),
  (123, 16946, false, [120, 3], 21, 99250),
  (124, 17211, false, [120, 4], 22, 97002),
  (125, 17478, false, [120, 5], 22, 99302),
  (126, 17747, false, [120, 6], 22, 101637),
  (127, 18018, false, [120, 7], 22, 104008),
  (128, 18291, false, [128], 22, 106415),
  (129, 18565, false, [128, 1], 22, 108853),
  (130, 18842, false, [128, 2], 22, 111334),
  (131, 19121, false, [128, 3], 22, 113851),
  (132, 19402, false, [128, 4], 22, 116407),
  (133, 19685, false, [128, 5], 22, 118999),
  (134, 19970, false, [128, 6], 22, 121630),
  (135, 20257, false, [128, 7], 22, 124299),
  (136, 20546, false, [128, 8], 22, 127006),
  (137, 20837, false, [128, 9], 22, 129752),
  (138, 21130, false, [128, 10], 22, 132537),
  (139, 21425, false, [128, 11], 22, 135361),
  (140, 21722, false, [128, 12], 22, 138225),
  (141, 22022, false, [128, 13], 22, 141135),
  (142, 22323, false, [128, 14], 22, 144079),
  (143, 22626, false, [128, 15], 22, 147063),
  (144, 22931, false, [128, 16], 22, 150088),
  (145, 23238, false, [128, 17], 22, 153153),
  (146, 23548, false, [128, 18], 22, 156267),
  (147, 23859, false, [128, 19], 22, 159415),
  (148, 24172, false, [128, 20], 22, 162605),
  (149, 24487, false, [128, 21], 22, 165838),
  (150, 24805, false, [128, 22], 22, 169119),
  (151, 25124, false, [128, 23], 22, 172436),
  (152, 25445, false, [128, 24], 22, 175795),
  (153, 25769, false, [128, 25], 22, 179205),
  (154, 26094, false, [128, 26], 22, 182652),
  (155, 26422, false, [128, 27], 22, 186148),
  (156, 26751, false, [128, 28], 22, 189682),
  (157, 27082, false, [128, 29], 23, 184858),
  (158, 27416, false, [128, 30], 23, 188330),
  (159, 27751, false, [128, 31], 23, 191837),
  (160, 28089, false, [128, 32], 23, 195395),
  (161, 28428, false, [128, 33], 23, 198990),
  (162, 28770, false, [128, 34], 23, 202634),
  (163, 29113, false, [128, 35], 23, 206316),
  (164, 29459, false, [128, 36], 23, 210049),
  (165, 29807, false, [128, 37], 23, 213826),
  (166, 30156, false, [128, 38], 23, 217641),
  (167, 30508, false, [128, 39], 23, 221508),
  (168, 30862, false, [128, 40], 23, 225420),
  (169, 31217, false, [128, 41], 23, 229370),
  (170, 31575, false, [128, 42], 23, 233374),
  (171, 31935, false, [128, 43], 23, 237423),
  (172, 32296, false, [128, 44], 23, 241511),
  (173, 32660, false, [1, 52, 120], 23, 245653),
  (174, 33026, false, [30, 48, 96], 23, 249842),
  (175, 33394, false, [31, 48, 96], 23, 254078),
  (176, 33763, false, [128, 48], 23, 258353),
  (177, 34135, false, [1, 80, 96], 23, 262684),
  (178, 34509, false, [2, 80, 96], 23, 267062),
  (179, 34885, false, [3, 80, 96], 23, 271489),
  (180, 35263, false, [128, 52], 23, 275964),
  (181, 35642, false, [1, 60, 120], 23, 280480),
  (182, 36024, false, [30, 56, 96], 23, 285052),
  (183, 36408, false, [31, 56, 96], 23, 289674),
  (184, 36794, false, [128, 56], 23, 294345),
  (185, 37182, false, [1, 88, 96], 23, 299065),
  (186, 37572, false, [2, 88, 96], 23, 303836),
  (187, 37964, false, [3, 88, 96], 23, 308656),
  (188, 38358, false, [128, 60], 23, 313527),
  (189, 38754, false, [1, 60, 128], 23, 318449),
  (190, 39152, false, [30, 64, 96], 23, 323422),
  (191, 39552, false, [31, 64, 96], 23, 328446),
  (192, 39954, false, [128, 64], 23, 333521),
  (193, 40358, false, [1, 96, 96], 23, 338648),
  (194, 40764, false, [2, 96, 96], 23, 343828),
  (195, 41172, false, [3, 96, 96], 23, 349059),
  (196, 41582, false, [4, 96, 96], 23, 354343),
  (197, 41994, false, [5, 96, 96], 23, 359680),
  (198, 42408, false, [6, 96, 96], 24, 349858),
  (199, 42825, false, [7, 96, 96], 24, 355083),
  (200, 43243, false, [128, 72], 24, 360351),
  (201, 43663, false, [1, 96, 104], 24, 365670),
  (202, 44085, false, [34, 72, 96], 24, 371041),
  (203, 44509, false, [11, 96, 96], 24, 376464),
  (204, 44936, false, [12, 96, 96], 24, 381948),
  (205, 45364, false, [29, 80, 96], 24, 387476),
  (206, 45794, false, [30, 80, 96], 24, 393057),
  (207, 46226, false, [31, 80, 96], 24, 398691),
  (208, 46660, false, [128, 80], 24, 404379),
  (209, 47097, false, [1, 96, 112], 24, 410128),
  (210, 47535, false, [2, 96, 112], 24, 415923),
  (211, 47975, false, [19, 96, 96], 24, 421772),
  (212, 48418, false, [20, 96, 96], 24, 427684),
  (213, 48862, false, [21, 96, 96], 24, 433642),
  (214, 49308, false, [22, 96, 96], 24, 439655),
  (215, 49757, false, [23, 96, 96], 24, 445731),
  (216, 50207, false, [128, 88], 24, 451855),
  (217, 50659, false, [1, 96, 120], 24, 458033),
  (218, 51114, false, [2, 96, 120], 24, 464277),
  (219, 51570, false, [27, 96, 96], 24, 470568),
  (220, 52029, false, [28, 96, 96], 24, 476924),
  (221, 52489, false, [29, 96, 96], 24, 483328),
  (222, 52952, false, [30, 96, 96], 24, 489797),
  (223, 53416, false, [31, 96, 96], 24, 496315),
  (224, 53883, false, [128, 96], 24, 502899),
  (225, 54351, false, [1, 96, 128], 24, 509532),
  (226, 54822, false, [34, 96, 96], 24, 516232),
  (227, 55294, false, [35, 96, 96], 24, 522980),
  (228, 55769, false, [36, 96, 96], 24, 529797),
  (229, 56245, false, [37, 96, 96], 24, 536662),
  (230, 56724, false, [38, 96, 96], 24, 543596),
  (231, 57204, false, [7, 96, 128], 24, 550579),
  (232, 57687, false, [128, 104], 24, 557632),
  (233, 58171, false, [1, 112, 120], 24, 564734),
  (234, 58658, false, [42, 96, 96], 24, 571906),
  (235, 59147, false, [43, 96, 96], 24, 579138),
  (236, 59637, false, [44, 96, 96], 24, 586421),
  (237, 60130, false, [29, 96, 112], 24, 593774),
  (238, 60625, false, [30, 96, 112], 24, 601189),
  (239, 61121, false, [31, 96, 112], 24, 608654),
  (240, 61620, false, [128, 112], 24, 616191),
  (241, 62121, false, [1, 120, 120], 24, 623789),
  (242, 62623, false, [34, 96, 112], 24, 631439),
  (243, 63128, false, [27, 96, 120], 24, 639161),
  (244, 63635, false, [52, 96, 96], 24, 646946),
  (245, 64144, false, [29, 96, 120], 24, 654794),
  (246, 64654, false, [30, 96, 120], 24, 662694),
  (247, 65167, false, [31, 96, 120], 24, 670667),
  (248, 65682, false, [128, 120], 24, 678704),
  (249, 66199, false, [1, 120, 128], 24, 686805),
  (250, 66717, false, [34, 96, 120], 24, 694959),
  (251, 67238, false, [35, 96, 120], 25, 675060),
  (252, 67761, false, [60, 96, 96], 25, 683021),
  (253, 68286, false, [29, 96, 128], 25, 691045),
  (254, 68813, false, [30, 96, 128], 25, 699130),
  (255, 69342, false, [31, 96, 128], 25, 707279)
]

def getPlaces (k : ℕ) : ℕ := BTree.get 5 certPlacesTree k
def getCoreVal (s m : ℕ) : ℕ := BTree.get 5 (BTree.get 8 certCoreValTree s) m
def getCoreRule (s m : ℕ) : MulRule := BTree.get 5 (BTree.get 8 certCoreRuleTree s) m

/-- Linear-time multiplicative binomial coefficient for fast kernel verification. -/
def chooseFastUp (n k : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | rem + 1, acc =>
      let j := k - (rem + 1)
      chooseFastUp n k rem ((acc * (n - j)) / (j + 1))

def chooseFast (n k : ℕ) : ℕ :=
  if k ≤ n then chooseFastUp n k k 1 else 0

theorem chooseFast_eq (n k : ℕ) : chooseFast n k = Nat.choose n k := by
  unfold chooseFast
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    have hinv : ∀ rem : ℕ, rem ≤ k →
        chooseFastUp n k rem (Nat.choose n (k - rem)) = Nat.choose n k := by
      intro rem
      induction rem with
      | zero => intro _; simp [chooseFastUp]
      | succ rem ih =>
        intro hle
        simp only [chooseFastUp]
        set j := k - (rem + 1)
        have hstep : Nat.choose n j * (n - j) = Nat.choose n (j + 1) * (j + 1) :=
          (Nat.choose_succ_right_eq n j).symm
        have hdiv : Nat.choose n j * (n - j) / (j + 1) = Nat.choose n (j + 1) := by
          rw [hstep, Nat.mul_div_cancel _ (Nat.succ_pos j)]
        have hj1 : j + 1 = k - rem := by omega
        rw [hdiv, hj1]
        exact ih (by omega)
    have h0 := hinv k (le_refl k)
    simpa [Nat.sub_self] using h0
  · simp only [hkn, ↓reduceIte]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def validTakesBool (cap : ℕ) : List ℕ → Bool
  | [] => true
  | t :: rest => decide (t ≤ cap) && validTakesBool t rest

theorem validTakesBool_sound : ∀ cap takes, validTakesBool cap takes = true → ValidTakes cap takes := by
  intro cap takes
  induction takes generalizing cap with
  | nil => intro _; trivial
  | cons t rest ih =>
    intro h
    simp only [validTakesBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ih t h.2⟩

def takesLenBool (takes : List ℕ) : ℕ := takes.foldl (· + ·) 0

theorem takesLenBool_eq (takes : List ℕ) : takesLenBool takes = takesLen takes := rfl

def takesCostFast (s term : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | h, t :: rest => t * chooseFast (s + h - 2) (h - 1) * term + takesCostFast s term (h + 1) rest

theorem takesCostFast_eq (s term : ℕ) : ∀ h takes, takesCostFast s term h takes = takesCostGo s term h takes := by
  intro h takes
  induction takes generalizing h with
  | nil => rfl
  | cons t rest ih =>
    simp only [takesCostFast, takesCostGo, chooseFast_eq, ih]

def checkHermiteItems (s m : ℕ) : ℕ → List (ℕ × List ℕ) → ℕ → ℕ → ℕ → Bool
  | _, [], lenAcc, costAcc, target => decide (s * (m - 1) + 1 ≤ lenAcc) && decide (costAcc ≤ target)
  | prev, (k, takes) :: rest, lenAcc, costAcc, target =>
      let rk := getCoreVal s k
      decide (prev < k) && decide (k < m) && decide (0 < rk) &&
        validTakesBool (getPlaces k) takes &&
        checkHermiteItems s m k rest (lenAcc + k * takesLenBool takes)
          (costAcc + takesCostFast s rk 1 takes) target

def checkCoreRule (s m target : ℕ) : MulRule → Bool
  | MulRule.unused => false
  | MulRule.oneFactor => decide (s = 1) && decide (m ≤ target)
  | MulRule.oneDeg => decide (m = 1) && decide (1 ≤ target)
  | MulRule.trivial => decide (m ^ s ≤ target)
  | MulRule.karatsuba => decide (s = 2) && decide (m = 2) && decide (3 ≤ target)
  | MulRule.split a =>
      let r1 := getCoreVal a m
      let r2 := getCoreVal (s - a) m
      decide (1 ≤ a) && decide (a < s) && decide (0 < r1) && decide (0 < r2) && decide (r1 * r2 ≤ target)
  | MulRule.towerQuad =>
      let r1 := getCoreVal 4 (m / 2)
      decide (s = 4) && decide (m % 2 = 0) && decide (2 ≤ m / 2) && decide (0 < r1) && decide (5 * r1 ≤ target)
  | MulRule.hermite items => checkHermiteItems s m 0 items 0 0 target

def certPlacesOk : Bool :=
  decide (getPlaces 1 = 3) &&
  (List.range' 2 24).all fun k =>
    let used := (List.range' 1 (k - 1)).foldl (fun acc i => if k % i == 0 then acc + i * getPlaces i else acc) 0
    decide (k * getPlaces k + used = 2 ^ k + 1)

def certCoreOk : Bool :=
  (List.range' 1 128).all fun s =>
    (List.range' 1 25).all fun m =>
      let v := getCoreVal s m
      if v == 0 then true else checkCoreRule s m v (getCoreRule s m)

def prodCoreParts (parts : List ℕ) (k : ℕ) : ℕ :=
  parts.foldl (fun acc p => acc * getCoreVal p k) 1

def partsOk (s k : ℕ) (parts : List ℕ) : Bool :=
  decide (parts ≠ []) &&
  decide (parts.foldl (· + ·) 0 = s) &&
  parts.all fun p => decide (1 ≤ p) && decide (p ≤ 128) && decide (0 < getCoreVal p k)

def certIndOk : Bool :=
  decide (certIndList.map Prod.fst = List.range' 128 128) &&
  certIndList.all fun (s, parts, k, t) =>
    decide (1 ≤ k) && decide (k ≤ 25) && decide (t ≤ getPlaces k) &&
    decide (s * 39 + 1 ≤ k * t) &&
    partsOk s k parts &&
    decide (24 * s * 20 ^ s * (t * prodCoreParts parts k) ≤ 87 ^ s)

def certRootOk : Bool :=
  decide (certRootList.map Prod.fst = List.range' 2 254) &&
  certRootList.all fun (d, E, isDir, parts, k, t) =>
    decide (1 ≤ E) &&
    decide (4 * allArityW d ^ (d - 1) ≤ 2 ^ E) &&
    let mult := if d < 128 then 390 else 1
    if isDir then
      decide (2 ^ (E - 1) < 4 * allArityW d ^ (d - 1)) &&
      decide (d ≤ 128) && decide (E ≤ 25) && decide (0 < getCoreVal d E) &&
      decide (3 * getCoreVal d E * 2 ^ d ≤ mult * 9 ^ d)
    else
      decide (1 ≤ k) && decide (k ≤ 25) && decide (t ≤ getPlaces k) &&
      decide (d * (E - 1) + 1 ≤ k * t) &&
      partsOk d k parts &&
      decide (3 * (t * prodCoreParts parts k) * 2 ^ d ≤ mult * 9 ^ d)

/-- Pure-kernel certification of binary place table `places 1..25` (pure kernel reduction). -/
theorem cert_places_ok : certPlacesOk = true := by decide +kernel

/-- Pure-kernel certification of all 739 reachable core multiplication bounds (pure kernel reduction). -/
theorem cert_core_ok : certCoreOk = true := by decide +kernel

/-- Pure-kernel certification of the induction base `128 ≤ s < 256` at `m ≤ 40` (pure kernel reduction). -/
theorem cert_ind_ok : certIndOk = true := by decide +kernel

/-- Pure-kernel certification of all small-arity roots `2 ≤ d < 256` (pure kernel reduction). -/
theorem cert_root_ok : certRootOk = true := by decide +kernel

/-! #### Soundness of the Pure-Kernel Certificates -/

/-- Exact agreement between `getPlaces k` and `places k` for every `1 ≤ k ≤ 25`. -/
theorem getPlaces_eq_places : ∀ k : ℕ, 1 ≤ k → k ≤ 25 → getPlaces k = places k := by
  have hok := cert_places_ok
  unfold certPlacesOk at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨h1, hall⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hk25
    by_cases heq1 : k = 1
    · subst heq1; rw [h1, places]
    · have hk2 : 2 ≤ k := by omega
      have hmem : k ∈ List.range' 2 24 := by
        rw [List.mem_range'_1]; omega
      have hchk := hall k hmem
      simp only [decide_eq_true_eq] at hchk
      -- Prove the foldl over `List.range' 1 (k - 1)` equals `∑ i ∈ k.divisors.erase k, i * places i`
      have hfold_sum : ∀ (L : List ℕ) (init : ℕ),
          L.foldl (fun acc i => if k % i == 0 then acc + i * getPlaces i else acc) init =
            init + (L.map fun i => if k % i = 0 then i * getPlaces i else 0).sum := by
        intro L init
        induction L generalizing init with
        | nil => simp
        | cons a as ihL =>
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          by_cases hdvd : k % a = 0
          · simp only [hdvd, beq_self_eq_true, ↓reduceIte]
            rw [ihL (init + a * getPlaces a)]
            omega
          · have hb : (k % a == 0) = false := beq_false_of_ne hdvd
            simp only [hb, Bool.false_eq_true, hdvd, ↓reduceIte, zero_add]
            exact ihL init
      rw [hfold_sum, zero_add] at hchk
      have hlist_finset : ((List.range' 1 (k - 1)).map fun i =>
            if k % i = 0 then i * getPlaces i else 0).sum =
          ∑ i ∈ k.divisors.erase k, i * places i := by
        have hnod : (List.range' 1 (k - 1)).Nodup := List.nodup_range'
        rw [← List.sum_toFinset _ hnod]
        have hsum_filter : ∑ i ∈ (List.range' 1 (k - 1)).toFinset,
              (if k % i = 0 then i * getPlaces i else 0) =
            ∑ i ∈ ((List.range' 1 (k - 1)).toFinset).filter (fun i => k % i = 0),
              i * getPlaces i := by
          rw [Finset.sum_filter]
        rw [hsum_filter]
        have hset : ((List.range' 1 (k - 1)).toFinset).filter (fun i => k % i = 0) =
            k.divisors.erase k := by
          ext i
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range'_1, Finset.mem_erase,
            Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hi1, hilt⟩, hmod⟩
            exact ⟨by omega, Nat.dvd_of_mod_eq_zero hmod, by omega⟩
          · rintro ⟨hne, hdvd, _⟩
            have hipos : 1 ≤ i := Nat.pos_of_dvd_of_pos hdvd (by omega)
            have hle : i ≤ k := Nat.le_of_dvd (by omega) hdvd
            exact ⟨⟨hipos, by omega⟩, Nat.mod_eq_zero_of_dvd hdvd⟩
        rw [hset]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ k := (Finset.mem_erase.mp hi).1
        have hdvd : i ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hi)
        have hipos : 1 ≤ i := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hilt : i < k := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
        rw [ih i hilt hipos (by omega)]
      rw [hlist_finset] at hchk
      have htrue := mul_places_add_used_eq hk2
      have hmul_eq : k * getPlaces k = k * places k := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul_eq

/-- Soundness of `checkHermiteItems` for strictly increasing degree lists. -/
theorem checkHermiteItems_sound {s m : ℕ} (hm25 : m ≤ 25)
    (hsub : ∀ k, 1 ≤ k → k < m → 0 < getCoreVal s k → ValidMulBound s k (getCoreVal s k)) :
    ∀ (prev : ℕ) (items : List (ℕ × List ℕ)) (lenAcc costAcc target : ℕ),
      checkHermiteItems s m prev items lenAcc costAcc target = true →
      let items' : List (ℕ × ℕ × List ℕ) := items.map fun x => (x.1, getCoreVal s x.1, x.2)
      (∀ it ∈ items', prev < it.1) ∧
      (items'.map Prod.fst).Nodup ∧
      (∀ it ∈ items', 1 ≤ it.1) ∧
      (∀ it ∈ items', ValidMulBound s it.1 it.2.1) ∧
      (∀ it ∈ items', ValidTakes (places it.1) it.2.2) ∧
      s * (m - 1) + 1 ≤ lenAcc + (items'.map fun it => it.1 * takesLen it.2.2).sum ∧
      costAcc + (items'.map fun it => takesCostGo s it.2.1 1 it.2.2).sum ≤ target := by
  intro prev items
  induction items generalizing prev with
  | nil =>
    intro lenAcc costAcc target h
    simp only [checkHermiteItems, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨fun _ h0 => False.elim (List.not_mem_nil h0), List.nodup_nil,
      fun _ h0 => False.elim (List.not_mem_nil h0),
      fun _ h0 => False.elim (List.not_mem_nil h0),
      fun _ h0 => False.elim (List.not_mem_nil h0), by simpa using h.1, by simpa using h.2⟩
  | cons hd rest ih =>
    rcases hd with ⟨k, takes⟩
    intro lenAcc costAcc target h
    simp only [checkHermiteItems, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hprev, hkm⟩, hrk_pos⟩, htakes⟩, hrest⟩
    have hih := ih k (lenAcc + k * takesLenBool takes)
      (costAcc + takesCostFast s (getCoreVal s k) 1 takes) target hrest
    rcases hih with ⟨hgt_k, hnod_rest, hpos_rest, hvb_rest, hvt_rest, hlen_rest, hcost_rest⟩
    have hk1 : 1 ≤ k := by omega
    have hk25 : k ≤ 25 := by omega
    have hvt_k : ValidTakes (places k) takes := by
      rw [← getPlaces_eq_places k hk1 hk25]
      exact validTakesBool_sound (getPlaces k) takes htakes
    have hvb_k : ValidMulBound s k (getCoreVal s k) := hsub k hk1 hkm hrk_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro it hit
      simp only [List.map_cons, List.mem_cons] at hit
      rcases hit with rfl | hmem
      · exact hprev
      · exact lt_trans hprev (hgt_k it hmem)
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hnod_rest⟩
      rcases List.mem_map.mp hmem with ⟨it, hit, heq⟩
      have := hgt_k it hit
      omega
    · intro it hit
      simp only [List.map_cons, List.mem_cons] at hit
      rcases hit with rfl | hmem
      · exact hk1
      · exact hpos_rest it hmem
    · intro it hit
      simp only [List.map_cons, List.mem_cons] at hit
      rcases hit with rfl | hmem
      · exact hvb_k
      · exact hvb_rest it hmem
    · intro it hit
      simp only [List.map_cons, List.mem_cons] at hit
      rcases hit with rfl | hmem
      · exact hvt_k
      · exact hvt_rest it hmem
    · simp only [List.map_cons, List.sum_cons]
      rw [takesLenBool_eq] at hlen_rest
      omega
    · simp only [List.map_cons, List.sum_cons]
      rw [takesCostFast_eq] at hcost_rest
      omega

/-- Every positive entry in `certCoreValTree` (`1 ≤ s ≤ 128`, `1 ≤ m ≤ 25`) is backed by a
formally verified `ValidMulBound s m (getCoreVal s m)`. -/
theorem getCoreVal_valid :
    ∀ s m : ℕ, 1 ≤ s → s ≤ 128 → 1 ≤ m → m ≤ 25 → 0 < getCoreVal s m →
      ValidMulBound s m (getCoreVal s m) := by
  have hok := cert_core_ok
  unfold certCoreOk at hok
  rw [List.all_eq_true] at hok
  -- Strong induction on `n = s + m`!
  have hstrong : ∀ n : ℕ, ∀ s m : ℕ, s + m = n →
      1 ≤ s → s ≤ 128 → 1 ≤ m → m ≤ 25 → 0 < getCoreVal s m →
      ValidMulBound s m (getCoreVal s m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s m hsum hs1 hs128 hm1 hm25 hpos
      have hs_mem : s ∈ List.range' 1 128 := by rw [List.mem_range'_1]; omega
      have hm_mem : m ∈ List.range' 1 25 := by rw [List.mem_range'_1]; omega
      have hrow := hok s hs_mem
      rw [List.all_eq_true] at hrow
      have hcell := hrow m hm_mem
      have hne0 : (getCoreVal s m == 0) = false := beq_false_of_ne (by omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcell
      cases hrule : getCoreRule s m with
      | unused => rw [hrule] at hcell; simp [checkCoreRule] at hcell
      | oneFactor =>
        rw [hrule] at hcell
        simp only [checkCoreRule, Bool.and_eq_true, decide_eq_true_eq] at hcell
        rcases hcell with ⟨rfl, hle⟩
        exact ValidMulBound.mono (ValidMulBound.one_factor m hm1) hle
      | oneDeg =>
        rw [hrule] at hcell
        simp only [checkCoreRule, Bool.and_eq_true, decide_eq_true_eq] at hcell
        rcases hcell with ⟨rfl, hle⟩
        exact ValidMulBound.mono (ValidMulBound.one_deg s hs1) hle
      | trivial =>
        rw [hrule] at hcell
        simp only [checkCoreRule, decide_eq_true_eq] at hcell
        exact ValidMulBound.mono (ValidMulBound.trivial s m hs1 hm1) hcell
      | karatsuba =>
        rw [hrule] at hcell
        simp only [checkCoreRule, Bool.and_eq_true, decide_eq_true_eq] at hcell
        rcases hcell with ⟨⟨rfl, rfl⟩, hle⟩
        exact ValidMulBound.mono ValidMulBound.karatsuba hle
      | split a =>
        rw [hrule] at hcell
        simp only [checkCoreRule, Bool.and_eq_true, decide_eq_true_eq] at hcell
        rcases hcell with ⟨⟨⟨⟨ha1, has⟩, hr1⟩, hr2⟩, hle⟩
        have hvb1 := ih (a + m) (by omega) a m rfl ha1 (by omega) hm1 hm25 hr1
        have hvb2 := ih (s - a + m) (by omega) (s - a) m rfl (by omega) (by omega) hm1 hm25 hr2
        have hsp := ValidMulBound.split ha1 (by omega : 1 ≤ s - a) hvb1 hvb2
        rw [Nat.add_sub_of_le (le_of_lt has)] at hsp
        exact ValidMulBound.mono hsp hle
      | towerQuad =>
        rw [hrule] at hcell
        simp only [checkCoreRule, Bool.and_eq_true, decide_eq_true_eq] at hcell
        rcases hcell with ⟨⟨⟨⟨rfl, hmod⟩, hm2⟩, hr1⟩, hle⟩
        have hvb1 := ih (4 + m / 2) (by omega) 4 (m / 2) rfl (by omega) (by omega) (by omega) (by omega) hr1
        have htw := ValidMulBound.tower_quad_four hm2 hvb1
        rw [show 2 * (m / 2) = m by omega] at htw
        exact ValidMulBound.mono htw hle
      | hermite items =>
        rw [hrule] at hcell
        simp only [checkCoreRule] at hcell
        have hsub : ∀ k, 1 ≤ k → k < m → 0 < getCoreVal s k → ValidMulBound s k (getCoreVal s k) :=
          fun k hk1 hkm hrk => ih (s + k) (by omega) s k rfl hs1 hs128 hk1 (by omega) hrk
        have hchk := checkHermiteItems_sound hm25 hsub 0 items 0 0 (getCoreVal s m) hcell
        rcases hchk with ⟨_, hnod, hpos_k, hvb_k, hvt_k, hlen, hcost⟩
        simp only [zero_add] at hlen hcost
        exact ValidMulBound.mono
          (ValidMulBound.hermite_layers _ hs1 hm1 hnod hpos_k hvb_k hvt_k hlen) hcost
  intro s m hs1 hs128 hm1 hm25 hpos
  exact hstrong (s + m) s m rfl hs1 hs128 hm1 hm25 hpos

/-- Product of verified core entries across any valid partition `parts` summing to `s`. -/
theorem partsOk_valid {s k : ℕ} {parts : List ℕ} (hk1 : 1 ≤ k) (hk25 : k ≤ 25)
    (hok : partsOk s k parts = true) :
    ValidMulBound s k (prodCoreParts parts k) := by
  unfold partsOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨hne, hsum⟩, hall⟩
  have hfold_add : ∀ (init : ℕ) (L : List ℕ), L.foldl (· + ·) init = init + L.foldl (· + ·) 0 := by
    intro init L; induction L generalizing init with
    | nil => simp
    | cons a as ih => simp only [List.foldl_cons, zero_add]; rw [ih (init + a), ih a]; omega
  have hfold_mul : ∀ (init : ℕ) (L : List ℕ),
      L.foldl (fun acc p => acc * getCoreVal p k) init = init * prodCoreParts L k := by
    intro init L; induction L generalizing init with
    | nil => simp [prodCoreParts]
    | cons a as ih =>
      simp only [prodCoreParts, List.foldl_cons, one_mul]
      rw [ih (init * getCoreVal a k), ih (getCoreVal a k), mul_assoc]
  have hgen : ∀ (L : List ℕ), L ≠ [] →
      (∀ p ∈ L, 1 ≤ p ∧ p ≤ 128 ∧ 0 < getCoreVal p k) →
      ValidMulBound (L.foldl (· + ·) 0) k (prodCoreParts L k) := by
    intro L
    induction L with
    | nil => intro h; exact False.elim (h rfl)
    | cons a as ih =>
      intro _ hall'
      have ha := hall' a (List.mem_cons_self ..)
      have hvba := getCoreVal_valid a k ha.1 ha.2.1 hk1 hk25 ha.2.2
      cases as with
      | nil => simpa [prodCoreParts] using hvba
      | cons b bs =>
        have hih := ih (List.cons_ne_nil b bs) (fun p hp => hall' p (List.mem_cons_of_mem a hp))
        have hpos_as : 1 ≤ (b :: bs).foldl (· + ·) 0 := by
          simp only [List.foldl_cons, zero_add]
          rw [hfold_add]
          have hb := (hall' b (List.mem_cons_of_mem a (List.mem_cons_self ..))).1
          omega
        have hsp := ValidMulBound.split ha.1 hpos_as hvba hih
        have hsum_eq : a + (b :: bs).foldl (· + ·) 0 = (a :: b :: bs).foldl (· + ·) 0 := by
          simp only [List.foldl_cons, zero_add]
          rw [hfold_add b bs, hfold_add (a + b) bs]; omega
        have hprod_eq : getCoreVal a k * prodCoreParts (b :: bs) k = prodCoreParts (a :: b :: bs) k := by
          simp only [prodCoreParts, List.foldl_cons, one_mul]
          rw [hfold_mul (getCoreVal b k) bs, hfold_mul (getCoreVal a k * getCoreVal b k) bs, mul_assoc]
        rwa [hsum_eq, hprod_eq] at hsp
  have hhall : ∀ p ∈ parts, 1 ≤ p ∧ p ≤ 128 ∧ 0 < getCoreVal p k := fun p hp => by
    have := hall p hp
    exact ⟨this.1.1, this.1.2, this.2⟩
  rw [← hsum]
  exact hgen parts hne hhall

/-- Single-degree simple-place Hermite rule: if `t ≤ places k` and `s * (m - 1) + 1 ≤ k * t`,
then `ValidMulBound s k rk → ValidMulBound s m (t * rk)`. -/
theorem validMulBound_single_place {s m k t rk : ℕ}
    (hs : 1 ≤ s) (hm : 1 ≤ m) (hk : 1 ≤ k) (ht : t ≤ places k)
    (hlen : s * (m - 1) + 1 ≤ k * t) (hrk : ValidMulBound s k rk) :
    ValidMulBound s m (t * rk) := by
  have h := ValidMulBound.hermite_layers (s := s) (m := m) [(k, rk, [t])]
    hs hm (by simp)
    (fun it hit => by simp only [List.mem_singleton] at hit; subst hit; exact hk)
    (fun it hit => by simp only [List.mem_singleton] at hit; subst hit; exact hrk)
    (fun it hit => by simp only [List.mem_singleton] at hit; subst hit; exact ⟨ht, trivial⟩)
    (by simpa [takesLen] using hlen)
  simpa [takesCostGo, Nat.choose_zero_right] using h

/-- **Certified Induction Base (`128 ≤ s < 256`, `1 ≤ m ≤ 40`):**
Directly decoded from `cert_ind_ok` (pure Lean 4 kernel reduction). -/
theorem small_arity_ind_base :
    ∀ s : ℕ, 128 ≤ s → s < 256 → ∀ m : ℕ, 1 ≤ m → m ≤ 40 →
      ∃ R : ℕ, ValidMulBound s m R ∧ 24 * s * 20 ^ s * R ≤ 87 ^ s := by
  have hok := cert_ind_ok
  unfold certIndOk at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨hmap, hall⟩
  intro s hs1 hs2 m hm1 hm40
  have hmem_fst : s ∈ certIndList.map Prod.fst := by
    rw [hmap, List.mem_range'_1]; omega
  rcases List.mem_map.mp hmem_fst with ⟨⟨s', parts, k, t⟩, hmem, hs_eq⟩
  dsimp only at hs_eq; subst hs_eq
  have hchk := hall (s', parts, k, t) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hk1, hk25⟩, ht_le⟩, hlen⟩, hparts⟩, htarget⟩
  have hvb_k : ValidMulBound s' k (prodCoreParts parts k) := partsOk_valid hk1 hk25 hparts
  have ht_pl : t ≤ places k := by rwa [← getPlaces_eq_places k hk1 hk25]
  have hlen_m : s' * (m - 1) + 1 ≤ k * t := by
    have : s' * (m - 1) ≤ s' * 39 := Nat.mul_le_mul_left s' (by omega)
    omega
  exact ⟨t * prodCoreParts parts k,
    validMulBound_single_place (by omega) hm1 hk1 ht_pl hlen_m hvb_k, htarget⟩

/-- **Certified Small-Arity Root Bounds (`2 ≤ d < 256`):**
For every `2 ≤ d < 128`, `3 * R * 2^d ≤ 390 * 9^d`; and for every `128 ≤ d < 256`,
`3 * R * 2^d ≤ 9^d` (pure Lean 4 kernel reduction). -/
theorem small_arity_roots :
    ∀ d : ℕ, 2 ≤ d → d < 256 →
      ∃ R : ℕ, ValidMulBound d (allArityE d) R ∧
        3 * R * 2 ^ d ≤ (if d < 128 then 390 else 1) * 9 ^ d := by
  have hok := cert_root_ok
  unfold certRootOk at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨hmap, hall⟩
  intro d hd2 hd256
  have hmem_fst : d ∈ certRootList.map Prod.fst := by
    rw [hmap, List.mem_range'_1]; omega
  rcases List.mem_map.mp hmem_fst with ⟨⟨d', E, isDir, parts, k, t⟩, hmem, hd_eq⟩
  dsimp only at hd_eq; subst hd_eq
  have hchk := hall (d', E, isDir, parts, k, t) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hE1, hE_upper⟩, hbranch⟩
  have hE_le : allArityE d' ≤ E := by
    unfold allArityE
    exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hE_upper
  cases isDir with
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbranch
    rcases hbranch with ⟨⟨⟨⟨hE_lower, hd128⟩, hE25⟩, hpos⟩, htarget⟩
    have hE_eq : allArityE d' = E := by
      apply le_antisymm hE_le
      by_contra hlt; push Not at hlt
      have hle_pred : allArityE d' ≤ E - 1 := by omega
      have hpow := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mp hle_pred
      omega
    rw [hE_eq]
    exact ⟨getCoreVal d' E, getCoreVal_valid d' E (by omega) hd128 hE1 hE25 hpos, htarget⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbranch
    rcases hbranch with ⟨⟨⟨⟨⟨hk1, hk25⟩, ht_le⟩, hlen⟩, hparts⟩, htarget⟩
    have hvb_k : ValidMulBound d' k (prodCoreParts parts k) := partsOk_valid hk1 hk25 hparts
    have ht_pl : t ≤ places k := by rwa [← getPlaces_eq_places k hk1 hk25]
    have hlen_E : d' * (allArityE d' - 1) + 1 ≤ k * t := by
      have : d' * (allArityE d' - 1) ≤ d' * (E - 1) := Nat.mul_le_mul_left d' (by omega)
      omega
    exact ⟨t * prodCoreParts parts k,
      validMulBound_single_place (by omega) (allArityE_pos hd2) hk1 ht_pl hlen_E hvb_k, htarget⟩

/-! #### Closed Induction (`s ≥ 128`) & All-Arity Asymptotic Tail (`d ≥ 256`) -/

/-- Helper: `Nat.clog 2 s ≤ Nat.clog 2 (s / 2) + 2`. -/
theorem clog_le_clog_half_add_two {s : ℕ} :
    Nat.clog 2 s ≤ Nat.clog 2 (s / 2) + 2 := by
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  have h1 : s / 2 ≤ 2 ^ Nat.clog 2 (s / 2) := Nat.le_pow_clog (by omega) _
  have h2 : s ≤ 2 * (s / 2) + 1 := by omega
  have h3 : 2 ^ (Nat.clog 2 (s / 2) + 2) = 4 * 2 ^ Nat.clog 2 (s / 2) := by
    rw [pow_add]; ring
  have hpos : 1 ≤ 2 ^ Nat.clog 2 (s / 2) := Nat.one_le_pow _ 2 (by omega)
  omega

/-- Helper: `24 * s * 20 ^ s ≤ 87 ^ s` for `s ≥ 256` (trivial `m = 1` case). -/
theorem twentyfour_mul_20_pow_le_87_pow {s : ℕ} (hs : 256 ≤ s) :
    24 * s * 20 ^ s ≤ 87 ^ s := by
  have hlin : ∀ n : ℕ, 24 * n ≤ 4 ^ n + 24 * 3 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ']
      have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
      by_cases hn : n ≤ 2
      · interval_cases n <;> norm_num
      · have h4 : 64 ≤ 4 ^ n := by
          have : 4 ^ 3 ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega
  have h24s : 24 * s ≤ 4 ^ s := by
    have h4 : 4 ^ (s - 1) ≥ 4 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hle := hlin (s - 1)
    have hpow : 4 ^ s = 4 * 4 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    omega
  calc
    24 * s * 20 ^ s ≤ 4 ^ s * 20 ^ s := Nat.mul_le_mul_right _ h24s
    _ = 80 ^ s := by rw [← mul_pow]; rfl
    _ ≤ 87 ^ s := Nat.pow_le_pow_left (by omega) s

/-- **All-Arity Closed Induction (`96X §5.3`):**
For EVERY `s ≥ 128` and EVERY `1 ≤ m ≤ 8 + 4 * Nat.clog 2 s`, there exists `R` with
`ValidMulBound s m R` and `24 * s * 20 ^ s * R ≤ 87 ^ s`. -/
theorem closed_induction_mulBound :
    ∀ s : ℕ, 128 ≤ s → ∀ m : ℕ, 1 ≤ m → m ≤ 8 + 4 * Nat.clog 2 s →
      ∃ R : ℕ, ValidMulBound s m R ∧ 24 * s * 20 ^ s * R ≤ 87 ^ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs128 m hm1 hm_le
    by_cases hs256 : s < 256
    · have hclog : Nat.clog 2 s ≤ 8 := by
        rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
        have : s ≤ 2 ^ 8 := by omega
        exact this
      exact small_arity_ind_base s hs128 hs256 m hm1 (by omega)
    · have hs_ge : 256 ≤ s := by omega
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        exact ⟨1, ValidMulBound.one_deg s (by omega), by
          simpa using twentyfour_mul_20_pow_le_87_pow hs_ge⟩
      · have hm2 : 2 ≤ m := by omega
        set M := s * (m - 1) + 1
        set c := Nat.clog 2 s
        set k := Nat.clog 2 (2 * M)
        set t := (M + k - 1) / k
        set l := s / 2
        set r := s - l
        have hc8 : 8 ≤ c := by
          have : 2 ^ 7 < s := by omega
          have hgt : 7 < Nat.clog 2 s := (Nat.lt_clog_iff_pow_lt (by omega)).mpr this
          omega
        have hk_ge2 : 2 ≤ k := by
          have hm1_pos : 1 ≤ m - 1 := by omega
          have hprod_pos : 1 ≤ s * (m - 1) := Nat.mul_pos (by omega) hm1_pos
          have : 2 ^ 1 < 2 * M := by dsimp only [M]; omega
          have hgt : 1 < Nat.clog 2 (2 * M) := (Nat.lt_clog_iff_pow_lt (by omega)).mpr this
          omega
        have hM_le_2km1 : M ≤ 2 ^ (k - 1) := by
          have hle : 2 * M ≤ 2 ^ k := Nat.le_pow_clog (by omega : 1 < 2) (2 * M)
          have hsplit : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          omega
        have ht_le_places : t ≤ places k := by
          have hpl := mul_places_ge_pow hk_ge2
          have hM_le_kpl : M ≤ k * places k := hM_le_2km1.trans hpl
          dsimp only [t]
          rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < k)]
          omega
        have hkt_ge_M : M ≤ k * t := by
          dsimp only [t]
          have hdiv := Nat.div_add_mod (M + k - 1) k
          have hmod := Nat.mod_lt (M + k - 1) (by omega : 0 < k)
          omega
        -- Check `k ≤ 4 * c ≤ 8 + 4 * clog 2 l` and `≤ 8 + 4 * clog 2 r`
        have hk_le_4c : k ≤ 4 * c := by
          dsimp only [k]
          rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
          have hs_le_2c : s ≤ 2 ^ c := Nat.le_pow_clog (by omega) s
          have hlin_c : 2 * (8 + 4 * c) ≤ 2 ^ (3 * c) := by
            have h1 : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
            have h2 : 256 ≤ 2 ^ c := by
              have : 2 ^ 8 ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hc8
              simpa using this
            have hpow3 : 2 ^ (3 * c) = 2 ^ c * 2 ^ c * 2 ^ c := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            nlinarith
          have h2M_le : 2 * M ≤ 2 ^ c * (2 * (8 + 4 * c)) := by
            dsimp only [M]
            have h1 : m - 1 ≤ 7 + 4 * c := by omega
            have h2 : s * (m - 1) ≤ 2 ^ c * (7 + 4 * c) := Nat.mul_le_mul hs_le_2c h1
            have h3 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by omega)
            nlinarith
          calc
            2 * M ≤ 2 ^ c * (2 * (8 + 4 * c)) := h2M_le
            _ ≤ 2 ^ c * 2 ^ (3 * c) := Nat.mul_le_mul_left _ hlin_c
            _ = 2 ^ (4 * c) := by rw [← pow_add]; congr 1; omega
        have hl_clog : c ≤ Nat.clog 2 l + 2 := clog_le_clog_half_add_two
        have hr_clog : Nat.clog 2 l ≤ Nat.clog 2 r := Nat.clog_mono_right 2 (by omega)
        have hk_le_l : k ≤ 8 + 4 * Nat.clog 2 l := by omega
        have hk_le_r : k ≤ 8 + 4 * Nat.clog 2 r := by omega
        -- Check `m - 1 ≤ 4 * k` ⇒ `t ≤ 5 * s`
        have hm1_le_4k : m - 1 < 4 * k := by
          have hs_gt : 2 ^ (c - 1) < s := by
            have := (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (show c - 1 < Nat.clog 2 s by omega)
            exact this
          by_cases hcase : m - 1 ≤ 4 * c
          · have h2M_gt : 2 ^ c < 2 * M := by
              have hsplit : 2 ^ c = 2 * 2 ^ (c - 1) := by
                conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ']
              have hsm : s ≤ s * (m - 1) := Nat.le_mul_of_pos_right s (by omega)
              dsimp only [M]; omega
            have hk_gt : c < k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr h2M_gt
            omega
          · have hm_ge33 : 33 ≤ m - 1 := by omega
            have h2M_gt : 2 ^ (c + 5) < 2 * M := by
              have hsplit : 2 ^ (c + 5) = 64 * 2 ^ (c - 1) := by
                have : c + 5 = (c - 1) + 6 := by omega
                rw [this, pow_add]; ring
              have hsm : 33 * s ≤ s * (m - 1) := by
                rw [mul_comm s]; exact Nat.mul_le_mul_right s hm_ge33
              dsimp only [M]; omega
            have hk_gt : c + 5 < k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr h2M_gt
            omega
        have ht_le_5s : t ≤ 5 * s := by
          have hM_le : M ≤ 4 * k * s := by
            dsimp only [M]
            have h1 : m - 1 + 1 ≤ 4 * k := hm1_le_4k
            have h2 : s * (m - 1) + s ≤ s * (4 * k) := by
              have : s * (m - 1) + s = s * (m - 1 + 1) := by ring
              rw [this]; exact Nat.mul_le_mul_left s h1
            nlinarith
          have hM_le5 : M ≤ k * (5 * s) := by
            calc M ≤ 4 * k * s := hM_le
              _ ≤ 5 * k * s := by nlinarith
              _ = k * (5 * s) := by ring
          dsimp only [t]
          rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < k)]
          omega
        -- Apply IH to `l` and `r` at `k`!
        obtain ⟨R₁, hvb₁, hbd₁⟩ := ih l (by omega) (by omega) k (by omega) hk_le_l
        obtain ⟨R₂, hvb₂, hbd₂⟩ := ih r (by omega) (by omega) k (by omega) hk_le_r
        have hvb_sk : ValidMulBound s k (R₁ * R₂) := by
          have hsp := ValidMulBound.split (by omega : 1 ≤ l) (by omega : 1 ≤ r) hvb₁ hvb₂
          rwa [show l + r = s by omega] at hsp
        have hvb_sm : ValidMulBound s m (t * (R₁ * R₂)) :=
          validMulBound_single_place (by omega) hm1 (by omega) ht_le_places hkt_ge_M hvb_sk
        refine ⟨t * (R₁ * R₂), hvb_sm, ?_⟩
        have hmul_ih : (24 * l * 20 ^ l * R₁) * (24 * r * 20 ^ r * R₂) ≤ 87 ^ l * 87 ^ r :=
          Nat.mul_le_mul hbd₁ hbd₂
        have hre_lhs : (24 * l * 20 ^ l * R₁) * (24 * r * 20 ^ r * R₂) =
            (24 * l * 24 * r) * (20 ^ s * (R₁ * R₂)) := by
          have : 20 ^ l * 20 ^ r = 20 ^ s := by rw [← pow_add, show l + r = s by omega]
          calc
            (24 * l * 20 ^ l * R₁) * (24 * r * 20 ^ r * R₂)
              = (24 * l * 24 * r) * ((20 ^ l * 20 ^ r) * (R₁ * R₂)) := by ring
            _ = (24 * l * 24 * r) * (20 ^ s * (R₁ * R₂)) := by rw [this]
        have hre_rhs : 87 ^ l * 87 ^ r = 87 ^ s := by rw [← pow_add, show l + r = s by omega]
        rw [hre_lhs, hre_rhs] at hmul_ih
        have hcoeff : 24 * s * t ≤ 24 * l * 24 * r := by
          have hst : s * t ≤ 5 * s * s := by
            calc s * t ≤ s * (5 * s) := Nat.mul_le_mul_left s ht_le_5s
              _ = 5 * s * s := by ring
          have hlr : 5 * s * s ≤ 24 * l * r := by
            have h2l : s - 1 ≤ 2 * l := by omega
            have h2r : s ≤ 2 * r := by omega
            have hprod : (s - 1) * s ≤ (2 * l) * (2 * r) := Nat.mul_le_mul h2l h2r
            have hsub : (s - 1) * s + s = s * s := by
              cases s with
              | zero => omega
              | succ n => simp [Nat.add_mul]
            have h4 : (2 * l) * (2 * r) = 4 * (l * r) := by ring
            have h5ss : 5 * (s * s) ≤ 6 * ((s - 1) * s) := by
              have h6s : 6 * s ≤ s * s := by nlinarith
              omega
            have h5re : 5 * s * s = 5 * (s * s) := by ring
            have h24 : 24 * l * r = 6 * (4 * (l * r)) := by ring
            omega
          calc
            24 * s * t = 24 * (s * t) := by ring
            _ ≤ 24 * (5 * s * s) := Nat.mul_le_mul_left 24 hst
            _ ≤ 24 * (24 * l * r) := Nat.mul_le_mul_left 24 hlr
            _ = 24 * l * 24 * r := by ring
        calc
          24 * s * 20 ^ s * (t * (R₁ * R₂))
            = (24 * s * t) * (20 ^ s * (R₁ * R₂)) := by ring
          _ ≤ (24 * l * 24 * r) * (20 ^ s * (R₁ * R₂)) := Nat.mul_le_mul_right _ hcoeff
          _ ≤ 87 ^ s := hmul_ih

/-- Elementary exponential-vs-linear tail inequality: `(5 d / 24) * (29 / 30)^d < 1`
for every `d ≥ 256` (`96X §5.3`). -/
theorem tail_ratio_lt_one {d : ℕ} (hd : 256 ≤ d) : 5 * d * 29 ^ d < 24 * 30 ^ d := by
  have hbase : 5 * 256 * 29 ^ 256 < 24 * 30 ^ 256 := by decide +kernel
  induction d, hd using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hstep : 29 * (n + 1) ≤ 30 * n := by omega
    calc
      5 * (n + 1) * 29 ^ (n + 1)
        = 5 * (29 * (n + 1)) * 29 ^ n := by rw [pow_succ]; ring
      _ ≤ 5 * (30 * n) * 29 ^ n := by gcongr
      _ = 30 * (5 * n * 29 ^ n) := by ring
      _ < 30 * (24 * 30 ^ n) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 24 * 30 ^ (n + 1) := by rw [pow_succ]; ring

/-- **Large-Arity Root Certification (`d ≥ 256`, `96X §5.3`):**
For EVERY `d ≥ 256`, `∃ R, ValidMulBound d (allArityE d) R ∧ 3 * R * 2 ^ d ≤ 9 ^ d`. -/
theorem large_arity_roots_ge256 {d : ℕ} (hd : 256 ≤ d) :
    ∃ R : ℕ, ValidMulBound d (allArityE d) R ∧ 3 * R * 2 ^ d ≤ 9 ^ d := by
  set E := allArityE d
  have hE1 : 1 ≤ E := allArityE_pos (by omega)
  have hE_le : E ≤ 8 * d ^ 2 := allArityE_le_eight_sq (by omega)
  set M := d * (E - 1) + 1
  set c := Nat.clog 2 d
  set k := Nat.clog 2 (2 * M)
  set t := (M + k - 1) / k
  set l := d / 2
  set r := d - l
  have hc8 : 8 ≤ c := by
    have : 2 ^ 7 < d := by omega
    have hgt : 7 < Nat.clog 2 d := (Nat.lt_clog_iff_pow_lt (by omega)).mpr this
    omega
  have hM_le : M ≤ 8 * d ^ 3 := by
    dsimp only [M]
    have h1 : d * (E - 1) + d ≤ d * (8 * d ^ 2) := by
      have : E - 1 + 1 ≤ 8 * d ^ 2 := by omega
      have h2 : d * (E - 1) + d = d * (E - 1 + 1) := by ring
      rw [h2]; exact Nat.mul_le_mul_left d this
    nlinarith
  have hk_ge2 : 2 ≤ k := by
    have hW2 : 2 ≤ allArityW d := allArityW_ge_two (by omega)
    have hE2 : 2 ≤ E := by
      unfold E allArityE
      have h1 : 2 < 4 * allArityW d ^ (d - 1) := by
        have : 1 ≤ allArityW d ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have hgt : 1 < Nat.clog 2 (4 * allArityW d ^ (d - 1)) :=
        (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by simpa using h1)
      omega
    have hEm1 : 1 ≤ E - 1 := by omega
    have hprod_pos : 1 ≤ d * (E - 1) := Nat.mul_pos (by omega) hEm1
    have : 2 ^ 1 < 2 * M := by dsimp only [M]; omega
    have hgt : 1 < Nat.clog 2 (2 * M) := (Nat.lt_clog_iff_pow_lt (by omega)).mpr this
    omega
  have hM_le_2km1 : M ≤ 2 ^ (k - 1) := by
    have hle : 2 * M ≤ 2 ^ k := Nat.le_pow_clog (by omega : 1 < 2) (2 * M)
    have hsplit : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  have ht_le_places : t ≤ places k := by
    have hpl := mul_places_ge_pow hk_ge2
    have hM_le_kpl : M ≤ k * places k := hM_le_2km1.trans hpl
    dsimp only [t]
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < k)]
    omega
  have hkt_ge_M : M ≤ k * t := by
    dsimp only [t]
    have hdiv := Nat.div_add_mod (M + k - 1) k
    have hmod := Nat.mod_lt (M + k - 1) (by omega : 0 < k)
    omega
  have ht_le_M : t ≤ M := by
    dsimp only [t]
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < k)]
    have : M ≤ k * M := Nat.le_mul_of_pos_left M (by omega)
    omega
  have hk_le_4c : k ≤ 4 * c := by
    dsimp only [k]
    rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
    have hd_le_2c : d ≤ 2 ^ c := Nat.le_pow_clog (by omega) d
    calc
      2 * M ≤ 16 * d ^ 3 := by omega
      _ = 2 ^ 4 * d ^ 3 := by norm_num
      _ ≤ 2 ^ 4 * (2 ^ c) ^ 3 := by gcongr
      _ = 2 ^ (3 * c + 4) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (4 * c) := Nat.pow_le_pow_right (by omega) (by omega)
  have hl_clog : c ≤ Nat.clog 2 l + 2 := clog_le_clog_half_add_two
  have hr_clog : Nat.clog 2 l ≤ Nat.clog 2 r := Nat.clog_mono_right 2 (by omega)
  obtain ⟨R₁, hvb₁, hbd₁⟩ := closed_induction_mulBound l (by omega) k (by omega) (by omega)
  obtain ⟨R₂, hvb₂, hbd₂⟩ := closed_induction_mulBound r (by omega) k (by omega) (by omega)
  have hvb_dk : ValidMulBound d k (R₁ * R₂) := by
    have hsp := ValidMulBound.split (by omega : 1 ≤ l) (by omega : 1 ≤ r) hvb₁ hvb₂
    rwa [show l + r = d by omega] at hsp
  have hvb_dE : ValidMulBound d E (t * (R₁ * R₂)) :=
    validMulBound_single_place (by omega) hE1 (by omega) ht_le_places hkt_ge_M hvb_dk
  refine ⟨t * (R₁ * R₂), hvb_dE, ?_⟩
  have hmul_ih : (24 * l * 24 * r) * (20 ^ d * (R₁ * R₂)) ≤ 87 ^ d := by
    have hprod := Nat.mul_le_mul hbd₁ hbd₂
    have h20 : 20 ^ l * 20 ^ r = 20 ^ d := by rw [← pow_add, show l + r = d by omega]
    have h87 : 87 ^ l * 87 ^ r = 87 ^ d := by rw [← pow_add, show l + r = d by omega]
    calc
      (24 * l * 24 * r) * (20 ^ d * (R₁ * R₂))
        = (24 * l * 24 * r) * ((20 ^ l * 20 ^ r) * (R₁ * R₂)) := by rw [h20]
      _ = (24 * l * 20 ^ l * R₁) * (24 * r * 20 ^ r * R₂) := by ring
      _ ≤ 87 ^ l * 87 ^ r := hprod
      _ = 87 ^ d := h87
  have hcoeff : 24 * (3 * t) ≤ 5 * d * (24 * l * 24 * r) := by
    have ht8 : t ≤ 8 * d ^ 3 := ht_le_M.trans hM_le
    have h2l : d - 1 ≤ 2 * l := by omega
    have h2r : d ≤ 2 * r := by omega
    have h4lr : (d - 1) * d ≤ 4 * (l * r) := by
      have := Nat.mul_le_mul h2l h2r; linarith
    have h5lr : d ^ 2 ≤ 5 * (l * r) := by
      have hsub : (d - 1) * d + d = d ^ 2 := by
        cases d with
        | zero => omega
        | succ n => simp [sq, Nat.add_mul]
      have hd_le_lr : d ≤ l * r := by
        have : 2 ≤ l := by omega
        have : d / 2 ≤ r := by omega
        nlinarith
      omega
    have h5dlr : d ^ 3 ≤ 5 * d * (l * r) := by
      calc d ^ 3 = d * d ^ 2 := by ring
        _ ≤ d * (5 * (l * r)) := Nat.mul_le_mul_left d h5lr
        _ = 5 * d * (l * r) := by ring
    nlinarith
  have htail := tail_ratio_lt_one hd
  have hbig : (24 * 10 ^ d) * (3 * (t * (R₁ * R₂)) * 2 ^ d) ≤ (24 * 10 ^ d) * 9 ^ d := by
    have h20_split : 2 ^ d * 10 ^ d = 20 ^ d := by rw [← mul_pow]; rfl
    have h87_split : 29 ^ d * 3 ^ d = 87 ^ d := by rw [← mul_pow]; rfl
    have h90_split : 30 ^ d * 3 ^ d = 9 ^ d * 10 ^ d := by rw [← mul_pow, ← mul_pow]; rfl
    calc
      (24 * 10 ^ d) * (3 * (t * (R₁ * R₂)) * 2 ^ d)
        = (24 * (3 * t)) * ((2 ^ d * 10 ^ d) * (R₁ * R₂)) := by ring
      _ = (24 * (3 * t)) * (20 ^ d * (R₁ * R₂)) := by rw [h20_split]
      _ ≤ (5 * d * (24 * l * 24 * r)) * (20 ^ d * (R₁ * R₂)) := Nat.mul_le_mul_right _ hcoeff
      _ = (5 * d) * ((24 * l * 24 * r) * (20 ^ d * (R₁ * R₂))) := by ring
      _ ≤ (5 * d) * 87 ^ d := Nat.mul_le_mul_left _ hmul_ih
      _ = (5 * d * 29 ^ d) * 3 ^ d := by rw [← h87_split]; ring
      _ ≤ (24 * 30 ^ d) * 3 ^ d := Nat.mul_le_mul_right _ (le_of_lt htail)
      _ = 24 * (30 ^ d * 3 ^ d) := by ring
      _ = 24 * (9 ^ d * 10 ^ d) := by rw [h90_split]
      _ = (24 * 10 ^ d) * 9 ^ d := by ring
  exact Nat.le_of_mul_le_mul_left hbig (by positivity)

/-! #### Unified Headline Single-Exponential Theorems (`96X §§5.2–5.3`) -/

/-- **All-Arity Single-Exponential Constant (`P ≤ 390 · 9^d r` for all `d ≥ 2`, `96X §5.3`):**
For EVERY arity `d ≥ 2`, there exists a verified multiplication-rank bound `R` over `E / F`
of degree `allArityE d` such that the product grid fits inside `2^{allArityE d}` AND
`R * masterRatio d (allArityW d) ≤ 390 * 9^d`. -/
theorem all_arity_bound_390 {d : ℕ} (hd : 2 ≤ d) :
    ∃ R : ℕ, ValidMulBound d (allArityE d) R ∧
      (∑ i : Fin d, gridB (allArityW d) d i.1 ≤ 2 ^ allArityE d) ∧
      (R : ℝ) * masterRatio d (allArityW d) ≤ 390 * (9 : ℝ) ^ d := by
  have hmr := (allArity_masterRatio_le_three_N hd).2
  have hgrid := allArity_grid_fits hd
  by_cases hd256 : d < 256
  · obtain ⟨R, hvb, hnat⟩ := small_arity_roots d hd hd256
    refine ⟨R, hvb, hgrid, ?_⟩
    have hnat390 : 3 * R * 2 ^ d ≤ 390 * 9 ^ d := by
      split_ifs at hnat
      · exact hnat
      · exact hnat.trans (Nat.mul_le_mul_right _ (by omega))
    have hreal : (R : ℝ) * (3 * (2 : ℝ) ^ d) ≤ 390 * (9 : ℝ) ^ d := by
      have hcast : ((3 * R * 2 ^ d : ℕ) : ℝ) ≤ ((390 * 9 ^ d : ℕ) : ℝ) := by exact_mod_cast hnat390
      push_cast at hcast; linarith
    exact (mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg R)).trans hreal
  · obtain ⟨R, hvb, hnat⟩ := large_arity_roots_ge256 (by omega : 256 ≤ d)
    refine ⟨R, hvb, hgrid, ?_⟩
    have hreal : (R : ℝ) * (3 * (2 : ℝ) ^ d) ≤ (9 : ℝ) ^ d := by
      have hcast : ((3 * R * 2 ^ d : ℕ) : ℝ) ≤ ((9 ^ d : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    have h9 : (0 : ℝ) ≤ (9 : ℝ) ^ d := by positivity
    exact (mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg R)).trans (by linarith)

/-- **Large-Arity Unit-Prefactor Single-Exponential Constant (`P ≤ 9^d r` for all `d ≥ 128`, `96X §5.3`):**
For EVERY arity `d ≥ 128`, the prefactor drops cleanly to `1`:
`R * masterRatio d (allArityW d) ≤ 9^d`. -/
theorem large_arity_bound_one {d : ℕ} (hd : 128 ≤ d) :
    ∃ R : ℕ, ValidMulBound d (allArityE d) R ∧
      (∑ i : Fin d, gridB (allArityW d) d i.1 ≤ 2 ^ allArityE d) ∧
      (R : ℝ) * masterRatio d (allArityW d) ≤ (9 : ℝ) ^ d := by
  have hmr := (allArity_masterRatio_le_three_N (by omega : 2 ≤ d)).2
  have hgrid := allArity_grid_fits (d := d) (by omega)
  by_cases hd256 : d < 256
  · obtain ⟨R, hvb, hnat⟩ := small_arity_roots d (by omega) hd256
    have hnot : ¬ d < 128 := by omega
    simp only [hnot, ↓reduceIte, one_mul] at hnat
    refine ⟨R, hvb, hgrid, ?_⟩
    have hreal : (R : ℝ) * (3 * (2 : ℝ) ^ d) ≤ (9 : ℝ) ^ d := by
      have hcast : ((3 * R * 2 ^ d : ℕ) : ℝ) ≤ ((9 ^ d : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    exact (mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg R)).trans hreal
  · obtain ⟨R, hvb, hnat⟩ := large_arity_roots_ge256 (by omega : 256 ≤ d)
    refine ⟨R, hvb, hgrid, ?_⟩
    have hreal : (R : ℝ) * (3 * (2 : ℝ) ^ d) ≤ (9 : ℝ) ^ d := by
      have hcast : ((3 * R * 2 ^ d : ℕ) : ℝ) ≤ ((9 ^ d : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    exact (mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg R)).trans hreal

/-- **End-to-End Extension Descent Theorem (`P ≤ 390 · 9^d r` for `d ≥ 2`, `96X §5.3`):**
For any coordinate tensor `T` of multilinear arity `d ≥ 2` over any finite field `F`, and any
degree-`allArityE d` extension `E / F` on which the master-ratio partition bound
`P' ≤ masterRatio d (allArityW d) * r'` holds, the base-field partition rank satisfies
`P_F(T) ≤ 390 · 9^d · r_F(T)`. -/
theorem all_arity_extension_descent_390 {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq F] [DecidableEq E]
    {d out P' : ℕ} (hd : 2 ≤ d) (hm : Module.finrank F E = allArityE d)
    {n : Fin d → ℕ} (T : (∀ i : Fin d, Fin (n i)) → Fin out → F)
    (hP' : HasPartitionRank (coordMMap E (extendTensor F E T)) P')
    (hbound : (P' : ℝ) ≤ masterRatio d (allArityW d) *
      analyticRank E (coordMMap E (extendTensor F E T))) :
    (partitionRank (coordMMap F T) : ℝ) ≤
      390 * (9 : ℝ) ^ d * analyticRank F (coordMMap F T) := by
  obtain ⟨R, hvb, _, hconst⟩ := all_arity_bound_390 hd
  have hmul : HasMulDecomp F E d R := validMulBound_sound hvb hm
  have hmr_nonneg : 0 ≤ masterRatio d (allArityW d) := by
    have hden := (allArity_masterRatio_le_three_N hd).1
    unfold masterRatio; dsimp only
    exact div_nonneg (Finset.sum_nonneg fun i _ => by
      have hW : (1 : ℝ) < (allArityW d : ℝ) := by exact_mod_cast allArityW_ge_two hd
      have hpos : (0 : ℝ) < (allArityW d : ℝ) - 1 := by linarith
      positivity) (le_of_lt hden)
  have hdesc := extension_descent_ratio (by omega) hm (allArityE_pos hd) T hmul hP' hmr_nonneg hbound
  have hr_nonneg : 0 ≤ analyticRank F (coordMMap F T) :=
    analyticRank_nonneg (coordMMap F T) (zeroProb_multilinear_pos (by omega) _)
  exact hdesc.trans (mul_le_mul_of_nonneg_right hconst hr_nonneg)

/-- **End-to-End Extension Descent Theorem (`P ≤ 9^d r` for `d ≥ 128`, `96X §5.3`):**
For any coordinate tensor `T` of multilinear arity `d ≥ 128` over any finite field `F`,
`P_F(T) ≤ 9^d · r_F(T)`. -/
theorem large_arity_extension_descent_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq F] [DecidableEq E]
    {d out P' : ℕ} (hd : 128 ≤ d) (hm : Module.finrank F E = allArityE d)
    {n : Fin d → ℕ} (T : (∀ i : Fin d, Fin (n i)) → Fin out → F)
    (hP' : HasPartitionRank (coordMMap E (extendTensor F E T)) P')
    (hbound : (P' : ℝ) ≤ masterRatio d (allArityW d) *
      analyticRank E (coordMMap E (extendTensor F E T))) :
    (partitionRank (coordMMap F T) : ℝ) ≤
      (9 : ℝ) ^ d * analyticRank F (coordMMap F T) := by
  obtain ⟨R, hvb, _, hconst⟩ := large_arity_bound_one hd
  have hmul : HasMulDecomp F E d R := validMulBound_sound hvb hm
  have hmr_nonneg : 0 ≤ masterRatio d (allArityW d) := by
    have hden := (allArity_masterRatio_le_three_N (by omega : 2 ≤ d)).1
    unfold masterRatio; dsimp only
    exact div_nonneg (Finset.sum_nonneg fun i _ => by
      have hW : (1 : ℝ) < (allArityW d : ℝ) := by exact_mod_cast allArityW_ge_two (by omega)
      have hpos : (0 : ℝ) < (allArityW d : ℝ) - 1 := by linarith
      positivity) (le_of_lt hden)
  have hdesc := extension_descent_ratio (by omega) hm (allArityE_pos (by omega)) T hmul hP' hmr_nonneg hbound
  have hr_nonneg : 0 ≤ analyticRank F (coordMMap F T) :=
    analyticRank_nonneg (coordMMap F T) (zeroProb_multilinear_pos (by omega) _)
  exact hdesc.trans (mul_le_mul_of_nonneg_right hconst hr_nonneg)

/-- **End-to-End Five-Leg Extension Descent Theorem (`P ≤ 87676 r` at `d = 4`, `96X §5.2`):**
For any 5-leg (`d = 4` inputs + 1 output) coordinate tensor `T` over any finite field `F` and
degree-31 extension `E / F`, `P_F(T) ≤ 87676 · r_F(T)`. -/
theorem five_leg_extension_descent_87676 {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq F] [DecidableEq E]
    {out P' : ℕ} (hm : Module.finrank F E = 31)
    {n : Fin 4 → ℕ} (T : (∀ i : Fin 4, Fin (n i)) → Fin out → F)
    (hP' : HasPartitionRank (coordMMap E (extendTensor F E T)) P')
    (hbound : (P' : ℝ) ≤ masterRatio 4 1023 *
      analyticRank E (coordMMap E (extendTensor F E T))) :
    (partitionRank (coordMMap F T) : ℝ) ≤
      87676 * analyticRank F (coordMMap F T) := by
  have hmul : HasMulDecomp F E 4 2720 := validMulBound_sound validMulBound_4_31 hm
  have hmr_nonneg : 0 ≤ masterRatio 4 1023 := by
    have h4 := masterRatio_four_eq 1023
    dsimp only at h4
    have h1022 : ((1023 : ℕ) : ℝ) - 1 = 1022 := by norm_num
    have h1023 : ((1023 : ℕ) : ℝ) = 1023 := by norm_num
    rw [h1022, h1023] at h4
    rw [h4]
    exact div_nonneg (by positivity) (le_of_lt five_leg_master_lt_87676.1)
  have hdesc := extension_descent_ratio (by omega) hm (by omega) T hmul hP' hmr_nonneg hbound
  have hr_nonneg : 0 ≤ analyticRank F (coordMMap F T) :=
    analyticRank_nonneg (coordMMap F T) (zeroProb_multilinear_pos (by omega) _)
  exact hdesc.trans (mul_le_mul_of_nonneg_right (le_of_lt five_leg_master_lt_87676.2) hr_nonneg)

end Part3_ExtensionDescentAndHermiteJets

/-! ============================================================================================
## Part IV (`96X §6`): Composite Ring `ZMod 6` Spectral Factorization & Persistent Factor-2 Cut Gap
============================================================================================ -/

section Part4_CompositeRingZMod6AndGap

/-! ### 4A. CRT Orthogonal Idempotents & Ring Splitting (`ZMod 6 ≃+* ZMod 2 × ZMod 3`) -/

/-- Orthogonal idempotent `3 ∈ ZMod 6` projecting onto the `ZMod 2` factor (`3 ≡ 1 [2]`, `3 ≡ 0 [3]`). -/
def e2 : ZMod 6 := 3

/-- Orthogonal idempotent `4 ∈ ZMod 6` projecting onto the `ZMod 3` factor (`4 ≡ 0 [2]`, `4 ≡ 1 [3]`). -/
def e3 : ZMod 6 := 4

theorem e2_mul_e2 : e2 * e2 = e2 := by decide
theorem e3_mul_e3 : e3 * e3 = e3 := by decide
theorem e2_mul_e3 : e2 * e3 = 0 := by decide
theorem e3_mul_e2 : e3 * e2 = 0 := by decide
theorem e2_add_e3 : e2 + e3 = 1 := by decide

theorem e2_pow {k : ℕ} (hk : 1 ≤ k) : e2 ^ k = e2 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n _ ih => rw [pow_succ, ih, e2_mul_e2]

theorem e3_pow {k : ℕ} (hk : 1 ≤ k) : e3 ^ k = e3 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n _ ih => rw [pow_succ, ih, e3_mul_e3]

/-- Canonical ring homomorphism `ZMod 6 →+* ZMod 2`. -/
def red2 : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)

/-- Canonical ring homomorphism `ZMod 6 →+* ZMod 3`. -/
def red3 : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)

/-- CRT embedding of `ZMod 2` into the `e2`-component of `ZMod 6`. -/
def lift2 (a : ZMod 2) : ZMod 6 := e2 * (a.val : ZMod 6)

/-- CRT embedding of `ZMod 3` into the `e3`-component of `ZMod 6`. -/
def lift3 (b : ZMod 3) : ZMod 6 := e3 * (b.val : ZMod 6)

theorem lift2_zero : lift2 0 = 0 := by decide
theorem lift2_one : lift2 1 = e2 := by decide
theorem lift2_add (a b : ZMod 2) : lift2 (a + b) = lift2 a + lift2 b := by revert a b; decide
theorem lift2_mul (a b : ZMod 2) : lift2 (a * b) = lift2 a * lift2 b := by revert a b; decide

theorem lift3_zero : lift3 0 = 0 := by decide
theorem lift3_one : lift3 1 = e3 := by decide
theorem lift3_add (a b : ZMod 3) : lift3 (a + b) = lift3 a + lift3 b := by revert a b; decide
theorem lift3_mul (a b : ZMod 3) : lift3 (a * b) = lift3 a * lift3 b := by revert a b; decide

theorem lift2_mul_lift3 (a : ZMod 2) (b : ZMod 3) : lift2 a * lift3 b = 0 := by revert a b; decide
theorem lift3_mul_lift2 (b : ZMod 3) (a : ZMod 2) : lift3 b * lift2 a = 0 := by revert b a; decide

theorem red2_lift2 (a : ZMod 2) : red2 (lift2 a) = a := by revert a; decide
theorem red3_lift2 (a : ZMod 2) : red3 (lift2 a) = 0 := by revert a; decide
theorem red2_lift3 (b : ZMod 3) : red2 (lift3 b) = 0 := by revert b; decide
theorem red3_lift3 (b : ZMod 3) : red3 (lift3 b) = b := by revert b; decide

theorem zmod6_crt_decomp (x : ZMod 6) : x = lift2 (red2 x) + lift3 (red3 x) := by
  revert x; decide

theorem zmod6_eq_iff (x y : ZMod 6) : x = y ↔ red2 x = red2 y ∧ red3 x = red3 y := by
  revert x y; decide

theorem e2_mul_eq (x : ZMod 6) : e2 * x = lift2 (red2 x) := by revert x; decide
theorem e3_mul_eq (x : ZMod 6) : e3 * x = lift3 (red3 x) := by revert x; decide

/-- Explicit CRT ring isomorphism `ZMod 6 ≃+* ZMod 2 × ZMod 3`. -/
def zmod6RingEquiv : ZMod 6 ≃+* ZMod 2 × ZMod 3 where
  toFun x := (red2 x, red3 x)
  invFun p := lift2 p.1 + lift3 p.2
  left_inv x := (zmod6_crt_decomp x).symm
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext <;> simp [red2_lift2, red2_lift3, red3_lift2, red3_lift3]
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem lift2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    lift2 (∑ i ∈ s, f i) = ∑ i ∈ s, lift2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift2_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift2_add, ih]

theorem lift3_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 3) :
    lift3 (∑ i ∈ s, f i) = ∑ i ∈ s, lift3 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift3_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift3_add, ih]

theorem lift2_prod {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ZMod 2) :
    (∏ i ∈ s, lift2 (f i)) = lift2 (∏ i ∈ s, f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.prod_cons, Finset.prod_cons, ih, lift2_mul]

theorem lift3_prod {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ZMod 3) :
    (∏ i ∈ s, lift3 (f i)) = lift3 (∏ i ∈ s, f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.prod_cons, Finset.prod_cons, ih, lift3_mul]

theorem lift2_add_lift3_prod {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ZMod 2) (g : ι → ZMod 3) :
    (∏ i ∈ s, (lift2 (f i) + lift3 (g i))) = lift2 (∏ i ∈ s, f i) + lift3 (∏ i ∈ s, g i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons, ih]
    rw [add_mul, mul_add, mul_add, lift2_mul_lift3, lift3_mul_lift2,
      ← lift2_mul, ← lift3_mul]
    ring

/-! ### 4B. Coordinate Tensors, Tensor Rank `R_6 = max(R_2, R_3)`, Grouped Powers, & Fekete Limit -/

/-- A `k`-leg coordinate tensor over a commutative ring `R` with leg dimensions `n : Fin k → ℕ`. -/
abbrev CoordTensor (R : Type*) (k : ℕ) (n : Fin k → ℕ) := (∀ i : Fin k, Fin (n i)) → R

/-- Coefficientwise reduction / base-change of a coordinate tensor along a ring homomorphism `φ`. -/
def redTensor {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} {n : Fin k → ℕ} (T : CoordTensor R k n) : CoordTensor S k n :=
  fun α => φ (T α)

/-- A `k`-leg tensor `T` has simple-tensor rank `≤ r` if it is a sum of `r` rank-1 tensors. -/
def HasTensorRank {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : CoordTensor R k n) (r : ℕ) : Prop :=
  ∃ (v : Fin r → ∀ i : Fin k, Fin (n i) → R),
    ∀ α, T α = ∑ t : Fin r, ∏ i : Fin k, v t i (α i)

theorem hasTensorRank_trivial {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {n : Fin k → ℕ} (T : CoordTensor R k n) : ∃ r, HasTensorRank T r := by
  classical
  let r := Fintype.card (∀ i : Fin k, Fin (n i))
  let e : Fin r ≃ (∀ i : Fin k, Fin (n i)) := (Fintype.equivFin _).symm
  refine ⟨r, fun t i a =>
      if i.1 = 0 then (if a = e t i then T (e t) else 0)
      else (if a = e t i then 1 else 0), fun α => ?_⟩
  have hterm : ∀ t : Fin r,
      (∏ i : Fin k,
        if i.1 = 0 then (if α i = e t i then T (e t) else 0)
        else (if α i = e t i then 1 else 0)) =
      if e t = α then T α else 0 := by
    intro t
    by_cases h : e t = α
    · subst h
      simp only [↓reduceIte]
      let i0 : Fin k := ⟨0, hk⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have h0 : (if i0.1 = 0 then T (e t) else 1) = T (e t) := by
        simp [i0]
      have hrest : ∏ i ∈ Finset.univ.erase i0,
          (if i.1 = 0 then T (e t) else (1 : R)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i.1 ≠ 0 := fun h0' => (Finset.mem_erase.mp hi).1 (Fin.ext h0')
        simp [hne]
      rw [h0, hrest, mul_one]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin k, α i ≠ e t i := by
        by_contra hall; push Not at hall
        exact h (funext fun i => (hall i).symm)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single (e.symm α)]
  · simp
  · intro t _ hne
    have : e t ≠ α := fun heq => hne (e.injective (by simpa using heq))
    simp [this]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Simple-tensor rank `R(T)` of a coordinate tensor over a commutative ring `R`. -/
noncomputable def tensorRank {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : CoordTensor R k n) : ℕ :=
  sInf {r : ℕ | HasTensorRank T r}

theorem tensorRank_le_of_hasTensorRank {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    {T : CoordTensor R k n} {r : ℕ} (h : HasTensorRank T r) : tensorRank T ≤ r :=
  Nat.sInf_le h

theorem hasTensorRank_tensorRank {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {n : Fin k → ℕ} (T : CoordTensor R k n) : HasTensorRank T (tensorRank T) :=
  Nat.sInf_mem (show {r : ℕ | HasTensorRank T r}.Nonempty from hasTensorRank_trivial hk T)

theorem hasTensorRank_mono {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    {T : CoordTensor R k n} {r₁ r₂ : ℕ} (h : HasTensorRank T r₁) (hle : r₁ ≤ r₂) :
    HasTensorRank T r₂ := by
  rcases h with ⟨v, hv⟩
  refine ⟨fun t i a => if ht : t.1 < r₁ then v ⟨t.1, ht⟩ i a else 0, fun α => ?_⟩
  rw [hv α]
  have hpad : ∀ t : Fin r₂,
      (∏ i : Fin k, (if ht : t.1 < r₁ then v ⟨t.1, ht⟩ i (α i) else (0 : R))) =
      if ht : t.1 < r₁ then ∏ i : Fin k, v ⟨t.1, ht⟩ i (α i) else 0 := fun t => by
    split_ifs with ht
    · rfl
    · exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) rfl
  simp_rw [hpad]
  have hlhs : (∑ t : Fin r₁, ∏ i : Fin k, v t i (α i)) =
      ∑ t : Fin r₁, if ht : t.1 < r₁ then ∏ i : Fin k, v ⟨t.1, ht⟩ i (α i) else 0 :=
    Finset.sum_congr rfl fun t _ => by simp [t.2]
  rw [hlhs,
    Fin.sum_univ_eq_sum_range (fun t => if ht : t < r₁ then ∏ i : Fin k, v ⟨t, ht⟩ i (α i) else 0) r₂,
    Fin.sum_univ_eq_sum_range (fun t => if ht : t < r₁ then ∏ i : Fin k, v ⟨t, ht⟩ i (α i) else 0) r₁]
  refine Finset.sum_subset (Finset.range_mono hle) fun t _ hnot => ?_
  rw [Finset.mem_range] at hnot
  have hlt : ¬ t < r₁ := hnot
  rw [dite_eq_right hlt]

theorem hasTensorRank_red {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} {n : Fin k → ℕ} {T : CoordTensor R k n} {r : ℕ}
    (h : HasTensorRank T r) : HasTensorRank (redTensor φ T) r := by
  rcases h with ⟨v, hv⟩
  refine ⟨fun t i a => φ (v t i a), fun α => ?_⟩
  simp only [redTensor, hv α, map_sum, map_prod]

/-- **CRT Tensor-Rank Splitting (`96X §6`):** A `k`-leg tensor (`k ≥ 1`) over `ZMod 6` has
tensor rank `≤ r` iff its `ZMod 2` and `ZMod 3` reductions both have tensor rank `≤ r`. -/
theorem hasTensorRank_zmod6_iff {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (T : CoordTensor (ZMod 6) k n) (r : ℕ) :
    HasTensorRank T r ↔ HasTensorRank (redTensor red2 T) r ∧ HasTensorRank (redTensor red3 T) r := by
  constructor
  · intro h
    exact ⟨hasTensorRank_red red2 h, hasTensorRank_red red3 h⟩
  · rintro ⟨⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩⟩
    refine ⟨fun t i a => lift2 (v₂ t i a) + lift3 (v₃ t i a), fun α => ?_⟩
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hprod : ∀ t : Fin r,
        (∏ i : Fin k, (lift2 (v₂ t i (α i)) + lift3 (v₃ t i (α i)))) =
        lift2 (∏ i : Fin k, v₂ t i (α i)) + lift3 (∏ i : Fin k, v₃ t i (α i)) := fun t =>
      lift2_add_lift3_prod hne (fun i => v₂ t i (α i)) (fun i => v₃ t i (α i))
    simp_rw [hprod]
    rw [Finset.sum_add_distrib, ← lift2_sum, ← lift3_sum]
    have h2 : red2 (T α) = ∑ t : Fin r, ∏ i : Fin k, v₂ t i (α i) := hv₂ α
    have h3 : red3 (T α) = ∑ t : Fin r, ∏ i : Fin k, v₃ t i (α i) := hv₃ α
    rw [← h2, ← h3, ← zmod6_crt_decomp]

/-- **Exact `ZMod 6` Tensor-Rank Identity (`96X §6`):** `R_6(T) = max(R_2(T), R_3(T))`. -/
theorem tensorRank_zmod6_eq_max {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (T : CoordTensor (ZMod 6) k n) :
    tensorRank T = max (tensorRank (redTensor red2 T)) (tensorRank (redTensor red3 T)) := by
  apply le_antisymm
  · refine tensorRank_le_of_hasTensorRank ((hasTensorRank_zmod6_iff hk T _).mpr ⟨?_, ?_⟩)
    · exact hasTensorRank_mono hk (hasTensorRank_tensorRank hk (redTensor red2 T)) (le_max_left _ _)
    · exact hasTensorRank_mono hk (hasTensorRank_tensorRank hk (redTensor red3 T)) (le_max_right _ _)
  · have h6 := (hasTensorRank_zmod6_iff hk T (tensorRank T)).mp (hasTensorRank_tensorRank hk T)
    exact max_le (tensorRank_le_of_hasTensorRank h6.1) (tensorRank_le_of_hasTensorRank h6.2)

/-- Kronecker product `T ⊗ S` of two `k`-leg tensors. -/
def tensorProd {R : Type*} [CommRing R] {k : ℕ} {n m : Fin k → ℕ}
    (T : CoordTensor R k n) (S : CoordTensor R k m) :
    CoordTensor R k (fun i => n i * m i) :=
  fun γ =>
    T (fun i => (finProdFinEquiv.symm (γ i)).1) *
    S (fun i => (finProdFinEquiv.symm (γ i)).2)

/-- Direct sum `T ⊕ S` of two `k`-leg tensors. -/
def tensorDirectSum {R : Type*} [CommRing R] {k : ℕ} {n m : Fin k → ℕ}
    (T : CoordTensor R k n) (S : CoordTensor R k m) :
    CoordTensor R k (fun i => n i + m i) :=
  fun γ =>
    if h1 : ∀ i : Fin k, (γ i).1 < n i then
      T (fun i => ⟨(γ i).1, h1 i⟩)
    else if h2 : ∀ i : Fin k, n i ≤ (γ i).1 then
      S (fun i => ⟨(γ i).1 - n i, by
        have hlt : (γ i).1 < n i + m i := (γ i).2
        have hge : n i ≤ (γ i).1 := h2 i
        omega⟩)
    else 0

theorem redTensor_tensorProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} {n m : Fin k → ℕ} (T : CoordTensor R k n) (U : CoordTensor R k m) :
    redTensor φ (tensorProd T U) = tensorProd (redTensor φ T) (redTensor φ U) := by
  funext γ; simp [redTensor, tensorProd]

theorem redTensor_tensorDirectSum {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} {n m : Fin k → ℕ} (T : CoordTensor R k n) (U : CoordTensor R k m) :
    redTensor φ (tensorDirectSum T U) = tensorDirectSum (redTensor φ T) (redTensor φ U) := by
  funext γ
  simp only [redTensor, tensorDirectSum]
  split_ifs <;> simp

/-- Explicit bijection `(Fin u → Fin a) ≃ Fin (a ^ u)` used to group tensor powers. -/
def finTupleEquiv (a : ℕ) : ∀ u : ℕ, (Fin u → Fin a) ≃ Fin (a ^ u)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => funext fun i => Fin.elim0 i
      right_inv := fun x => by
        apply Fin.ext
        dsimp only
        have hx : x.1 < 1 := by simpa [pow_zero] using x.2
        omega }
  | u + 1 =>
    let e1 : (Fin (u + 1) → Fin a) ≃ (Fin u → Fin a) × Fin a :=
      { toFun := fun f => (Fin.init f, f (Fin.last u))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun f => Fin.snoc_init_self f
        right_inv := fun ⟨g, x⟩ => Prod.ext (by simp) (by simp) }
    e1.trans (((Equiv.prodCongr (finTupleEquiv a u) (Equiv.refl (Fin a))).trans finProdFinEquiv).trans
      (finCongr (pow_succ a u).symm))

/-- Grouped `u`-th tensor power `T^{⊗ u}` of a `k`-leg tensor `T`, with leg dimensions `n_i ^ u`. -/
def tensorPow {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : CoordTensor R k n) (u : ℕ) : CoordTensor R k (fun i => n i ^ u) :=
  fun α => ∏ j : Fin u, T (fun i => (finTupleEquiv (n i) u).symm (α i) j)

theorem redTensor_tensorPow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} {n : Fin k → ℕ} (T : CoordTensor R k n) (u : ℕ) :
    redTensor φ (tensorPow T u) = tensorPow (redTensor φ T) u := by
  funext α; simp [redTensor, tensorPow]

theorem tensorRank_pow_zmod6_eq_max {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (T : CoordTensor (ZMod 6) k n) (u : ℕ) :
    tensorRank (tensorPow T u) =
      max (tensorRank (tensorPow (redTensor red2 T) u))
          (tensorRank (tensorPow (redTensor red3 T) u)) := by
  rw [tensorRank_zmod6_eq_max hk (tensorPow T u), redTensor_tensorPow, redTensor_tensorPow]

theorem hasTensorRank_tensorProd {R : Type*} [CommRing R] {k : ℕ} {n m : Fin k → ℕ}
    {T : CoordTensor R k n} {S : CoordTensor R k m} {r₁ r₂ : ℕ}
    (h₁ : HasTensorRank T r₁) (h₂ : HasTensorRank S r₂) :
    HasTensorRank (tensorProd T S) (r₁ * r₂) := by
  rcases h₁ with ⟨v₁, hv₁⟩
  rcases h₂ with ⟨v₂, hv₂⟩
  refine ⟨fun t i γ =>
      let p := finProdFinEquiv.symm t
      let q := finProdFinEquiv.symm γ
      v₁ p.1 i q.1 * v₂ p.2 i q.2, fun γ => ?_⟩
  simp only [tensorProd, hv₁, hv₂]
  rw [Finset.sum_mul_sum]
  symm
  rw [← Equiv.sum_comp (finProdFinEquiv (m := r₁) (n := r₂)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib]

theorem hasTensorRank_of_coordEquiv {R : Type*} [CommRing R] {k : ℕ} {n m : Fin k → ℕ}
    (e : ∀ i : Fin k, Fin (n i) ≃ Fin (m i))
    {T : CoordTensor R k n} {S : CoordTensor R k m}
    (hTS : ∀ α, T α = S (fun i => e i (α i))) {r : ℕ}
    (hS : HasTensorRank S r) : HasTensorRank T r := by
  rcases hS with ⟨v, hv⟩
  refine ⟨fun t i a => v t i (e i a), fun α => ?_⟩
  rw [hTS α, hv]

theorem tensorRank_tensorPow_submult {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {n : Fin k → ℕ} (T : CoordTensor R k n) (a b : ℕ) :
    tensorRank (tensorPow T (a + b)) ≤
      tensorRank (tensorPow T a) * tensorRank (tensorPow T b) := by
  have hprod : HasTensorRank (tensorProd (tensorPow T a) (tensorPow T b))
      (tensorRank (tensorPow T a) * tensorRank (tensorPow T b)) :=
    hasTensorRank_tensorProd (hasTensorRank_tensorRank hk _) (hasTensorRank_tensorRank hk _)
  let mid : ∀ i : Fin k, (Fin (a + b) → Fin (n i)) ≃ (Fin a → Fin (n i)) × (Fin b → Fin (n i)) := fun i =>
    { toFun := fun f =>
        (fun j : Fin a => f (Fin.castAdd b j),
         fun j : Fin b => f (Fin.natAdd a j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun f => by
        funext j
        by_cases hj : j.1 < a
        · have hcast : j = Fin.castAdd b ⟨j.1, hj⟩ := Fin.ext rfl
          dsimp only; rw [hcast, Fin.append_left]
        · have hnat : j = Fin.natAdd a ⟨j.1 - a, by have := j.2; omega⟩ := by
            apply Fin.ext; simp; omega
          dsimp only; rw [hnat, Fin.append_right]
      right_inv := fun ⟨f₁, f₂⟩ => by
        ext j <;> simp [Fin.append_left, Fin.append_right] }
  let splitEquiv : ∀ i : Fin k, Fin (n i ^ (a + b)) ≃ Fin (n i ^ a * n i ^ b) := fun i =>
    (finTupleEquiv (n i) (a + b)).symm.trans
      ((mid i).trans ((Equiv.prodCongr (finTupleEquiv (n i) a) (finTupleEquiv (n i) b)).trans finProdFinEquiv))
  refine tensorRank_le_of_hasTensorRank (hasTensorRank_of_coordEquiv splitEquiv (fun α => ?_) hprod)
  simp only [tensorPow, tensorProd]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; funext i
    simp [splitEquiv, mid]
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; funext i
    simp [splitEquiv, mid]

/-- Helper: for any `C > 0`, `C ^ (1 / (n : ℝ)) → 1` as `n → ∞`. -/
theorem tendsto_rpow_one_div_nat {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun n : ℕ => C ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (Real.log C)
  have h2 : Filter.Tendsto (fun n : ℕ => Real.exp (Real.log C / (n : ℝ))) Filter.atTop (nhds 1) := by
    have hc := (Real.continuous_exp.tendsto 0).comp h1
    simpa [Function.comp_def, Real.exp_zero] using hc
  refine h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩)
  dsimp only
  rw [Real.rpow_def_of_pos hC, mul_one_div]

/-- **Fekete's Submultiplicative Root Limit (`96X §6`):**
For any positive submultiplicative sequence `f : ℕ → ℝ` (`f (a + b) ≤ f a * f b`), the `n`-th
roots `f(n)^{1/n}` converge to `inf_{m ≥ 1} f(m)^{1/m}`. -/
theorem fekete_submult_root_limit {f : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < f n)
    (hsub : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → f (a + b) ≤ f a * f b) :
    let L : ℝ := sInf {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = (f m) ^ ((1 : ℝ) / (m : ℝ))}
    Filter.Tendsto (fun n : ℕ => (f n) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds L) := by
  intro L
  set S : Set ℝ := {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = (f m) ^ ((1 : ℝ) / (m : ℝ))}
  have hS_ne : S.Nonempty := ⟨(f 1) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)), 1, le_refl 1, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨m, hm, rfl⟩; exact Real.rpow_nonneg (le_of_lt (hpos m hm)) _⟩
  have hL_le : ∀ n : ℕ, 1 ≤ n → L ≤ (f n) ^ ((1 : ℝ) / (n : ℝ)) := fun n hn =>
    csInf_le hS_bdd ⟨n, hn, rfl⟩
  have hL_nonneg : 0 ≤ L := le_csInf hS_ne (by rintro _ ⟨m, hm, rfl⟩; exact Real.rpow_nonneg (le_of_lt (hpos m hm)) _)
  have hpow_le : ∀ m q : ℕ, 1 ≤ m → 1 ≤ q → f (q * m) ≤ (f m) ^ q := by
    intro m q hm hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      rw [Nat.succ_mul, pow_succ]
      have hqm : 1 ≤ q * m := Nat.mul_pos hq hm
      exact (hsub (q * m) m hqm hm).trans (mul_le_mul_of_nonneg_right ih (le_of_lt (hpos m hm)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : L < L + ε / 2 := by linarith
  obtain ⟨y, ⟨m, hm1, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
  set a : ℝ := (f m) ^ ((1 : ℝ) / (m : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (hpos m hm1) _
  have hfm_eq : f m = a ^ m := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hpos m hm1))]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hm_ne, Real.rpow_one]
  set Mrem : ℝ := 1 + ∑ r ∈ Finset.range m, if r = 0 then 0 else f r
  have hMrem_ge1 : 1 ≤ Mrem := by
    have hnn : 0 ≤ ∑ r ∈ Finset.range m, if r = 0 then (0 : ℝ) else f r :=
      Finset.sum_nonneg fun r _ => by
        by_cases hr : r = 0
        · simp [hr]
        · simp only [hr, ↓reduceIte]; exact le_of_lt (hpos r (by omega))
    linarith
  have hMrem_ge : ∀ r : ℕ, 1 ≤ r → r < m → f r ≤ Mrem := fun r hr1 hrm => by
    have hmem : r ∈ Finset.range m := Finset.mem_range.mpr hrm
    have hle := Finset.single_le_sum (f := fun r => if r = 0 then (0 : ℝ) else f r)
      (fun j _ => by
        by_cases hj : j = 0
        · simp [hj]
        · simp only [hj, ↓reduceIte]; exact le_of_lt (hpos j (by omega))) hmem
    have hne : r ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hle
    linarith
  set C : ℝ := max 1 ((f m)⁻¹ * Mrem) * max 1 Mrem
  have hC_ge1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hC_pos : 0 < C := by linarith
  -- Since `C^(1/n) → 1`, choose `N₀` so that `a * C^(1/n) < L + ε`
  have htend : Filter.Tendsto (fun n : ℕ => a * C ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds a) := by
    simpa using (tendsto_rpow_one_div_nat hC_pos).const_mul a
  rw [Metric.tendsto_atTop] at htend
  have hδ : 0 < (L + ε) - a := by linarith
  obtain ⟨N₀, hN₀⟩ := htend ((L + ε) - a) hδ
  refine ⟨max m (max 1 N₀), fun n hn => ?_⟩
  have hnm : m ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN0 : N₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlow : L ≤ (f n) ^ ((1 : ℝ) / (n : ℝ)) := hL_le n hn1
  -- Show `f n ≤ a ^ n * C`
  have hfn_le : f n ≤ a ^ n * C := by
    set q := n / m
    set r := n % m
    have hdiv : n = q * m + r := by
      have hdm := Nat.div_add_mod n m
      change m * q + r = n at hdm
      linarith
    have hq1 : 1 ≤ q := Nat.div_pos hnm hm1
    have hrm : r < m := Nat.mod_lt n hm1
    by_cases hr0 : r = 0
    · have hnqm : n = q * m := by omega
      have h1 : f n ≤ (f m) ^ q := by rw [hnqm]; exact hpow_le m q hm1 hq1
      have h2 : (f m) ^ q = a ^ n := by rw [hfm_eq, ← pow_mul, mul_comm m q, ← hnqm]
      rw [h2] at h1
      calc f n ≤ a ^ n := h1
        _ = a ^ n * 1 := (mul_one _).symm
        _ ≤ a ^ n * C := mul_le_mul_of_nonneg_left hC_ge1 (pow_nonneg (le_of_lt ha_pos) n)
    · have hr1 : 1 ≤ r := by omega
      have hqm1 : 1 ≤ q * m := Nat.mul_pos hq1 hm1
      have h1 : f n ≤ (f m) ^ q * f r := by
        rw [hdiv]
        exact (hsub (q * m) r hqm1 hr1).trans
          (mul_le_mul_of_nonneg_right (hpow_le m q hm1 hq1) (le_of_lt (hpos r hr1)))
      have h2 : (f m) ^ q * f r ≤ (f m) ^ q * Mrem :=
        mul_le_mul_of_nonneg_left (hMrem_ge r hr1 hrm) (pow_nonneg (le_of_lt (hpos m hm1)) q)
      have ha_qm : (f m) ^ q = a ^ (q * m) := by rw [hfm_eq, ← pow_mul, mul_comm m q]
      have ha_split : a ^ n = a ^ (q * m) * a ^ r := by rw [← pow_add, ← hdiv]
      have har_inv : (a ^ r)⁻¹ ≤ max 1 (f m)⁻¹ := by
        by_cases ha1 : 1 ≤ a
        · have : 1 ≤ a ^ r := one_le_pow₀ ha1
          exact (inv_le_one_of_one_le₀ this).trans (le_max_left _ _)
        · push Not at ha1
          have : a ^ m ≤ a ^ r := pow_le_pow_of_le_one (le_of_lt ha_pos) (le_of_lt ha1) (le_of_lt hrm)
          rw [← hfm_eq] at this
          exact (inv_anti₀ (hpos m hm1) this).trans (le_max_right _ _)
      have hM_bound : (a ^ r)⁻¹ * Mrem ≤ C := by
        have hstep : (a ^ r)⁻¹ * Mrem ≤ max 1 (f m)⁻¹ * Mrem :=
          mul_le_mul_of_nonneg_right har_inv (by linarith)
        have hstep2 : max 1 (f m)⁻¹ * Mrem ≤ max 1 ((f m)⁻¹ * Mrem) * max 1 Mrem := by
          rcases le_total 1 (f m)⁻¹ with h | h
          · rw [max_eq_right h]
            calc (f m)⁻¹ * Mrem = ((f m)⁻¹ * Mrem) * 1 := (mul_one _).symm
              _ ≤ max 1 ((f m)⁻¹ * Mrem) * max 1 Mrem :=
                mul_le_mul (le_max_right _ _) (le_max_left _ _) (by norm_num) (by positivity)
          · rw [max_eq_left h, one_mul]
            exact le_trans (le_max_right 1 Mrem) (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        exact hstep.trans hstep2
      have ha_r_pos : 0 < a ^ r := pow_pos ha_pos r
      have h3 : a ^ (q * m) * Mrem ≤ a ^ n * C := by
        rw [ha_split, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt ha_pos) (q * m))
        calc Mrem = a ^ r * ((a ^ r)⁻¹ * Mrem) := by field_simp [ha_r_pos.ne']
          _ ≤ a ^ r * C := mul_le_mul_of_nonneg_left hM_bound (le_of_lt ha_r_pos)
      rw [ha_qm] at h1 h2
      exact (h1.trans h2).trans h3
  have hroot_le : (f n) ^ ((1 : ℝ) / (n : ℝ)) ≤ a * C ^ ((1 : ℝ) / (n : ℝ)) := by
    have hstep := Real.rpow_le_rpow (le_of_lt (hpos n hn1)) hfn_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ))
    rw [Real.mul_rpow (pow_nonneg (le_of_lt ha_pos) n) (le_of_lt hC_pos),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha_pos),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hstep
    exact hstep
  have hclose := hN₀ n hnN0
  rw [Real.dist_eq] at hclose ⊢
  have hupper : a * C ^ ((1 : ℝ) / (n : ℝ)) < L + ε := by
    have := (abs_lt.mp hclose).2; linarith
  rw [abs_lt]
  constructor <;> linarith

/-- Asymptotic simple-tensor rank `R̃(T) = inf_{u ≥ 1} R(T^{⊗ u})^{1/u}`. -/
noncomputable def asymptoticTensorRank {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : CoordTensor R k n) : ℝ :=
  sInf {x : ℝ | ∃ u : ℕ, 1 ≤ u ∧ x = (tensorRank (tensorPow T u) : ℝ) ^ ((1 : ℝ) / (u : ℝ))}

theorem tensorRank_pos_of_ne_zero {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {n : Fin k → ℕ} {T : CoordTensor R k n} (hT : T ≠ 0) : 1 ≤ tensorRank T := by
  by_contra h0
  have hrank0 : tensorRank T = 0 := by omega
  have h := hasTensorRank_tensorRank hk T
  rw [hrank0] at h
  rcases h with ⟨_, hv⟩
  apply hT
  funext α
  simpa using hv α

/-- For any nonzero tensor over an integral domain (e.g. `ZMod 2` or `ZMod 3`), all tensor powers
are nonzero and `R(T^{⊗ u})^{1/u} → R̃(T)`. -/
theorem asymptoticTensorRank_tendsto_domain {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ} {T : CoordTensor R k n} (hT : T ≠ 0) :
    Filter.Tendsto (fun u : ℕ => (tensorRank (tensorPow T u) : ℝ) ^ ((1 : ℝ) / (u : ℝ)))
      Filter.atTop (nhds (asymptoticTensorRank T)) := by
  have hpow_ne : ∀ u : ℕ, tensorPow T u ≠ 0 := fun u => by
    have hex : ∃ α, T α ≠ 0 := by
      by_contra hall; push Not at hall; exact hT (funext hall)
    rcases hex with ⟨α, hα⟩
    intro h0
    have heval := congrFun h0 (fun i => finTupleEquiv (n i) u (fun _ => α i))
    simp only [tensorPow, Pi.zero_apply, Equiv.symm_apply_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at heval
    exact pow_ne_zero u hα heval
  exact fekete_submult_root_limit
    (fun u _ => by exact_mod_cast tensorRank_pos_of_ne_zero hk (hpow_ne u))
    (fun a b _ _ => by exact_mod_cast tensorRank_tensorPow_submult hk T a b)

/-- **Asymptotic Tensor-Rank Max Identity over `ZMod 6` (`96X §6`):**
Whenever `T₂ ≠ 0` and `T₃ ≠ 0`, `R(T^{⊗ u})^{1/u} → max(R̃(T₂), R̃(T₃))`. -/
theorem asymptoticTensorRank_zmod6_tendsto_max {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    {T : CoordTensor (ZMod 6) k n}
    (h2 : redTensor red2 T ≠ 0) (h3 : redTensor red3 T ≠ 0) :
    Filter.Tendsto (fun u : ℕ => (tensorRank (tensorPow T u) : ℝ) ^ ((1 : ℝ) / (u : ℝ)))
      Filter.atTop (nhds (max (asymptoticTensorRank (redTensor red2 T))
                               (asymptoticTensorRank (redTensor red3 T)))) := by
  have ht2 := asymptoticTensorRank_tendsto_domain hk h2
  have ht3 := asymptoticTensorRank_tendsto_domain hk h3
  have hmax := ht2.max ht3
  refine hmax.congr' (Filter.eventually_atTop.mpr ⟨1, fun u _ => ?_⟩)
  dsimp only
  rw [tensorRank_pow_zmod6_eq_max hk T u]
  simp only [Nat.cast_max]
  rcases le_total (tensorRank (tensorPow (redTensor red2 T) u) : ℝ)
      (tensorRank (tensorPow (redTensor red3 T) u) : ℝ) with hle | hle
  · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity))]
  · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity))]

/-! ### 4C. Spectral Factorization Theorem over `ZMod 6` (`96X §6`) -/

/-- Strassen restriction `T ≥ S` between `k`-leg coordinate tensors over a commutative ring `R`. -/
def RestrictsTo {R : Type*} [CommRing R] {k : ℕ} {n m : Fin k → ℕ}
    (T : CoordTensor R k n) (S : CoordTensor R k m) : Prop :=
  ∃ (A : ∀ i : Fin k, Fin (m i) → Fin (n i) → R),
    ∀ β, S β = ∑ α : (∀ i : Fin k, Fin (n i)), T α * ∏ i : Fin k, A i (β i) (α i)

theorem restrictsTo_refl {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : CoordTensor R k n) : RestrictsTo T T := by
  classical
  refine ⟨fun i b a => if b = a then 1 else 0, fun β => ?_⟩
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hne
    have hex : ∃ i, β i ≠ α i := by
      by_contra h; push Not at h; exact hne (funext fun i => (h i).symm)
    rcases hex with ⟨i, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem redTensor_restrictsTo {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} {n m : Fin k → ℕ} {T : CoordTensor R k n} {U : CoordTensor R k m}
    (h : RestrictsTo T U) : RestrictsTo (redTensor φ T) (redTensor φ U) := by
  rcases h with ⟨A, hA⟩
  refine ⟨fun i b a => φ (A i b a), fun β => ?_⟩
  simp only [redTensor, hA β, map_sum, map_mul, map_prod]

/-- The `1 × 1 × ⋯ × 1` scalar tensor with entry `c : R`. -/
def scalarTensor (R : Type*) [CommRing R] (k : ℕ) (c : R) : CoordTensor R k (fun _ => 1) :=
  fun _ => c

/-- A normalized Strassen spectral point on finite free `R`-modules of arity `k` (`96X §6`). -/
structure NormalizedSpectralPoint (R : Type*) [CommRing R] (k : ℕ) where
  val : ∀ {n : Fin k → ℕ}, CoordTensor R k n → ℝ
  nonneg : ∀ {n} (T : CoordTensor R k n), 0 ≤ val T
  mono : ∀ {n m} {T : CoordTensor R k n} {S : CoordTensor R k m}, RestrictsTo T S → val S ≤ val T
  map_add : ∀ {n m} (T : CoordTensor R k n) (S : CoordTensor R k m),
    val (tensorDirectSum T S) = val T + val S
  map_mul : ∀ {n m} (T : CoordTensor R k n) (S : CoordTensor R k m),
    val (tensorProd T S) = val T * val S
  map_one : val (scalarTensor R k 1) = 1

theorem NormalizedSpectralPoint.val_eq_of_equiv {R : Type*} [CommRing R] {k : ℕ}
    (φ : NormalizedSpectralPoint R k) {n m : Fin k → ℕ}
    {T : CoordTensor R k n} {S : CoordTensor R k m}
    (h1 : RestrictsTo T S) (h2 : RestrictsTo S T) : φ.val T = φ.val S :=
  le_antisymm (φ.mono h2) (φ.mono h1)

theorem NormalizedSpectralPoint.val_zero {R : Type*} [CommRing R] {k : ℕ}
    (φ : NormalizedSpectralPoint R k) {n : Fin k → ℕ} :
    φ.val (0 : CoordTensor R k n) = 0 := by
  have h1 : RestrictsTo (0 : CoordTensor R k n)
      (tensorDirectSum (0 : CoordTensor R k n) (0 : CoordTensor R k n)) :=
    ⟨fun _ _ _ => 0, fun β => by simp [tensorDirectSum]⟩
  have h2 : RestrictsTo (tensorDirectSum (0 : CoordTensor R k n) (0 : CoordTensor R k n))
      (0 : CoordTensor R k n) :=
    ⟨fun _ _ _ => 0, fun β => by simp [tensorDirectSum]⟩
  have heq := φ.val_eq_of_equiv h1 h2
  rw [φ.map_add] at heq
  linarith

/-- Pullback of any normalized spectral point along a ring homomorphism `ρ : R →+* S`. -/
def NormalizedSpectralPoint.pullback {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    {k : ℕ} (ψ : NormalizedSpectralPoint S k) : NormalizedSpectralPoint R k where
  val T := ψ.val (redTensor ρ T)
  nonneg T := ψ.nonneg _
  mono h := ψ.mono (redTensor_restrictsTo ρ h)
  map_add T U := by rw [redTensor_tensorDirectSum, ψ.map_add]
  map_mul T U := by rw [redTensor_tensorProd, ψ.map_mul]
  map_one := by
    have : redTensor ρ (scalarTensor R k 1) = scalarTensor S k 1 := by
      funext _; simp [redTensor, scalarTensor]
    rw [this, ψ.map_one]

theorem restrictsTo_scalar_mul_left {R : Type*} [CommRing R] {k : ℕ} (c : R)
    {n : Fin k → ℕ} (T : CoordTensor R k n) :
    RestrictsTo (tensorProd (scalarTensor R k c) T) (fun α => c * T α) ∧
    RestrictsTo (fun α => c * T α) (tensorProd (scalarTensor R k c) T) := by
  classical
  have hfin1 : ∀ {m : ℕ} (x : Fin (1 * m)), ((finProdFinEquiv.symm x).2 : Fin m).1 = x.1 := fun {m} x => by
    have h0 : (finProdFinEquiv.symm x).1 = (0 : Fin 1) := Subsingleton.elim _ _
    have happ := finProdFinEquiv.apply_symm_apply x
    have hv := congrArg Fin.val happ
    have hval : (finProdFinEquiv (finProdFinEquiv.symm x)).1 = (finProdFinEquiv.symm x).2.1 := by
      simp [finProdFinEquiv]
    rw [hval] at hv
    exact hv
  constructor
  · refine ⟨fun i b a => if a.1 = b.1 then 1 else 0, fun β => ?_⟩
    let α₀ : ∀ i : Fin k, Fin (1 * n i) := fun i => ⟨(β i).1, by simp⟩
    rw [Finset.sum_eq_single α₀]
    · have hprod : (∏ i : Fin k, if (α₀ i).1 = (β i).1 then (1 : R) else 0) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [α₀]
      rw [hprod, mul_one]
      simp only [tensorProd, scalarTensor]
      congr 1; congr 1; funext i
      exact Fin.ext (hfin1 (α₀ i)).symm
    · intro α _ hne
      have hex : ∃ i, (α i).1 ≠ (β i).1 := by
        by_contra h; push Not at h
        exact hne (funext fun i => Fin.ext (h i))
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine ⟨fun i b a => if b.1 = a.1 then 1 else 0, fun β => ?_⟩
    let α₀ : ∀ i : Fin k, Fin (n i) := fun i => ⟨(β i).1, by have := (β i).2; simpa using this⟩
    rw [Finset.sum_eq_single α₀]
    · have hprod : (∏ i : Fin k, if (β i).1 = (α₀ i).1 then (1 : R) else 0) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [α₀]
      rw [hprod, mul_one]
      simp only [tensorProd, scalarTensor]
      congr 1; congr 1; funext i
      exact Fin.ext (hfin1 (β i))
    · intro α _ hne
      have hex : ∃ i, (β i).1 ≠ (α i).1 := by
        by_contra h; push Not at h
        exact hne (funext fun i => Fin.ext (h i).symm)
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- CRT restriction equivalence `T ~ (e2 • T) ⊕ (e3 • T)` over `ZMod 6` (`k ≥ 1`). -/
theorem zmod6_crt_restrictsTo_equiv {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (T : CoordTensor (ZMod 6) k n) :
    RestrictsTo T (tensorDirectSum (fun α => e2 * T α) (fun α => e3 * T α)) ∧
    RestrictsTo (tensorDirectSum (fun α => e2 * T α) (fun α => e3 * T α)) T := by
  classical
  constructor
  · refine ⟨fun i b a =>
        if b.1 < n i then (if b.1 = a.1 then e2 else 0)
        else (if b.1 - n i = a.1 then e3 else 0), fun β => ?_⟩
    simp only [tensorDirectSum]
    split_ifs with h1 h2
    · let α₀ : ∀ i : Fin k, Fin (n i) := fun i => ⟨(β i).1, h1 i⟩
      rw [Finset.sum_eq_single α₀]
      · have hprod : (∏ i : Fin k,
            if (β i).1 < n i then (if (β i).1 = (α₀ i).1 then e2 else 0)
            else (if (β i).1 - n i = (α₀ i).1 then e3 else 0)) = e2 := by
          have : (∏ i : Fin k,
              if (β i).1 < n i then (if (β i).1 = (α₀ i).1 then e2 else 0)
              else (if (β i).1 - n i = (α₀ i).1 then e3 else 0)) = ∏ _i : Fin k, e2 :=
            Finset.prod_congr rfl fun i _ => by simp [h1 i, α₀]
          rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, e2_pow hk]
        rw [hprod, mul_comm]
      · intro α _ hne
        have hex : ∃ i, (β i).1 ≠ (α i).1 := by
          by_contra h; push Not at h
          exact hne (funext fun i => Fin.ext (h i).symm)
        rcases hex with ⟨i, hi⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h1 i, hi]), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · let α₀ : ∀ i : Fin k, Fin (n i) := fun i =>
        ⟨(β i).1 - n i, by have hlt : (β i).1 < n i + n i := (β i).2; have hge := h2 i; omega⟩
      rw [Finset.sum_eq_single α₀]
      · have hprod : (∏ i : Fin k,
            if (β i).1 < n i then (if (β i).1 = (α₀ i).1 then e2 else 0)
            else (if (β i).1 - n i = (α₀ i).1 then e3 else 0)) = e3 := by
          have : (∏ i : Fin k,
              if (β i).1 < n i then (if (β i).1 = (α₀ i).1 then e2 else 0)
              else (if (β i).1 - n i = (α₀ i).1 then e3 else 0)) = ∏ _i : Fin k, e3 :=
            Finset.prod_congr rfl fun i _ => by
              have hnot : ¬ (β i).1 < n i := by have := h2 i; omega
              simp [hnot, α₀]
          rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, e3_pow hk]
        rw [hprod, mul_comm]
      · intro α _ hne
        have hex : ∃ i, (β i).1 - n i ≠ (α i).1 := by
          by_contra h; push Not at h
          exact hne (funext fun i => Fin.ext (h i).symm)
        rcases hex with ⟨i, hi⟩
        have hnot : ¬ (β i).1 < n i := by have := h2 i; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hnot, hi]), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · symm
      refine Finset.sum_eq_zero fun α _ => ?_
      push Not at h1 h2
      rcases h1 with ⟨i₂, hi₂⟩
      rcases h2 with ⟨i₁, hi₁⟩
      have hne : i₁ ≠ i₂ := fun heq => by subst heq; omega
      have hsub : ({i₁, i₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hsub]
      have hpair : (∏ i ∈ ({i₁, i₂} : Finset (Fin k)),
          if (β i).1 < n i then (if (β i).1 = (α i).1 then e2 else 0)
          else (if (β i).1 - n i = (α i).1 then e3 else 0)) = 0 := by
        rw [Finset.prod_pair hne]
        have hnot2 : ¬ (β i₂).1 < n i₂ := by omega
        simp only [hi₁, hnot2, ↓reduceIte]
        split_ifs <;> simp [e2_mul_e3]
      rw [hpair, mul_zero, mul_zero]
  · refine ⟨fun i b a => if a.1 = b.1 ∨ a.1 = n i + b.1 then 1 else 0, fun β => ?_⟩
    let α₁ : ∀ i : Fin k, Fin (n i + n i) := fun i => ⟨(β i).1, by have := (β i).2; omega⟩
    let α₂ : ∀ i : Fin k, Fin (n i + n i) := fun i => ⟨n i + (β i).1, by have := (β i).2; omega⟩
    have hne12 : α₁ ≠ α₂ := fun heq => by
      have hv := congrArg (fun f => (f ⟨0, hk⟩).1) heq
      have hpos : (β ⟨0, hk⟩).1 < n ⟨0, hk⟩ := (β ⟨0, hk⟩).2
      simp only [α₁, α₂] at hv
      omega
    have hsum_pair :
        (∑ α : ∀ i : Fin k, Fin (n i + n i),
          tensorDirectSum (fun α => e2 * T α) (fun α => e3 * T α) α *
          ∏ i : Fin k, if (α i).1 = (β i).1 ∨ (α i).1 = n i + (β i).1 then (1 : ZMod 6) else 0) =
        tensorDirectSum (fun α => e2 * T α) (fun α => e3 * T α) α₁ *
          (∏ i : Fin k, if (α₁ i).1 = (β i).1 ∨ (α₁ i).1 = n i + (β i).1 then 1 else 0) +
        tensorDirectSum (fun α => e2 * T α) (fun α => e3 * T α) α₂ *
          (∏ i : Fin k, if (α₂ i).1 = (β i).1 ∨ (α₂ i).1 = n i + (β i).1 then 1 else 0) := by
      let g : (∀ i : Fin k, Fin (n i + n i)) → ZMod 6 := fun α =>
        tensorDirectSum (fun α => e2 * T α) (fun α => e3 * T α) α *
          ∏ i : Fin k, if (α i).1 = (β i).1 ∨ (α i).1 = n i + (β i).1 then (1 : ZMod 6) else 0
      change (∑ α : ∀ i : Fin k, Fin (n i + n i), g α) = g α₁ + g α₂
      rw [← Finset.sum_pair hne12]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      dsimp only [g, tensorDirectSum]
      split_ifs with h1 h2
      · have hex : ∃ i, (α i).1 ≠ (β i).1 := by
          by_contra h; push Not at h
          exact hnot.1 (funext fun i => Fin.ext (h i))
        rcases hex with ⟨i, hi⟩
        have hnot_or : ¬ ((α i).1 = (β i).1 ∨ (α i).1 = n i + (β i).1) := by
          have := h1 i; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hnot_or]), mul_zero]
      · have hex : ∃ i, (α i).1 ≠ n i + (β i).1 := by
          by_contra h; push Not at h
          exact hnot.2 (funext fun i => Fin.ext (h i))
        rcases hex with ⟨i, hi⟩
        have hnot_or : ¬ ((α i).1 = (β i).1 ∨ (α i).1 = n i + (β i).1) := by
          have := h2 i; have := (β i).2; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hnot_or]), mul_zero]
      · simp
    rw [hsum_pair]
    have hval1 : tensorDirectSum (fun α => e2 * T α) (fun α => e3 * T α) α₁ = e2 * T β := by
      have h1 : ∀ i : Fin k, (α₁ i).1 < n i := fun i => (β i).2
      rw [tensorDirectSum, dite_eq_left h1]
    have hval2 : tensorDirectSum (fun α => e2 * T α) (fun α => e3 * T α) α₂ = e3 * T β := by
      have hnot1 : ¬ ∀ i : Fin k, (α₂ i).1 < n i := by
        intro h; have := h ⟨0, hk⟩; simp only [α₂] at this; omega
      have h2 : ∀ i : Fin k, n i ≤ (α₂ i).1 := fun i => by simp only [α₂]; omega
      rw [tensorDirectSum, dite_eq_right hnot1, dite_eq_left h2]
      congr 1; congr 1; funext i; apply Fin.ext; simp [α₂]
    have hp1 : (∏ i : Fin k, if (α₁ i).1 = (β i).1 ∨ (α₁ i).1 = n i + (β i).1 then (1 : ZMod 6) else 0) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [α₁]
    have hp2 : (∏ i : Fin k, if (α₂ i).1 = (β i).1 ∨ (α₂ i).1 = n i + (β i).1 then (1 : ZMod 6) else 0) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [α₂]
    rw [hval1, hval2, hp1, hp2, mul_one, mul_one, ← add_mul, e2_add_e3, one_mul]

/-- **Spectral Factorization Theorem over `ZMod 6` (`96X §6`):**
Every normalized spectral point `φ` on finite free `ZMod 6`-modules of arity `k ≥ 1` factors
uniquely through EITHER `red2 : ZMod 6 →+* ZMod 2` OR `red3 : ZMod 6 →+* ZMod 3`. -/
theorem spectralPoint_zmod6_factors {k : ℕ} (hk : 1 ≤ k)
    (φ : NormalizedSpectralPoint (ZMod 6) k) :
    (∃ ψ : NormalizedSpectralPoint (ZMod 2) k,
        ∀ {n : Fin k → ℕ} (T : CoordTensor (ZMod 6) k n), φ.val T = ψ.val (redTensor red2 T)) ∨
    (∃ ψ : NormalizedSpectralPoint (ZMod 3) k,
        ∀ {n : Fin k → ℕ} (T : CoordTensor (ZMod 6) k n), φ.val T = ψ.val (redTensor red3 T)) := by
  let E2 : CoordTensor (ZMod 6) k (fun _ => 1) := scalarTensor (ZMod 6) k e2
  let E3 : CoordTensor (ZMod 6) k (fun _ => 1) := scalarTensor (ZMod 6) k e3
  -- Step 1: `φ(E2)^2 = φ(E2)`, `φ(E3)^2 = φ(E3)`, `φ(E2) * φ(E3) = 0`
  have hE2_sq : φ.val E2 * φ.val E2 = φ.val E2 := by
    rw [← φ.map_mul]
    have heq : (fun α : ∀ _ : Fin k, Fin 1 => e2 * E2 α) = E2 := by
      funext _; simp [E2, scalarTensor, e2_mul_e2]
    have h := restrictsTo_scalar_mul_left e2 E2
    rw [heq] at h
    exact φ.val_eq_of_equiv h.1 h.2
  have hE3_sq : φ.val E3 * φ.val E3 = φ.val E3 := by
    rw [← φ.map_mul]
    have heq : (fun α : ∀ _ : Fin k, Fin 1 => e3 * E3 α) = E3 := by
      funext _; simp [E3, scalarTensor, e3_mul_e3]
    have h := restrictsTo_scalar_mul_left e3 E3
    rw [heq] at h
    exact φ.val_eq_of_equiv h.1 h.2
  have hE23_zero : φ.val E2 * φ.val E3 = 0 := by
    rw [← φ.map_mul]
    have heq : tensorProd E2 E3 = (0 : CoordTensor (ZMod 6) k (fun _ => 1 * 1)) := by
      funext _; simp [tensorProd, E2, E3, scalarTensor, e2_mul_e3]
    rw [heq, φ.val_zero]
  -- Step 2: `E2 ⊕ E3 ≥ scalarTensor 1` ⇒ `1 ≤ φ(E2) + φ(E3)`
  have hsum_ge1 : 1 ≤ φ.val E2 + φ.val E3 := by
    have hrest : RestrictsTo (tensorDirectSum E2 E3) (scalarTensor (ZMod 6) k 1) := by
      have hcrt := (zmod6_crt_restrictsTo_equiv hk (scalarTensor (ZMod 6) k 1)).2
      have h1 : (fun α : ∀ _ : Fin k, Fin 1 => e2 * scalarTensor (ZMod 6) k 1 α) = E2 := by
        funext _; simp [E2, scalarTensor]
      have h2 : (fun α : ∀ _ : Fin k, Fin 1 => e3 * scalarTensor (ZMod 6) k 1 α) = E3 := by
        funext _; simp [E3, scalarTensor]
      rwa [h1, h2] at hcrt
    have hle := φ.mono hrest
    rw [φ.map_one, φ.map_add] at hle
    exact hle
  -- Step 3: Exactly one of `(φ E2 = 1, φ E3 = 0)` or `(φ E2 = 0, φ E3 = 1)` holds!
  have hcases : (φ.val E2 = 1 ∧ φ.val E3 = 0) ∨ (φ.val E2 = 0 ∧ φ.val E3 = 1) := by
    have h2 : φ.val E2 = 0 ∨ φ.val E2 = 1 := by
      have : φ.val E2 * (φ.val E2 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have h3 : φ.val E3 = 0 ∨ φ.val E3 = 1 := by
      have : φ.val E3 * (φ.val E3 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · linarith
    · exact Or.inr ⟨h2, h3⟩
    · exact Or.inl ⟨h2, h3⟩
    · rw [h2, h3] at hE23_zero; norm_num at hE23_zero
  -- Helper: `φ(T) = φ(e2 • T) + φ(e3 • T)`, `φ(e2 • T) = φ(E2) * φ(T)`, `φ(e3 • T) = φ(E3) * φ(T)`
  have hval_split : ∀ {n : Fin k → ℕ} (T : CoordTensor (ZMod 6) k n),
      φ.val T = φ.val (fun α => e2 * T α) + φ.val (fun α => e3 * T α) ∧
      φ.val (fun α => e2 * T α) = φ.val E2 * φ.val T ∧
      φ.val (fun α => e3 * T α) = φ.val E3 * φ.val T := fun T => by
    have hcrt := zmod6_crt_restrictsTo_equiv hk T
    have hadd := φ.val_eq_of_equiv hcrt.1 hcrt.2
    rw [φ.map_add] at hadd
    have hm2 := restrictsTo_scalar_mul_left e2 T
    have hm3 := restrictsTo_scalar_mul_left e3 T
    have hv2 := φ.val_eq_of_equiv hm2.2 hm2.1
    have hv3 := φ.val_eq_of_equiv hm3.2 hm3.1
    rw [φ.map_mul] at hv2 hv3
    exact ⟨hadd, hv2, hv3⟩
  rcases hcases with ⟨hE2, hE3⟩ | ⟨hE2, hE3⟩
  · left
    refine ⟨{
      val := fun U => φ.val (fun α => lift2 (U α))
      nonneg := fun U => φ.nonneg _
      mono := fun {n m U V} h => by
        rcases h with ⟨A, hA⟩
        refine φ.mono ⟨fun i b a => lift2 (A i b a), fun β => ?_⟩
        dsimp only
        rw [hA β, lift2_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        rw [lift2_prod hne, lift2_mul]
      map_add := fun U V => by
        have heq : (fun α => lift2 (tensorDirectSum U V α)) =
            tensorDirectSum (fun α => lift2 (U α)) (fun α => lift2 (V α)) := by
          funext α; simp only [tensorDirectSum]; split_ifs <;> simp [lift2_zero]
        rw [heq, φ.map_add]
      map_mul := fun U V => by
        have heq : (fun α => lift2 (tensorProd U V α)) =
            tensorProd (fun α => lift2 (U α)) (fun α => lift2 (V α)) := by
          funext α; simp only [tensorProd, lift2_mul]
        rw [heq, φ.map_mul]
      map_one := by
        have heq : (fun α : ∀ _ : Fin k, Fin 1 => lift2 (scalarTensor (ZMod 2) k 1 α)) = E2 := by
          funext _; simp [scalarTensor, E2, lift2_one]
        rw [heq, hE2]
    }, fun T => ?_⟩
    have hsp := hval_split T
    have hT2 : (fun α => lift2 (redTensor red2 T α)) = (fun α => e2 * T α) := by
      funext α; exact (e2_mul_eq (T α)).symm
    dsimp only
    rw [hT2, hsp.2.1, hE2, one_mul]
  · right
    refine ⟨{
      val := fun U => φ.val (fun α => lift3 (U α))
      nonneg := fun U => φ.nonneg _
      mono := fun {n m U V} h => by
        rcases h with ⟨A, hA⟩
        refine φ.mono ⟨fun i b a => lift3 (A i b a), fun β => ?_⟩
        dsimp only
        rw [hA β, lift3_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        rw [lift3_prod hne, lift3_mul]
      map_add := fun U V => by
        have heq : (fun α => lift3 (tensorDirectSum U V α)) =
            tensorDirectSum (fun α => lift3 (U α)) (fun α => lift3 (V α)) := by
          funext α; simp only [tensorDirectSum]; split_ifs <;> simp [lift3_zero]
        rw [heq, φ.map_add]
      map_mul := fun U V => by
        have heq : (fun α => lift3 (tensorProd U V α)) =
            tensorProd (fun α => lift3 (U α)) (fun α => lift3 (V α)) := by
          funext α; simp only [tensorProd, lift3_mul]
        rw [heq, φ.map_mul]
      map_one := by
        have heq : (fun α : ∀ _ : Fin k, Fin 1 => lift3 (scalarTensor (ZMod 3) k 1 α)) = E3 := by
          funext _; simp [scalarTensor, E3, lift3_one]
        rw [heq, hE3]
    }, fun T => ?_⟩
    have hsp := hval_split T
    have hT3 : (fun α => lift3 (redTensor red3 T α)) = (fun α => e3 * T α) := by
      funext α; exact (e3_mul_eq (T α)).symm
    dsimp only
    rw [hT3, hsp.2.2, hE3, one_mul]

/-! ### 4D. Cut-Indexed Partition Rank, CRT Cut-Profile Identity, & Direct-Sum Lower Bound -/

/-- Proper nonempty cut `S ⊂ Fin k`. -/
abbrev ProperCut (k : ℕ) := {S : Finset (Fin k) // S.Nonempty ∧ S ≠ Finset.univ}

/-- Canonical representative of an unordered bipartition of `Fin k` (`k ≥ 1`): the side containing `0`. -/
abbrev NormCut (k : ℕ) (hk : 1 ≤ k) := {S : Finset (Fin k) // (⟨0, hk⟩ : Fin k) ∈ S ∧ S ≠ Finset.univ}

/-- A single partition-rank slice of a `k`-leg coordinate tensor along a fixed proper cut `S`. -/
structure SliceOfCut (R : Type*) [CommRing R] (k : ℕ) (n : Fin k → ℕ) (S : Finset (Fin k)) where
  left : (∀ i : S, Fin (n i.1)) → R
  right : (∀ i : {j : Fin k // j ∉ S}, Fin (n i.1)) → R

/-- Evaluation of a `SliceOfCut` as a coordinate tensor. -/
def SliceOfCut.eval {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ} {S : Finset (Fin k)}
    (sl : SliceOfCut R k n S) : CoordTensor R k n :=
  fun α => sl.left (fun i => α i.1) * sl.right (fun i => α i.1)

/-- Zero slice along cut `S`. -/
def SliceOfCut.zero (R : Type*) [CommRing R] {k : ℕ} {n : Fin k → ℕ} (S : Finset (Fin k)) :
    SliceOfCut R k n S :=
  ⟨fun _ => 0, fun _ => 0⟩

@[simp] theorem SliceOfCut.eval_zero {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (S : Finset (Fin k)) (α : ∀ i : Fin k, Fin (n i)) :
    (SliceOfCut.zero R (n := n) S).eval α = 0 := by
  simp [SliceOfCut.zero, SliceOfCut.eval]

/-- A general partition-rank slice of a `k`-leg tensor across any proper nonempty cut. -/
structure TensorSlice (R : Type*) [CommRing R] (k : ℕ) (n : Fin k → ℕ) where
  cut : ProperCut k
  slice : SliceOfCut R k n cut.1

/-- `T` has partition rank `≤ P` over `R` if it is a sum of `P` slices across proper nonempty cuts. -/
def HasTensorPRank {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : CoordTensor R k n) (P : ℕ) : Prop :=
  ∃ slices : Fin P → TensorSlice R k n, ∀ α, T α = ∑ t : Fin P, (slices t).slice.eval α

/-- `T` has a partition decomposition with exact unordered-cut profile `c : NormCut k hk → ℕ`. -/
def HasCutProfile {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (T : CoordTensor R k n) (c : NormCut k hk → ℕ) : Prop :=
  ∃ slices : ∀ S : NormCut k hk, Fin (c S) → SliceOfCut R k n S.1,
    ∀ α, T α = ∑ S : NormCut k hk, ∑ t : Fin (c S), (slices S t).eval α

/-- Flip a slice along cut `S` to the complementary cut `Sᶜ` with identical tensor evaluation. -/
def SliceOfCut.flip {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ} {S : Finset (Fin k)}
    (sl : SliceOfCut R k n S) : SliceOfCut R k n Sᶜ where
  left x := sl.right (fun j => x ⟨j.1, Finset.mem_compl.mpr j.2⟩)
  right y := sl.left (fun i => y ⟨i.1, fun hc => (Finset.mem_compl.mp hc) i.2⟩)

theorem SliceOfCut.eval_flip {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ} {S : Finset (Fin k)}
    (sl : SliceOfCut R k n S) (α : ∀ i : Fin k, Fin (n i)) :
    sl.flip.eval α = sl.eval α := by
  simp [SliceOfCut.flip, SliceOfCut.eval, mul_comm]

theorem hasTensorPRank_trivial {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    {n : Fin k → ℕ} (T : CoordTensor R k n) : ∃ P, HasTensorPRank T P := by
  let S0 : ProperCut k := ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, fun h => by
    have hmem : (⟨1, hk⟩ : Fin k) ∈ ({⟨0, by omega⟩} : Finset (Fin k)) := h ▸ Finset.mem_univ _
    rw [Finset.mem_singleton] at hmem
    have := congrArg Fin.val hmem
    simp at this⟩
  refine ⟨n ⟨0, by omega⟩, fun t => ⟨S0,
      ⟨fun x => if x ⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩ = t then 1 else 0,
       fun y => T (fun i => if h : i = ⟨0, by omega⟩ then h ▸ t else y ⟨i, by simp [S0, h]⟩)⟩⟩,
    fun α => ?_⟩
  rw [Finset.sum_eq_single (α ⟨0, by omega⟩)]
  · simp only [SliceOfCut.eval, ↓reduceIte, one_mul]
    congr 1; funext i
    split_ifs with hi
    · subst hi; rfl
    · rfl
  · intro t _ hne
    simp [SliceOfCut.eval, Ne.symm hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Coordinate-tensor partition rank `P_R(T)` over any commutative ring `R`. -/
noncomputable def tensorPRank {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : CoordTensor R k n) : ℕ :=
  sInf {P : ℕ | HasTensorPRank T P}

theorem tensorPRank_le_of_hasTensorPRank {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    {T : CoordTensor R k n} {P : ℕ} (h : HasTensorPRank T P) : tensorPRank T ≤ P :=
  Nat.sInf_le h

theorem hasTensorPRank_tensorPRank {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    {n : Fin k → ℕ} (T : CoordTensor R k n) : HasTensorPRank T (tensorPRank T) :=
  Nat.sInf_mem (show {P : ℕ | HasTensorPRank T P}.Nonempty from hasTensorPRank_trivial hk T)

/-- Equivalence between `HasTensorPRank T P` and existence of a cut profile `c` summing to `P`. -/
theorem hasTensorPRank_iff_exists_cutProfile {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {n : Fin k → ℕ} (T : CoordTensor R k n) (P : ℕ) :
    HasTensorPRank T P ↔ ∃ c : NormCut k hk → ℕ, (∑ S : NormCut k hk, c S) = P ∧ HasCutProfile hk T c := by
  classical
  constructor
  · rintro ⟨slices, hslices⟩
    -- Normalize every slice so that `⟨0, hk⟩` lies in its cut
    let orient : Fin P → Σ S : NormCut k hk, SliceOfCut R k n S.1 := fun t =>
      if h0 : (⟨0, hk⟩ : Fin k) ∈ (slices t).cut.1 then
        ⟨⟨(slices t).cut.1, h0, (slices t).cut.2.2⟩, (slices t).slice⟩
      else
        ⟨⟨(slices t).cut.1ᶜ, Finset.mem_compl.mpr h0, fun hc => by
          rcases (slices t).cut.2.1 with ⟨x, hx⟩
          have hxm : x ∈ (slices t).cut.1ᶜ := by rw [hc]; exact Finset.mem_univ x
          exact (Finset.mem_compl.mp hxm) hx⟩, (slices t).slice.flip⟩
    let normOf : Fin P → NormCut k hk := fun t => (orient t).1
    let sliceNorm : ∀ t : Fin P, SliceOfCut R k n (normOf t).1 := fun t => (orient t).2
    have heval_norm : ∀ t α, (sliceNorm t).eval α = (slices t).slice.eval α := fun t α => by
      have hsd : ∀ {p : Prop} [Decidable p]
          {a : p → Σ S : NormCut k hk, SliceOfCut R k n S.1}
          {b : ¬ p → Σ S : NormCut k hk, SliceOfCut R k n S.1},
          (if h : p then a h else b h).2.eval α =
            if h : p then (a h).2.eval α else (b h).2.eval α := by
        intro p _ a b
        by_cases hp : p
        · conv_rhs => rw [dite_eq_left hp]
          exact congrArg (fun x : Σ S : NormCut k hk, SliceOfCut R k n S.1 => x.2.eval α) (dite_eq_left hp)
        · conv_rhs => rw [dite_eq_right hp]
          exact congrArg (fun x : Σ S : NormCut k hk, SliceOfCut R k n S.1 => x.2.eval α) (dite_eq_right hp)
      change (orient t).2.eval α = (slices t).slice.eval α
      dsimp only [orient]
      rw [hsd]
      split_ifs
      · rfl
      · exact SliceOfCut.eval_flip _ α
    let bucket : NormCut k hk → Finset (Fin P) := fun S =>
      Finset.univ.filter (fun t : Fin P => normOf t = S)
    let c : NormCut k hk → ℕ := fun S => (bucket S).card
    have hsum_c : (∑ S : NormCut k hk, c S) = P := by
      have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin P)))
        (t := (Finset.univ : Finset (NormCut k hk))) (f := normOf)
        (fun _ _ => Finset.mem_univ _)
      simpa [c, bucket] using hpart.symm
    refine ⟨c, hsum_c, ?_⟩
    let equivB : ∀ S : NormCut k hk, Fin (c S) ≃ bucket S := fun S =>
      (Fintype.equivFinOfCardEq (Fintype.card_coe (bucket S))).symm
    have hcast_eval : ∀ {S₁ S₂ : NormCut k hk} (h : S₁ = S₂) (sl : SliceOfCut R k n S₁.1) α,
        (Eq.rec (motive := fun S' _ => SliceOfCut R k n S'.1) sl h).eval α = sl.eval α := by
      rintro S₁ _ rfl sl α; rfl
    refine ⟨fun S u =>
        have hmem : normOf (equivB S u).1 = S := (Finset.mem_filter.mp (equivB S u).2).2
        Eq.rec (motive := fun S' _ => SliceOfCut R k n S'.1) (sliceNorm (equivB S u).1) hmem,
      fun α => ?_⟩
    rw [hslices α]
    have hterm : ∀ (S : NormCut k hk) (u : Fin (c S)),
        (Eq.rec (motive := fun S' _ => SliceOfCut R k n S'.1) (sliceNorm (equivB S u).1)
          (Finset.mem_filter.mp (equivB S u).2).2).eval α =
        (slices (equivB S u).1).slice.eval α := fun S u => by
      rw [hcast_eval, heval_norm]
    simp_rw [hterm]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin P)))
      (t := (Finset.univ : Finset (NormCut k hk))) (g := normOf)
      (f := fun t => (slices t).slice.eval α) (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_coe_sort (bucket S), ← Equiv.sum_comp (equivB S)]
  · rintro ⟨c, hsum, ⟨slices, hslices⟩⟩
    let e : Fin P ≃ (Σ S : NormCut k hk, Fin (c S)) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hsum])).symm
    refine ⟨fun t =>
        let p := e t
        ⟨⟨p.1.1, ⟨⟨0, hk⟩, p.1.2.1⟩, p.1.2.2⟩, slices p.1 p.2⟩,
      fun α => ?_⟩
    rw [hslices α]
    have hcomp : (∑ t : Fin P, (slices (e t).1 (e t).2).eval α) =
        ∑ p : (Σ S : NormCut k hk, Fin (c S)), (slices p.1 p.2).eval α :=
      Equiv.sum_comp e (fun p : Σ S : NormCut k hk, Fin (c S) => (slices p.1 p.2).eval α)
    exact (hcomp.trans (Fintype.sum_sigma (fun p : Σ S : NormCut k hk, Fin (c S) => (slices p.1 p.2).eval α))).symm

theorem hasCutProfile_mono {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    {T : CoordTensor R k n} {c₁ c₂ : NormCut k hk → ℕ}
    (h : HasCutProfile hk T c₁) (hle : ∀ S, c₁ S ≤ c₂ S) : HasCutProfile hk T c₂ := by
  rcases h with ⟨slices, hslices⟩
  refine ⟨fun S t => if ht : t.1 < c₁ S then slices S ⟨t.1, ht⟩ else SliceOfCut.zero R S.1, fun α => ?_⟩
  rw [hslices α]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hpad : ∀ t : Fin (c₂ S),
      (if ht : t.1 < c₁ S then slices S ⟨t.1, ht⟩ else SliceOfCut.zero R S.1).eval α =
      if ht : t.1 < c₁ S then (slices S ⟨t.1, ht⟩).eval α else 0 := fun t => by
    split_ifs <;> simp
  simp_rw [hpad]
  have hlhs : (∑ t : Fin (c₁ S), (slices S t).eval α) =
      ∑ t : Fin (c₁ S), if ht : t.1 < c₁ S then (slices S ⟨t.1, ht⟩).eval α else 0 :=
    Finset.sum_congr rfl fun t _ => by simp [t.2]
  rw [hlhs,
    Fin.sum_univ_eq_sum_range (fun t => if ht : t < c₁ S then (slices S ⟨t, ht⟩).eval α else 0) (c₂ S),
    Fin.sum_univ_eq_sum_range (fun t => if ht : t < c₁ S then (slices S ⟨t, ht⟩).eval α else 0) (c₁ S)]
  refine Finset.sum_subset (Finset.range_mono (hle S)) fun t _ hnot => ?_
  rw [Finset.mem_range] at hnot
  have hlt : ¬ t < c₁ S := hnot
  rw [dite_eq_right hlt]

theorem hasCutProfile_red {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ} {T : CoordTensor R k n} {c : NormCut k hk → ℕ}
    (h : HasCutProfile hk T c) : HasCutProfile hk (redTensor φ T) c := by
  rcases h with ⟨slices, hslices⟩
  refine ⟨fun U t => ⟨fun x => φ ((slices U t).left x), fun y => φ ((slices U t).right y)⟩, fun α => ?_⟩
  simp only [redTensor, hslices α, SliceOfCut.eval, map_sum, map_mul]

/-- **CRT Cut-Profile Splitting Identity (`96X §6`):**
Over `ZMod 6`, a tensor `T` has cut profile `c` iff BOTH its `ZMod 2` and `ZMod 3` reductions
have the EXACT SAME cut profile `c`. -/
theorem hasCutProfile_zmod6_iff {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (T : CoordTensor (ZMod 6) k n) (c : NormCut k hk → ℕ) :
    HasCutProfile hk T c ↔
      HasCutProfile hk (redTensor red2 T) c ∧ HasCutProfile hk (redTensor red3 T) c := by
  constructor
  · intro h; exact ⟨hasCutProfile_red red2 hk h, hasCutProfile_red red3 hk h⟩
  · rintro ⟨⟨s₂, hs₂⟩, ⟨s₃, hs₃⟩⟩
    refine ⟨fun U t =>
        ⟨fun x => lift2 ((s₂ U t).left x) + lift3 ((s₃ U t).left x),
         fun y => lift2 ((s₂ U t).right y) + lift3 ((s₃ U t).right y)⟩,
      fun α => ?_⟩
    have hterm : ∀ (U : NormCut k hk) (t : Fin (c U)),
        (lift2 ((s₂ U t).left fun i => α i.1) + lift3 ((s₃ U t).left fun i => α i.1)) *
        (lift2 ((s₂ U t).right fun i => α i.1) + lift3 ((s₃ U t).right fun i => α i.1)) =
        lift2 ((s₂ U t).eval α) + lift3 ((s₃ U t).eval α) := fun U t => by
      simp only [SliceOfCut.eval]
      rw [add_mul, mul_add, mul_add, lift2_mul_lift3, lift3_mul_lift2, ← lift2_mul, ← lift3_mul]
      ring
    simp only [SliceOfCut.eval]
    simp_rw [hterm, Finset.sum_add_distrib, ← lift2_sum, ← lift3_sum]
    have h2 : red2 (T α) = ∑ U : NormCut k hk, ∑ t : Fin (c U), (s₂ U t).eval α := hs₂ α
    have h3 : red3 (T α) = ∑ U : NormCut k hk, ∑ t : Fin (c U), (s₃ U t).eval α := hs₃ α
    rw [← h2, ← h3, ← zmod6_crt_decomp]

/-- Exact variational formula: `P_6(T)` minimizes `∑_S c(S)` over paired mod-2 / mod-3 cut profiles. -/
theorem tensorPRank_zmod6_eq_min_cutProfile {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (T : CoordTensor (ZMod 6) k n) :
    tensorPRank T = sInf {P : ℕ | ∃ c : NormCut k hk → ℕ, (∑ S, c S) = P ∧
      HasCutProfile hk (redTensor red2 T) c ∧ HasCutProfile hk (redTensor red3 T) c} := by
  unfold tensorPRank
  congr 1; ext P
  simp only [Set.mem_ofPred_eq]
  rw [hasTensorPRank_iff_exists_cutProfile hk T P]
  simp_rw [hasCutProfile_zmod6_iff hk T]

/-- **CRT Partition Rank Sandwich (`96X §6`):** `max(P_2(T), P_3(T)) ≤ P_6(T) ≤ P_2(T) + P_3(T)`. -/
theorem tensorPRank_zmod6_sandwich {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (T : CoordTensor (ZMod 6) k n) :
    max (tensorPRank (redTensor red2 T)) (tensorPRank (redTensor red3 T)) ≤ tensorPRank T ∧
    tensorPRank T ≤ tensorPRank (redTensor red2 T) + tensorPRank (redTensor red3 T) := by
  have hk1 : 1 ≤ k := by omega
  constructor
  · obtain ⟨c, hsum, hc⟩ := (hasTensorPRank_iff_exists_cutProfile hk1 T _).mp
      (hasTensorPRank_tensorPRank hk T)
    have ⟨hc2, hc3⟩ := (hasCutProfile_zmod6_iff hk1 T c).mp hc
    exact max_le
      (tensorPRank_le_of_hasTensorPRank ((hasTensorPRank_iff_exists_cutProfile hk1 _ _).mpr ⟨c, hsum, hc2⟩))
      (tensorPRank_le_of_hasTensorPRank ((hasTensorPRank_iff_exists_cutProfile hk1 _ _).mpr ⟨c, hsum, hc3⟩))
  · obtain ⟨c₂, hsum₂, hc₂⟩ := (hasTensorPRank_iff_exists_cutProfile hk1 _ _).mp
      (hasTensorPRank_tensorPRank hk (redTensor red2 T))
    obtain ⟨c₃, hsum₃, hc₃⟩ := (hasTensorPRank_iff_exists_cutProfile hk1 _ _).mp
      (hasTensorPRank_tensorPRank hk (redTensor red3 T))
    let c : NormCut k hk1 → ℕ := fun S => c₂ S + c₃ S
    have hsum : (∑ S, c S) = tensorPRank (redTensor red2 T) + tensorPRank (redTensor red3 T) := by
      simp only [c, Finset.sum_add_distrib, hsum₂, hsum₃]
    have hc2' : HasCutProfile hk1 (redTensor red2 T) c := hasCutProfile_mono hk1 hc₂ (fun S => Nat.le_add_right _ _)
    have hc3' : HasCutProfile hk1 (redTensor red3 T) c := hasCutProfile_mono hk1 hc₃ (fun S => Nat.le_add_left _ _)
    have hc6 : HasCutProfile hk1 T c := (hasCutProfile_zmod6_iff hk1 T c).mpr ⟨hc2', hc3'⟩
    exact tensorPRank_le_of_hasTensorPRank ((hasTensorPRank_iff_exists_cutProfile hk1 T _).mpr ⟨c, hsum, hc6⟩)

/-- Restriction preserves cut profiles (hence `RestrictsTo T S → P(S) ≤ P(T)`). -/
theorem hasCutProfile_restrictsTo {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {n m : Fin k → ℕ} {T : CoordTensor R k n} {S : CoordTensor R k m}
    (hrest : RestrictsTo T S) {c : NormCut k hk → ℕ} (hc : HasCutProfile hk T c) :
    HasCutProfile hk S c := by
  rcases hrest with ⟨A, hA⟩
  rcases hc with ⟨slices, hslices⟩
  refine ⟨fun U t =>
      ⟨fun x => ∑ a : (∀ i : U.1, Fin (n i.1)),
          (slices U t).left a * ∏ i : U.1, A i.1 (x i) (a i),
       fun y => ∑ b : (∀ i : {j : Fin k // j ∉ U.1}, Fin (n i.1)),
          (slices U t).right b * ∏ i : {j : Fin k // j ∉ U.1}, A i.1 (y i) (b i)⟩,
    fun β => ?_⟩
  rw [hA β]
  simp_rw [hslices, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [SliceOfCut.eval]
  rw [Finset.sum_mul_sum]
  -- Bijection `(∀ i : Fin k, Fin (n i)) ≃ (∀ i : U.1, Fin (n i.1)) × (∀ i : {j // j ∉ U.1}, Fin (n i.1))`
  let splitDom : (∀ i : Fin k, Fin (n i)) ≃
      (∀ i : U.1, Fin (n i.1)) × (∀ i : {j : Fin k // j ∉ U.1}, Fin (n i.1)) :=
    { toFun := fun α => (fun i => α i.1, fun i => α i.1)
      invFun := fun p i => if h : i ∈ U.1 then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun α => by funext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨a, b⟩ => by ext i <;> simp [i.2] }
  rw [← Equiv.sum_comp splitDom.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hprod_split :
      (∏ i : Fin k, A i (β i) (splitDom.symm (a, b) i)) =
      (∏ i : U.1, A i.1 (β i.1) (a i)) *
      (∏ i : {j : Fin k // j ∉ U.1}, A i.1 (β i.1) (b i)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => i ∈ U.1)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_coe_sort U.1]
      refine Finset.prod_congr rfl fun i _ => by simp [splitDom, i.2]
    · rw [← Finset.prod_coe_sort (Finset.univ.filter (fun i : Fin k => i ∉ U.1))]
      refine Finset.prod_bij (fun i _ => ⟨i.1, (Finset.mem_filter.mp i.2).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨i₁, _⟩ _ ⟨i₂, _⟩ _ h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
        (fun j _ => ⟨⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by
          have hnot : i.1 ∉ U.1 := (Finset.mem_filter.mp i.2).2
          simp [splitDom, hnot])
  have hleft : (fun i : U.1 => splitDom.symm (a, b) i.1) = a := by
    funext i; simp [splitDom, i.2]
  have hright : (fun i : {j : Fin k // j ∉ U.1} => splitDom.symm (a, b) i.1) = b := by
    funext i; simp [splitDom, i.2]
  rw [hleft, hright, hprod_split]
  ring

theorem tensorPRank_le_of_restrictsTo {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    {n m : Fin k → ℕ} {T : CoordTensor R k n} {S : CoordTensor R k m}
    (hrest : RestrictsTo T S) : tensorPRank S ≤ tensorPRank T := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨c, hsum, hc⟩ := (hasTensorPRank_iff_exists_cutProfile hk1 T _).mp
    (hasTensorPRank_tensorPRank hk T)
  exact tensorPRank_le_of_hasTensorPRank
    ((hasTensorPRank_iff_exists_cutProfile hk1 S _).mpr ⟨c, hsum, hasCutProfile_restrictsTo hk1 hrest hc⟩)

/-- Direct sum of two cut profiles sums the cut counts componentwise. -/
theorem hasCutProfile_directSum {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {n m : Fin k → ℕ} {T : CoordTensor R k n} {S : CoordTensor R k m}
    {c₁ c₂ : NormCut k hk → ℕ}
    (h₁ : HasCutProfile hk T c₁) (h₂ : HasCutProfile hk S c₂) :
    HasCutProfile hk (tensorDirectSum T S) (fun U => c₁ U + c₂ U) := by
  rcases h₁ with ⟨s₁, hs₁⟩
  rcases h₂ with ⟨s₂, hs₂⟩
  let sl : ∀ U : NormCut k hk, Fin (c₁ U + c₂ U) → SliceOfCut R k (fun i => n i + m i) U.1 := fun U t =>
    if ht : t.1 < c₁ U then
      ⟨fun x => if hx : ∀ i : U.1, (x i).1 < n i.1 then
          (s₁ U ⟨t.1, ht⟩).left (fun i => ⟨(x i).1, hx i⟩) else 0,
       fun y => if hy : ∀ i : {j : Fin k // j ∉ U.1}, (y i).1 < n i.1 then
          (s₁ U ⟨t.1, ht⟩).right (fun i => ⟨(y i).1, hy i⟩) else 0⟩
    else
      ⟨fun x => if hx : ∀ i : U.1, n i.1 ≤ (x i).1 then
          (s₂ U ⟨t.1 - c₁ U, by have := t.2; omega⟩).left
            (fun i => ⟨(x i).1 - n i.1, by have hlt : (x i).1 < n i.1 + m i.1 := (x i).2; have hge := hx i; omega⟩) else 0,
       fun y => if hy : ∀ i : {j : Fin k // j ∉ U.1}, n i.1 ≤ (y i).1 then
          (s₂ U ⟨t.1 - c₁ U, by have := t.2; omega⟩).right
            (fun i => ⟨(y i).1 - n i.1, by have hlt : (y i).1 < n i.1 + m i.1 := (y i).2; have hge := hy i; omega⟩) else 0⟩
  refine ⟨sl, fun α => ?_⟩
  have hsplit_sum : ∀ U : NormCut k hk,
      (∑ t : Fin (c₁ U + c₂ U), (sl U t).eval α) =
      (if h1 : ∀ i : Fin k, (α i).1 < n i then
        ∑ t : Fin (c₁ U), (s₁ U t).eval (fun i => ⟨(α i).1, h1 i⟩)
      else 0) +
      (if h2 : ∀ i : Fin k, n i ≤ (α i).1 then
        ∑ t : Fin (c₂ U), (s₂ U t).eval (fun i => ⟨(α i).1 - n i, by
          have hlt : (α i).1 < n i + m i := (α i).2; have hge := h2 i; omega⟩)
      else 0) := fun U => by
    rw [Fin.sum_univ_add]
    congr 1
    · split_ifs with h1
      · refine Finset.sum_congr rfl fun t _ => ?_
        have ht : (Fin.castAdd (c₂ U) t).1 < c₁ U := t.2
        have hx : ∀ i : U.1, (α i.1).1 < n i.1 := fun i => h1 i.1
        have hy : ∀ i : {j : Fin k // j ∉ U.1}, (α i.1).1 < n i.1 := fun i => h1 i.1
        dsimp only [sl]
        rw [dite_eq_left ht]
        simp only [SliceOfCut.eval]
        rw [dite_eq_left hx, dite_eq_left hy]
        rfl
      · refine Finset.sum_eq_zero fun t _ => ?_
        have ht : (Fin.castAdd (c₂ U) t).1 < c₁ U := t.2
        dsimp only [sl]
        rw [dite_eq_left ht]
        simp only [SliceOfCut.eval]
        split_ifs with hx hy
        · exact False.elim (h1 fun i => by by_cases hi : i ∈ U.1; exact hx ⟨i, hi⟩; exact hy ⟨i, hi⟩)
        · simp
        · simp
        · simp
    · split_ifs with h2
      · refine Finset.sum_congr rfl fun t _ => ?_
        have ht : ¬ (Fin.natAdd (c₁ U) t).1 < c₁ U := by simp
        have hx : ∀ i : U.1, n i.1 ≤ (α i.1).1 := fun i => h2 i.1
        have hy : ∀ i : {j : Fin k // j ∉ U.1}, n i.1 ≤ (α i.1).1 := fun i => h2 i.1
        dsimp only [sl]
        rw [dite_eq_right ht]
        simp only [SliceOfCut.eval]
        rw [dite_eq_left hx, dite_eq_left hy]
        have hidx : (⟨(Fin.natAdd (c₁ U) t).1 - c₁ U, by have := (Fin.natAdd (c₁ U) t).2; omega⟩ : Fin (c₂ U)) = t := by
          apply Fin.ext; simp
        rw [hidx]
      · refine Finset.sum_eq_zero fun t _ => ?_
        have ht : ¬ (Fin.natAdd (c₁ U) t).1 < c₁ U := by simp
        dsimp only [sl]
        rw [dite_eq_right ht]
        simp only [SliceOfCut.eval]
        split_ifs with hx hy
        · exact False.elim (h2 fun i => by by_cases hi : i ∈ U.1; exact hx ⟨i, hi⟩; exact hy ⟨i, hi⟩)
        · simp
        · simp
        · simp
  simp_rw [hsplit_sum]
  rw [Finset.sum_add_distrib]
  by_cases h1 : ∀ i : Fin k, (α i).1 < n i
  · have hnot2 : ¬ ∀ i : Fin k, n i ≤ (α i).1 := fun h => by
      have := h1 ⟨0, hk⟩; have := h ⟨0, hk⟩; omega
    rw [tensorDirectSum, dite_eq_left h1, hs₁]
    simp only [dite_eq_left h1, dite_eq_right hnot2, Finset.sum_const_zero, add_zero]
  · by_cases h2 : ∀ i : Fin k, n i ≤ (α i).1
    · rw [tensorDirectSum, dite_eq_right h1, dite_eq_left h2, hs₂]
      simp only [dite_eq_right h1, dite_eq_left h2, Finset.sum_const_zero, zero_add]
    · rw [tensorDirectSum, dite_eq_right h1, dite_eq_right h2]
      simp only [dite_eq_right h1, dite_eq_right h2, Finset.sum_const_zero, add_zero]

/-- Convert a `(d + 1)`-leg coordinate tensor into a `d`-input multilinear tensor table (last leg = output). -/
def toMMapTensor {R : Type*} [CommRing R] {d : ℕ} {n : Fin (d + 1) → ℕ}
    (T : CoordTensor R (d + 1) n) :
    (∀ i : Fin d, Fin (n i.castSucc)) → Fin (n (Fin.last d)) → R :=
  fun α c => T (Fin.snoc α c)

/-- **Exact Bridge Between Cut-Indexed `tensorPRank` and Part-I `partitionRank (coordMMap)`:**
For any `(d + 1)`-leg tensor (`d ≥ 1`) over a commutative ring `R`, `HasTensorPRank T P` holds
if and only if `HasPartitionRank (coordMMap R (toMMapTensor T)) P` holds! -/
theorem hasTensorPRank_iff_hasPartitionRank_coordMMap {R : Type*} [CommRing R]
    {d : ℕ} {n : Fin (d + 1) → ℕ} (T : CoordTensor R (d + 1) n) (P : ℕ) :
    HasTensorPRank T P ↔ HasPartitionRank (coordMMap R (toMMapTensor T)) P := by
  classical
  constructor
  · rintro ⟨slices, hslices⟩
    -- Orient every slice so `Fin.last d` is NOT in its cut `U_t`
    let orient : Fin P → Σ U : Finset (Fin (d + 1)), SliceOfCut R (d + 1) n U := fun t =>
      if Fin.last d ∈ (slices t).cut.1 then ⟨(slices t).cut.1ᶜ, (slices t).slice.flip⟩
      else ⟨(slices t).cut.1, (slices t).slice⟩
    let U_of : Fin P → Finset (Fin (d + 1)) := fun t => (orient t).1
    let sl_of : ∀ t : Fin P, SliceOfCut R (d + 1) n (U_of t) := fun t => (orient t).2
    have hU_not_last : ∀ t, Fin.last d ∉ U_of t := fun t => by
      dsimp only [U_of, orient]; split_ifs with h
      · exact Finset.mem_compl.not.mpr (not_not.mpr h)
      · exact h
    have hU_nonempty : ∀ t, (U_of t).Nonempty := fun t => by
      dsimp only [U_of, orient]; split_ifs with h
      · by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
        exact (slices t).cut.2.2 hempty
      · exact (slices t).cut.2.1
    have heval_of : ∀ t α, (sl_of t).eval α = (slices t).slice.eval α := fun t α => by
      have hsd : ∀ {p : Prop} [Decidable p]
          {a b : Σ U : Finset (Fin (d + 1)), SliceOfCut R (d + 1) n U},
          (if p then a else b).2.eval α = if p then a.2.eval α else b.2.eval α := by
        intro p _ a b
        by_cases hp : p
        · simp only [hp, ↓reduceIte]
          exact congrArg (fun x : Σ U : Finset (Fin (d + 1)), SliceOfCut R (d + 1) n U => x.2.eval α) (by simp [hp])
        · simp only [hp, ↓reduceIte]
          exact congrArg (fun x : Σ U : Finset (Fin (d + 1)), SliceOfCut R (d + 1) n U => x.2.eval α) (by simp [hp])
      change (orient t).2.eval α = (slices t).slice.eval α
      dsimp only [orient]
      rw [hsd]
      split_ifs
      · exact SliceOfCut.eval_flip (slices t).slice α
      · rfl
    let S_of : Fin P → Finset (Fin d) := fun t =>
      Finset.univ.filter (fun i : Fin d => i.castSucc ∈ U_of t)
    have hS_ne : ∀ t, (S_of t).Nonempty := fun t => by
      rcases hU_nonempty t with ⟨x, hx⟩
      have hne_last : x ≠ Fin.last d := fun heq => hU_not_last t (heq ▸ hx)
      refine ⟨x.castPred hne_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [Fin.castSucc_castPred, hx]
    -- Bijection `U_of t ≃ S_of t` and `{j : Fin (d+1) // j ∉ U_of t} ≃ {i : Fin d // i ∉ S_of t} ⊕ Unit`
    let mkTerm : Fin P → PartitionTerm R (fun i : Fin d => Fin (n i.castSucc) → R)
        (Fin (n (Fin.last d)) → R) := fun t =>
      { S := S_of t
        S_nonempty := hS_ne t
        scalar :=
          { toFun := fun x =>
              ∑ a : (∀ i : S_of t, Fin (n i.1.castSucc)),
                (sl_of t).left (fun j =>
                  have hne : j.1 ≠ Fin.last d := fun h => hU_not_last t (h ▸ j.2)
                  have hmem : j.1.castPred hne ∈ S_of t :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.castSucc_castPred, j.2]⟩
                  have hcast : (j.1.castPred hne).castSucc = j.1 := Fin.castSucc_castPred j.1 hne
                  hcast ▸ a ⟨j.1.castPred hne, hmem⟩) *
                ∏ i : S_of t, x i (a i)
            map_update_add' := fun x i v₁ v₂ => by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hp : ∀ v : Fin (n i.1.castSucc) → R,
                  (∏ j : S_of t, Function.update x i v j (a j)) =
                  v (a i) * ∏ j ∈ Finset.univ.erase i, x j (a j) := fun v => by
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
                congr 1
                refine Finset.prod_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
              rw [hp (v₁ + v₂), hp v₁, hp v₂, Pi.add_apply]; ring
            map_update_smul' := fun x i s v => by
              simp only [smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hp : ∀ u : Fin (n i.1.castSucc) → R,
                  (∏ j : S_of t, Function.update x i u j (a j)) =
                  u (a i) * ∏ j ∈ Finset.univ.erase i, x j (a j) := fun u => by
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
                congr 1
                refine Finset.prod_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
              rw [hp (s • v), hp v, Pi.smul_apply, smul_eq_mul]; ring }
        vec :=
          { toFun := fun x c =>
              ∑ b : (∀ i : {i : Fin d // i ∉ S_of t}, Fin (n i.1.castSucc)),
                (sl_of t).right (fun j =>
                  if hlast : j.1 = Fin.last d then hlast ▸ c
                  else
                    have hmem : j.1.castPred hlast ∉ S_of t := by
                      intro hm
                      have hm' := (Finset.mem_filter.mp hm).2
                      rw [Fin.castSucc_castPred] at hm'
                      exact j.2 hm'
                    have hcast : (j.1.castPred hlast).castSucc = j.1 := Fin.castSucc_castPred j.1 hlast
                    hcast ▸ b ⟨j.1.castPred hlast, hmem⟩) *
                ∏ i : {i : Fin d // i ∉ S_of t}, x i (b i)
            map_update_add' := fun x i v₁ v₂ => by
              funext c
              simp only [Pi.add_apply, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hp : ∀ v : Fin (n i.1.castSucc) → R,
                  (∏ j : {i : Fin d // i ∉ S_of t}, Function.update x i v j (b j)) =
                  v (b i) * ∏ j ∈ Finset.univ.erase i, x j (b j) := fun v => by
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
                congr 1
                refine Finset.prod_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
              rw [hp (v₁ + v₂), hp v₁, hp v₂, Pi.add_apply]; ring
            map_update_smul' := fun x i s v => by
              funext c
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hp : ∀ u : Fin (n i.1.castSucc) → R,
                  (∏ j : {i : Fin d // i ∉ S_of t}, Function.update x i u j (b j)) =
                  u (b i) * ∏ j ∈ Finset.univ.erase i, x j (b j) := fun u => by
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
                congr 1
                refine Finset.prod_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
              rw [hp (s • v), hp v, Pi.smul_apply, smul_eq_mul]; ring } }
    refine ⟨mkTerm, ?_⟩
    ext x c
    simp only [coordMMap, toMMapTensor, MultilinearMap.coe_mk, FunLike.coe_sum,
      Finset.sum_apply, PartitionTerm.toMultilinearMap, Pi.smul_apply, smul_eq_mul]
    simp_rw [hslices, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [mkTerm, MultilinearMap.coe_mk]
    rw [Finset.sum_mul_sum]
    let splitD : (∀ i : Fin d, Fin (n i.castSucc)) ≃
        (∀ i : S_of t, Fin (n i.1.castSucc)) × (∀ i : {i : Fin d // i ∉ S_of t}, Fin (n i.1.castSucc)) :=
      { toFun := fun α => (fun i => α i.1, fun i => α i.1)
        invFun := fun p i => if h : i ∈ S_of t then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
        left_inv := fun α => by funext i; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨a, b⟩ => by ext i <;> simp [i.2] }
    rw [← Equiv.sum_comp splitD.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← heval_of t (Fin.snoc (α := fun i : Fin (d + 1) => Fin (n i)) (splitD.symm (a, b)) c)]
    simp only [SliceOfCut.eval]
    have hL : (fun j : U_of t =>
          Fin.snoc (α := fun i : Fin (d + 1) => Fin (n i)) (splitD.symm (a, b)) c j.1) =
        (fun j : U_of t =>
          have hne : j.1 ≠ Fin.last d := fun h => hU_not_last t (h ▸ j.2)
          have hmem : j.1.castPred hne ∈ S_of t :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.castSucc_castPred, j.2]⟩
          have hcast : (j.1.castPred hne).castSucc = j.1 := Fin.castSucc_castPred j.1 hne
          hcast ▸ a ⟨j.1.castPred hne, hmem⟩) := by
      funext ⟨jv, hj⟩
      refine Fin.lastCases (fun hj => False.elim (hU_not_last t hj)) (fun i hi => ?_) jv hj
      have hmem : i ∈ S_of t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp [Fin.snoc_castSucc, Fin.castPred_castSucc, splitD, hmem]
    have hR : (fun j : {j : Fin (d + 1) // j ∉ U_of t} =>
          Fin.snoc (α := fun i : Fin (d + 1) => Fin (n i)) (splitD.symm (a, b)) c j.1) =
        (fun j : {j : Fin (d + 1) // j ∉ U_of t} =>
          if hlast : j.1 = Fin.last d then hlast ▸ c
          else
            have hmem : j.1.castPred hlast ∉ S_of t := by
              intro hm; have hm' := (Finset.mem_filter.mp hm).2
              rw [Fin.castSucc_castPred] at hm'; exact j.2 hm'
            have hcast : (j.1.castPred hlast).castSucc = j.1 := Fin.castSucc_castPred j.1 hlast
            hcast ▸ b ⟨j.1.castPred hlast, hmem⟩) := by
      funext ⟨jv, hj⟩
      refine Fin.lastCases (fun _ => by simp [Fin.snoc_last]) (fun i hi => ?_) jv hj
      have hne : i.castSucc ≠ Fin.last d := Fin.castSucc_ne_last i
      have hmem : i ∉ S_of t := fun hm => hi (Finset.mem_filter.mp hm).2
      simp [hne, Fin.snoc_castSucc, Fin.castPred_castSucc, splitD, hmem]
    have hprod_split :
        (∏ i : Fin d, x i (splitD.symm (a, b) i)) =
        (∏ i : S_of t, x i.1 (a i)) *
        (∏ i : {i : Fin d // i ∉ S_of t}, x i.1 (b i)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => i ∈ S_of t)]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_coe_sort (S_of t)]
        refine Finset.prod_congr rfl fun i _ => by simp [splitD, i.2]
      · rw [← Finset.prod_coe_sort (Finset.univ.filter (fun i : Fin d => i ∉ S_of t))]
        refine Finset.prod_bij (fun i _ => ⟨i.1, (Finset.mem_filter.mp i.2).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun ⟨i₁, _⟩ _ ⟨i₂, _⟩ _ h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
          (fun j _ => ⟨⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by
            have hnot : i.1 ∉ S_of t := (Finset.mem_filter.mp i.2).2
            simp [splitD, hnot])
    rw [hL, hR, hprod_split]
    ring
  · rintro ⟨terms, hterms⟩
    let cut_of : Fin P → ProperCut (d + 1) := fun t =>
      ⟨(terms t).S.map Fin.castSuccEmb,
       (terms t).S_nonempty.map,
       fun h => by
         have hmem : Fin.last d ∈ (terms t).S.map Fin.castSuccEmb := h ▸ Finset.mem_univ _
         rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
         exact Fin.castSucc_ne_last i hi⟩
    refine ⟨fun t =>
        ⟨cut_of t,
         ⟨fun a => (terms t).scalar (fun i =>
            Pi.single (a ⟨i.1.castSucc, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩) (1 : R)),
          fun b => (terms t).vec (fun i =>
            have hnot : i.1.castSucc ∉ (cut_of t).1 := fun hm => by
              rcases Finset.mem_map.mp hm with ⟨j, hj, heq⟩
              exact i.2 (Fin.castSucc_injective d heq ▸ hj)
            Pi.single (b ⟨i.1.castSucc, hnot⟩) (1 : R))
            (b ⟨Fin.last d, fun hm => by
              rcases Finset.mem_map.mp hm with ⟨j, _, heq⟩
              exact Fin.castSucc_ne_last j heq⟩)⟩⟩,
      fun α => ?_⟩
    let x_α : ∀ i : Fin d, Fin (n i.castSucc) → R := fun i => Pi.single (α i.castSucc) 1
    have heval := congrFun (congrFun (congrArg DFunLike.coe hterms) x_α) (α (Fin.last d))
    have hlhs : coordMMap R (toMMapTensor T) x_α (α (Fin.last d)) = T α := by
      simp only [coordMMap, toMMapTensor, MultilinearMap.coe_mk]
      let α_init : ∀ i : Fin d, Fin (n i.castSucc) := fun i => α i.castSucc
      rw [Finset.sum_eq_single α_init]
      · have hp : (∏ i : Fin d, x_α i (α_init i)) = 1 :=
          Finset.prod_eq_one fun i _ => by simp [x_α, α_init]
        rw [hp, mul_one]
        congr 1; funext j
        exact Fin.lastCases (by simp) (fun i => by simp [α_init]) j
      · intro β _ hne
        have hex : ∃ i, β i ≠ α_init i := by
          by_contra h; push Not at h; exact hne (funext h)
        rcases hex with ⟨i, hi⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [x_α, α_init, hi]), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hlhs] at heval
    simpa [Finset.sum_apply, PartitionTerm.toMultilinearMap,
      SliceOfCut.eval, x_α] using heval

theorem tensorPRank_eq_partitionRank_coordMMap {R : Type*} [CommRing R]
    {d : ℕ} {n : Fin (d + 1) → ℕ} (T : CoordTensor R (d + 1) n) :
    tensorPRank T = partitionRank (coordMMap R (toMMapTensor T)) := by
  unfold tensorPRank partitionRank
  congr 1; ext P
  exact hasTensorPRank_iff_hasPartitionRank_coordMMap T P

/-- Bijection `(Σ q : Fin t, Fin (m q)) ≃ Fin (∑ q : Fin t, m q)` for `t`-fold direct sums. -/
noncomputable def sigmaFinEquiv {t : ℕ} (m : Fin t → ℕ) :
    (Σ q : Fin t, Fin (m q)) ≃ Fin (∑ q : Fin t, m q) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

/-- Indexed direct sum `⨁_{q < t} T_q` of `t` coordinate tensors of arity `k`. -/
noncomputable def tensorDirectSumFin {R : Type*} [CommRing R] {k t : ℕ}
    {n : Fin t → Fin k → ℕ} (Ts : ∀ q : Fin t, CoordTensor R k (n q)) :
    CoordTensor R k (fun i => ∑ q : Fin t, n q i) :=
  fun α => ∑ q : Fin t,
    if h : ∀ i : Fin k, ((sigmaFinEquiv (fun q' => n q' i)).symm (α i)).1 = q then
      Ts q (fun i => Eq.rec (motive := fun q' _ => Fin (n q' i))
        ((sigmaFinEquiv (fun q' => n q' i)).symm (α i)).2 (h i))
    else 0

theorem redTensor_tensorDirectSumFin {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k t : ℕ} {n : Fin t → Fin k → ℕ} (Ts : ∀ q : Fin t, CoordTensor R k (n q)) :
    redTensor φ (tensorDirectSumFin Ts) = tensorDirectSumFin (fun q => redTensor φ (Ts q)) := by
  funext α
  simp only [redTensor, tensorDirectSumFin, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- **Additivity of Analytic Rank on `tensorDirectSumFin` (`96X §6`):**
`r_F(⨁_{q < t} T_q) = ∑_{q < t} r_F(T_q)` over every finite field `F` (`d ≥ 1`). -/
theorem analyticRank_tensorDirectSumFin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d t : ℕ} (hd : 1 ≤ d) {n : Fin t → Fin (d + 1) → ℕ}
    (Ts : ∀ q : Fin t, CoordTensor F (d + 1) (n q)) :
    analyticRank F (coordMMap F (toMMapTensor (tensorDirectSumFin Ts))) =
      ∑ q : Fin t, analyticRank F (coordMMap F (toMMapTensor (Ts q))) := by
  classical
  -- Bijection on inputs and outputs splitting into `q`-indexed blocks
  let eIn : (∀ i : Fin d, Fin (∑ q : Fin t, n q i.castSucc) → F) ≃
      (∀ q : Fin t, ∀ i : Fin d, Fin (n q i.castSucc) → F) :=
    { toFun := fun x q i a => x i (sigmaFinEquiv (fun q' => n q' i.castSucc) ⟨q, a⟩)
      invFun := fun y i c =>
        let p := (sigmaFinEquiv (fun q' => n q' i.castSucc)).symm c
        y p.1 i p.2
      left_inv := fun x => by
        funext i c; dsimp only; rw [Sigma.eta, Equiv.apply_symm_apply]
      right_inv := fun y => by
        funext q i a; dsimp only; rw [Equiv.symm_apply_apply] }
  let eOut : (Fin (∑ q : Fin t, n q (Fin.last d)) → F) ≃
      (∀ q : Fin t, Fin (n q (Fin.last d)) → F) :=
    { toFun := fun v q c => v (sigmaFinEquiv (fun q' => n q' (Fin.last d)) ⟨q, c⟩)
      invFun := fun w c =>
        let p := (sigmaFinEquiv (fun q' => n q' (Fin.last d))).symm c
        w p.1 p.2
      left_inv := fun v => by funext c; dsimp only; rw [Sigma.eta, Equiv.apply_symm_apply]
      right_inv := fun w => by funext q c; dsimp only; rw [Equiv.symm_apply_apply] }
  have hcomp : ∀ x, eOut (coordMMap F (toMMapTensor (tensorDirectSumFin Ts)) x) =
      fun q => coordMMap F (toMMapTensor (Ts q)) (eIn x q) := fun x => by
    funext q c
    simp only [eOut, eIn, Equiv.coe_fn_mk, coordMMap, toMMapTensor, MultilinearMap.coe_mk,
      tensorDirectSumFin]
    have hcast_eq : ∀ {m : Fin t → ℕ} {x₁ x₂ : Fin (∑ q'', m q'')} (hxy : x₁ = x₂)
        (hx₁ : ((sigmaFinEquiv m).symm x₁).1 = q) (hx₂ : ((sigmaFinEquiv m).symm x₂).1 = q),
        Eq.rec (motive := fun q'' _ => Fin (m q'')) ((sigmaFinEquiv m).symm x₁).2 hx₁ =
        Eq.rec (motive := fun q'' _ => Fin (m q'')) ((sigmaFinEquiv m).symm x₂).2 hx₂ := by
      intro m x₁ x₂ hxy; subst hxy; intro _ _; rfl
    have hsigma_rec : ∀ {m : Fin t → ℕ} (p : Σ q'', Fin (m q'')) (hp : p.1 = q),
        (⟨q, Eq.rec (motive := fun q'' _ => Fin (m q'')) p.2 hp⟩ : Σ q'', Fin (m q'')) = p := by
      rintro m ⟨q', a'⟩ hp; dsimp only at hp; subst hp; rfl
    have hcast_mk : ∀ {m : Fin t → ℕ} (a₀ : Fin (m q))
        (hx : ((sigmaFinEquiv m).symm (sigmaFinEquiv m ⟨q, a₀⟩)).1 = q),
        Eq.rec (motive := fun q'' _ => Fin (m q''))
          ((sigmaFinEquiv m).symm (sigmaFinEquiv m ⟨q, a₀⟩)).2 hx = a₀ := by
      intro m a₀ hx
      have h1 := hsigma_rec ((sigmaFinEquiv m).symm (sigmaFinEquiv m ⟨q, a₀⟩)) hx
      have h2 := h1.trans (Equiv.symm_apply_apply (sigmaFinEquiv m) ⟨q, a₀⟩)
      exact eq_of_heq (Sigma.mk.inj h2).2
    have hsigma_eq : ∀ {m : Fin t → ℕ} (y : Fin (∑ q'', m q'')) (hy : ((sigmaFinEquiv m).symm y).1 = q),
        sigmaFinEquiv m ⟨q, Eq.rec (motive := fun q'' _ => Fin (m q'')) ((sigmaFinEquiv m).symm y).2 hy⟩ = y := by
      intro m y hy
      rw [hsigma_rec ((sigmaFinEquiv m).symm y) hy, Equiv.apply_symm_apply]
    have hinner : ∀ α : (∀ i : Fin d, Fin (∑ q' : Fin t, n q' i.castSucc)),
        (∑ q' : Fin t,
          if h : ∀ i : Fin (d + 1),
              ((sigmaFinEquiv (fun q'' => n q'' i)).symm
                (Fin.snoc (α := fun i : Fin (d + 1) => Fin (∑ q'' : Fin t, n q'' i))
                  α (sigmaFinEquiv (fun q'' => n q'' (Fin.last d)) ⟨q, c⟩) i)).1 = q' then
            Ts q' (fun i => Eq.rec (motive := fun q'' _ => Fin (n q'' i))
              ((sigmaFinEquiv (fun q'' => n q'' i)).symm
                (Fin.snoc (α := fun i : Fin (d + 1) => Fin (∑ q'' : Fin t, n q'' i))
                  α (sigmaFinEquiv (fun q'' => n q'' (Fin.last d)) ⟨q, c⟩) i)).2 (h i))
          else 0) =
        if h : ∀ i : Fin d, ((sigmaFinEquiv (fun q'' => n q'' i.castSucc)).symm (α i)).1 = q then
          Ts q (Fin.snoc (α := fun i : Fin (d + 1) => Fin (n q i))
            (fun i : Fin d => Eq.rec (motive := fun q'' _ => Fin (n q'' i.castSucc))
              ((sigmaFinEquiv (fun q'' => n q'' i.castSucc)).symm (α i)).2 (h i)) c)
        else 0 := fun α => by
      rw [Finset.sum_eq_single q]
      · by_cases hinit : ∀ i : Fin d, ((sigmaFinEquiv (fun q'' => n q'' i.castSucc)).symm (α i)).1 = q
        · have hfull : ∀ i : Fin (d + 1),
              ((sigmaFinEquiv (fun q'' => n q'' i)).symm
                (Fin.snoc (α := fun i : Fin (d + 1) => Fin (∑ q'' : Fin t, n q'' i))
                  α (sigmaFinEquiv (fun q'' => n q'' (Fin.last d)) ⟨q, c⟩) i)).1 = q := fun j =>
            Fin.lastCases
              (by rw [Fin.snoc_last, Equiv.symm_apply_apply])
              (fun i => by rw [Fin.snoc_castSucc]; exact hinit i) j
          rw [dite_eq_left hfull, dite_eq_left hinit]
          congr 1
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · conv_rhs => rw [Fin.snoc_last]
            exact (hcast_eq (Fin.snoc_last _ _) (hfull (Fin.last d))
              (by rw [Equiv.symm_apply_apply])).trans (hcast_mk (m := fun q'' => n q'' (Fin.last d)) c _)
          · conv_rhs => rw [Fin.snoc_castSucc]
            exact hcast_eq (Fin.snoc_castSucc _ _ i) (hfull i.castSucc) (hinit i)
        · have hnotfull : ¬ ∀ i : Fin (d + 1),
              ((sigmaFinEquiv (fun q'' => n q'' i)).symm
                (Fin.snoc (α := fun i : Fin (d + 1) => Fin (∑ q'' : Fin t, n q'' i))
                  α (sigmaFinEquiv (fun q'' => n q'' (Fin.last d)) ⟨q, c⟩) i)).1 = q := fun hf =>
            hinit fun i => by simpa [Fin.snoc_castSucc] using hf i.castSucc
          rw [dite_eq_right hnotfull, dite_eq_right hinit]
      · intro q' _ hne
        have hnot : ¬ ∀ i : Fin (d + 1),
            ((sigmaFinEquiv (fun q'' => n q'' i)).symm
              (Fin.snoc (α := fun i : Fin (d + 1) => Fin (∑ q'' : Fin t, n q'' i))
                α (sigmaFinEquiv (fun q'' => n q'' (Fin.last d)) ⟨q, c⟩) i)).1 = q' := by
          intro h
          have hl := h (Fin.last d)
          rw [Fin.snoc_last, Equiv.symm_apply_apply] at hl
          exact hne hl.symm
        rw [dite_eq_right hnot]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hinner]
    -- Restrict the sum over `α` to tuples with all block indices equal to `q`
    let embed : (∀ i : Fin d, Fin (n q i.castSucc)) →
        (∀ i : Fin d, Fin (∑ q' : Fin t, n q' i.castSucc)) :=
      fun a i => sigmaFinEquiv (fun q' => n q' i.castSucc) ⟨q, a i⟩
    have hinj : Function.Injective embed := fun a₁ a₂ heq => funext fun i => by
      have hi := congrFun heq i
      have hpair := (sigmaFinEquiv (fun q' => n q' i.castSucc)).injective hi
      simpa using hpair
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))]
    · rw [Finset.sum_image (fun a₁ _ a₂ _ h => hinj h)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hq : ∀ i : Fin d, ((sigmaFinEquiv (fun q'' => n q'' i.castSucc)).symm (embed a i)).1 = q :=
        fun i => by simp [embed]
      rw [dite_eq_left hq]
      congr 1
      congr 1
      funext j
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun i => ?_) j
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hcast_mk (m := fun q'' => n q'' i.castSucc) (a i) (hq i)
    · intro α _ hnot
      have hnotq : ¬ ∀ i : Fin d, ((sigmaFinEquiv (fun q'' => n q'' i.castSucc)).symm (α i)).1 = q := by
        intro hq
        apply hnot
        rw [Finset.mem_image]
        refine ⟨fun i => Eq.rec (motive := fun q'' _ => Fin (n q'' i.castSucc))
            ((sigmaFinEquiv (fun q'' => n q'' i.castSucc)).symm (α i)).2 (hq i),
          Finset.mem_univ _, ?_⟩
        funext i
        exact hsigma_eq (α i) (hq i)
      rw [dite_eq_right hnotq, zero_mul]
  have hzero : zeroProb (coordMMap F (toMMapTensor (tensorDirectSumFin Ts))) =
      zeroProb (fun y : ∀ q : Fin t, ∀ i : Fin d, Fin (n q i.castSucc) → F =>
        fun q => coordMMap F (toMMapTensor (Ts q)) (y q)) := by
    unfold zeroProb
    have hcard_dom : Fintype.card (∀ i : Fin d, Fin (∑ q : Fin t, n q i.castSucc) → F) =
        Fintype.card (∀ q : Fin t, ∀ i : Fin d, Fin (n q i.castSucc) → F) :=
      Fintype.card_congr eIn
    have hcard_filt :
        (Finset.univ.filter fun x => coordMMap F (toMMapTensor (tensorDirectSumFin Ts)) x = 0).card =
        (Finset.univ.filter fun y : ∀ q : Fin t, ∀ i : Fin d, Fin (n q i.castSucc) → F =>
          (fun q => coordMMap F (toMMapTensor (Ts q)) (y q)) = 0).card := by
      refine Finset.card_bij (fun x _ => eIn x) ?_ (fun _ _ _ _ h => eIn.injective h) ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← hcomp x, hx]
        funext q c; simp [eOut]
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨eIn.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eIn.apply_symm_apply y⟩
        apply eOut.injective
        rw [hcomp (eIn.symm y), eIn.apply_symm_apply, hy]
        funext q c; simp [eOut]
    rw [hcard_dom, hcard_filt]
  unfold analyticRank
  rw [hzero]
  exact analyticRank_piDirectSum (fun q => coordMMap F (toMMapTensor (Ts q)))
    (fun q => zeroProb_multilinear_pos hd _)

/-- **Direct-Sum Partition-Rank Lower Bound over `ZMod 6` (`96X §6`):**
Combining the `ZMod 6` CRT sandwich (`max(P_2, P_3) ≤ P_6 ≤ P_2 + P_3`), Part I's `r ≤ P` and
direct-sum additivity of analytic rank, and the Part III single-exponential constant `C = 390 · 9^d`,
we obtain `P_6(⨁_q T_q) ≥ (∑_q P_6(T_q)) / (780 · 9^d)`! -/
theorem tensorPRank_zmod6_directSum_ge {d t : ℕ} (hd : 2 ≤ d)
    {n : Fin t → Fin (d + 1) → ℕ} (Ts : ∀ q : Fin t, CoordTensor (ZMod 6) (d + 1) (n q))
    (hbound2 : ∀ q : Fin t,
      (partitionRank (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (Ts q)))) : ℝ) ≤
        390 * (9 : ℝ) ^ d *
          analyticRank (ZMod 2) (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (Ts q)))))
    (hbound3 : ∀ q : Fin t,
      (partitionRank (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (Ts q)))) : ℝ) ≤
        390 * (9 : ℝ) ^ d *
          analyticRank (ZMod 3) (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (Ts q))))) :
    (∑ q : Fin t, (tensorPRank (Ts q) : ℝ)) / (780 * (9 : ℝ) ^ d) ≤
      (tensorPRank (tensorDirectSumFin Ts) : ℝ) := by
  have hk2 : 2 ≤ d + 1 := by omega
  have hd1 : 1 ≤ d := by omega
  set C : ℝ := 390 * (9 : ℝ) ^ d
  have hC_pos : 0 < C := by positivity
  -- Step 1: `∑ P_6(T_q) ≤ ∑ P_2(T_q) + ∑ P_3(T_q) ≤ C * (r_2(⨁ T_q) + r_3(⨁ T_q))`
  have hsum_le : (∑ q : Fin t, (tensorPRank (Ts q) : ℝ)) ≤
      C * (analyticRank (ZMod 2) (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (tensorDirectSumFin Ts)))) +
           analyticRank (ZMod 3) (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (tensorDirectSumFin Ts))))) := by
    have h1 : ∀ q : Fin t, (tensorPRank (Ts q) : ℝ) ≤
        C * analyticRank (ZMod 2) (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (Ts q)))) +
        C * analyticRank (ZMod 3) (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (Ts q)))) := fun q => by
      have hs : (tensorPRank (Ts q) : ℝ) ≤
          (tensorPRank (redTensor red2 (Ts q)) : ℝ) + (tensorPRank (redTensor red3 (Ts q)) : ℝ) := by
        exact_mod_cast (tensorPRank_zmod6_sandwich hk2 (Ts q)).2
      rw [tensorPRank_eq_partitionRank_coordMMap (redTensor red2 (Ts q)),
        tensorPRank_eq_partitionRank_coordMMap (redTensor red3 (Ts q))] at hs
      have h2q := hbound2 q
      have h3q := hbound3 q
      dsimp only [C]
      linarith
    calc
      (∑ q : Fin t, (tensorPRank (Ts q) : ℝ))
        ≤ ∑ q : Fin t,
            (C * analyticRank (ZMod 2) (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (Ts q)))) +
             C * analyticRank (ZMod 3) (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (Ts q))))) :=
          Finset.sum_le_sum fun q _ => h1 q
      _ = C * (∑ q : Fin t, analyticRank (ZMod 2) (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (Ts q))))) +
          C * (∑ q : Fin t, analyticRank (ZMod 3) (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (Ts q))))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = C * (analyticRank (ZMod 2) (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (tensorDirectSumFin Ts)))) +
               analyticRank (ZMod 3) (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (tensorDirectSumFin Ts))))) := by
          rw [redTensor_tensorDirectSumFin, redTensor_tensorDirectSumFin,
            analyticRank_tensorDirectSumFin hd1, analyticRank_tensorDirectSumFin hd1]
          ring
  -- Step 2: `r_2(⨁) ≤ P_2(⨁) ≤ P_6(⨁)` and `r_3(⨁) ≤ P_3(⨁) ≤ P_6(⨁)`
  have hr2 : analyticRank (ZMod 2) (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (tensorDirectSumFin Ts)))) ≤
      (tensorPRank (tensorDirectSumFin Ts) : ℝ) := by
    have hex2 : ∃ P, HasPartitionRank (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (tensorDirectSumFin Ts)))) P := by
      obtain ⟨P, hP⟩ := hasTensorPRank_trivial hk2 (redTensor red2 (tensorDirectSumFin Ts))
      exact ⟨P, (hasTensorPRank_iff_hasPartitionRank_coordMMap _ P).mp hP⟩
    have hle := analyticRank_le_partitionRank _ hex2
    rw [← tensorPRank_eq_partitionRank_coordMMap] at hle
    have hsand : (tensorPRank (redTensor red2 (tensorDirectSumFin Ts)) : ℝ) ≤
        (tensorPRank (tensorDirectSumFin Ts) : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (tensorPRank_zmod6_sandwich hk2 (tensorDirectSumFin Ts)).1
    exact hle.trans hsand
  have hr3 : analyticRank (ZMod 3) (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (tensorDirectSumFin Ts)))) ≤
      (tensorPRank (tensorDirectSumFin Ts) : ℝ) := by
    have hex3 : ∃ P, HasPartitionRank (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (tensorDirectSumFin Ts)))) P := by
      obtain ⟨P, hP⟩ := hasTensorPRank_trivial hk2 (redTensor red3 (tensorDirectSumFin Ts))
      exact ⟨P, (hasTensorPRank_iff_hasPartitionRank_coordMMap _ P).mp hP⟩
    have hle := analyticRank_le_partitionRank _ hex3
    rw [← tensorPRank_eq_partitionRank_coordMMap] at hle
    have hsand : (tensorPRank (redTensor red3 (tensorDirectSumFin Ts)) : ℝ) ≤
        (tensorPRank (tensorDirectSumFin Ts) : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (tensorPRank_zmod6_sandwich hk2 (tensorDirectSumFin Ts)).1
    exact hle.trans hsand
  have h2C : 780 * (9 : ℝ) ^ d = 2 * C := by dsimp only [C]; ring
  rw [h2C, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C)]
  have hstep : C * (analyticRank (ZMod 2) (coordMMap (ZMod 2) (toMMapTensor (redTensor red2 (tensorDirectSumFin Ts)))) +
      analyticRank (ZMod 3) (coordMMap (ZMod 3) (toMMapTensor (redTensor red3 (tensorDirectSumFin Ts))))) ≤
      (tensorPRank (tensorDirectSumFin Ts) : ℝ) * (2 * C) := by
    nlinarith
  exact hsum_le.trans hstep

/-! ### 4E. Explicit Persistent Factor-2 Cut Gap at EVERY Tensor Power `u ≥ 1` (`96X §6`) -/

/-- The three canonical unordered cuts of `Fin 3` (`{0} | {1,2}`, `{1} | {0,2}`, `{2} | {0,1}`). -/
def cut0 : NormCut 3 (by omega) := ⟨{0}, by decide, by decide⟩
def cut1 : NormCut 3 (by omega) := ⟨{0, 2}, by decide, by decide⟩
def cut2 : NormCut 3 (by omega) := ⟨{0, 1}, by decide, by decide⟩

theorem normCut_fin3_univ :
    (Finset.univ : Finset (NormCut 3 (by omega))) = {cut0, cut1, cut2} := by
  have hall : ∀ S : Finset (Fin 3), (0 : Fin 3) ∈ S → S ≠ Finset.univ →
      S = ({0} : Finset (Fin 3)) ∨ S = {0, 2} ∨ S = {0, 1} := by decide
  ext S
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases S with ⟨S, h0, hne⟩
  rcases hall S h0 hne with h | h | h
  · left; exact Subtype.ext h
  · right; left; exact Subtype.ext h
  · right; right; exact Subtype.ext h

theorem cut0_ne_cut1 : cut0 ≠ cut1 := by decide
theorem cut0_ne_cut2 : cut0 ≠ cut2 := by decide
theorem cut1_ne_cut2 : cut1 ≠ cut2 := by decide

theorem sum_normCut_fin3 {α : Type*} [AddCommMonoid α] (f : NormCut 3 (by omega) → α) :
    (∑ S : NormCut 3 (by omega), f S) = f cut0 + f cut1 + f cut2 := by
  rw [normCut_fin3_univ, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simp [cut1_ne_cut2]
  · simp [cut0_ne_cut1, cut0_ne_cut2]

/-- Generalized block-diagonal 3-leg tensor: `∑_{a : ιA} ∑_{b : ιB} e_{embA a} ⊗ e_{embB (a, b)} ⊗ e_{embB (a, b)}`. -/
noncomputable def genBlockDiag (R : Type*) [CommRing R] {ιA ιB : Type*} {N : ℕ}
    (embA : ιA ↪ Fin N) (embB : ιA × ιB ↪ Fin N) : CoordTensor R 3 (fun _ => N) := by
  classical
  exact fun α => if ∃ (a : ιA) (b : ιB), α 0 = embA a ∧ α 1 = embB (a, b) ∧ α 2 = embB (a, b) then 1 else 0

/-- **Upper bound:** `genBlockDiag` has a pure `cut0` decomposition of size `Fintype.card ιA`. -/
theorem hasCutProfile_genBlockDiag (R : Type*) [CommRing R]
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] {N : ℕ}
    (embA : ιA ↪ Fin N) (embB : ιA × ιB ↪ Fin N) :
    HasCutProfile (by omega : 1 ≤ 3) (genBlockDiag R embA embB)
      (fun S => if S = cut0 then Fintype.card ιA else 0) := by
  classical
  let eA : Fin (Fintype.card ιA) ≃ ιA := (Fintype.equivFin ιA).symm
  let sl : ∀ S : NormCut 3 (by omega), Fin (if S = cut0 then Fintype.card ιA else 0) →
      SliceOfCut R 3 (fun _ => N) S.1 := fun S t =>
    if hS : S = cut0 then
      let a := eA (finCongr (by rw [hS]; simp) t)
      ⟨fun x => if x ⟨0, hS ▸ cut0.2.1⟩ = embA a then 1 else 0,
       fun y =>
         have h1 : (1 : Fin 3) ∉ S.1 := hS ▸ (by decide : (1 : Fin 3) ∉ cut0.1)
         have h2 : (2 : Fin 3) ∉ S.1 := hS ▸ (by decide : (2 : Fin 3) ∉ cut0.1)
         if ∃ b : ιB, y ⟨1, h1⟩ = embB (a, b) ∧ y ⟨2, h2⟩ = embB (a, b) then 1 else 0⟩
    else SliceOfCut.zero R S.1
  refine ⟨sl, fun α => ?_⟩
  rw [sum_normCut_fin3]
  have hz1 : ∑ t : Fin (if cut1 = cut0 then Fintype.card ιA else 0), (sl cut1 t).eval α = 0 :=
    Finset.sum_eq_zero fun t _ => by simp [sl, cut0_ne_cut1.symm]
  have hz2 : ∑ t : Fin (if cut2 = cut0 then Fintype.card ιA else 0), (sl cut2 t).eval α = 0 :=
    Finset.sum_eq_zero fun t _ => by simp [sl, cut0_ne_cut2.symm]
  rw [hz1, hz2, add_zero, add_zero]
  let e0 : Fin (if cut0 = cut0 then Fintype.card ιA else 0) ≃ ιA :=
    (finCongr (by simp)).trans eA
  have hcast : ∀ t : Fin (if cut0 = cut0 then Fintype.card ιA else 0),
      (sl cut0 t).eval α =
      if α 0 = embA (e0 t) ∧
         ∃ b : ιB, α 1 = embB (e0 t, b) ∧ α 2 = embB (e0 t, b)
      then (1 : R) else 0 := fun t => by
    change (if α 0 = embA (e0 t) then (1 : R) else 0) *
        (if ∃ b : ιB, α 1 = embB (e0 t, b) ∧ α 2 = embB (e0 t, b) then 1 else 0) = _
    have hmul_ite : ∀ (p q : Prop) [Decidable p] [Decidable q],
        (if p then (1 : R) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
      intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    exact hmul_ite _ _
  simp_rw [hcast]
  have hrew : (∑ t : Fin (if cut0 = cut0 then Fintype.card ιA else 0),
      if α 0 = embA (e0 t) ∧ ∃ b : ιB, α 1 = embB (e0 t, b) ∧ α 2 = embB (e0 t, b)
      then (1 : R) else 0) =
      ∑ a : ιA, if α 0 = embA a ∧ ∃ b : ιB, α 1 = embB (a, b) ∧ α 2 = embB (a, b) then 1 else 0 :=
    Equiv.sum_comp e0 (fun a => if α 0 = embA a ∧ ∃ b : ιB, α 1 = embB (a, b) ∧ α 2 = embB (a, b) then 1 else 0)
  rw [hrew]
  simp only [genBlockDiag]
  split_ifs with hex
  · rcases hex with ⟨a₀, b₀, ha₀, hb1, hb2⟩
    rw [Finset.sum_eq_single a₀]
    · have hcond : α 0 = embA a₀ ∧ ∃ b : ιB, α 1 = embB (a₀, b) ∧ α 2 = embB (a₀, b) := ⟨ha₀, b₀, hb1, hb2⟩
      simp [hcond]
    · intro a _ hne
      have : α 0 ≠ embA a := fun h => hne (embA.injective (ha₀.symm.trans h)).symm
      simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine (Finset.sum_eq_zero fun a _ => ?_).symm
    have hnot : ¬ (α 0 = embA a ∧ ∃ b : ιB, α 1 = embB (a, b) ∧ α 2 = embB (a, b)) := by
      rintro ⟨ha, b, h1, h2⟩; exact hex ⟨a, b, ha, h1, h2⟩
    simp [hnot]

/-- **Core Field Cut-Constraint Lemma (`96X §6`):**
Over ANY field `F`, any valid cut profile `c` of `genBlockDiag F embA embB` satisfies
`Fintype.card ιA ≤ c cut0 ∨ Fintype.card ιB ≤ c cut1 + c cut2`!
(Proof by two-map linear-algebraic contraction: kill `< |ιA|` `cut0`-slices with a nonzero vector
`v : ιA → F`, leaving a diagonal block `v(a₀) • I_{ιB}` covered by `c cut1 + c cut2` rank-1 terms.) -/
theorem genBlockDiag_cut_constraint {F : Type*} [Field F]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] {N : ℕ}
    (embA : ιA ↪ Fin N) (embB : ιA × ιB ↪ Fin N)
    {c : NormCut 3 (by omega) → ℕ}
    (hc : HasCutProfile (by omega : 1 ≤ 3) (genBlockDiag F embA embB) c) :
    Fintype.card ιA ≤ c cut0 ∨ Fintype.card ιB ≤ c cut1 + c cut2 := by
  classical
  by_cases h0 : Fintype.card ιA ≤ c cut0
  · exact Or.inl h0
  · right
    push Not at h0
    rcases hc with ⟨slices, hslices⟩
    -- Step 1: Linear map `Φ : (ιA → F) →ₗ[F] (Fin (c cut0) → F)` contracting `cut0` slices
    let Φ : (ιA → F) →ₗ[F] (Fin (c cut0) → F) :=
      { toFun := fun v t => ∑ a : ιA, v a * (slices cut0 t).left (fun _ => embA a)
        map_add' := fun v₁ v₂ => by
          funext t; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
      have hfin := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi, Fintype.card_fin] at hfin
      omega
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hΦv : ∀ t : Fin (c cut0), ∑ a : ιA, v a * (slices cut0 t).left (fun _ => embA a) = 0 :=
      fun t => congrFun (LinearMap.mem_ker.mp hv_ker) t
    have hex_a0 : ∃ a₀ : ιA, v a₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    rcases hex_a0 with ⟨a₀, hva₀⟩
    -- Step 2: Define the `c cut1 + c cut2` linear forms `u₁ : Fin (c cut1) → ιB → F` and `q₂ : Fin (c cut2) → ιB → F`
    let u₁ : Fin (c cut1) → ιB → F := fun t b' =>
      ∑ a : ιA, v a * (slices cut1 t).left (fun i =>
        if i.1 = 0 then embA a else embB (a₀, b'))
    let w₁ : Fin (c cut1) → ιB → F := fun t b =>
      (slices cut1 t).right (fun _ => embB (a₀, b))
    let p₂ : Fin (c cut2) → ιB → F := fun t b =>
      ∑ a : ιA, v a * (slices cut2 t).left (fun i =>
        if i.1 = 0 then embA a else embB (a₀, b))
    let q₂ : Fin (c cut2) → ιB → F := fun t b' =>
      (slices cut2 t).right (fun _ => embB (a₀, b'))
    -- Step 3: Exact identity `(if b = b' then v a₀ else 0) = ∑ w₁ * u₁ + ∑ p₂ * q₂`
    have hmat : ∀ b b' : ιB,
        (if b = b' then v a₀ else 0) =
        (∑ t : Fin (c cut1), w₁ t b * u₁ t b') + (∑ t : Fin (c cut2), p₂ t b * q₂ t b') := by
      intro b b'
      let α_of : ιA → (∀ _ : Fin 3, Fin N) := fun a => ![embA a, embB (a₀, b), embB (a₀, b')]
      have hlhs : (∑ a : ιA, v a * genBlockDiag F embA embB (α_of a)) =
          if b = b' then v a₀ else 0 := by
        split_ifs with hbb
        · subst hbb
          rw [Finset.sum_eq_single a₀]
          · have h1 : genBlockDiag F embA embB (α_of a₀) = 1 := by
              rw [genBlockDiag]
              split_ifs with h
              · rfl
              · exact False.elim (h ⟨a₀, b, rfl, rfl, rfl⟩)
            rw [h1, mul_one]
          · intro a _ hne
            have h0' : genBlockDiag F embA embB (α_of a) = 0 := by
              rw [genBlockDiag]
              split_ifs with h
              · rcases h with ⟨a', b', ha', hb1, _⟩
                have h1 := embA.injective ha'
                have h2 := Prod.mk.inj (embB.injective hb1)
                exact False.elim (hne (h1.trans h2.1.symm))
              · rfl
            rw [h0', mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · refine Finset.sum_eq_zero fun a _ => ?_
          have h0' : genBlockDiag F embA embB (α_of a) = 0 := by
            rw [genBlockDiag]
            split_ifs with h
            · rcases h with ⟨a', b'', _, hb1, hb2⟩
              have h1 := Prod.mk.inj (embB.injective hb1)
              have h2 := Prod.mk.inj (embB.injective hb2)
              exact False.elim (hbb (h1.2.trans h2.2.symm))
            · rfl
          rw [h0', mul_zero]
      rw [← hlhs]
      simp_rw [hslices, sum_normCut_fin3, mul_add, Finset.sum_add_distrib]
      -- The `cut0` contribution vanishes by `hΦv`
      have hcut0_zero :
          (∑ a : ιA, v a * ∑ t : Fin (c cut0), (slices cut0 t).eval (α_of a)) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => ?_
        have hterm : ∀ a : ιA,
            v a * (slices cut0 t).eval (α_of a) =
            (v a * (slices cut0 t).left (fun _ => embA a)) *
            (slices cut0 t).right (fun j => if j.1 = 1 then embB (a₀, b) else embB (a₀, b')) := fun a => by
          simp only [SliceOfCut.eval]
          have hL : (fun i : cut0.1 => α_of a i.1) = (fun _ : cut0.1 => embA a) := by
            funext ⟨i, hi⟩
            have hi0 : i = 0 := by
              have : i ∈ ({0} : Finset (Fin 3)) := hi
              exact Finset.mem_singleton.mp this
            subst hi0; rfl
          have hR : (fun j : {j : Fin 3 // j ∉ cut0.1} => α_of a j.1) =
              (fun j : {j : Fin 3 // j ∉ cut0.1} => if j.1 = 1 then embB (a₀, b) else embB (a₀, b')) := by
            funext ⟨j, hj⟩
            fin_cases j
            · exact False.elim (hj (by decide))
            · rfl
            · rfl
          rw [hL, hR, mul_assoc]
        simp_rw [hterm, ← Finset.sum_mul, hΦv t, zero_mul]
      have hcut1_eq :
          (∑ a : ιA, v a * ∑ t : Fin (c cut1), (slices cut1 t).eval (α_of a)) =
          ∑ t : Fin (c cut1), w₁ t b * u₁ t b' := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [u₁, w₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [SliceOfCut.eval]
        have hL : (fun i : cut1.1 => α_of a i.1) =
            (fun i : cut1.1 => if i.1 = 0 then embA a else embB (a₀, b')) := by
          funext ⟨i, hi⟩
          fin_cases i
          · rfl
          · exact False.elim ((by decide : (1 : Fin 3) ∉ cut1.1) hi)
          · rfl
        have hR : (fun j : {j : Fin 3 // j ∉ cut1.1} => α_of a j.1) =
            (fun _ : {j : Fin 3 // j ∉ cut1.1} => embB (a₀, b)) := by
          funext ⟨j, hj⟩
          fin_cases j
          · exact False.elim (hj (by decide))
          · rfl
          · exact False.elim (hj (by decide))
        rw [hL, hR]; ring
      have hcut2_eq :
          (∑ a : ιA, v a * ∑ t : Fin (c cut2), (slices cut2 t).eval (α_of a)) =
          ∑ t : Fin (c cut2), p₂ t b * q₂ t b' := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [p₂, q₂, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [SliceOfCut.eval]
        have hL : (fun i : cut2.1 => α_of a i.1) =
            (fun i : cut2.1 => if i.1 = 0 then embA a else embB (a₀, b)) := by
          funext ⟨i, hi⟩
          fin_cases i
          · rfl
          · rfl
          · exact False.elim ((by decide : (2 : Fin 3) ∉ cut2.1) hi)
        have hR : (fun j : {j : Fin 3 // j ∉ cut2.1} => α_of a j.1) =
            (fun _ : {j : Fin 3 // j ∉ cut2.1} => embB (a₀, b')) := by
          funext ⟨j, hj⟩
          fin_cases j
          · exact False.elim (hj (by decide))
          · exact False.elim (hj (by decide))
          · rfl
        rw [hL, hR]; ring
      rw [hcut0_zero, zero_add, hcut1_eq, hcut2_eq]
    -- Step 4: Linear map `Ψ : (ιB → F) →ₗ[F] (Fin (c cut1) → F) × (Fin (c cut2) → F)` is INJECTIVE!
    let Ψ : (ιB → F) →ₗ[F] (Fin (c cut1) → F) × (Fin (c cut2) → F) :=
      { toFun := fun z => (fun t => ∑ b' : ιB, u₁ t b' * z b', fun t => ∑ b' : ιB, q₂ t b' * z b')
        map_add' := fun z₁ z₂ => by
          ext t <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          ext t <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum] <;>
            refine Finset.sum_congr rfl fun _ _ => by ring }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hz1 : ∀ t : Fin (c cut1), ∑ b' : ιB, u₁ t b' * z b' = 0 := fun t =>
        congrFun (congrArg Prod.fst hz) t
      have hz2 : ∀ t : Fin (c cut2), ∑ b' : ιB, q₂ t b' * z b' = 0 := fun t =>
        congrFun (congrArg Prod.snd hz) t
      funext b
      have hmul0 : v a₀ * z b = 0 := by
        have hdiag : v a₀ * z b = ∑ b' : ιB, (if b = b' then v a₀ else 0) * z b' := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hne; simp [Ne.symm hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hdiag]
        simp_rw [hmat, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        have hs1 : (∑ b' : ιB, ∑ t : Fin (c cut1), w₁ t b * u₁ t b' * z b') = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun t _ => by
            have : (∑ b' : ιB, w₁ t b * u₁ t b' * z b') = w₁ t b * ∑ b' : ιB, u₁ t b' * z b' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [this, hz1 t, mul_zero]
        have hs2 : (∑ b' : ιB, ∑ t : Fin (c cut2), p₂ t b * q₂ t b' * z b') = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun t _ => by
            have : (∑ b' : ιB, p₂ t b * q₂ t b' * z b') = p₂ t b * ∑ b' : ιB, q₂ t b' * z b' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [this, hz2 t, mul_zero]
        rw [hs1, hs2, add_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left hva₀
    have hfin := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at hfin
    exact hfin

/-- Swap legs 0 and 1 of a 3-leg tensor with equal leg dimensions. -/
def swap01 {R : Type*} [CommRing R] {N : ℕ} (T : CoordTensor R 3 (fun _ => N)) :
    CoordTensor R 3 (fun _ => N) :=
  fun α => T ![α 1, α 0, α 2]

/-- Swapping legs 0 and 1 swaps `cut0` and `cut1` while fixing `cut2`. -/
def swapCut01 (c : NormCut 3 (by omega) → ℕ) : NormCut 3 (by omega) → ℕ :=
  fun S => if S = cut0 then c cut1 else if S = cut1 then c cut0 else c cut2

theorem sum_swapCut01 (c : NormCut 3 (by omega) → ℕ) :
    (∑ S : NormCut 3 (by omega), swapCut01 c S) = ∑ S : NormCut 3 (by omega), c S := by
  rw [sum_normCut_fin3, sum_normCut_fin3]
  simp only [swapCut01, ↓reduceIte, cut0_ne_cut1.symm, cut0_ne_cut2.symm, cut1_ne_cut2.symm]
  omega

theorem hasCutProfile_swap01_of {R : Type*} [CommRing R] {N : ℕ}
    {T : CoordTensor R 3 (fun _ => N)} {c : NormCut 3 (by omega) → ℕ}
    (hc : HasCutProfile (by omega : 1 ≤ 3) T c) :
    HasCutProfile (by omega : 1 ≤ 3) (swap01 T) (swapCut01 c) := by
  rcases hc with ⟨slices, hslices⟩
  let slices' : ∀ S : NormCut 3 (by omega), Fin (swapCut01 c S) → SliceOfCut R 3 (fun _ => N) S.1 := fun S t =>
    if h0 : S = cut0 then
      let t' : Fin (c cut1) := ⟨t.1, by have := t.2; simp only [swapCut01, h0, ↓reduceIte] at this; exact this⟩
      ⟨fun x => (slices cut1 t').right (fun _ => x ⟨0, h0 ▸ cut0.2.1⟩),
       fun y => (slices cut1 t').left (fun j =>
         if j.1 = 0 then y ⟨1, h0 ▸ (by decide : (1 : Fin 3) ∉ cut0.1)⟩
         else y ⟨2, h0 ▸ (by decide : (2 : Fin 3) ∉ cut0.1)⟩)⟩
    else if h1 : S = cut1 then
      let t' : Fin (c cut0) := ⟨t.1, by
        have := t.2; simp only [swapCut01, h1, cut0_ne_cut1.symm, ↓reduceIte] at this; exact this⟩
      ⟨fun x => (slices cut0 t').right (fun j =>
         if j.1 = 1 then x ⟨0, h1 ▸ (by decide : (0 : Fin 3) ∈ cut1.1)⟩
         else x ⟨2, h1 ▸ (by decide : (2 : Fin 3) ∈ cut1.1)⟩),
       fun y => (slices cut0 t').left (fun _ => y ⟨1, h1 ▸ (by decide : (1 : Fin 3) ∉ cut1.1)⟩)⟩
    else
      have h2 : S = cut2 := by
        have hmem : S ∈ ({cut0, cut1, cut2} : Finset _) := normCut_fin3_univ ▸ Finset.mem_univ S
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        tauto
      let t' : Fin (c cut2) := ⟨t.1, by
        have := t.2; simp only [swapCut01, h2, cut0_ne_cut2.symm, cut1_ne_cut2.symm, ↓reduceIte] at this; exact this⟩
      ⟨fun x => (slices cut2 t').left (fun j =>
         if j.1 = 0 then x ⟨1, h2 ▸ (by decide : (1 : Fin 3) ∈ cut2.1)⟩
         else x ⟨0, h2 ▸ (by decide : (0 : Fin 3) ∈ cut2.1)⟩),
       fun y => (slices cut2 t').right (fun _ => y ⟨2, h2 ▸ (by decide : (2 : Fin 3) ∉ cut2.1)⟩)⟩
  refine ⟨slices', fun α => ?_⟩
  rw [swap01, hslices ![α 1, α 0, α 2], sum_normCut_fin3, sum_normCut_fin3]
  have hsum0 :
      (∑ t : Fin (swapCut01 c cut0), (slices' cut0 t).eval α) =
      ∑ t : Fin (c cut1), (slices cut1 t).eval ![α 1, α 0, α 2] := by
    let e : Fin (swapCut01 c cut0) ≃ Fin (c cut1) := finCongr (by simp [swapCut01])
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [slices', ↓reduceDIte, SliceOfCut.eval]
    have ht : (⟨(e.symm t).1, by have := (e.symm t).2; simp only [swapCut01, ↓reduceIte] at this; exact this⟩ : Fin (c cut1)) = t := by
      apply Fin.ext; simp [e]
    rw [ht, mul_comm]
    congr 1
    · congr 1; funext ⟨j, hj⟩
      fin_cases j
      · rfl
      · exact False.elim ((by decide : (1 : Fin 3) ∉ cut1.1) hj)
      · rfl
    · congr 1; funext ⟨j, hj⟩
      fin_cases j
      · exact False.elim (hj (by decide))
      · rfl
      · exact False.elim (hj (by decide))
  have hsum1 :
      (∑ t : Fin (swapCut01 c cut1), (slices' cut1 t).eval α) =
      ∑ t : Fin (c cut0), (slices cut0 t).eval ![α 1, α 0, α 2] := by
    let e : Fin (swapCut01 c cut1) ≃ Fin (c cut0) := finCongr (by simp [swapCut01, cut0_ne_cut1.symm])
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [slices', cut0_ne_cut1.symm, ↓reduceDIte, SliceOfCut.eval]
    have ht : (⟨(e.symm t).1, by
        have := (e.symm t).2; simp only [swapCut01, cut0_ne_cut1.symm, ↓reduceIte] at this; exact this⟩ : Fin (c cut0)) = t := by
      apply Fin.ext; simp [e]
    rw [ht, mul_comm]
    congr 1
    · congr 1; funext ⟨j, hj⟩
      fin_cases j
      · rfl
      · exact False.elim ((by decide : (1 : Fin 3) ∉ cut0.1) hj)
      · exact False.elim ((by decide : (2 : Fin 3) ∉ cut0.1) hj)
    · congr 1; funext ⟨j, hj⟩
      fin_cases j
      · exact False.elim (hj (by decide))
      · rfl
      · rfl
  have hsum2 :
      (∑ t : Fin (swapCut01 c cut2), (slices' cut2 t).eval α) =
      ∑ t : Fin (c cut2), (slices cut2 t).eval ![α 1, α 0, α 2] := by
    let e : Fin (swapCut01 c cut2) ≃ Fin (c cut2) :=
      finCongr (by simp [swapCut01, cut0_ne_cut2.symm, cut1_ne_cut2.symm])
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [slices', cut0_ne_cut2.symm, cut1_ne_cut2.symm, ↓reduceDIte, SliceOfCut.eval]
    have ht : (⟨(e.symm t).1, by
        have := (e.symm t).2
        simp only [swapCut01, cut0_ne_cut2.symm, cut1_ne_cut2.symm, ↓reduceIte] at this; exact this⟩ : Fin (c cut2)) = t := by
      apply Fin.ext; simp [e]
    rw [ht]
    congr 1
    · congr 1; funext ⟨j, hj⟩
      fin_cases j
      · rfl
      · rfl
      · exact False.elim ((by decide : (2 : Fin 3) ∉ cut2.1) hj)
    · congr 1; funext ⟨j, hj⟩
      fin_cases j
      · exact False.elim (hj (by decide))
      · exact False.elim (hj (by decide))
      · rfl
  rw [hsum0, hsum1, hsum2]
  ring

theorem swap01_swap01 {R : Type*} [CommRing R] {N : ℕ} (T : CoordTensor R 3 (fun _ => N)) :
    swap01 (swap01 T) = T := by
  funext α
  simp only [swap01]
  congr 1; funext i; fin_cases i <;> rfl

theorem hasCutProfile_swap01_iff {R : Type*} [CommRing R] {N : ℕ}
    (T : CoordTensor R 3 (fun _ => N)) (c : NormCut 3 (by omega) → ℕ) :
    HasCutProfile (by omega : 1 ≤ 3) (swap01 T) c ↔
      HasCutProfile (by omega : 1 ≤ 3) T (swapCut01 c) := by
  constructor
  · intro h
    have h' := hasCutProfile_swap01_of h
    rwa [swap01_swap01] at h'
  · intro h
    have h' := hasCutProfile_swap01_of h
    have hinv : swapCut01 (swapCut01 c) = c := by
      funext S
      have hmem : S ∈ ({cut0, cut1, cut2} : Finset _) := normCut_fin3_univ ▸ Finset.mem_univ S
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;>
        simp [swapCut01, cut0_ne_cut1.symm, cut0_ne_cut2.symm, cut1_ne_cut2.symm]
    rwa [hinv] at h'

theorem redTensor_swap01 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (T : CoordTensor R 3 (fun _ => N)) :
    redTensor φ (swap01 T) = swap01 (redTensor φ T) := by
  funext α; rfl

theorem tensorPow_swap01 {R : Type*} [CommRing R] {N : ℕ}
    (T : CoordTensor R 3 (fun _ => N)) (u : ℕ) :
    tensorPow (swap01 T) u = swap01 (tensorPow T u) := by
  funext α
  simp only [tensorPow, swap01]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1; funext i; fin_cases i <;> rfl

/-- Explicit `M`-block × `L`-length diagonal 3-leg tensor padded to dimension `N`:
`∑_{a < M} ∑_{b < L} x_a y_{a L + b} z_{a L + b}`. -/
def blockDiagTensor (R : Type*) [CommRing R] (M L N : ℕ) : CoordTensor R 3 (fun _ => N) :=
  fun α =>
    let a := (α 0).1
    let b := (α 1).1
    let c := (α 2).1
    if a < M ∧ b < M * L ∧ c = b ∧ b / L = a then 1 else 0

/-- **The Flagship `96X §6` Persistent Factor-2 Cut-Gap Tensor (`gapTensor m`):**
3 legs padded to length `2 m²`:
- Mod 2: `∑_{i < m} ∑_{j < 2 m} x_i y_{ij} z_{ij}`
- Mod 3: `∑_{i < m} ∑_{j < 2 m} x_{ij} y_i z_{ij}` (first two legs exchanged). -/
def gapTensor (m : ℕ) : CoordTensor (ZMod 6) 3 (fun _ => 2 * m ^ 2) :=
  fun α =>
    lift2 (blockDiagTensor (ZMod 2) m (2 * m) (2 * m ^ 2) α) +
    lift3 (swap01 (blockDiagTensor (ZMod 3) m (2 * m) (2 * m ^ 2)) α)

theorem redTensor_red2_gapTensor (m : ℕ) :
    redTensor red2 (gapTensor m) = blockDiagTensor (ZMod 2) m (2 * m) (2 * m ^ 2) := by
  funext α; simp [redTensor, gapTensor, red2_lift2, red2_lift3]

theorem redTensor_red3_gapTensor (m : ℕ) :
    redTensor red3 (gapTensor m) = swap01 (blockDiagTensor (ZMod 3) m (2 * m) (2 * m ^ 2)) := by
  funext α; simp [redTensor, gapTensor, red3_lift2, red3_lift3]

/-- Exact identification of `tensorPow (blockDiagTensor R M L N) u` with `genBlockDiag` on
`ιA = Fin u → Fin M` (size `M^u`) and `ιB = Fin u → Fin L` (size `L^u`)! -/
theorem tensorPow_blockDiag_eq_genBlockDiag (R : Type*) [CommRing R] {M L N : ℕ}
    (hL : 1 ≤ L) (hML : M * L ≤ N) (u : ℕ) :
    ∃ (embA : (Fin u → Fin M) ↪ Fin (N ^ u))
      (embB : (Fin u → Fin M) × (Fin u → Fin L) ↪ Fin (N ^ u)),
      tensorPow (blockDiagTensor R M L N) u = genBlockDiag R embA embB := by
  classical
  have hM_le_N : M ≤ N := by
    have : M ≤ M * L := Nat.le_mul_of_pos_right M hL
    omega
  let embA : (Fin u → Fin M) ↪ Fin (N ^ u) :=
    { toFun := fun a => finTupleEquiv N u (fun j => ⟨(a j).1, lt_of_lt_of_le (a j).2 hM_le_N⟩)
      inj' := fun a₁ a₂ heq => funext fun j => by
        have h := congrFun ((finTupleEquiv N u).injective heq) j
        have hv := congrArg Fin.val h
        exact Fin.ext hv }
  let embB : (Fin u → Fin M) × (Fin u → Fin L) ↪ Fin (N ^ u) :=
    { toFun := fun p => finTupleEquiv N u (fun j =>
        ⟨(p.1 j).1 * L + (p.2 j).1, by
          have ha := (p.1 j).2
          have hb := (p.2 j).2
          have h1 : ((p.1 j).1 + 1) * L ≤ M * L := Nat.mul_le_mul_right L ha
          have h2 : (p.1 j).1 * L + L = ((p.1 j).1 + 1) * L := by ring
          omega⟩)
      inj' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
        have h := (finTupleEquiv N u).injective heq
        ext j
        · have hj := congrArg Fin.val (congrFun h j)
          dsimp only at hj
          have hq1 : ((a₁ j).1 * L + (b₁ j).1) / L = (a₁ j).1 := by
            rw [mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt (b₁ j).2, add_zero]
          have hq2 : ((a₂ j).1 * L + (b₂ j).1) / L = (a₂ j).1 := by
            rw [mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt (b₂ j).2, add_zero]
          rw [← hq1, hj, hq2]
        · have hj := congrArg Fin.val (congrFun h j)
          dsimp only at hj
          have hr1 : ((a₁ j).1 * L + (b₁ j).1) % L = (b₁ j).1 := by
            rw [mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt (b₁ j).2]
          have hr2 : ((a₂ j).1 * L + (b₂ j).1) % L = (b₂ j).1 := by
            rw [mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt (b₂ j).2]
          rw [← hr1, hj, hr2] }
  have hembA_symm : ∀ a j, ((finTupleEquiv N u).symm (embA a) j).1 = (a j).1 := fun a j => by
    change ((finTupleEquiv N u).symm (finTupleEquiv N u _) j).1 = (a j).1
    rw [Equiv.symm_apply_apply]
  have hembB_symm : ∀ a b j, ((finTupleEquiv N u).symm (embB (a, b)) j).1 = (a j).1 * L + (b j).1 := fun a b j => by
    change ((finTupleEquiv N u).symm (finTupleEquiv N u _) j).1 = (a j).1 * L + (b j).1
    rw [Equiv.symm_apply_apply]
  refine ⟨embA, embB, funext fun α => ?_⟩
  simp only [tensorPow, blockDiagTensor, genBlockDiag]
  split_ifs with hex
  · rcases hex with ⟨a, b, h0, h1, h2⟩
    refine Finset.prod_eq_one fun j _ => ?_
    have ha := (a j).2
    have hb := (b j).2
    have hlt : (a j).1 * L + (b j).1 < M * L := by
      have h1' : ((a j).1 + 1) * L ≤ M * L := Nat.mul_le_mul_right L ha
      have h2' : (a j).1 * L + L = ((a j).1 + 1) * L := by ring
      omega
    have hdiv : ((a j).1 * L + (b j).1) / L = (a j).1 := by
      rw [mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt hb, add_zero]
    have hcond :
        ((finTupleEquiv N u).symm (α 0) j).1 < M ∧
        ((finTupleEquiv N u).symm (α 1) j).1 < M * L ∧
        ((finTupleEquiv N u).symm (α 2) j).1 = ((finTupleEquiv N u).symm (α 1) j).1 ∧
        ((finTupleEquiv N u).symm (α 1) j).1 / L = ((finTupleEquiv N u).symm (α 0) j).1 := by
      rw [h0, h1, h2, hembA_symm, hembB_symm]
      exact ⟨ha, hlt, rfl, hdiv⟩
    simp only [hcond, and_self, ↓reduceIte]
  · -- Some coordinate `j : Fin u` fails the predicate, making the product `0`
    by_contra hne
    have hall : ∀ j : Fin u,
        ((finTupleEquiv N u).symm (α 0) j).1 < M ∧
        ((finTupleEquiv N u).symm (α 1) j).1 < M * L ∧
        ((finTupleEquiv N u).symm (α 2) j).1 = ((finTupleEquiv N u).symm (α 1) j).1 ∧
        ((finTupleEquiv N u).symm (α 1) j).1 / L = ((finTupleEquiv N u).symm (α 0) j).1 := by
      intro j
      by_contra hfail
      apply hne
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hfail])
    apply hex
    let a : Fin u → Fin M := fun j => ⟨((finTupleEquiv N u).symm (α 0) j).1, (hall j).1⟩
    let b : Fin u → Fin L := fun j =>
      ⟨((finTupleEquiv N u).symm (α 1) j).1 % L, Nat.mod_lt _ hL⟩
    refine ⟨a, b, ?_, ?_, ?_⟩
    · apply (finTupleEquiv N u).symm.injective
      funext j; apply Fin.ext
      rw [hembA_symm]
    · apply (finTupleEquiv N u).symm.injective
      funext j; apply Fin.ext
      rw [hembB_symm]
      have hdm := Nat.div_add_mod ((finTupleEquiv N u).symm (α 1) j).1 L
      rw [(hall j).2.2.2, mul_comm] at hdm
      exact hdm.symm
    · apply (finTupleEquiv N u).symm.injective
      funext j; apply Fin.ext
      rw [hembB_symm, (hall j).2.2.1]
      have hdm := Nat.div_add_mod ((finTupleEquiv N u).symm (α 1) j).1 L
      rw [(hall j).2.2.2, mul_comm] at hdm
      exact hdm.symm

/-- **Exact Mod-2 Partition Rank at Every Power (`96X §6`):**
`P_2((gapTensor m)^{⊗ u}) = m ^ u` for all `m ≥ 1, u ≥ 1`. -/
theorem gapTensor_pow_prank_mod2 {m u : ℕ} (hm : 1 ≤ m) (_hu : 1 ≤ u) :
    tensorPRank (redTensor red2 (tensorPow (gapTensor m) u)) = m ^ u := by
  rw [redTensor_tensorPow, redTensor_red2_gapTensor]
  have hL : 1 ≤ 2 * m := by omega
  have hML : m * (2 * m) ≤ 2 * m ^ 2 := by nlinarith
  obtain ⟨embA, embB, heq⟩ := tensorPow_blockDiag_eq_genBlockDiag (ZMod 2) hL hML u
  rw [heq]
  have hcardA : Fintype.card (Fin u → Fin m) = m ^ u := by simp
  have hcardB : Fintype.card (Fin u → Fin (2 * m)) = (2 * m) ^ u := by simp
  apply le_antisymm
  · have hc := hasCutProfile_genBlockDiag (ZMod 2) embA embB
    have hsum : (∑ S : NormCut 3 (by omega), if S = cut0 then Fintype.card (Fin u → Fin m) else 0) = m ^ u := by
      rw [sum_normCut_fin3]
      simp [cut0_ne_cut1.symm, cut0_ne_cut2.symm, hcardA]
    exact tensorPRank_le_of_hasTensorPRank
      ((hasTensorPRank_iff_exists_cutProfile (by omega : 1 ≤ 3) _ _).mpr ⟨_, hsum, hc⟩)
  · obtain ⟨c, hsum, hc⟩ := (hasTensorPRank_iff_exists_cutProfile (by omega : 1 ≤ 3) _ _).mp
      (hasTensorPRank_tensorPRank (by omega : 2 ≤ 3) (genBlockDiag (ZMod 2) embA embB))
    have hcon := genBlockDiag_cut_constraint embA embB hc
    rw [hcardA, hcardB] at hcon
    rw [sum_normCut_fin3] at hsum
    have hpow : m ^ u ≤ (2 * m) ^ u := Nat.pow_le_pow_left (by omega) u
    rcases hcon with h0 | h12 <;> omega

/-- **Exact Mod-3 Partition Rank at Every Power (`96X §6`):**
`P_3((gapTensor m)^{⊗ u}) = m ^ u` for all `m ≥ 1, u ≥ 1`. -/
theorem gapTensor_pow_prank_mod3 {m u : ℕ} (hm : 1 ≤ m) (_hu : 1 ≤ u) :
    tensorPRank (redTensor red3 (tensorPow (gapTensor m) u)) = m ^ u := by
  rw [redTensor_tensorPow, redTensor_red3_gapTensor, tensorPow_swap01]
  have hL : 1 ≤ 2 * m := by omega
  have hML : m * (2 * m) ≤ 2 * m ^ 2 := by nlinarith
  obtain ⟨embA, embB, heq⟩ := tensorPow_blockDiag_eq_genBlockDiag (ZMod 3) hL hML u
  rw [heq]
  have hcardA : Fintype.card (Fin u → Fin m) = m ^ u := by simp
  have hcardB : Fintype.card (Fin u → Fin (2 * m)) = (2 * m) ^ u := by simp
  apply le_antisymm
  · have hc0 := hasCutProfile_genBlockDiag (ZMod 3) embA embB
    have hc := hasCutProfile_swap01_of hc0
    have hsum : (∑ S : NormCut 3 (by omega),
        swapCut01 (fun S => if S = cut0 then Fintype.card (Fin u → Fin m) else 0) S) = m ^ u := by
      rw [sum_swapCut01, sum_normCut_fin3]
      simp [cut0_ne_cut1.symm, cut0_ne_cut2.symm, hcardA]
    exact tensorPRank_le_of_hasTensorPRank
      ((hasTensorPRank_iff_exists_cutProfile (by omega : 1 ≤ 3) _ _).mpr ⟨_, hsum, hc⟩)
  · obtain ⟨c, hsum, hc⟩ := (hasTensorPRank_iff_exists_cutProfile (by omega : 1 ≤ 3) _ _).mp
      (hasTensorPRank_tensorPRank (by omega : 2 ≤ 3) (swap01 (genBlockDiag (ZMod 3) embA embB)))
    have hc' := (hasCutProfile_swap01_iff _ c).mp hc
    have hcon := genBlockDiag_cut_constraint embA embB hc'
    rw [hcardA, hcardB] at hcon
    simp only [swapCut01, ↓reduceIte, cut0_ne_cut1.symm, cut0_ne_cut2.symm, cut1_ne_cut2.symm] at hcon
    rw [sum_normCut_fin3] at hsum
    have hpow : m ^ u ≤ (2 * m) ^ u := Nat.pow_le_pow_left (by omega) u
    rcases hcon with h1 | h02 <;> omega

/-- **Exact `ZMod 6` Persistent Factor-2 Cut Gap at EVERY Tensor Power (`96X §6`):**
`P_6((gapTensor m)^{⊗ u}) = 2 * m ^ u` for ALL `m ≥ 1` and ALL `u ≥ 1`, while
`P_2((gapTensor m)^{⊗ u}) = P_3((gapTensor m)^{⊗ u}) = m ^ u`! -/
theorem gapTensor_pow_prank_zmod6 {m u : ℕ} (hm : 1 ≤ m) (hu : 1 ≤ u) :
    tensorPRank (tensorPow (gapTensor m) u) = 2 * m ^ u := by
  apply le_antisymm
  · have hsand := (tensorPRank_zmod6_sandwich (by omega : 2 ≤ 3) (tensorPow (gapTensor m) u)).2
    rw [gapTensor_pow_prank_mod2 hm hu, gapTensor_pow_prank_mod3 hm hu] at hsand
    omega
  · obtain ⟨c, hsum, hc⟩ := (hasTensorPRank_iff_exists_cutProfile (by omega : 1 ≤ 3) _ _).mp
      (hasTensorPRank_tensorPRank (by omega : 2 ≤ 3) (tensorPow (gapTensor m) u))
    have ⟨hc2, hc3⟩ := (hasCutProfile_zmod6_iff (by omega : 1 ≤ 3) _ c).mp hc
    rw [redTensor_tensorPow, redTensor_red2_gapTensor] at hc2
    rw [redTensor_tensorPow, redTensor_red3_gapTensor, tensorPow_swap01] at hc3
    have hL : 1 ≤ 2 * m := by omega
    have hML : m * (2 * m) ≤ 2 * m ^ 2 := by nlinarith
    obtain ⟨embA2, embB2, heq2⟩ := tensorPow_blockDiag_eq_genBlockDiag (ZMod 2) hL hML u
    obtain ⟨embA3, embB3, heq3⟩ := tensorPow_blockDiag_eq_genBlockDiag (ZMod 3) hL hML u
    rw [heq2] at hc2
    rw [heq3] at hc3
    have hc3' := (hasCutProfile_swap01_iff _ c).mp hc3
    have hcon2 := genBlockDiag_cut_constraint embA2 embB2 hc2
    have hcon3 := genBlockDiag_cut_constraint embA3 embB3 hc3'
    simp only [Fintype.card_fun, Fintype.card_fin] at hcon2 hcon3
    simp only [swapCut01, ↓reduceIte, cut0_ne_cut1.symm, cut0_ne_cut2.symm, cut1_ne_cut2.symm] at hcon3
    rw [sum_normCut_fin3] at hsum
    have h2u : 2 * m ^ u ≤ (2 * m) ^ u := by
      rw [mul_pow]
      have h2pow : 2 ≤ 2 ^ u := by
        have : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hu
        simpa using this
      exact Nat.mul_le_mul_right (m ^ u) h2pow
    rcases hcon2 with h0 | h12 <;> rcases hcon3 with h1 | h02 <;> omega

/-- **Headline Persistent Factor-2 Cut-Gap & Common Root-Limit Theorem (`96X §6`):**
For every `m ≥ 1`, the explicit 3-leg `ZMod 6` tensor `T = gapTensor m` (padded to `2 m²`)
satisfies at EVERY positive tensor power `u ≥ 1`:
1. `P_2(T^{⊗ u}) = m ^ u`,
2. `P_3(T^{⊗ u}) = m ^ u`,
3. `P_6(T^{⊗ u}) = 2 * m ^ u` (exact persistent factor-2 cut gap!),
4. All three `u`-th root sequences `P_2(T^{⊗ u})^{1/u}`, `P_3(T^{⊗ u})^{1/u}`, and
   `P_6(T^{⊗ u})^{1/u}` converge to the SAME common limit `m`. -/
theorem gapTensor_persistent_factor_two_gap {m : ℕ} (hm : 1 ≤ m) :
    (∀ u : ℕ, 1 ≤ u →
      tensorPRank (redTensor red2 (tensorPow (gapTensor m) u)) = m ^ u ∧
      tensorPRank (redTensor red3 (tensorPow (gapTensor m) u)) = m ^ u ∧
      tensorPRank (tensorPow (gapTensor m) u) = 2 * m ^ u) ∧
    Filter.Tendsto (fun u : ℕ => (tensorPRank (redTensor red2 (tensorPow (gapTensor m) u)) : ℝ) ^ ((1 : ℝ) / (u : ℝ)))
      Filter.atTop (nhds (m : ℝ)) ∧
    Filter.Tendsto (fun u : ℕ => (tensorPRank (redTensor red3 (tensorPow (gapTensor m) u)) : ℝ) ^ ((1 : ℝ) / (u : ℝ)))
      Filter.atTop (nhds (m : ℝ)) ∧
    Filter.Tendsto (fun u : ℕ => (tensorPRank (tensorPow (gapTensor m) u) : ℝ) ^ ((1 : ℝ) / (u : ℝ)))
      Filter.atTop (nhds (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow_root : ∀ u : ℕ, 1 ≤ u → ((m ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / (u : ℝ)) = (m : ℝ) := fun u hu => by
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos),
      mul_one_div_cancel hu_ne, Real.rpow_one]
  refine ⟨fun u hu => ⟨gapTensor_pow_prank_mod2 hm hu, gapTensor_pow_prank_mod3 hm hu,
      gapTensor_pow_prank_zmod6 hm hu⟩, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun u hu => ?_⟩)
    dsimp only; rw [gapTensor_pow_prank_mod2 hm hu, hpow_root u hu]
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun u hu => ?_⟩)
    dsimp only; rw [gapTensor_pow_prank_mod3 hm hu, hpow_root u hu]
  · have ht2 : Filter.Tendsto (fun u : ℕ => (2 : ℝ) ^ ((1 : ℝ) / (u : ℝ)) * (m : ℝ))
        Filter.atTop (nhds (m : ℝ)) := by
      simpa using (tendsto_rpow_one_div_nat (by norm_num : (0 : ℝ) < 2)).mul_const (m : ℝ)
    refine ht2.congr' (Filter.eventually_atTop.mpr ⟨1, fun u hu => ?_⟩)
    dsimp only
    rw [gapTensor_pow_prank_zmod6 hm hu, Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), hpow_root u hu]

/-- Helper: `tensorPow T 1` is restriction-equivalent to `T`. -/
theorem tensorPow_one_restrictsTo_equiv {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : CoordTensor R k n) :
    RestrictsTo (tensorPow T 1) T ∧ RestrictsTo T (tensorPow T 1) := by
  classical
  have hpow1 : ∀ i : Fin k, n i ^ 1 = n i := fun i => pow_one (n i)
  have hval : ∀ α : (∀ i : Fin k, Fin (n i)),
      tensorPow T 1 (fun i => finTupleEquiv (n i) 1 (fun _ => α i)) = T α := fun α => by
    simp [tensorPow]
  constructor
  · refine ⟨fun i b a => if a = finTupleEquiv (n i) 1 (fun _ => b) then 1 else 0, fun β => ?_⟩
    let α₀ : ∀ i : Fin k, Fin (n i ^ 1) := fun i => finTupleEquiv (n i) 1 (fun _ => β i)
    rw [Finset.sum_eq_single α₀]
    · simp only [α₀, ↓reduceIte, Finset.prod_const_one, mul_one, hval]
    · intro α _ hne
      have hex : ∃ i, α i ≠ α₀ i := by
        by_contra h; push Not at h; exact hne (funext h)
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [α₀, hi]), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine ⟨fun i b a => if b = finTupleEquiv (n i) 1 (fun _ => a) then 1 else 0, fun β => ?_⟩
    let α₀ : ∀ i : Fin k, Fin (n i) := fun i => (finTupleEquiv (n i) 1).symm (β i) 0
    have hα₀ : ∀ i, β i = finTupleEquiv (n i) 1 (fun _ => α₀ i) := fun i => by
      have : (fun _ : Fin 1 => α₀ i) = (finTupleEquiv (n i) 1).symm (β i) := by
        funext j; fin_cases j; rfl
      rw [this, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single α₀]
    · have hp : (∏ i : Fin k, if β i = finTupleEquiv (n i) 1 (fun _ => α₀ i) then (1 : R) else 0) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [hα₀ i]
      rw [hp, mul_one]
      have hβ : β = fun i => finTupleEquiv (n i) 1 (fun _ => α₀ i) := funext hα₀
      conv_lhs => rw [hβ]
      exact hval α₀
    · intro α _ hne
      have hex : ∃ i, β i ≠ finTupleEquiv (n i) 1 (fun _ => α i) := by
        by_contra h; push Not at h
        apply hne; funext i
        have hi := (h i).symm.trans (hα₀ i)
        have hfn := (finTupleEquiv (n i) 1).injective hi
        exact congrFun hfn 0
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))

theorem gapTensor_prank_zmod6 {m : ℕ} (hm : 1 ≤ m) :
    tensorPRank (gapTensor m) = 2 * m := by
  have heq := tensorPow_one_restrictsTo_equiv (gapTensor m)
  have h1 := tensorPRank_le_of_restrictsTo (by omega : 2 ≤ 3) heq.1
  have h2 := tensorPRank_le_of_restrictsTo (by omega : 2 ≤ 3) heq.2
  have hp := gapTensor_pow_prank_zmod6 hm (le_refl 1)
  simp only [pow_one] at hp
  omega

/-- **Exact Failure of Unnormalized Direct-Sum Superadditivity over `ZMod 6` (`96X §6`):**
With `T = gapTensor m` and `T' = swap01 (gapTensor m)`:
`P_6(T) = 2 m`, `P_6(T') = 2 m`, yet **`P_6(T ⊕ T') = 2 m < 4 m = P_6(T) + P_6(T')`**! -/
theorem gapTensor_directSum_superadditivity_fails {m : ℕ} (hm : 1 ≤ m) :
    let T := gapTensor m
    let T' := swap01 (gapTensor m)
    tensorPRank T = 2 * m ∧
    tensorPRank T' = 2 * m ∧
    tensorPRank (tensorDirectSum T T') = 2 * m ∧
    tensorPRank (tensorDirectSum T T') < tensorPRank T + tensorPRank T' := by
  intro T T'
  have hT : tensorPRank T = 2 * m := gapTensor_prank_zmod6 hm
  have hT' : tensorPRank T' = 2 * m := by
    have hsw : ∀ P, HasTensorPRank T' P ↔ HasTensorPRank T P := fun P => by
      rw [hasTensorPRank_iff_exists_cutProfile (by omega : 1 ≤ 3) T' P,
        hasTensorPRank_iff_exists_cutProfile (by omega : 1 ≤ 3) T P]
      constructor
      · rintro ⟨c, hsum, hc⟩
        exact ⟨swapCut01 c, by rw [sum_swapCut01, hsum], (hasCutProfile_swap01_iff T c).mp hc⟩
      · rintro ⟨c, hsum, hc⟩
        exact ⟨swapCut01 c, by rw [sum_swapCut01, hsum], hasCutProfile_swap01_of hc⟩
    have heq : tensorPRank T' = tensorPRank T := by
      unfold tensorPRank; congr 1; ext P; exact hsw P
    rw [heq, hT]
  -- Upper bound `P_6(T ⊕ T') ≤ 2 m`: both mod 2 and mod 3 share the EXACT SAME cut profile `(m, m, 0)`!
  have hupper : tensorPRank (tensorDirectSum T T') ≤ 2 * m := by
    have hL : 1 ≤ 2 * m := by omega
    have hML : m * (2 * m) ≤ 2 * m ^ 2 := by nlinarith
    obtain ⟨embA2, embB2, heq2⟩ := tensorPow_blockDiag_eq_genBlockDiag (ZMod 2) hL hML 1
    obtain ⟨embA3, embB3, heq3⟩ := tensorPow_blockDiag_eq_genBlockDiag (ZMod 3) hL hML 1
    have hpow2 := tensorPow_one_restrictsTo_equiv (blockDiagTensor (ZMod 2) m (2 * m) (2 * m ^ 2))
    have hpow3 := tensorPow_one_restrictsTo_equiv (blockDiagTensor (ZMod 3) m (2 * m) (2 * m ^ 2))
    rw [heq2] at hpow2
    rw [heq3] at hpow3
    let c0 : NormCut 3 (by omega) → ℕ := fun S => if S = cut0 then m else 0
    have hcard : Fintype.card (Fin 1 → Fin m) = m := by simp
    have hbd2 : HasCutProfile (by omega : 1 ≤ 3) (blockDiagTensor (ZMod 2) m (2 * m) (2 * m ^ 2)) c0 := by
      have h := hasCutProfile_restrictsTo (by omega : 1 ≤ 3) hpow2.1
        (hasCutProfile_genBlockDiag (ZMod 2) embA2 embB2)
      simpa [c0, hcard] using h
    have hbd3 : HasCutProfile (by omega : 1 ≤ 3) (blockDiagTensor (ZMod 3) m (2 * m) (2 * m ^ 2)) c0 := by
      have h := hasCutProfile_restrictsTo (by omega : 1 ≤ 3) hpow3.1
        (hasCutProfile_genBlockDiag (ZMod 3) embA3 embB3)
      simpa [c0, hcard] using h
    have hbd2_sw : HasCutProfile (by omega : 1 ≤ 3)
        (swap01 (blockDiagTensor (ZMod 2) m (2 * m) (2 * m ^ 2))) (swapCut01 c0) :=
      hasCutProfile_swap01_of hbd2
    have hbd3_sw : HasCutProfile (by omega : 1 ≤ 3)
        (swap01 (blockDiagTensor (ZMod 3) m (2 * m) (2 * m ^ 2))) (swapCut01 c0) :=
      hasCutProfile_swap01_of hbd3
    let cSum : NormCut 3 (by omega) → ℕ := fun S => c0 S + swapCut01 c0 S
    have hred2 : HasCutProfile (by omega : 1 ≤ 3) (redTensor red2 (tensorDirectSum T T')) cSum := by
      rw [redTensor_tensorDirectSum, redTensor_swap01, redTensor_red2_gapTensor]
      exact hasCutProfile_directSum (by omega : 1 ≤ 3) hbd2 hbd2_sw
    have hred3 : HasCutProfile (by omega : 1 ≤ 3) (redTensor red3 (tensorDirectSum T T')) cSum := by
      rw [redTensor_tensorDirectSum, redTensor_swap01, redTensor_red3_gapTensor, swap01_swap01]
      have hcomm : (fun S => swapCut01 c0 S + c0 S) = cSum := funext fun S => add_comm _ _
      rw [← hcomm]
      exact hasCutProfile_directSum (by omega : 1 ≤ 3) hbd3_sw hbd3
    have h6 : HasCutProfile (by omega : 1 ≤ 3) (tensorDirectSum T T') cSum :=
      (hasCutProfile_zmod6_iff (by omega : 1 ≤ 3) _ cSum).mpr ⟨hred2, hred3⟩
    have hsum_c : (∑ S : NormCut 3 (by omega), cSum S) = 2 * m := by
      simp only [cSum, Finset.sum_add_distrib, sum_normCut_fin3, c0, swapCut01,
        ↓reduceIte, cut0_ne_cut1.symm, cut0_ne_cut2.symm, cut1_ne_cut2.symm]
      omega
    exact tensorPRank_le_of_hasTensorPRank
      ((hasTensorPRank_iff_exists_cutProfile (by omega : 1 ≤ 3) _ _).mpr ⟨cSum, hsum_c, h6⟩)
  -- Lower bound `2 m = P_6(T) ≤ P_6(T ⊕ T')` by restricting `T ⊕ T'` back to the first block `T`
  have hlower : 2 * m ≤ tensorPRank (tensorDirectSum T T') := by
    have hproj : RestrictsTo (tensorDirectSum T T') T := by
      refine ⟨fun _ b a => if a.1 = b.1 then 1 else 0, fun β => ?_⟩
      let α₀ : ∀ _ : Fin 3, Fin (2 * m ^ 2 + 2 * m ^ 2) := fun i =>
        ⟨(β i).1, by have hlt : (β i).1 < 2 * m ^ 2 := (β i).2; omega⟩
      rw [Finset.sum_eq_single α₀]
      · have hp : (∏ i : Fin 3, if (α₀ i).1 = (β i).1 then (1 : ZMod 6) else 0) = 1 :=
          Finset.prod_eq_one fun i _ => by simp [α₀]
        have h1 : ∀ i : Fin 3, (α₀ i).1 < 2 * m ^ 2 := fun i => (β i).2
        rw [tensorDirectSum, dite_eq_left h1, hp, mul_one]
      · intro α _ hne
        have hex : ∃ i, (α i).1 ≠ (β i).1 := by
          by_contra h; push Not at h
          exact hne (funext fun i => Fin.ext (h i))
        rcases hex with ⟨i, hi⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [← hT]
    exact tensorPRank_le_of_restrictsTo (by omega : 2 ≤ 3) hproj
  have heq : tensorPRank (tensorDirectSum T T') = 2 * m := le_antisymm hupper hlower
  exact ⟨hT, hT', heq, by omega⟩

end Part4_CompositeRingZMod6AndGap

end CampWishlist.Seam96X
