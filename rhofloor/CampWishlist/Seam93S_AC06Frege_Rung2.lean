module

public import CampWishlist.Seam92S_ResMod6
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Seam 93S Core Formalization (`CampWishlist.Seam93S_AC06Frege_Rung2`)

**Zero incomplete proofs, zero custom postulates, zero compiler-trusted evaluation.**

Formally certifies the three Camp 3/4 foundational mathematical engines underlying
**Seam 93S** (`sketches/blueprints/seam_93s_uncond_ac023_frege_rung2_resmod6_const_t_bool/SEAM_REPORT.md`),
reusing `CampWishlist.Seam92S_ResMod6`'s product-lattice dimension/modularity, supermodular block
closure, and walk-potential algebra:

1. **Section 1 — Simultaneous `p = 2, 3` OPHP Board-Rank Algebra, Blowup Cancellation, & Vanishing
   Obstruction (`93S` §1):**
   - `m × v` partial-matching board algebra `BoardFunc K m v` over any field `K` (instantiated at
     `K = ZMod p` for prime `p`, specifically `p = 2, 3`), edge indicators `x_e`, monomials `x_M`,
     vertex vacancies `u_i = 1 - ∑_{e ∋ i} x_e`, filtration `B_j`, ideal `I_j = ∑_i u_i B_{j-1}`,
     quotient `Q_j = B_j / I_j`, transition rank `ρ(k, l)`, and filtration-preserving multiplication.
   - Board weight `w(M) = ∑_{(i,j) ∈ M} (m - i)(v - j)`: exact inversion/exchange lemma, index-shift
     monotonicity, and unique weight extremizers on fixed pools (strictly increasing pairing uniquely
     maximizes weight; strictly decreasing pairing uniquely minimizes weight).
   - Good matchings (chain-height `h` has `≥ h` earlier unused indices on both axes), the exact
     good-matching spanning identity `0 = x_L ∏_{i ∈ R} (1 - u_i - ∑_{j ∈ T} x_{ij})`, and the full
     Good-Matching Spanning Theorem for `B_k` modulo `I_k`.
   - `p + 1`-color blowup construction & cancellation over `ZMod p`: exact scaling `N ↦ (p + 2) N`,
     `g ↦ p g`, pullback mapping `I_{2D + 1}` into `I_D`, and the iterated `s`-step mass-one linear
     functional killing `I_{2^s - 1}` (instantiated at `p = 2` and `p = 3`).
   - Simultaneous dual-prime overlap & rank bound: unit-vector support-projection overlap
     `⟨w_m, w_v⟩_{supp w_r} ≥ (49 - 15) / 64 > 1 / 2`, moment-order inequality
     `L P^{1/q} ≥ ‖(Y - q)_+‖_q ≥ ‖Y‖_2 - q`, Bernoulli threshold `≥ 7/8` for `r ≥ 16^4 b_*^6`,
     and pigeonhole over `v` sizes yielding a common `k` with `ρ(k, k + 2^s - 1) ≥ F / (2 v)`.
   - Exact vanishing obstruction at `q = p^{ord_p g}`: Freshman's dream `(1 + X)^g = (1 + X^q)^{g/q}`
     in `(ZMod p)[X]` proves `1 ∈ I_q` and hence `ρ(k, k + q) = 0`.

2. **Section 2 — Generalized Multi-Miss Alarm-Score Closure-Game Walk & 6-Valued Rung-2 Density
   Engine (`93S` §§4–5).**

3. **Section 3 — Self-Contained `ℤ/6ℤ` Entropic Marton/PFR Inverse, Random-Swap Matroid
   Supermartingale, Tie-Forest Counting, & Constant-`T` Master Scaling (`93S` §6).**
-/

@[expose] public section

namespace CampWishlist.Seam93S

open scoped BigOperators
open CampWishlist.Seam92S

/-! ## Section 1: Simultaneous `p = 2, 3` OPHP Board-Rank Algebra (`93S` §1) -/

section OPHPBoardAlgebra

/-! ### 1A. Partial Matchings, Board Function Algebra, Filtrations & Quotients -/

/-- A partial matching on the `m × v` bipartite board `Fin m × Fin v` (`93S` §1). -/
@[ext]
structure PartialMatching (m v : ℕ) where
  edges : Finset (Fin m × Fin v)
  row_inj : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.1 = e₂.1 → e₁ = e₂
  col_inj : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.2 = e₂.2 → e₁ = e₂
  deriving DecidableEq

namespace PartialMatching

variable {m v : ℕ}

/-- Number of edges `|M|` in a partial matching. -/
def size (M : PartialMatching m v) : ℕ := M.edges.card

/-- Matched rows of `M`. -/
def rows (M : PartialMatching m v) : Finset (Fin m) := M.edges.image Prod.fst

/-- Matched columns of `M`. -/
def cols (M : PartialMatching m v) : Finset (Fin v) := M.edges.image Prod.snd

/-- The empty partial matching. -/
def empty (m v : ℕ) : PartialMatching m v where
  edges := ∅
  row_inj := by simp
  col_inj := by simp

instance : EmptyCollection (PartialMatching m v) := ⟨PartialMatching.empty m v⟩

@[simp] theorem empty_edges : (∅ : PartialMatching m v).edges = ∅ := rfl
@[simp] theorem empty_size : (∅ : PartialMatching m v).size = 0 := rfl
@[simp] theorem empty_rows : (∅ : PartialMatching m v).rows = ∅ := rfl
@[simp] theorem empty_cols : (∅ : PartialMatching m v).cols = ∅ := rfl

/-- Finite-type instance on `PartialMatching m v` via subtype of `Finset (Fin m × Fin v)`. -/
noncomputable instance fintype : Fintype (PartialMatching m v) := by
  classical
  exact Fintype.ofEquiv
    { s : Finset (Fin m × Fin v) //
      (∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁.2 = e₂.2 → e₁ = e₂) }
    { toFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
      invFun := fun M => ⟨M.edges, M.row_inj, M.col_inj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A sub-finset of a partial matching is a partial matching. -/
def restrict (M : PartialMatching m v) (S : Finset (Fin m × Fin v)) (hS : S ⊆ M.edges) :
    PartialMatching m v where
  edges := S
  row_inj := fun e₁ h₁ e₂ h₂ h => M.row_inj e₁ (hS h₁) e₂ (hS h₂) h
  col_inj := fun e₁ h₁ e₂ h₂ h => M.col_inj e₁ (hS h₁) e₂ (hS h₂) h

/-- Transpose of an `m × v` partial matching is a `v × m` partial matching. -/
def transpose (M : PartialMatching m v) : PartialMatching v m where
  edges := M.edges.image Prod.swap
  row_inj := by
    intro e₁ h₁ e₂ h₂ hrow
    rcases Finset.mem_image.mp h₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨p₂, hp₂, rfl⟩
    have := M.col_inj p₁ hp₁ p₂ hp₂ hrow
    subst this; rfl
  col_inj := by
    intro e₁ h₁ e₂ h₂ hcol
    rcases Finset.mem_image.mp h₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨p₂, hp₂, rfl⟩
    have := M.row_inj p₁ hp₁ p₂ hp₂ hcol
    subst this; rfl

@[simp]
theorem transpose_transpose (M : PartialMatching m v) : M.transpose.transpose = M := by
  ext e
  simp only [transpose, Finset.mem_image]
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    simpa using hq
  · intro he
    exact ⟨e.swap, ⟨e, he, rfl⟩, by simp⟩

theorem card_rows (M : PartialMatching m v) : M.rows.card = M.size := by
  unfold rows size
  exact Finset.card_image_iff.mpr fun e₁ h₁ e₂ h₂ h => M.row_inj e₁ h₁ e₂ h₂ h

theorem card_cols (M : PartialMatching m v) : M.cols.card = M.size := by
  unfold cols size
  exact Finset.card_image_iff.mpr fun e₁ h₁ e₂ h₂ h => M.col_inj e₁ h₁ e₂ h₂ h

theorem size_le_min (M : PartialMatching m v) : M.size ≤ min m v := by
  refine le_min ?_ ?_
  · rw [← M.card_rows]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  · rw [← M.card_cols]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin v)

theorem mem_rows_iff {M : PartialMatching m v} {i : Fin m} :
    i ∈ M.rows ↔ ∃ j : Fin v, (i, j) ∈ M.edges := by
  unfold rows
  simp only [Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a, b, hab, h⟩ => ⟨b, h ▸ hab⟩, fun ⟨j, hj⟩ => ⟨i, j, hj, rfl⟩⟩

theorem mem_cols_iff {M : PartialMatching m v} {j : Fin v} :
    j ∈ M.cols ↔ ∃ i : Fin m, (i, j) ∈ M.edges := by
  unfold cols
  simp only [Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a, b, hab, h⟩ => ⟨a, h ▸ hab⟩, fun ⟨i, hi⟩ => ⟨i, j, hi, rfl⟩⟩

/-- Singleton partial matching `{e}`. -/
def single (e : Fin m × Fin v) : PartialMatching m v where
  edges := {e}
  row_inj := by simp
  col_inj := by simp

@[simp] theorem single_size (e : Fin m × Fin v) : (single e).size = 1 := by simp [single, size]

end PartialMatching

/-- Algebra of `K`-valued functions on all `m × v` partial matchings (`93S` §1). -/
abbrev BoardFunc (K : Type*) (m v : ℕ) : Type _ :=
  PartialMatching m v → K

section BoardRing

variable {K : Type*} [Field K] {m v : ℕ}

/-- Edge indicator `x_e` on the `m × v` board (`93S` §1). -/
def edgeInd (K : Type*) [Field K] {m v : ℕ} (e : Fin m × Fin v) : BoardFunc K m v :=
  fun N => if e ∈ N.edges then 1 else 0

/-- Matching monomial `x_M = ∏_{e ∈ M} x_e` on the `m × v` board (`93S` §1). -/
def monomial (K : Type*) [Field K] {m v : ℕ} (M : PartialMatching m v) : BoardFunc K m v :=
  ∏ e ∈ M.edges, edgeInd K e

/-- Pointwise evaluation of `x_M`: `x_M(N) = 1` iff `M ⊆ N`, else `0`. -/
theorem monomial_apply (M N : PartialMatching m v) :
    monomial K M N = if M.edges ⊆ N.edges then 1 else 0 := by
  unfold monomial edgeInd
  rw [Finset.prod_apply]
  by_cases hsub : M.edges ⊆ N.edges
  · simp only [hsub, ↓reduceIte]
    refine Finset.prod_eq_one fun e he => by simp [hsub he]
  · simp only [hsub, ↓reduceIte]
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨e, heM, heN⟩
    exact Finset.prod_eq_zero heM (by simp [heN])

@[simp]
theorem monomial_empty : monomial K (∅ : PartialMatching m v) = 1 := by
  ext N
  simp [monomial_apply]

@[simp]
theorem monomial_single (e : Fin m × Fin v) : monomial K (PartialMatching.single e) = edgeInd K e := by
  ext N
  simp [monomial_apply, edgeInd, PartialMatching.single]

/-- Product of two matching monomials: either `0` (if edges conflict) or `x_{M₁ ∪ M₂}` of size
`≤ |M₁| + |M₂|`. -/
theorem monomial_mul (M₁ M₂ : PartialMatching m v) :
    (∃ M : PartialMatching m v, M.edges = M₁.edges ∪ M₂.edges ∧
      M.size ≤ M₁.size + M₂.size ∧ monomial K M₁ * monomial K M₂ = monomial K M) ∨
    monomial K M₁ * monomial K M₂ = 0 := by
  by_cases hcompat :
      (∀ e₁ ∈ M₁.edges ∪ M₂.edges, ∀ e₂ ∈ M₁.edges ∪ M₂.edges, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ M₁.edges ∪ M₂.edges, ∀ e₂ ∈ M₁.edges ∪ M₂.edges, e₁.2 = e₂.2 → e₁ = e₂)
  · left
    let M : PartialMatching m v := ⟨M₁.edges ∪ M₂.edges, hcompat.1, hcompat.2⟩
    refine ⟨M, rfl, Finset.card_union_le M₁.edges M₂.edges, ?_⟩
    ext N
    simp only [Pi.mul_apply, monomial_apply, M, Finset.union_subset_iff]
    by_cases h1 : M₁.edges ⊆ N.edges <;> by_cases h2 : M₂.edges ⊆ N.edges <;> simp [h1, h2]
  · right
    ext N
    simp only [Pi.mul_apply, Pi.zero_apply, monomial_apply]
    by_cases h1 : M₁.edges ⊆ N.edges
    · by_cases h2 : M₂.edges ⊆ N.edges
      · exfalso
        apply hcompat
        have hunion : M₁.edges ∪ M₂.edges ⊆ N.edges := Finset.union_subset h1 h2
        exact ⟨fun e₁ he₁ e₂ he₂ hr => N.row_inj e₁ (hunion he₁) e₂ (hunion he₂) hr,
               fun e₁ he₁ e₂ he₂ hc => N.col_inj e₁ (hunion he₁) e₂ (hunion he₂) hc⟩
      · simp [h1, h2]
    · simp [h1]

/-- Row vacancy polynomial `u_i = 1 - ∑_j x_{i,j}` (`93S` §1). -/
def rowVac (K : Type*) [Field K] {m v : ℕ} (i : Fin m) : BoardFunc K m v :=
  1 - ∑ j : Fin v, edgeInd K (i, j)

/-- Column vacancy polynomial `u_j = 1 - ∑_i x_{i,j}` (`93S` §1). -/
def colVac (K : Type*) [Field K] {m v : ℕ} (j : Fin v) : BoardFunc K m v :=
  1 - ∑ i : Fin m, edgeInd K (i, j)

/-- Unified vertex vacancy polynomial `u_x` for `x : Fin m ⊕ Fin v` (`93S` §1). -/
def vertexVac (K : Type*) [Field K] {m v : ℕ} : Fin m ⊕ Fin v → BoardFunc K m v
  | Sum.inl i => rowVac K i
  | Sum.inr j => colVac K j

theorem sum_edgeInd_row_apply (i : Fin m) (N : PartialMatching m v) :
    (∑ j : Fin v, edgeInd K (i, j)) N = if i ∈ N.rows then 1 else 0 := by
  rw [Finset.sum_apply]
  by_cases hi : i ∈ N.rows
  · simp only [hi, ↓reduceIte]
    rcases PartialMatching.mem_rows_iff.mp hi with ⟨j₀, hj₀⟩
    rw [Finset.sum_eq_single j₀]
    · simp [edgeInd, hj₀]
    · intro j _ hjne
      have hnot : (i, j) ∉ N.edges := by
        intro hmem
        have heq := N.row_inj (i, j) hmem (i, j₀) hj₀ rfl
        exact hjne (congrArg Prod.snd heq)
      simp [edgeInd, hnot]
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : (i, j) ∉ N.edges := fun hmem => hi (PartialMatching.mem_rows_iff.mpr ⟨j, hmem⟩)
    simp [edgeInd, hnot]

theorem sum_edgeInd_col_apply (j : Fin v) (N : PartialMatching m v) :
    (∑ i : Fin m, edgeInd K (i, j)) N = if j ∈ N.cols then 1 else 0 := by
  rw [Finset.sum_apply]
  by_cases hj : j ∈ N.cols
  · simp only [hj, ↓reduceIte]
    rcases PartialMatching.mem_cols_iff.mp hj with ⟨i₀, hi₀⟩
    rw [Finset.sum_eq_single i₀]
    · simp [edgeInd, hi₀]
    · intro i _ hine
      have hnot : (i, j) ∉ N.edges := by
        intro hmem
        have heq := N.col_inj (i, j) hmem (i₀, j) hi₀ rfl
        exact hine (congrArg Prod.fst heq)
      simp [edgeInd, hnot]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : (i, j) ∉ N.edges := fun hmem => hj (PartialMatching.mem_cols_iff.mpr ⟨i, hmem⟩)
    simp [edgeInd, hnot]

theorem rowVac_apply (i : Fin m) (N : PartialMatching m v) :
    rowVac K i N = if i ∉ N.rows then 1 else 0 := by
  unfold rowVac
  simp only [Pi.sub_apply, Pi.one_apply, sum_edgeInd_row_apply]
  by_cases hi : i ∈ N.rows <;> simp [hi]

theorem colVac_apply (j : Fin v) (N : PartialMatching m v) :
    colVac K j N = if j ∉ N.cols then 1 else 0 := by
  unfold colVac
  simp only [Pi.sub_apply, Pi.one_apply, sum_edgeInd_col_apply]
  by_cases hj : j ∈ N.cols <;> simp [hj]

theorem edgeInd_sq (e : Fin m × Fin v) : edgeInd K e * edgeInd K e = edgeInd K e := by
  ext N; by_cases h : e ∈ N.edges <;> simp [edgeInd, h]

theorem rowVac_sq (i : Fin m) :
    (rowVac K (v := v) i) * (rowVac K (v := v) i) = rowVac K (v := v) i := by
  ext N; simp only [Pi.mul_apply, rowVac_apply]; by_cases h : i ∉ N.rows <;> simp [h]

theorem colVac_sq (j : Fin v) :
    (colVac K (m := m) j) * (colVac K (m := m) j) = colVac K (m := m) j := by
  ext N; simp only [Pi.mul_apply, colVac_apply]; by_cases h : j ∉ N.cols <;> simp [h]

/-- Degree-`j` board filtration `B_j = span { x_M | |M| ≤ j }` (`93S` §1). -/
def boardFilt (K : Type*) [Field K] (m v j : ℕ) : Submodule K (BoardFunc K m v) :=
  Submodule.span K { f | ∃ M : PartialMatching m v, M.size ≤ j ∧ f = monomial K M }

/-- Degree-`j` vacancy ideal `I_j = ∑_x u_x B_{j-1}` (with `I_0 = ⊥`) (`93S` §1). -/
def vacIdeal (K : Type*) [Field K] (m v : ℕ) : ℕ → Submodule K (BoardFunc K m v)
  | 0 => ⊥
  | j + 1 =>
      ⨆ x : Fin m ⊕ Fin v, (boardFilt K m v j).map (LinearMap.mulLeft K (vertexVac K x))

theorem monomial_mem_boardFilt {M : PartialMatching m v} {j : ℕ} (h : M.size ≤ j) :
    monomial K M ∈ boardFilt K m v j :=
  Submodule.subset_span ⟨M, h, rfl⟩

theorem one_mem_boardFilt (j : ℕ) : (1 : BoardFunc K m v) ∈ boardFilt K m v j := by
  rw [← monomial_empty (K := K)]
  exact monomial_mem_boardFilt (Nat.zero_le j)

theorem edgeInd_mem_boardFilt (e : Fin m × Fin v) {j : ℕ} (hj : 1 ≤ j) :
    edgeInd K e ∈ boardFilt K m v j := by
  rw [← monomial_single (K := K)]
  exact monomial_mem_boardFilt (by simpa using hj)

theorem vertexVac_mem_boardFilt (x : Fin m ⊕ Fin v) {j : ℕ} (hj : 1 ≤ j) :
    vertexVac K x ∈ boardFilt K m v j := by
  cases x with
  | inl i =>
    unfold vertexVac rowVac
    exact Submodule.sub_mem _ (one_mem_boardFilt j)
      (Submodule.sum_mem _ fun c _ => edgeInd_mem_boardFilt (i, c) hj)
  | inr c =>
    unfold vertexVac colVac
    exact Submodule.sub_mem _ (one_mem_boardFilt j)
      (Submodule.sum_mem _ fun i _ => edgeInd_mem_boardFilt (i, c) hj)

theorem boardFilt_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    boardFilt K m v j₁ ≤ boardFilt K m v j₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨M, hM, rfl⟩
  exact ⟨M, hM.trans h, rfl⟩

/-- Filtration-preserving multiplication: `B_j * B_t ⊆ B_{j + t}` (`93S` §1). -/
theorem mul_mem_boardFilt {f g : BoardFunc K m v} {j t : ℕ}
    (hf : f ∈ boardFilt K m v j) (hg : g ∈ boardFilt K m v t) :
    f * g ∈ boardFilt K m v (j + t) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨M₁, hM₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨M₂, hM₂, rfl⟩
      rcases monomial_mul (K := K) M₁ M₂ with ⟨M, _, hMsize, hMeq⟩ | h0
      · rw [hMeq]
        exact monomial_mem_boardFilt (hMsize.trans (Nat.add_le_add hM₁ hM₂))
      · rw [h0]
        exact Submodule.zero_mem _
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- `I_j ≤ B_j` for every `j`. -/
theorem vacIdeal_le_boardFilt (j : ℕ) : vacIdeal K m v j ≤ boardFilt K m v j := by
  cases j with
  | zero => exact bot_le
  | succ j =>
    refine iSup_le fun x => ?_
    rintro _ ⟨f, hf, rfl⟩
    simpa [LinearMap.mulLeft_apply, Nat.add_comm] using
      mul_mem_boardFilt (vertexVac_mem_boardFilt (K := K) x le_rfl) hf

theorem vacIdeal_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    vacIdeal K m v j₁ ≤ vacIdeal K m v j₂ := by
  cases j₁ with
  | zero => exact bot_le
  | succ j₁ =>
    cases j₂ with
    | zero => omega
    | succ j₂ =>
      refine iSup_le fun x => le_trans ?_ (le_iSup _ x)
      exact Submodule.map_mono (boardFilt_mono (by omega))

theorem vertexVac_mul_mem_vacIdeal (x : Fin m ⊕ Fin v) {f : BoardFunc K m v} {j : ℕ}
    (hf : f ∈ boardFilt K m v j) :
    vertexVac K x * f ∈ vacIdeal K m v (j + 1) :=
  Submodule.mem_iSup_of_mem x ⟨f, hf, rfl⟩

/-- Multiplication by `B_t` preserves the vacancy ideal filtration with shift `t`:
`I_j * B_t ⊆ I_{j + t}` (`93S` §1). -/
theorem mul_mem_vacIdeal_right {f g : BoardFunc K m v} {j t : ℕ}
    (hf : f ∈ vacIdeal K m v j) (hg : g ∈ boardFilt K m v t) :
    f * g ∈ vacIdeal K m v (j + t) := by
  cases j with
  | zero =>
    rw [vacIdeal, Submodule.mem_bot] at hf
    rw [hf, zero_mul]
    exact Submodule.zero_mem _
  | succ j =>
    have hle : vacIdeal K m v (j + 1) ≤
        Submodule.comap (LinearMap.mulRight K g) (vacIdeal K m v (j + 1 + t)) := by
      refine iSup_le fun x => ?_
      rintro _ ⟨h, hh, rfl⟩
      show (vertexVac K x * h) * g ∈ vacIdeal K m v (j + 1 + t)
      rw [mul_assoc, show j + 1 + t = (j + t) + 1 by omega]
      exact vertexVac_mul_mem_vacIdeal x (mul_mem_boardFilt hh hg)
    exact hle hf

theorem mul_mem_vacIdeal_left {f g : BoardFunc K m v} {j t : ℕ}
    (hf : f ∈ boardFilt K m v t) (hg : g ∈ vacIdeal K m v j) :
    f * g ∈ vacIdeal K m v (j + t) := by
  rw [mul_comm]
  exact mul_mem_vacIdeal_right hg hf

/-- Board quotient `Q_j = B_j / I_j` (`93S` §1). -/
abbrev BoardQuot (K : Type*) [Field K] (m v j : ℕ) : Type _ :=
  ↥(boardFilt K m v j) ⧸ (vacIdeal K m v j).comap (boardFilt K m v j).subtype

/-- Canonical transition map `Q_k →ₗ[K] Q_l` for `k ≤ l` (`93S` §1). -/
noncomputable def transitionMap (K : Type*) [Field K] (m v : ℕ) {k l : ℕ} (h : k ≤ l) :
    BoardQuot K m v k →ₗ[K] BoardQuot K m v l :=
  Submodule.mapQ
    ((vacIdeal K m v k).comap (boardFilt K m v k).subtype)
    ((vacIdeal K m v l).comap (boardFilt K m v l).subtype)
    (Submodule.inclusion (boardFilt_mono h))
    (fun _f hf => vacIdeal_mono h hf)

/-- Filtration-preserving multiplication action `Q_j →ₗ[K] Q_{j + t}` by `g ∈ B_t` (`93S` §1). -/
noncomputable def mulActionQ (K : Type*) [Field K] (m v j t : ℕ)
    (g : BoardFunc K m v) (hg : g ∈ boardFilt K m v t) :
    BoardQuot K m v j →ₗ[K] BoardQuot K m v (j + t) :=
  Submodule.mapQ
    ((vacIdeal K m v j).comap (boardFilt K m v j).subtype)
    ((vacIdeal K m v (j + t)).comap (boardFilt K m v (j + t)).subtype)
    { toFun := fun f => ⟨f.1 * g, mul_mem_boardFilt f.2 hg⟩
      map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 g)
      map_smul' := fun c a => Subtype.ext (smul_mul_assoc c a.1 g) }
    (fun _f hf => mul_mem_vacIdeal_right hf hg)

/-- Board rank `ρ(k, l) = rank(1 : Q_k → Q_l)` (`93S` §1). -/
noncomputable def boardRank (K : Type*) [Field K] (m v : ℕ) {k l : ℕ} (h : k ≤ l) : ℕ :=
  Module.finrank K (LinearMap.range (transitionMap K m v h))

/-- If `1 ∈ I_q`, then `B_k ≤ I_{k + q}` and `ρ(k, k + q) = 0` (`93S` §1). -/
theorem boardRank_eq_zero_of_one_mem_vacIdeal {q : ℕ}
    (h1 : (1 : BoardFunc K m v) ∈ vacIdeal K m v q) (k : ℕ) :
    boardRank K m v (Nat.le_add_right k q) = 0 := by
  have hzero : transitionMap K m v (Nat.le_add_right k q) = 0 := by
    refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun f => ?_
    simp only [LinearMap.zero_apply, transitionMap, Submodule.mapQ_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    show f.1 ∈ vacIdeal K m v (k + q)
    have hmul := mul_mem_vacIdeal_left f.2 h1
    rw [mul_one, Nat.add_comm] at hmul
    exact hmul
  unfold boardRank
  rw [hzero, LinearMap.range_zero, finrank_bot]

end BoardRing

/-! ### 1B. Board Weight, Inversion/Exchange Lemma & Unique Pool Extremizers -/

section BoardWeight

variable {m v : ℕ}

/-- Edge weight `(m - i)(v - j)` (equivalent to 1-indexed `(m + 1 - i)(v + 1 - j)`) (`93S` §1). -/
def edgeWeight (m v : ℕ) (e : Fin m × Fin v) : ℕ :=
  (m - e.1.val) * (v - e.2.val)

/-- Total weight of a partial matching `w(M) = ∑_{e ∈ M} (m - i)(v - j)` (`93S` §1). -/
def boardWeight (M : PartialMatching m v) : ℕ :=
  ∑ e ∈ M.edges, edgeWeight m v e

/-- **Exact Inversion/Exchange Identity (`93S` §1):**
Uncrossing an inversion `(i₁, j₂), (i₂, j₁)` (`i₁ < i₂`, `j₁ < j₂`) strictly increases total weight
by `(i₂ - i₁)(j₂ - j₁) > 0`. -/
theorem edgeWeight_exchange_eq {i₁ i₂ : Fin m} {j₁ j₂ : Fin v}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    edgeWeight m v (i₁, j₁) + edgeWeight m v (i₂, j₂) =
      edgeWeight m v (i₁, j₂) + edgeWeight m v (i₂, j₁) +
        (i₂.val - i₁.val) * (j₂.val - j₁.val) := by
  unfold edgeWeight
  have hi1 : i₁.val < m := i₁.isLt
  have hi2 : i₂.val < m := i₂.isLt
  have hj1 : j₁.val < v := j₁.isLt
  have hj2 : j₂.val < v := j₂.isLt
  have hi' : i₁.val < i₂.val := hi
  have hj' : j₁.val < j₂.val := hj
  zify [le_of_lt hi1, le_of_lt hi2, le_of_lt hj1, le_of_lt hj2, le_of_lt hi', le_of_lt hj']
  ring

theorem edgeWeight_exchange_lt {i₁ i₂ : Fin m} {j₁ j₂ : Fin v}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    edgeWeight m v (i₁, j₂) + edgeWeight m v (i₂, j₁) <
      edgeWeight m v (i₁, j₁) + edgeWeight m v (i₂, j₂) := by
  rw [edgeWeight_exchange_eq hi hj]
  have h1 : 0 < i₂.val - i₁.val := Nat.sub_pos_of_lt hi
  have h2 : 0 < j₂.val - j₁.val := Nat.sub_pos_of_lt hj
  have hpos : 0 < (i₂.val - i₁.val) * (j₂.val - j₁.val) := Nat.mul_pos h1 h2
  omega

/-- Shifting a row strictly earlier strictly increases edge weight. -/
theorem edgeWeight_row_shift_lt {i₁ i₂ : Fin m} {j : Fin v} (hi : i₁ < i₂) :
    edgeWeight m v (i₂, j) < edgeWeight m v (i₁, j) := by
  unfold edgeWeight
  have hi1 : i₁.val < m := i₁.isLt
  have hi2 : i₂.val < m := i₂.isLt
  have hj : 0 < v - j.val := Nat.sub_pos_of_lt j.isLt
  have hsub : m - i₂.val < m - i₁.val := by omega
  exact Nat.mul_lt_mul_of_pos_right hsub hj

/-- Shifting a column strictly earlier strictly increases edge weight. -/
theorem edgeWeight_col_shift_lt {i : Fin m} {j₁ j₂ : Fin v} (hj : j₁ < j₂) :
    edgeWeight m v (i, j₂) < edgeWeight m v (i, j₁) := by
  unfold edgeWeight
  have hj1 : j₁.val < v := j₁.isLt
  have hj2 : j₂.val < v := j₂.isLt
  have hi : 0 < m - i.val := Nat.sub_pos_of_lt i.isLt
  have hsub : v - j₂.val < v - j₁.val := by omega
  exact Nat.mul_lt_mul_of_pos_left hsub hi

/-- Strictly increasing pairing on fixed row/column pools `R, C` of equal size `k`. -/
def incPairing {k : ℕ} (R : Finset (Fin m)) (C : Finset (Fin v))
    (hR : R.card = k) (hC : C.card = k) : PartialMatching m v where
  edges := Finset.univ.image (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC t))
  row_inj := by
    intro e₁ h₁ e₂ h₂ hr
    rcases Finset.mem_image.mp h₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨t₂, _, rfl⟩
    have : t₁ = t₂ := (R.orderEmbOfFin hR).injective hr
    subst this; rfl
  col_inj := by
    intro e₁ h₁ e₂ h₂ hc
    rcases Finset.mem_image.mp h₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨t₂, _, rfl⟩
    have : t₁ = t₂ := (C.orderEmbOfFin hC).injective hc
    subst this; rfl

/-- Strictly decreasing pairing on fixed row/column pools `R, C` of equal size `k`. -/
def decPairing {k : ℕ} (R : Finset (Fin m)) (C : Finset (Fin v))
    (hR : R.card = k) (hC : C.card = k) : PartialMatching m v where
  edges := Finset.univ.image (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC t.rev))
  row_inj := by
    intro e₁ h₁ e₂ h₂ hr
    rcases Finset.mem_image.mp h₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨t₂, _, rfl⟩
    have : t₁ = t₂ := (R.orderEmbOfFin hR).injective hr
    subst this; rfl
  col_inj := by
    intro e₁ h₁ e₂ h₂ hc
    rcases Finset.mem_image.mp h₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨t₂, _, rfl⟩
    have hrev : t₁.rev = t₂.rev := (C.orderEmbOfFin hC).injective hc
    have : t₁ = t₂ := Fin.rev_injective hrev
    subst this; rfl

theorem incPairing_rows {k : ℕ} (R : Finset (Fin m)) (C : Finset (Fin v))
    (hR : R.card = k) (hC : C.card = k) :
    (incPairing R C hR hC).rows = R := by
  ext r
  simp only [PartialMatching.rows, incPairing, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact Finset.orderEmbOfFin_mem R hR t
  · intro hr
    obtain ⟨t, ht⟩ := (Finset.range_orderEmbOfFin R hR).symm ▸ (show r ∈ (R : Set (Fin m)) from hr)
    exact ⟨(R.orderEmbOfFin hR t, C.orderEmbOfFin hC t), ⟨t, rfl⟩, ht⟩

theorem incPairing_cols {k : ℕ} (R : Finset (Fin m)) (C : Finset (Fin v))
    (hR : R.card = k) (hC : C.card = k) :
    (incPairing R C hR hC).cols = C := by
  ext c
  simp only [PartialMatching.cols, incPairing, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact Finset.orderEmbOfFin_mem C hC t
  · intro hc
    obtain ⟨t, ht⟩ := (Finset.range_orderEmbOfFin C hC).symm ▸ (show c ∈ (C : Set (Fin v)) from hc)
    exact ⟨(R.orderEmbOfFin hR t, C.orderEmbOfFin hC t), ⟨t, rfl⟩, ht⟩

theorem decPairing_rows {k : ℕ} (R : Finset (Fin m)) (C : Finset (Fin v))
    (hR : R.card = k) (hC : C.card = k) :
    (decPairing R C hR hC).rows = R := by
  ext r
  simp only [PartialMatching.rows, decPairing, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact Finset.orderEmbOfFin_mem R hR t
  · intro hr
    obtain ⟨t, ht⟩ := (Finset.range_orderEmbOfFin R hR).symm ▸ (show r ∈ (R : Set (Fin m)) from hr)
    exact ⟨(R.orderEmbOfFin hR t, C.orderEmbOfFin hC t.rev), ⟨t, rfl⟩, ht⟩

theorem decPairing_cols {k : ℕ} (R : Finset (Fin m)) (C : Finset (Fin v))
    (hR : R.card = k) (hC : C.card = k) :
    (decPairing R C hR hC).cols = C := by
  ext c
  simp only [PartialMatching.cols, decPairing, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact Finset.orderEmbOfFin_mem C hC t.rev
  · intro hc
    obtain ⟨t, ht⟩ := (Finset.range_orderEmbOfFin C hC).symm ▸ (show c ∈ (C : Set (Fin v)) from hc)
    exact ⟨(R.orderEmbOfFin hR t.rev, C.orderEmbOfFin hC t.rev.rev), ⟨t.rev, rfl⟩, by simpa using ht⟩

/-- Number of inversions of a permutation `σ : Equiv.Perm (Fin k)`. -/
def permInversions {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℕ :=
  (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

private lemma permInversions_eq_zero_iff {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    permInversions σ = 0 ↔ σ = 1 := by
  constructor
  · intro h0
    have hmono : StrictMono σ := by
      intro a b hab
      by_contra hnot
      push Not at hnot
      have hlt : σ b < σ a := lt_of_le_of_ne hnot (fun heq => hab.ne (σ.injective heq).symm)
      have hmem : (a, b) ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ σ p.2 < σ p.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hlt⟩
      have hpos : 0 < permInversions σ := Finset.card_pos.mpr ⟨(a, b), hmem⟩
      omega
    ext i
    have hge : ∀ (n : ℕ) (hn : n < k), n ≤ (σ ⟨n, hn⟩).val := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have hlt : (σ ⟨n, by omega⟩).val < (σ ⟨n + 1, hn⟩).val :=
          hmono (Fin.lt_def.mpr (Nat.lt_succ_self n))
        omega
    have hinv_mono : StrictMono σ.symm := by
      intro a b hab
      by_contra hle
      push Not at hle
      have := hmono.monotone hle
      simp only [Equiv.apply_symm_apply] at this
      exact not_le_of_gt hab this
    have hle : ∀ (n : ℕ) (hn : n < k), n ≤ (σ.symm ⟨n, hn⟩).val := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have hlt : (σ.symm ⟨n, by omega⟩).val < (σ.symm ⟨n + 1, hn⟩).val :=
          hinv_mono (Fin.lt_def.mpr (Nat.lt_succ_self n))
        omega
    have h1 := hge i.val i.isLt
    have h2 := hle (σ i).val (σ i).isLt
    simp only [Fin.eta, Equiv.symm_apply_apply] at h1 h2
    simp only [Equiv.Perm.coe_one, id_eq]
    omega
  · rintro rfl
    unfold permInversions
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    simp only [Equiv.Perm.coe_one, id_eq, not_and, not_lt]
    exact fun h => le_of_lt h

private lemma exists_adj_inversion {k : ℕ} {σ : Equiv.Perm (Fin k)} (hne : σ ≠ 1) :
    ∃ (t : ℕ) (ht : t + 1 < k), σ ⟨t + 1, ht⟩ < σ ⟨t, by omega⟩ := by
  by_contra hall
  push Not at hall
  have hmono : ∀ a b : Fin k, a ≤ b → σ a ≤ σ b := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ x : ℕ, (hx : x + d < k) → σ ⟨x, by omega⟩ ≤ σ ⟨x + d, hx⟩ := by
      intro d
      induction d with
      | zero => intro x hx; exact le_rfl
      | succ d ih =>
        intro x hx
        have h1 := ih x (by omega)
        have h2 := hall (x + d) (by omega)
        exact h1.trans h2
    have hdiff := hstep (b.val - a.val) a.val (by
      have : a.val ≤ b.val := hab
      have : b.val < k := b.isLt
      omega)
    have heq : (⟨a.val + (b.val - a.val), by have := hab; have := b.isLt; omega⟩ : Fin k) = b := by
      apply Fin.ext; dsimp; have : a.val ≤ b.val := hab; omega
    simpa [heq] using hdiff
  have h0 : permInversions σ = 0 := by
    unfold permInversions
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    simp only [not_and, not_lt]
    intro hlt
    exact hmono p.1 p.2 (le_of_lt hlt)
  exact hne ((permInversions_eq_zero_iff σ).mp h0)

private lemma permInversions_swap_adj_lt {k : ℕ} (σ : Equiv.Perm (Fin k))
    (t : ℕ) (ht : t + 1 < k) (hinv : σ ⟨t + 1, ht⟩ < σ ⟨t, by omega⟩) :
    permInversions (σ * Equiv.swap (⟨t, by omega⟩ : Fin k) ⟨t + 1, ht⟩) < permInversions σ := by
  let a : Fin k := ⟨t, by omega⟩
  let b : Fin k := ⟨t + 1, ht⟩
  let τ : Equiv.Perm (Fin k) := Equiv.swap a b
  let σ' : Equiv.Perm (Fin k) := σ * τ
  let invSet (π : Equiv.Perm (Fin k)) : Finset (Fin k × Fin k) :=
    Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ π p.2 < π p.1)
  -- Show `(invSet σ').image (Prod.map τ τ) ⊂ invSet σ` (it misses `(a, b)`!).
  have hsub : (invSet σ').image (Prod.map τ τ) ⊆ (invSet σ).erase (a, b) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases (Finset.mem_filter.mp hxy).2 with ⟨hxy_lt, hval_lt⟩
    have hxy_ne_ab : (x, y) ≠ (a, b) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [σ', Equiv.Perm.coe_mul, Function.comp_apply, τ, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at hval_lt
      exact lt_asymm hinv hval_lt
    have hτxy_ne_ab : (τ x, τ y) ≠ (a, b) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have hx' : x = b := τ.injective (hx.trans (Equiv.swap_apply_right a b).symm)
      have hy' : y = a := τ.injective (hy.trans (Equiv.swap_apply_left a b).symm)
      subst hx'; subst hy'
      exact not_lt_of_gt (show a < b from Fin.lt_def.mpr (by dsimp [a, b]; omega)) hxy_lt
    have hord : τ x < τ y := by
      by_cases hxa : x = a
      · subst hxa
        have hyb : y ≠ b := fun hy => hxy_ne_ab (Prod.ext rfl hy)
        have hya : y ≠ a := ne_of_gt hxy_lt
        have hgt : t + 1 < y.val := by
          have h1 : t < y.val := hxy_lt
          have h2 : y.val ≠ t + 1 := fun h => hyb (Fin.ext h)
          omega
        simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact Fin.lt_def.mpr hgt
      · by_cases hxb : x = b
        · subst hxb
          have hya : y ≠ a := fun hy => by
            subst hy
            exact not_lt_of_gt (show a < b from Fin.lt_def.mpr (by dsimp [a, b]; omega)) hxy_lt
          have hyb : y ≠ b := ne_of_gt hxy_lt
          simp only [τ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
          exact lt_trans (show a < b from Fin.lt_def.mpr (by dsimp [a, b]; omega)) hxy_lt
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
          by_cases hya : y = a
          · subst hya
            have hlt : x.val < t := hxy_lt
            simp only [τ, Equiv.swap_apply_left]
            exact Fin.lt_def.mpr (by dsimp [b]; omega)
          · by_cases hyb : y = b
            · subst hyb
              have hlt : x.val < t := by
                have h1 : x.val < t + 1 := hxy_lt
                have h2 : x.val ≠ t := fun h => hxa (Fin.ext h)
                omega
              simp only [τ, Equiv.swap_apply_right]
              exact Fin.lt_def.mpr hlt
            · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
              exact hxy_lt
    refine Finset.mem_erase.mpr ⟨hτxy_ne_ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord, ?_⟩⟩
    simpa [σ', Equiv.Perm.coe_mul, Function.comp_apply] using hval_lt
  have hinj : Function.Injective (Prod.map τ τ) :=
    fun p₁ p₂ h => Prod.ext (τ.injective (congrArg Prod.fst h)) (τ.injective (congrArg Prod.snd h))
  have hab_mem : (a, b) ∈ invSet σ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [a, b]; omega), hinv⟩
  calc
    permInversions σ' = ((invSet σ').image (Prod.map τ τ)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((invSet σ).erase (a, b)).card := Finset.card_le_card hsub
    _ < (invSet σ).card := Finset.card_erase_lt_of_mem hab_mem

/-- Weight of a permutation pairing `r ∘ id` with `c ∘ σ` on `Fin k` is uniquely maximized at `σ = 1`. -/
theorem sum_edgeWeight_perm_lt_id {k : ℕ}
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin v) (σ : Equiv.Perm (Fin k)) (hne : σ ≠ 1) :
    (∑ t : Fin k, edgeWeight m v (r t, c (σ t))) < ∑ t : Fin k, edgeWeight m v (r t, c t) := by
  have hind : ∀ n : ℕ, ∀ π : Equiv.Perm (Fin k), permInversions π ≤ n → π ≠ 1 →
      (∑ t : Fin k, edgeWeight m v (r t, c (π t))) < ∑ t : Fin k, edgeWeight m v (r t, c t) := by
    intro n
    induction n with
    | zero =>
      intro π hle hπne
      exact absurd ((permInversions_eq_zero_iff π).mp (Nat.eq_zero_of_le_zero hle)) hπne
    | succ n ih =>
      intro π hle hπne
      obtain ⟨t, ht, hinv⟩ := exists_adj_inversion hπne
      let a : Fin k := ⟨t, by omega⟩
      let b : Fin k := ⟨t + 1, ht⟩
      let τ : Equiv.Perm (Fin k) := Equiv.swap a b
      let π' : Equiv.Perm (Fin k) := π * τ
      have hab_ne : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
      have hstep_lt :
          (∑ x : Fin k, edgeWeight m v (r x, c (π x))) <
            ∑ x : Fin k, edgeWeight m v (r x, c (π' x)) := by
        have hsplit (f : Fin k → ℕ) :
            (∑ x : Fin k, f x) = f a + f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
            ← Finset.add_sum_erase (Finset.univ.erase a) f hb_mem, add_assoc]
        rw [hsplit (fun x => edgeWeight m v (r x, c (π x))),
            hsplit (fun x => edgeWeight m v (r x, c (π' x)))]
        have hrest :
            (∑ x ∈ (Finset.univ.erase a).erase b, edgeWeight m v (r x, c (π x))) =
              ∑ x ∈ (Finset.univ.erase a).erase b, edgeWeight m v (r x, c (π' x)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxb : x ≠ b := Finset.ne_of_mem_erase hx
          have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          simp [π', τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [hrest]
        have hpair :
            edgeWeight m v (r a, c (π a)) + edgeWeight m v (r b, c (π b)) <
              edgeWeight m v (r a, c (π' a)) + edgeWeight m v (r b, c (π' b)) := by
          have hπ'a : π' a = π b := by simp [π', τ]
          have hπ'b : π' b = π a := by simp [π', τ]
          rw [hπ'a, hπ'b]
          exact edgeWeight_exchange_lt
            (r.strictMono (Fin.lt_def.mpr (by dsimp [a, b]; omega)))
            (c.strictMono hinv)
        omega
      have hinv_lt : permInversions π' < permInversions π := permInversions_swap_adj_lt π t ht hinv
      by_cases hπ'1 : π' = 1
      · simpa [hπ'1] using hstep_lt
      · exact lt_trans hstep_lt (ih π' (by omega) hπ'1)
  exact hind (permInversions σ) σ le_rfl hne

/-- Weight of a permutation pairing is uniquely minimized at `σ = Fin.revPerm`. -/
theorem sum_edgeWeight_rev_lt_perm {k : ℕ}
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin v) (σ : Equiv.Perm (Fin k)) (hne : σ ≠ Fin.revPerm) :
    (∑ t : Fin k, edgeWeight m v (r t, c t.rev)) < ∑ t : Fin k, edgeWeight m v (r t, c (σ t)) := by
  have hind : ∀ n : ℕ, ∀ π : Equiv.Perm (Fin k), permInversions (Fin.revPerm * π) ≤ n →
      π ≠ Fin.revPerm →
      (∑ t : Fin k, edgeWeight m v (r t, c t.rev)) < ∑ t : Fin k, edgeWeight m v (r t, c (π t)) := by
    intro n
    induction n with
    | zero =>
      intro π hle hπne
      have h1 : Fin.revPerm * π = 1 :=
        (permInversions_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hle)
      have hrev2 : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin k)) := by
        ext t; simp [Fin.revPerm]
      have : π = Fin.revPerm := by
        calc
          π = 1 * π := (one_mul π).symm
          _ = (Fin.revPerm * Fin.revPerm) * π := by rw [hrev2]
          _ = Fin.revPerm * (Fin.revPerm * π) := mul_assoc _ _ _
          _ = Fin.revPerm := by rw [h1, mul_one]
      exact absurd this hπne
    | succ n ih =>
      intro π hle hπne
      have hne1 : Fin.revPerm * π ≠ 1 := by
        intro h1
        have hrev2 : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin k)) := by
          ext t; simp [Fin.revPerm]
        apply hπne
        calc
          π = (Fin.revPerm * Fin.revPerm) * π := by rw [hrev2, one_mul]
          _ = Fin.revPerm * (Fin.revPerm * π) := mul_assoc _ _ _
          _ = Fin.revPerm := by rw [h1, mul_one]
      obtain ⟨t, ht, hinv⟩ := exists_adj_inversion hne1
      let a : Fin k := ⟨t, by omega⟩
      let b : Fin k := ⟨t + 1, ht⟩
      let τ : Equiv.Perm (Fin k) := Equiv.swap a b
      let π' : Equiv.Perm (Fin k) := π * τ
      have hab_ne : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
      -- `hinv : (π b).rev < (π a).rev`, i.e., `π a < π b`!
      have hπ_lt : π a < π b := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply] at hinv
        exact Fin.rev_lt_rev.mp hinv
      have hstep_lt :
          (∑ x : Fin k, edgeWeight m v (r x, c (π' x))) <
            ∑ x : Fin k, edgeWeight m v (r x, c (π x)) := by
        have hsplit (f : Fin k → ℕ) :
            (∑ x : Fin k, f x) = f a + f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
            ← Finset.add_sum_erase (Finset.univ.erase a) f hb_mem, add_assoc]
        rw [hsplit (fun x => edgeWeight m v (r x, c (π' x))),
            hsplit (fun x => edgeWeight m v (r x, c (π x)))]
        have hrest :
            (∑ x ∈ (Finset.univ.erase a).erase b, edgeWeight m v (r x, c (π' x))) =
              ∑ x ∈ (Finset.univ.erase a).erase b, edgeWeight m v (r x, c (π x)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxb : x ≠ b := Finset.ne_of_mem_erase hx
          have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          simp [π', τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [hrest]
        have hpair :
            edgeWeight m v (r a, c (π' a)) + edgeWeight m v (r b, c (π' b)) <
              edgeWeight m v (r a, c (π a)) + edgeWeight m v (r b, c (π b)) := by
          have hπ'a : π' a = π b := by simp [π', τ]
          have hπ'b : π' b = π a := by simp [π', τ]
          rw [hπ'a, hπ'b]
          exact edgeWeight_exchange_lt
            (r.strictMono (Fin.lt_def.mpr (by dsimp [a, b]; omega)))
            (c.strictMono hπ_lt)
        omega
      have hinv_lt : permInversions (Fin.revPerm * π') < permInversions (Fin.revPerm * π) := by
        rw [show Fin.revPerm * π' = (Fin.revPerm * π) * τ by simp [π', mul_assoc]]
        exact permInversions_swap_adj_lt (Fin.revPerm * π) t ht hinv
      by_cases hπ'rev : π' = Fin.revPerm
      · simpa [hπ'rev, Fin.revPerm] using hstep_lt
      · exact lt_trans (ih π' (by omega) hπ'rev) hstep_lt
  exact hind (permInversions (Fin.revPerm * σ)) σ le_rfl hne

private lemma matching_eq_perm_image {k : ℕ} (M : PartialMatching m v)
    (R : Finset (Fin m)) (C : Finset (Fin v)) (hR : R.card = k) (hC : C.card = k)
    (hMR : M.rows = R) (hMC : M.cols = C) :
    ∃ σ : Equiv.Perm (Fin k),
      M.edges = Finset.univ.image (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC (σ t))) := by
  classical
  let r := R.orderEmbOfFin hR
  let c := C.orderEmbOfFin hC
  have hex : ∀ t : Fin k, ∃ s : Fin k, (r t, c s) ∈ M.edges := by
    intro t
    have hrt : r t ∈ M.rows := hMR.symm ▸ Finset.orderEmbOfFin_mem R hR t
    rcases PartialMatching.mem_rows_iff.mp hrt with ⟨j, hj⟩
    have hjC : j ∈ C := hMC ▸ PartialMatching.mem_cols_iff.mpr ⟨r t, hj⟩
    obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin C hC).symm ▸ (show j ∈ (C : Set (Fin v)) from hjC)
    exact ⟨s, hs.symm ▸ hj⟩
  let f : Fin k → Fin k := fun t => Classical.choose (hex t)
  have hf_mem : ∀ t : Fin k, (r t, c (f t)) ∈ M.edges := fun t => Classical.choose_spec (hex t)
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hfeq
    have heq := M.col_inj (r t₁, c (f t₁)) (hf_mem t₁) (r t₂, c (f t₂)) (hf_mem t₂) (by rw [hfeq])
    exact r.injective (congrArg Prod.fst heq)
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  ext ⟨i, j⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hij
    have hiR : i ∈ R := hMR ▸ PartialMatching.mem_rows_iff.mpr ⟨j, hij⟩
    obtain ⟨t, ht⟩ := (Finset.range_orderEmbOfFin R hR).symm ▸ (show i ∈ (R : Set (Fin m)) from hiR)
    have hmem : (r t, c (σ t)) ∈ M.edges := hf_mem t
    have heq := M.row_inj (r t, c (σ t)) hmem (i, j) hij ht
    exact ⟨t, heq⟩
  · rintro ⟨t, heq⟩
    rw [← heq]
    exact hf_mem t

/-- **Unique Weight Maximizer on Fixed Pools (`93S` §1):**
Among all matchings on fixed row pool `R` and column pool `C` of size `k`, the strictly increasing
pairing `incPairing R C` strictly and uniquely maximizes `boardWeight`. -/
theorem boardWeight_lt_incPairing {k : ℕ} {M : PartialMatching m v}
    {R : Finset (Fin m)} {C : Finset (Fin v)} (hR : R.card = k) (hC : C.card = k)
    (hMR : M.rows = R) (hMC : M.cols = C) (hne : M ≠ incPairing R C hR hC) :
    boardWeight M < boardWeight (incPairing R C hR hC) := by
  obtain ⟨σ, hσ⟩ := matching_eq_perm_image M R C hR hC hMR hMC
  have hσ_ne : σ ≠ 1 := by
    intro h1; apply hne; ext e; rw [hσ, h1]; rfl
  have hinj1 : Function.Injective (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC (σ t))) :=
    fun a b h => (R.orderEmbOfFin hR).injective (congrArg Prod.fst h)
  have hinj2 : Function.Injective (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC t)) :=
    fun a b h => (R.orderEmbOfFin hR).injective (congrArg Prod.fst h)
  unfold boardWeight
  rw [hσ, Finset.sum_image (fun a _ b _ h => hinj1 h)]
  change (∑ t : Fin k, edgeWeight m v (R.orderEmbOfFin hR t, C.orderEmbOfFin hC (σ t))) <
      ∑ e ∈ Finset.univ.image (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC t)),
        edgeWeight m v e
  rw [Finset.sum_image (fun a _ b _ h => hinj2 h)]
  exact sum_edgeWeight_perm_lt_id (R.orderEmbOfFin hR) (C.orderEmbOfFin hC) σ hσ_ne

/-- **Unique Weight Minimizer on Fixed Pools (`93S` §1):**
Among all matchings on fixed row pool `R` and column pool `C` of size `k`, the strictly decreasing
pairing `decPairing R C` strictly and uniquely minimizes `boardWeight`. -/
theorem decPairing_lt_boardWeight {k : ℕ} {M : PartialMatching m v}
    {R : Finset (Fin m)} {C : Finset (Fin v)} (hR : R.card = k) (hC : C.card = k)
    (hMR : M.rows = R) (hMC : M.cols = C) (hne : M ≠ decPairing R C hR hC) :
    boardWeight (decPairing R C hR hC) < boardWeight M := by
  obtain ⟨σ, hσ⟩ := matching_eq_perm_image M R C hR hC hMR hMC
  have hσ_ne : σ ≠ Fin.revPerm := by
    intro h1; apply hne; ext e; rw [hσ, h1]; rfl
  have hinj1 : Function.Injective (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC (σ t))) :=
    fun a b h => (R.orderEmbOfFin hR).injective (congrArg Prod.fst h)
  have hinj2 : Function.Injective (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC t.rev)) :=
    fun a b h => (R.orderEmbOfFin hR).injective (congrArg Prod.fst h)
  unfold boardWeight
  rw [hσ, Finset.sum_image (fun a _ b _ h => hinj1 h)]
  change (∑ e ∈ Finset.univ.image (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC t.rev)),
        edgeWeight m v e) <
      ∑ t : Fin k, edgeWeight m v (R.orderEmbOfFin hR t, C.orderEmbOfFin hC (σ t))
  rw [Finset.sum_image (fun a _ b _ h => hinj2 h)]
  exact sum_edgeWeight_rev_lt_perm (R.orderEmbOfFin hR) (C.orderEmbOfFin hC) σ hσ_ne

/-- **Column-Pool Domination Lemma (`93S` §1):**
If `M` and `M₀` share the same row pool `R` of size `k`, `M₀` is the strictly increasing pairing
onto column pool `C₀`, and `M`'s column pool `C` is coordinatewise `≥ C₀` (in sorted order), then
`boardWeight M ≤ boardWeight M₀`, with strict inequality whenever `M ≠ M₀`. -/
theorem boardWeight_lt_of_col_dom {k : ℕ} {M : PartialMatching m v}
    {R : Finset (Fin m)} {C₀ C : Finset (Fin v)}
    (hR : R.card = k) (hC₀ : C₀.card = k) (hC : C.card = k)
    (hMR : M.rows = R) (hMC : M.cols = C)
    (hdom : ∀ t : Fin k, C₀.orderEmbOfFin hC₀ t ≤ C.orderEmbOfFin hC t)
    (hne : M ≠ incPairing R C₀ hR hC₀) :
    boardWeight M < boardWeight (incPairing R C₀ hR hC₀) := by
  have hinc_le : boardWeight (incPairing R C hR hC) ≤ boardWeight (incPairing R C₀ hR hC₀) := by
    have hinjC : Function.Injective (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC t)) :=
      fun a b h => (R.orderEmbOfFin hR).injective (congrArg Prod.fst h)
    have hinjC₀ : Function.Injective (fun t : Fin k => (R.orderEmbOfFin hR t, C₀.orderEmbOfFin hC₀ t)) :=
      fun a b h => (R.orderEmbOfFin hR).injective (congrArg Prod.fst h)
    unfold boardWeight incPairing
    rw [Finset.sum_image (fun a _ b _ h => hinjC h), Finset.sum_image (fun a _ b _ h => hinjC₀ h)]
    refine Finset.sum_le_sum fun t _ => ?_
    rcases eq_or_lt_of_le (hdom t) with heq | hlt
    · rw [heq]
    · exact le_of_lt (edgeWeight_col_shift_lt hlt)
  by_cases hMinc : M = incPairing R C hR hC
  · subst hMinc
    have hCne : C₀ ≠ C := by
      intro heq; subst heq; exact hne rfl
    have hex_lt : ∃ t : Fin k, C₀.orderEmbOfFin hC₀ t < C.orderEmbOfFin hC t := by
      by_contra hall
      push Not at hall
      apply hCne
      have heq_emb : ∀ t : Fin k, C₀.orderEmbOfFin hC₀ t = C.orderEmbOfFin hC t :=
        fun t => le_antisymm (hdom t) (hall t)
      ext c
      constructor
      · intro hc
        obtain ⟨t, ht⟩ := (Finset.range_orderEmbOfFin C₀ hC₀).symm ▸ (show c ∈ (C₀ : Set (Fin v)) from hc)
        rw [← ht, heq_emb t]
        exact Finset.orderEmbOfFin_mem C hC t
      · intro hc
        obtain ⟨t, ht⟩ := (Finset.range_orderEmbOfFin C hC).symm ▸ (show c ∈ (C : Set (Fin v)) from hc)
        rw [← ht, ← heq_emb t]
        exact Finset.orderEmbOfFin_mem C₀ hC₀ t
    rcases hex_lt with ⟨t₀, ht₀⟩
    have hinjC : Function.Injective (fun t : Fin k => (R.orderEmbOfFin hR t, C.orderEmbOfFin hC t)) :=
      fun a b h => (R.orderEmbOfFin hR).injective (congrArg Prod.fst h)
    have hinjC₀ : Function.Injective (fun t : Fin k => (R.orderEmbOfFin hR t, C₀.orderEmbOfFin hC₀ t)) :=
      fun a b h => (R.orderEmbOfFin hR).injective (congrArg Prod.fst h)
    unfold boardWeight incPairing
    rw [Finset.sum_image (fun a _ b _ h => hinjC h), Finset.sum_image (fun a _ b _ h => hinjC₀ h)]
    refine Finset.sum_lt_sum (fun t _ => ?_) ⟨t₀, Finset.mem_univ t₀, edgeWeight_col_shift_lt ht₀⟩
    rcases eq_or_lt_of_le (hdom t) with heq | hlt
    · rw [heq]
    · exact le_of_lt (edgeWeight_col_shift_lt hlt)
  · exact lt_of_lt_of_le (boardWeight_lt_incPairing hR hC hMR hMC hMinc) hinc_le

end BoardWeight

/-! ### 1C. Good Matchings, Spanning Identity & Good-Matching Spanning Theorem -/

section GoodMatchings

variable {m v : ℕ}

/-- A subset of edges forms a strictly increasing chain (both row and column strictly increase). -/
def IsIncChain (S : Finset (Fin m × Fin v)) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.1 < e₂.1 → e₁.2 < e₂.2

/-- A chain `S` ends at edge `e`. -/
def ChainEndsAt (S : Finset (Fin m × Fin v)) (e : Fin m × Fin v) : Prop :=
  e ∈ S ∧ ∀ e' ∈ S, e'.1 ≤ e.1

/-- Chain height of an edge `e` in a partial matching `M`: longest strictly increasing chain
in `M` ending at `e` (`93S` §1). -/
noncomputable def chainHeight (M : PartialMatching m v) (e : Fin m × Fin v) : ℕ := by
  classical
  exact (M.edges.powerset.filter (fun S => IsIncChain S ∧ ChainEndsAt S e)).sup Finset.card

/-- Number of unused rows in `M` strictly earlier than `e.1`. -/
def earlierUnusedRows (M : PartialMatching m v) (e : Fin m × Fin v) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => i < e.1 ∧ i ∉ M.rows)).card

/-- Number of unused columns in `M` strictly earlier than `e.2`. -/
def earlierUnusedCols (M : PartialMatching m v) (e : Fin m × Fin v) : ℕ :=
  (Finset.univ.filter (fun j : Fin v => j < e.2 ∧ j ∉ M.cols)).card

/-- A partial matching `M` is **good** if every edge of chain height `h` has at least `h` earlier
unused rows and at least `h` earlier unused columns (`93S` §1). -/
def IsGoodMatching (M : PartialMatching m v) : Prop :=
  ∀ e ∈ M.edges, chainHeight M e ≤ earlierUnusedRows M e ∧ chainHeight M e ≤ earlierUnusedCols M e

/-- Matching slack `v - |M| - max h` (with empty max = 0) (`93S` §1). -/
noncomputable def matchingSlack (M : PartialMatching m v) : ℕ :=
  v - M.size - M.edges.sup (chainHeight M)

theorem exists_chain_of_chainHeight (M : PartialMatching m v) {e : Fin m × Fin v} (he : e ∈ M.edges) :
    ∃ C ⊆ M.edges, IsIncChain C ∧ ChainEndsAt C e ∧ C.card = chainHeight M e := by
  classical
  let F := M.edges.powerset.filter (fun S => IsIncChain S ∧ ChainEndsAt S e)
  have hsing : ({e} : Finset (Fin m × Fin v)) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he), ?_, ?_⟩
    · intro a ha b hb hlt
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact ⟨Finset.mem_singleton_self e, fun a ha => by rw [Finset.mem_singleton.mp ha]⟩
  obtain ⟨C, hCF, hCmax⟩ := Finset.exists_mem_eq_sup F ⟨{e}, hsing⟩ Finset.card
  rcases Finset.mem_filter.mp hCF with ⟨hCsub, hCinc, hCend⟩
  exact ⟨C, Finset.mem_powerset.mp hCsub, hCinc, hCend, hCmax.symm⟩

/-- **Good-Matching Column-Failure Algebraic Identity (`93S` §1 lines 16–17):**
For any submatching `L` and disjoint row set `R` with free columns partitioned into `U ∪ T`
where `|U| < |R|`,
`0 = x_L * ∏_{i ∈ R} ∑_{j ∈ U} x_{i,j} = x_L * ∏_{i ∈ R} (1 - u_i - ∑_{j ∈ T} x_{i,j})`. -/
theorem column_failure_identity {K : Type*} [Field K]
    (L : PartialMatching m v) (R : Finset (Fin m)) (U T : Finset (Fin v))
    (hRdisj : Disjoint R L.rows)
    (hUTdisj : Disjoint U T)
    (hUTcover : U ∪ T = L.colsᶜ)
    (hUcard : U.card < R.card) :
    monomial K L * (∏ i ∈ R, (∑ j ∈ U, edgeInd K (i, j))) = 0 ∧
    monomial K L * (∏ i ∈ R, (∑ j ∈ U, edgeInd K (i, j))) =
      monomial K L * (∏ i ∈ R, (1 - rowVac K i - ∑ j ∈ T, edgeInd K (i, j))) := by
  constructor
  · -- LHS = 0 by pigeonhole: `|U| < |R|` forbids matching all rows of `R` into `U`.
    ext N
    simp only [Pi.mul_apply, Pi.zero_apply, Finset.prod_apply, Finset.sum_apply]
    by_contra hne
    have hprod_ne : (∏ i ∈ R, ∑ j ∈ U, edgeInd K (i, j) N) ≠ 0 := right_ne_zero_of_mul hne
    have hrow_hit : ∀ i ∈ R, ∃ j ∈ U, (i, j) ∈ N.edges := by
      intro i hi
      have hsum_ne : (∑ j ∈ U, edgeInd K (i, j) N) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hprod_ne i hi
      obtain ⟨j, hjU, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      refine ⟨j, hjU, ?_⟩
      by_contra hnot
      exact hjne (by simp [edgeInd, hnot])
    -- Build an injection `R → U` via `N.col_inj`.
    classical
    let f : R → U := fun i => ⟨Classical.choose (hrow_hit i.1 i.2), (Classical.choose_spec (hrow_hit i.1 i.2)).1⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfeq
      have h1 := (Classical.choose_spec (hrow_hit i₁.1 i₁.2)).2
      have h2 := (Classical.choose_spec (hrow_hit i₂.1 i₂.2)).2
      have hcol : (f i₁).1 = (f i₂).1 := congrArg Subtype.val hfeq
      have heq := N.col_inj _ h1 _ h2 hcol
      exact Subtype.ext (congrArg Prod.fst heq)
    have hcard_le : R.card ≤ U.card := by
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
    omega
  · -- Pointwise identity: on any `N ⊇ L`, every `i ∈ R` cannot match any `j ∈ L.cols`.
    ext N
    simp only [Pi.mul_apply, monomial_apply]
    by_cases hLN : L.edges ⊆ N.edges
    · simp only [hLN, ↓reduceIte, one_mul, Finset.prod_apply]
      refine Finset.prod_congr rfl fun i hiR => ?_
      simp only [Pi.sub_apply, rowVac, sub_sub_cancel]
      have hsplit :
          (∑ j : Fin v, edgeInd K (i, j) N) =
            (∑ j ∈ L.cols, edgeInd K (i, j) N) + (∑ j ∈ L.colsᶜ, edgeInd K (i, j) N) := by
        rw [Finset.sum_add_sum_compl]
      have hLcols_zero : (∑ j ∈ L.cols, edgeInd K (i, j) N) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rcases PartialMatching.mem_cols_iff.mp hj with ⟨i', hi'⟩
        have hi'_ne : i ≠ i' := by
          intro heq
          subst heq
          exact Finset.disjoint_left.mp hRdisj hiR (PartialMatching.mem_rows_iff.mpr ⟨j, hi'⟩)
        have hnotN : (i, j) ∉ N.edges := by
          intro hmem
          have heq := N.col_inj (i, j) hmem (i', j) (hLN hi') rfl
          exact hi'_ne (congrArg Prod.fst heq)
        simp [edgeInd, hnotN]
      simp only [Finset.sum_apply]
      rw [hsplit, hLcols_zero, zero_add, ← hUTcover, Finset.sum_union hUTdisj]
      ring
    · simp only [hLN, ↓reduceIte, zero_mul]

/-- Expanding `∏_{i ∈ R} (1 - u_i - ∑_{j ∈ T} x_{i,j})` modulo `I_{|L| + |R|}` and `B_{|L| + |R| - 1}`
equals `(-1)^{|R|} * x_L * ∏_{i ∈ R} (∑_{j ∈ T} x_{i,j})`. -/
private lemma prod_row_expansion_mod_ideal {K : Type*} [Field K]
    (L : PartialMatching m v) (R : Finset (Fin m)) (T : Finset (Fin v)) :
    monomial K L * (∏ i ∈ R, (1 - rowVac K i - ∑ j ∈ T, edgeInd K (i, j))) -
      ((-1 : K) ^ R.card • (monomial K L * ∏ i ∈ R, ∑ j ∈ T, edgeInd K (i, j))) ∈
    (if L.size + R.card = 0 then ⊥ else boardFilt K m v (L.size + R.card - 1)) ⊔
      vacIdeal K m v (L.size + R.card) := by
  classical
  -- Induct on `R` keeping `L` fixed; prove the statement for any `f ∈ B_d`.
  have hgen : ∀ (S : Finset (Fin m)) (d : ℕ) (f : BoardFunc K m v),
      f ∈ boardFilt K m v d →
      f * (∏ i ∈ S, (1 - rowVac K i - ∑ j ∈ T, edgeInd K (i, j))) -
        ((-1 : K) ^ S.card • (f * ∏ i ∈ S, ∑ j ∈ T, edgeInd K (i, j))) ∈
      (if d + S.card = 0 then ⊥ else boardFilt K m v (d + S.card - 1)) ⊔
        vacIdeal K m v (d + S.card) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro d f _
      simp
    | insert a s has ih =>
      intro d f hf
      rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has]
      let P := ∏ i ∈ s, (1 - rowVac K i - ∑ j ∈ T, edgeInd K (i, j))
      let Q := ∏ i ∈ s, ∑ j ∈ T, edgeInd K (i, j)
      let gT : BoardFunc K m v := ∑ j ∈ T, edgeInd K (a, j)
      have hP_mem : P ∈ boardFilt K m v s.card := by
        dsimp only [P]
        clear ih has P Q gT
        induction s using Finset.induction_on with
        | empty => simp [one_mem_boardFilt]
        | insert b t hbt iht =>
          rw [Finset.prod_insert hbt, Finset.card_insert_of_notMem hbt]
          have hfac : 1 - rowVac K b - ∑ j ∈ T, edgeInd K (b, j) ∈ boardFilt K m v 1 :=
            Submodule.sub_mem _
              (Submodule.sub_mem _ (one_mem_boardFilt 1) (vertexVac_mem_boardFilt (Sum.inl b) le_rfl))
              (Submodule.sum_mem _ fun j _ => edgeInd_mem_boardFilt (b, j) le_rfl)
          simpa [Nat.add_comm] using mul_mem_boardFilt hfac iht
      have hgT_mem : gT ∈ boardFilt K m v 1 :=
        Submodule.sum_mem _ fun j _ => edgeInd_mem_boardFilt (a, j) le_rfl
      -- Split `(1 - u_a - gT) * P - (-1)^{s.card+1} * gT * Q`
      -- = `P - u_a * P - gT * (P - (-1)^{s.card} Q)`.
      have hident :
          f * ((1 - rowVac K a - gT) * P) - ((-1 : K) ^ (s.card + 1) • (f * (gT * Q))) =
            (f * P) - (vertexVac K (Sum.inl a) * (f * P)) -
              (gT * (f * P - ((-1 : K) ^ s.card • (f * Q)))) := by
        simp only [vertexVac, pow_succ]
        ext N
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
        ring
      rw [hident]
      have hpos : d + (s.card + 1) ≠ 0 := by omega
      simp only [hpos, ↓reduceIte]
      have hsub1 : d + (s.card + 1) - 1 = d + s.card := by omega
      rw [hsub1]
      -- Term 1: `f * P ∈ B_{d + s.card}`
      have ht1 : f * P ∈ boardFilt K m v (d + s.card) ⊔ vacIdeal K m v (d + (s.card + 1)) :=
        Submodule.mem_sup_left (mul_mem_boardFilt hf hP_mem)
      -- Term 2: `u_a * (f * P) ∈ I_{d + s.card + 1}`
      have ht2 : vertexVac K (Sum.inl a) * (f * P) ∈
          boardFilt K m v (d + s.card) ⊔ vacIdeal K m v (d + (s.card + 1)) :=
        Submodule.mem_sup_right (by
          rw [show d + (s.card + 1) = (d + s.card) + 1 by omega]
          exact vertexVac_mul_mem_vacIdeal (Sum.inl a) (mul_mem_boardFilt hf hP_mem))
      -- Term 3: `gT * (f * P - (-1)^{|s|} f * Q)` by IH!
      have hIH := ih d f hf
      rcases Submodule.mem_sup.mp hIH with ⟨u, hu, w, hw, huw⟩
      have ht3 : gT * (f * P - ((-1 : K) ^ s.card • (f * Q))) ∈
          boardFilt K m v (d + s.card) ⊔ vacIdeal K m v (d + (s.card + 1)) := by
        rw [← huw, mul_add]
        refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
        · split_ifs at hu with h0
          · rw [Submodule.mem_bot] at hu; rw [hu, mul_zero]; exact Submodule.zero_mem _
          · have hmul := mul_mem_boardFilt hgT_mem hu
            exact boardFilt_mono (by omega) hmul
        · have hmul := mul_mem_vacIdeal_left hgT_mem hw
          simpa [Nat.add_assoc] using hmul
      exact Submodule.sub_mem _ (Submodule.sub_mem _ ht1 ht2) ht3
  exact hgen R L.size (monomial K L) (monomial_mem_boardFilt le_rfl)

/-- Expanding `x_L * ∏_{i ∈ R} ∑_{j ∈ T} x_{i,j}` as the sum over injective maps `f : R → T`
producing matchings `L ∪ graph(f)` of size `|L| + |R|`. -/
private lemma monomial_mul_prod_sum_edges {K : Type*} [Field K]
    (L : PartialMatching m v) (R : Finset (Fin m)) (T : Finset (Fin v))
    (hRdisj : Disjoint R L.rows) (_hTdisj : Disjoint T L.cols) :
    let extensions :=
      (Finset.univ : Finset (PartialMatching m v)).filter
        (fun M' => L.edges ⊆ M'.edges ∧ M'.rows = L.rows ∪ R ∧ M'.cols ⊆ L.cols ∪ T ∧
          M'.size = L.size + R.card)
    monomial K L * (∏ i ∈ R, ∑ j ∈ T, edgeInd K (i, j)) = ∑ M' ∈ extensions, monomial K M' := by
  classical
  intro extensions
  ext N
  simp only [Pi.mul_apply, monomial_apply, Finset.prod_apply, Finset.sum_apply]
  by_cases hLN : L.edges ⊆ N.edges
  · simp only [hLN, ↓reduceIte, one_mul]
    -- On `N ⊇ L`, LHS is `1` iff every `i ∈ R` is matched in `N` to some `j ∈ T`, else `0`.
    by_cases hall : ∀ i ∈ R, ∃ j ∈ T, (i, j) ∈ N.edges
    · have hLHS : (∏ i ∈ R, ∑ j ∈ T, edgeInd K (i, j) N) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        rcases hall i hi with ⟨j₀, hj₀T, hj₀N⟩
        rw [Finset.sum_eq_single j₀]
        · simp [edgeInd, hj₀N]
        · intro j _ hjne
          have hnot : (i, j) ∉ N.edges := fun hmem =>
            hjne (congrArg Prod.snd (N.row_inj (i, j) hmem (i, j₀) hj₀N rfl))
          simp [edgeInd, hnot]
        · intro hnot; exact absurd hj₀T hnot
      -- Construct the UNIQUE `M₀ ∈ extensions` contained in `N`.
      let E_R : Finset (Fin m × Fin v) := N.edges.filter (fun e => e.1 ∈ R)
      have hER_sub : E_R ⊆ N.edges := Finset.filter_subset _ _
      have hER_disj : Disjoint L.edges E_R := by
        rw [Finset.disjoint_left]
        intro e heL heR
        have he1R : e.1 ∈ R := (Finset.mem_filter.mp heR).2
        exact Finset.disjoint_left.mp hRdisj he1R (PartialMatching.mem_rows_iff.mpr ⟨e.2, heL⟩)
      have hER_card : E_R.card = R.card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he; exact (Finset.mem_filter.mp he).2
        · intro e₁ h₁ e₂ h₂ hr
          exact N.row_inj e₁ (hER_sub h₁) e₂ (hER_sub h₂) hr
        · intro i hi
          rcases hall i hi with ⟨j, _, hjN⟩
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨hjN, hi⟩, rfl⟩
      let M₀ : PartialMatching m v :=
        N.restrict (L.edges ∪ E_R) (Finset.union_subset hLN hER_sub)
      have hM₀_ext : M₀ ∈ extensions := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left, ?_, ?_, ?_⟩
        · ext i
          simp only [PartialMatching.rows, M₀, PartialMatching.restrict, Finset.image_union,
            Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (h | ⟨e, he, rfl⟩)
            · exact Or.inl h
            · exact Or.inr (Finset.mem_filter.mp he).2
          · rintro (h | hiR)
            · exact Or.inl h
            · rcases hall i hiR with ⟨j, _, hjN⟩
              exact Or.inr ⟨(i, j), Finset.mem_filter.mpr ⟨hjN, hiR⟩, rfl⟩
        · intro j hj
          rcases PartialMatching.mem_cols_iff.mp hj with ⟨i, hij⟩
          rcases Finset.mem_union.mp hij with hL | hER
          · exact Finset.mem_union_left T (PartialMatching.mem_cols_iff.mpr ⟨i, hL⟩)
          · have hiR : i ∈ R := (Finset.mem_filter.mp hER).2
            have hijN : (i, j) ∈ N.edges := (Finset.mem_filter.mp hER).1
            rcases hall i hiR with ⟨j₀, hj₀T, hj₀N⟩
            have hj_eq : j = j₀ := congrArg Prod.snd (N.row_inj (i, j) hijN (i, j₀) hj₀N rfl)
            rw [hj_eq]
            exact Finset.mem_union_right L.cols hj₀T
        · unfold PartialMatching.size
          change (L.edges ∪ E_R).card = L.edges.card + R.card
          rw [Finset.card_union_of_disjoint hER_disj, hER_card]
      rw [hLHS, Finset.sum_eq_single M₀]
      · have hM₀sub : M₀.edges ⊆ N.edges := Finset.union_subset hLN hER_sub
        simp [hM₀sub]
      · intro M' hM' hne
        have hnot : ¬ M'.edges ⊆ N.edges := by
          intro hM'N
          apply hne
          rcases (Finset.mem_filter.mp hM').2 with ⟨hLM', hM'rows, _, _⟩
          ext ⟨i, j⟩
          constructor
          · intro hij
            have hi_row : i ∈ L.rows ∪ R := hM'rows ▸ PartialMatching.mem_rows_iff.mpr ⟨j, hij⟩
            rcases Finset.mem_union.mp hi_row with hiL | hiR
            · rcases PartialMatching.mem_rows_iff.mp hiL with ⟨j', hj'L⟩
              have heq := N.row_inj (i, j) (hM'N hij) (i, j') (hLN hj'L) rfl
              exact Finset.mem_union_left E_R (heq ▸ hj'L)
            · exact Finset.mem_union_right L.edges (Finset.mem_filter.mpr ⟨hM'N hij, hiR⟩)
          · intro hij
            rcases Finset.mem_union.mp hij with hL | hER
            · exact hLM' hL
            · have hiR : i ∈ R := (Finset.mem_filter.mp hER).2
              have hiM' : i ∈ M'.rows := hM'rows ▸ Finset.mem_union_right L.rows hiR
              rcases PartialMatching.mem_rows_iff.mp hiM' with ⟨j', hj'M'⟩
              have heq := N.row_inj (i, j) (hER_sub hER) (i, j') (hM'N hj'M') rfl
              exact heq ▸ hj'M'
        simp [hnot]
      · intro hnot; exact absurd hM₀_ext hnot
    · push Not at hall
      rcases hall with ⟨i₀, hi₀R, hno⟩
      have hLHS : (∏ i ∈ R, ∑ j ∈ T, edgeInd K (i, j) N) = 0 := by
        refine Finset.prod_eq_zero hi₀R (Finset.sum_eq_zero fun j hjT => ?_)
        simp [edgeInd, hno j hjT]
      rw [hLHS]
      symm
      refine Finset.sum_eq_zero fun M' hM' => ?_
      have hnot : ¬ M'.edges ⊆ N.edges := by
        intro hM'N
        rcases (Finset.mem_filter.mp hM').2 with ⟨hLM', hM'rows, hM'cols, _⟩
        have hi₀M' : i₀ ∈ M'.rows := hM'rows ▸ Finset.mem_union_right L.rows hi₀R
        rcases PartialMatching.mem_rows_iff.mp hi₀M' with ⟨j₀, hj₀M'⟩
        have hj₀col : j₀ ∈ L.cols ∪ T := hM'cols (PartialMatching.mem_cols_iff.mpr ⟨i₀, hj₀M'⟩)
        rcases Finset.mem_union.mp hj₀col with hj₀L | hj₀T
        · rcases PartialMatching.mem_cols_iff.mp hj₀L with ⟨i', hi'L⟩
          have hi_eq : i₀ = i' := congrArg Prod.fst (M'.col_inj (i₀, j₀) hj₀M' (i', j₀) (hLM' hi'L) rfl)
          have hi₀L : i₀ ∈ L.rows := PartialMatching.mem_rows_iff.mpr ⟨j₀, hi_eq ▸ hi'L⟩
          exact Finset.disjoint_left.mp hRdisj hi₀R hi₀L
        · exact hno j₀ hj₀T (hM'N hj₀M')
      simp [hnot]
  · simp only [hLN, ↓reduceIte, zero_mul]
    symm
    refine Finset.sum_eq_zero fun M' hM' => ?_
    have hLM' : L.edges ⊆ M'.edges := (Finset.mem_filter.mp hM').2.1
    have hnot : ¬ M'.edges ⊆ N.edges := fun h => hLN (hLM'.trans h)
    simp [hnot]

/-- **Column-Failure Weight Reduction (`93S` §1 lines 15–18):**
If `M` fails the column good-matching condition at some edge `e`, then `x_M` lies in the span of
strictly lighter matchings of size `|M|`, lower-degree matchings `B_{|M|-1}`, and `I_{|M|}`. -/
theorem monomial_mem_lighter_of_col_failure {K : Type*} [Field K]
    (M : PartialMatching m v) {e : Fin m × Fin v} (he : e ∈ M.edges)
    (hfail : earlierUnusedCols M e < chainHeight M e) :
    monomial K M ∈
      Submodule.span K { f | ∃ M' : PartialMatching m v, M'.size = M.size ∧
        boardWeight M' < boardWeight M ∧ f = monomial K M' } ⊔
      (if M.size = 0 then ⊥ else boardFilt K m v (M.size - 1)) ⊔
      vacIdeal K m v M.size := by
  classical
  obtain ⟨C, hCM, hCinc, hCend, hCcard⟩ := exists_chain_of_chainHeight M he
  let L : PartialMatching m v := M.restrict (M.edges \ C) Finset.sdiff_subset
  let R : Finset (Fin m) := C.image Prod.fst
  let Ccols : Finset (Fin v) := C.image Prod.snd
  let U : Finset (Fin v) := Finset.univ.filter (fun j : Fin v => j < e.2 ∧ j ∉ M.cols)
  let T : Finset (Fin v) := L.colsᶜ \ U
  have hLsize : L.size + C.card = M.size := by
    unfold PartialMatching.size
    change (M.edges \ C).card + C.card = M.edges.card
    exact Finset.card_sdiff_add_card_eq_card hCM
  have hRcard : R.card = C.card :=
    Finset.card_image_iff.mpr fun e₁ h₁ e₂ h₂ h => M.row_inj e₁ (hCM h₁) e₂ (hCM h₂) h
  have hCcols_card : Ccols.card = C.card :=
    Finset.card_image_iff.mpr fun e₁ h₁ e₂ h₂ h => M.col_inj e₁ (hCM h₁) e₂ (hCM h₂) h
  have hRdisj : Disjoint R L.rows := by
    rw [Finset.disjoint_left]
    intro i hiR hiL
    rcases Finset.mem_image.mp hiR with ⟨p₁, hp₁C, rfl⟩
    rcases PartialMatching.mem_rows_iff.mp hiL with ⟨j₂, hp₂L⟩
    rcases Finset.mem_sdiff.mp hp₂L with ⟨hp₂M, hp₂notC⟩
    have heq := M.row_inj p₁ (hCM hp₁C) (p₁.1, j₂) hp₂M rfl
    exact hp₂notC (heq ▸ hp₁C)
  have hCcols_disj_L : Disjoint Ccols L.cols := by
    rw [Finset.disjoint_left]
    intro j hjC hjL
    rcases Finset.mem_image.mp hjC with ⟨p₁, hp₁C, rfl⟩
    rcases PartialMatching.mem_cols_iff.mp hjL with ⟨i₂, hp₂L⟩
    rcases Finset.mem_sdiff.mp hp₂L with ⟨hp₂M, hp₂notC⟩
    have heq := M.col_inj p₁ (hCM hp₁C) (i₂, p₁.2) hp₂M rfl
    exact hp₂notC (heq ▸ hp₁C)
  have hUsub : U ⊆ L.colsᶜ := by
    intro j hj
    have hjnotM : j ∉ M.cols := (Finset.mem_filter.mp hj).2.2
    refine Finset.mem_compl.mpr fun hjL => hjnotM ?_
    rcases PartialMatching.mem_cols_iff.mp hjL with ⟨i, hiL⟩
    exact PartialMatching.mem_cols_iff.mpr ⟨i, Finset.sdiff_subset hiL⟩
  have hUTdisj : Disjoint U T := disjoint_sdiff_self_right
  have hUTcover : U ∪ T = L.colsᶜ := Finset.union_sdiff_of_subset hUsub
  have hUcard : U.card < R.card := by
    rw [hRcard, hCcard]
    exact hfail
  -- Apply column_failure_identity and prod_row_expansion_mod_ideal!
  have hfail_id := column_failure_identity (K := K) L R U T hRdisj hUTdisj hUTcover hUcard
  have hexp := prod_row_expansion_mod_ideal (K := K) L R T
  have hzero_lhs : monomial K L * ∏ i ∈ R, (1 - rowVac K i - ∑ j ∈ T, edgeInd K (i, j)) = 0 :=
    hfail_id.2.symm.trans hfail_id.1
  rw [hzero_lhs, zero_sub] at hexp
  have hneg_mem := Submodule.neg_mem _ hexp
  rw [neg_neg] at hneg_mem
  have hunit_smul := Submodule.smul_mem _ ((-1 : K) ^ R.card) hneg_mem
  have hsign_cancel : (-1 : K) ^ R.card • ((-1 : K) ^ R.card •
      (monomial K L * ∏ i ∈ R, ∑ j ∈ T, edgeInd K (i, j))) =
      monomial K L * ∏ i ∈ R, ∑ j ∈ T, edgeInd K (i, j) := by
    rw [smul_smul, ← mul_pow]
    norm_num
  rw [hsign_cancel] at hunit_smul
  have hLRsize : L.size + R.card = M.size := by rw [hRcard, hLsize]
  rw [hLRsize] at hunit_smul
  -- Rewrite the product as sum over extensions using `monomial_mul_prod_sum_edges`.
  have hTdisj : Disjoint T L.cols := by
    rw [Finset.disjoint_left]
    intro j hjT hjL
    exact (Finset.mem_compl.mp (Finset.sdiff_subset hjT)) hjL
  have hsum_eq := monomial_mul_prod_sum_edges (K := K) L R T hRdisj hTdisj
  dsimp only at hsum_eq
  rw [hsum_eq] at hunit_smul
  let extensions :=
    (Finset.univ : Finset (PartialMatching m v)).filter
      (fun M' => L.edges ⊆ M'.edges ∧ M'.rows = L.rows ∪ R ∧ M'.cols ⊆ L.cols ∪ T ∧
        M'.size = L.size + R.card)
  -- Show `M ∈ extensions` and every `M' ∈ extensions \ {M}` has `boardWeight M' < boardWeight M`!
  have hM_mem : M ∈ extensions := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ M, Finset.sdiff_subset, ?_, ?_, hLRsize.symm⟩
    · ext i
      simp only [PartialMatching.rows, L, PartialMatching.restrict, R, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨p, hpM, rfl⟩
        by_cases hpC : p ∈ C
        · exact Or.inr ⟨p, hpC, rfl⟩
        · exact Or.inl ⟨p, Finset.mem_sdiff.mpr ⟨hpM, hpC⟩, rfl⟩
      · rintro (⟨p, hpL, rfl⟩ | ⟨p, hpC, rfl⟩)
        · exact ⟨p, Finset.sdiff_subset hpL, rfl⟩
        · exact ⟨p, hCM hpC, rfl⟩
    · intro j hj
      rcases PartialMatching.mem_cols_iff.mp hj with ⟨i, hijM⟩
      by_cases hijC : (i, j) ∈ C
      · refine Finset.mem_union_right L.cols (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · refine Finset.mem_compl.mpr fun hjL => ?_
          exact Finset.disjoint_left.mp hCcols_disj_L (Finset.mem_image.mpr ⟨(i, j), hijC, rfl⟩) hjL
        · intro hjU
          exact (Finset.mem_filter.mp hjU).2.2 (PartialMatching.mem_cols_iff.mpr ⟨i, hijM⟩)
      · exact Finset.mem_union_left T (PartialMatching.mem_cols_iff.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hijM, hijC⟩⟩)
  -- Key weight claim: `C` is `incPairing R Ccols` and dominates every `M' \ L` for `M' ∈ extensions`!
  have hC_is_inc : M.restrict C hCM = incPairing R Ccols hRcard hCcols_card := by
    -- Both have rows `R` and cols `Ccols`, and `C` is strictly increasing!
    have hCrows : (M.restrict C hCM).rows = R := rfl
    have hCcols' : (M.restrict C hCM).cols = Ccols := rfl
    obtain ⟨σ, hσ⟩ := matching_eq_perm_image (M.restrict C hCM) R Ccols hRcard hCcols_card hCrows hCcols'
    have hσ1 : σ = 1 := by
      rw [← permInversions_eq_zero_iff]
      unfold permInversions
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      simp only [not_and, not_lt]
      intro hlt
      have h1 : (R.orderEmbOfFin hRcard p.1, Ccols.orderEmbOfFin hCcols_card (σ p.1)) ∈ C := by
        change _ ∈ (M.restrict C hCM).edges
        rw [hσ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : (R.orderEmbOfFin hRcard p.2, Ccols.orderEmbOfFin hCcols_card (σ p.2)) ∈ C := by
        change _ ∈ (M.restrict C hCM).edges
        rw [hσ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hcol_lt := hCinc _ h1 _ h2 ((R.orderEmbOfFin hRcard).strictMono hlt)
      exact le_of_lt ((Ccols.orderEmbOfFin hCcols_card).strictMono.lt_iff_lt.mp hcol_lt)
    ext p
    rw [hσ, hσ1]; rfl
  -- Every `j ∈ T` is either in `Ccols` or `> e.2` (hence `> c` for all `c ∈ Ccols`)!
  have hT_dom_Ccols : ∀ j ∈ T, j ∉ Ccols → ∀ c ∈ Ccols, c < j := by
    intro j hjT hjnotC c hcC
    have hc_le : c ≤ e.2 := by
      rcases Finset.mem_image.mp hcC with ⟨p, hpC, rfl⟩
      have hp1 : p.1 ≤ e.1 := hCend.2 p hpC
      rcases eq_or_lt_of_le hp1 with heq | hlt
      · have := M.row_inj p (hCM hpC) e he heq
        rw [this]
      · exact le_of_lt (hCinc p hpC e hCend.1 hlt)
    have hj_ge : e.2 ≤ j := by
      by_contra hlt
      push Not at hlt
      have hjnotU : j ∉ U := (Finset.mem_sdiff.mp hjT).2
      have hjnotL : j ∉ L.cols := Finset.mem_compl.mp (Finset.mem_sdiff.mp hjT).1
      have hjM : j ∈ M.cols := by
        by_contra hnotM
        exact hjnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hnotM⟩)
      rcases PartialMatching.mem_cols_iff.mp hjM with ⟨i, hijM⟩
      by_cases hijC : (i, j) ∈ C
      · exact hjnotC (Finset.mem_image.mpr ⟨(i, j), hijC, rfl⟩)
      · exact hjnotL (PartialMatching.mem_cols_iff.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hijM, hijC⟩⟩)
    have hne : c ≠ j := fun h => hjnotC (h ▸ hcC)
    exact lt_of_le_of_ne (hc_le.trans hj_ge) hne
  have hlighter : ∀ M' ∈ extensions.erase M, M'.size = M.size ∧ boardWeight M' < boardWeight M := by
    intro M' hM'
    have hne : M' ≠ M := Finset.ne_of_mem_erase hM'
    rcases (Finset.mem_filter.mp (Finset.mem_of_mem_erase hM')).2 with
      ⟨hLM', hM'rows, hM'cols, hM'size⟩
    refine ⟨hM'size.trans hLRsize, ?_⟩
    -- Split `M' = L ∪ D'` and `M = L ∪ C`.
    let D' : PartialMatching m v := M'.restrict (M'.edges \ L.edges) Finset.sdiff_subset
    have hD'rows : D'.rows = R := by
      ext i
      constructor
      · intro hi
        rcases PartialMatching.mem_rows_iff.mp hi with ⟨j, hijD'⟩
        rcases Finset.mem_sdiff.mp hijD' with ⟨hijM', hijnotL⟩
        have hiM' : i ∈ L.rows ∪ R := hM'rows ▸ PartialMatching.mem_rows_iff.mpr ⟨j, hijM'⟩
        rcases Finset.mem_union.mp hiM' with hiL | hiR
        · rcases PartialMatching.mem_rows_iff.mp hiL with ⟨j', hj'L⟩
          have heq := M'.row_inj (i, j) hijM' (i, j') (hLM' hj'L) rfl
          exact absurd (heq ▸ hj'L) hijnotL
        · exact hiR
      · intro hiR
        have hiM' : i ∈ M'.rows := hM'rows ▸ Finset.mem_union_right L.rows hiR
        rcases PartialMatching.mem_rows_iff.mp hiM' with ⟨j, hijM'⟩
        have hijnotL : (i, j) ∉ L.edges := fun hL =>
          Finset.disjoint_left.mp hRdisj hiR (PartialMatching.mem_rows_iff.mpr ⟨j, hL⟩)
        exact PartialMatching.mem_rows_iff.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hijM', hijnotL⟩⟩
    have hD'cols_sub : D'.cols ⊆ T := by
      intro j hj
      rcases PartialMatching.mem_cols_iff.mp hj with ⟨i, hijD'⟩
      rcases Finset.mem_sdiff.mp hijD' with ⟨hijM', hijnotL⟩
      have hj_union : j ∈ L.cols ∪ T := hM'cols (PartialMatching.mem_cols_iff.mpr ⟨i, hijM'⟩)
      rcases Finset.mem_union.mp hj_union with hjL | hjT
      · rcases PartialMatching.mem_cols_iff.mp hjL with ⟨i', hi'L⟩
        have heq := M'.col_inj (i, j) hijM' (i', j) (hLM' hi'L) rfl
        exact absurd (heq ▸ hi'L) hijnotL
      · exact hjT
    have hD'cols_card : D'.cols.card = C.card := by
      rw [D'.card_cols, ← D'.card_rows, hD'rows, hRcard]
    -- Show sorted `Ccols` ≤ sorted `D'.cols`!
    have hdom : ∀ t : Fin C.card,
        Ccols.orderEmbOfFin hCcols_card t ≤ D'.cols.orderEmbOfFin hD'cols_card t := by
      intro t
      by_contra hlt
      push Not at hlt
      -- Every element of `D'.cols` strictly below `Ccols[t]` must lie in `Ccols` (by `hT_dom_Ccols`),
      -- so all `t + 1` elements `D'.cols[0], ..., D'.cols[t]` lie in `{ c ∈ Ccols | c < Ccols[t] }`,
      -- which has size only `t`!
      let S_lt := Finset.univ.filter (fun s : Fin C.card => s ≤ t)
      have hS_card : S_lt.card = t.val + 1 := by
        have hbij : S_lt.card = (Finset.range (t.val + 1)).card := by
          refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
          · intro s hs; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
          · intro a _ b _ h; exact Fin.ext h
          · intro x hx
            have hxlt : x < t.val + 1 := Finset.mem_range.mp hx
            have htlt : t.val < C.card := t.isLt
            exact ⟨⟨x, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; omega)⟩, rfl⟩
        rw [hbij, Finset.card_range]
      let target := Ccols.filter (fun c => c < Ccols.orderEmbOfFin hCcols_card t)
      have hmap_sub : S_lt.image (fun s => D'.cols.orderEmbOfFin hD'cols_card s) ⊆ target := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨s, hs, rfl⟩
        have hsle : s ≤ t := (Finset.mem_filter.mp hs).2
        have hcle : D'.cols.orderEmbOfFin hD'cols_card s ≤ D'.cols.orderEmbOfFin hD'cols_card t :=
          (D'.cols.orderEmbOfFin hD'cols_card).monotone hsle
        have hclt : D'.cols.orderEmbOfFin hD'cols_card s < Ccols.orderEmbOfFin hCcols_card t :=
          lt_of_le_of_lt hcle hlt
        have hcT : D'.cols.orderEmbOfFin hD'cols_card s ∈ T :=
          hD'cols_sub (Finset.orderEmbOfFin_mem D'.cols hD'cols_card s)
        have hcCcols : D'.cols.orderEmbOfFin hD'cols_card s ∈ Ccols := by
          by_contra hnot
          have hgt := hT_dom_Ccols _ hcT hnot _ (Finset.orderEmbOfFin_mem Ccols hCcols_card t)
          exact lt_asymm hclt hgt
        exact Finset.mem_filter.mpr ⟨hcCcols, hclt⟩
      have htarget_card : target.card ≤ t.val := by
        have hsub_img : target ⊆ (Finset.univ.filter (fun s : Fin C.card => s < t)).image
            (fun s => Ccols.orderEmbOfFin hCcols_card s) := by
          intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hcC, hclt⟩
          obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin Ccols hCcols_card).symm ▸
            (show c ∈ (Ccols : Set (Fin v)) from hcC)
          rw [← hs] at hclt
          have hslt : s < t := (Ccols.orderEmbOfFin hCcols_card).strictMono.lt_iff_lt.mp hclt
          exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hslt⟩, hs⟩
        calc
          target.card ≤ ((Finset.univ.filter (fun s : Fin C.card => s < t)).image
              (fun s => Ccols.orderEmbOfFin hCcols_card s)).card := Finset.card_le_card hsub_img
          _ ≤ (Finset.univ.filter (fun s : Fin C.card => s < t)).card := Finset.card_image_le
          _ = t.val := by
            have hbij : (Finset.univ.filter (fun s : Fin C.card => s < t)).card =
                (Finset.range t.val).card := by
              refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
              · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
              · intro a _ b _ h; exact Fin.ext h
              · intro x hx
                exact ⟨⟨x, by have := Finset.mem_range.mp hx; have := t.isLt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hx)⟩, rfl⟩
            rw [hbij, Finset.card_range]
      have hcard_img : (S_lt.image (fun s => D'.cols.orderEmbOfFin hD'cols_card s)).card = t.val + 1 := by
        rw [Finset.card_image_of_injective _ (D'.cols.orderEmbOfFin hD'cols_card).injective, hS_card]
      have hle_card := Finset.card_le_card hmap_sub
      omega
    have hD'ne : D' ≠ incPairing R Ccols hRcard hCcols_card := by
      intro heq
      apply hne
      have hD'C : M'.edges \ L.edges = C := by
        have := congrArg PartialMatching.edges (heq.trans hC_is_inc.symm)
        exact this
      ext p
      have hM'split : M'.edges = L.edges ∪ (M'.edges \ L.edges) := (Finset.union_sdiff_of_subset hLM').symm
      have hMsplit : M.edges = L.edges ∪ C := (Finset.sdiff_union_of_subset hCM).symm
      rw [hM'split, hD'C, ← hMsplit]
    have hD'lt : boardWeight D' < boardWeight (M.restrict C hCM) := by
      rw [hC_is_inc]
      exact boardWeight_lt_of_col_dom hRcard hCcols_card hD'cols_card hD'rows rfl hdom hD'ne
    have hM'w : boardWeight M' = boardWeight L + boardWeight D' := by
      unfold boardWeight
      have hsplit : M'.edges = L.edges ∪ D'.edges := (Finset.union_sdiff_of_subset hLM').symm
      rw [hsplit, Finset.sum_union disjoint_sdiff_self_right]
    have hMw : boardWeight M = boardWeight L + boardWeight (M.restrict C hCM) := by
      unfold boardWeight
      have hsplit : M.edges = L.edges ∪ C := (Finset.sdiff_union_of_subset hCM).symm
      have hdisj : Disjoint L.edges C := Finset.sdiff_disjoint
      rw [hsplit, Finset.sum_union hdisj]; rfl
    omega
  -- Split `∑ M' ∈ extensions, x_{M'} = x_M + ∑ M' ∈ extensions.erase M, x_{M'}`!
  rw [← Finset.add_sum_erase extensions _ hM_mem] at hunit_smul
  have hsum_lighter :
      (∑ M' ∈ extensions.erase M, monomial K M') ∈
        Submodule.span K { f | ∃ M' : PartialMatching m v, M'.size = M.size ∧
          boardWeight M' < boardWeight M ∧ f = monomial K M' } := by
    refine Submodule.sum_mem _ fun M' hM' => ?_
    obtain ⟨hsz, hlt⟩ := hlighter M' hM'
    exact Submodule.subset_span ⟨M', hsz, hlt, rfl⟩
  have hmem_tot :
      monomial K M + (∑ M' ∈ extensions.erase M, monomial K M') ∈
        Submodule.span K { f | ∃ M' : PartialMatching m v, M'.size = M.size ∧
          boardWeight M' < boardWeight M ∧ f = monomial K M' } ⊔
        (if M.size = 0 then ⊥ else boardFilt K m v (M.size - 1)) ⊔
        vacIdeal K m v M.size := by
    rw [sup_assoc]
    exact Submodule.mem_sup_right hunit_smul
  have hmem_rest :
      (∑ M' ∈ extensions.erase M, monomial K M') ∈
        Submodule.span K { f | ∃ M' : PartialMatching m v, M'.size = M.size ∧
          boardWeight M' < boardWeight M ∧ f = monomial K M' } ⊔
        (if M.size = 0 then ⊥ else boardFilt K m v (M.size - 1)) ⊔
        vacIdeal K m v M.size :=
    Submodule.mem_sup_left (Submodule.mem_sup_left hsum_lighter)
  have hsub := Submodule.sub_mem _ hmem_tot hmem_rest
  simpa using hsub

/-- Transpose equivalence on board functions preserves monomials, weights, filtrations, and ideals. -/
private def transposeBoard (K : Type*) [Field K] (m v : ℕ) :
    BoardFunc K m v →ₗ[K] BoardFunc K v m where
  toFun f N := f N.transpose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma transposeBoard_monomial {K : Type*} [Field K] (M : PartialMatching m v) :
    transposeBoard K m v (monomial K M) = monomial K M.transpose := by
  ext N
  simp only [transposeBoard, LinearMap.coe_mk, AddHom.coe_mk, monomial_apply,
    PartialMatching.transpose]
  have hiff : M.edges ⊆ N.edges.image Prod.swap ↔ M.edges.image Prod.swap ⊆ N.edges := by
    constructor
    · intro h p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp (h hq) with ⟨r, hr, hrq⟩
      have : r = q.swap := by rw [← hrq]; simp
      exact this ▸ hr
    · intro h p hp
      have : p.swap ∈ N.edges := h (Finset.mem_image_of_mem _ hp)
      exact Finset.mem_image.mpr ⟨p.swap, this, by simp⟩
  simp [hiff]

private lemma transposeBoard_boardWeight (M : PartialMatching m v) :
    boardWeight M.transpose = boardWeight M := by
  unfold boardWeight PartialMatching.transpose edgeWeight
  rw [Finset.sum_image (fun a _ b _ h => Prod.swap_injective h)]
  refine Finset.sum_congr rfl fun e _ => Nat.mul_comm _ _

private lemma transposeBoard_size (M : PartialMatching m v) :
    M.transpose.size = M.size := by
  unfold PartialMatching.size PartialMatching.transpose
  exact Finset.card_image_of_injective _ Prod.swap_injective

private lemma transposeBoard_chainHeight (M : PartialMatching m v) (e : Fin m × Fin v) :
    chainHeight M.transpose e.swap = chainHeight M e := by
  classical
  unfold chainHeight
  apply le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    rcases Finset.mem_filter.mp hS with ⟨hSsub, hSinc, hSend⟩
    let S' := S.image Prod.swap
    have hS'sub : S' ⊆ M.edges := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_powerset.mp hSsub hq) with ⟨r, hr, hrq⟩
      have : r = q.swap := by rw [← hrq]; simp
      exact this ▸ hr
    have hS'inc : IsIncChain S' := by
      intro a ha b hb hlt
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      -- `a'.2 < b'.2` and `a', b' ∈ M.transpose`: if `b'.1 < a'.1` then `b'.2 < a'.2`, contradiction.
      by_contra hnot
      push Not at hnot
      rcases eq_or_lt_of_le hnot with heq | hgt
      · have := M.transpose.row_inj a' (Finset.mem_powerset.mp hSsub ha') b'
          (Finset.mem_powerset.mp hSsub hb') heq.symm
        subst this; exact lt_irrefl _ hlt
      · exact lt_asymm hlt (hSinc b' hb' a' ha' hgt)
    have hS'end : ChainEndsAt S' e := by
      refine ⟨Finset.mem_image.mpr ⟨e.swap, hSend.1, by simp⟩, ?_⟩
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hq1 : q.1 ≤ e.swap.1 := hSend.2 q hq
      rcases eq_or_lt_of_le hq1 with heq | hlt
      · have := M.transpose.row_inj q (Finset.mem_powerset.mp hSsub hq) e.swap
          (Finset.mem_powerset.mp hSsub hSend.1) heq
        rw [this]; simp
      · exact le_of_lt (hSinc q hq e.swap hSend.1 hlt)
    have hmem : S' ∈ M.edges.powerset.filter (fun T => IsIncChain T ∧ ChainEndsAt T e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hS'inc, hS'end⟩
    have hcard : S'.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
    rw [← hcard]
    exact Finset.le_sup (f := Finset.card) hmem
  · refine Finset.sup_le fun S hS => ?_
    rcases Finset.mem_filter.mp hS with ⟨hSsub, hSinc, hSend⟩
    let S' := S.image Prod.swap
    have hS'sub : S' ⊆ M.transpose.edges := Finset.image_subset_image (Finset.mem_powerset.mp hSsub)
    have hS'inc : IsIncChain S' := by
      intro a ha b hb hlt
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      by_contra hnot
      push Not at hnot
      rcases eq_or_lt_of_le hnot with heq | hgt
      · have := M.row_inj a' (Finset.mem_powerset.mp hSsub ha') b'
          (Finset.mem_powerset.mp hSsub hb') heq.symm
        subst this; exact lt_irrefl _ hlt
      · exact lt_asymm hlt (hSinc b' hb' a' ha' hgt)
    have hS'end : ChainEndsAt S' e.swap := by
      refine ⟨Finset.mem_image_of_mem _ hSend.1, ?_⟩
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hq1 : q.1 ≤ e.1 := hSend.2 q hq
      rcases eq_or_lt_of_le hq1 with heq | hlt
      · have := M.row_inj q (Finset.mem_powerset.mp hSsub hq) e
          (Finset.mem_powerset.mp hSsub hSend.1) heq
        rw [this]
      · exact le_of_lt (hSinc q hq e hSend.1 hlt)
    have hmem : S' ∈ M.transpose.edges.powerset.filter (fun T => IsIncChain T ∧ ChainEndsAt T e.swap) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hS'inc, hS'end⟩
    have hcard : S'.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
    rw [← hcard]
    exact Finset.le_sup (f := Finset.card) hmem

private lemma transposeBoard_earlierUnusedCols (M : PartialMatching m v) (e : Fin m × Fin v) :
    earlierUnusedCols M.transpose e.swap = earlierUnusedRows M e := by
  unfold earlierUnusedCols earlierUnusedRows
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.snd_swap,
    PartialMatching.mem_cols_iff, PartialMatching.mem_rows_iff, PartialMatching.transpose,
    Finset.mem_image]
  constructor
  · rintro ⟨hlt, hnot⟩
    refine ⟨hlt, fun ⟨j, hj⟩ => hnot ⟨j, (i, j), hj, rfl⟩⟩
  · rintro ⟨hlt, hnot⟩
    refine ⟨hlt, fun ⟨j, p, hp, hpeq⟩ => ?_⟩
    have : p = (i, j) := by
      cases p; simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hpeq; exact Prod.ext hpeq.2 hpeq.1
    exact hnot ⟨j, this ▸ hp⟩

private lemma transposeBoard_maps_boardFilt {K : Type*} [Field K] (j : ℕ) :
    (boardFilt K v m j).map (transposeBoard K v m) ≤ boardFilt K m v j := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hM, rfl⟩
  show transposeBoard K v m (monomial K M) ∈ boardFilt K m v j
  rw [transposeBoard_monomial]
  exact monomial_mem_boardFilt (by rwa [transposeBoard_size])

private lemma transposeBoard_maps_vacIdeal {K : Type*} [Field K] (j : ℕ) :
    (vacIdeal K v m j).map (transposeBoard K v m) ≤ vacIdeal K m v j := by
  cases j with
  | zero => simp [vacIdeal]
  | succ j =>
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun x => ?_
    rintro _ ⟨f, hf, rfl⟩
    show transposeBoard K v m (vertexVac K x * f) ∈ vacIdeal K m v (j + 1)
    have hmul : transposeBoard K v m (vertexVac K x * f) =
        transposeBoard K v m (vertexVac K x) * transposeBoard K v m f := rfl
    rw [hmul]
    have hf' : transposeBoard K v m f ∈ boardFilt K m v j :=
      transposeBoard_maps_boardFilt j ⟨f, hf, rfl⟩
    cases x with
    | inl c =>
      have hv : transposeBoard K v m (vertexVac K (Sum.inl c)) = vertexVac K (Sum.inr c) := by
        ext N
        simp only [transposeBoard, LinearMap.coe_mk, AddHom.coe_mk, vertexVac, rowVac_apply,
          colVac_apply, PartialMatching.mem_rows_iff, PartialMatching.mem_cols_iff,
          PartialMatching.transpose, Finset.mem_image]
        have hiff : (∃ j, ∃ p ∈ N.edges, p.swap = (c, j)) ↔ ∃ i, (i, c) ∈ N.edges := by
          constructor
          · rintro ⟨j, ⟨a, b⟩, hab, h⟩
            simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
            exact ⟨j, by rw [← h.1, ← h.2]; exact hab⟩
          · rintro ⟨i, hi⟩; exact ⟨i, (i, c), hi, rfl⟩
        simp only [hiff]
      rw [hv]
      exact vertexVac_mul_mem_vacIdeal (Sum.inr c) hf'
    | inr r =>
      have hv : transposeBoard K v m (vertexVac K (Sum.inr r)) = vertexVac K (Sum.inl r) := by
        ext N
        simp only [transposeBoard, LinearMap.coe_mk, AddHom.coe_mk, vertexVac, rowVac_apply,
          colVac_apply, PartialMatching.mem_rows_iff, PartialMatching.mem_cols_iff,
          PartialMatching.transpose, Finset.mem_image]
        have hiff : (∃ i, ∃ p ∈ N.edges, p.swap = (i, r)) ↔ ∃ j, (r, j) ∈ N.edges := by
          constructor
          · rintro ⟨i, ⟨a, b⟩, hab, h⟩
            simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
            exact ⟨i, by rw [← h.1, ← h.2]; exact hab⟩
          · rintro ⟨j, hj⟩; exact ⟨j, (r, j), hj, rfl⟩
        simp only [hiff]
      rw [hv]
      exact vertexVac_mul_mem_vacIdeal (Sum.inl r) hf'

/-- **Row-Failure Weight Reduction (`93S` §1 line 18, by transposition):**
If `M` fails the row good-matching condition at some edge `e`, then `x_M` lies in the span of
strictly lighter matchings of size `|M|`, lower-degree matchings `B_{|M|-1}`, and `I_{|M|}`. -/
theorem monomial_mem_lighter_of_row_failure {K : Type*} [Field K]
    (M : PartialMatching m v) {e : Fin m × Fin v} (he : e ∈ M.edges)
    (hfail : earlierUnusedRows M e < chainHeight M e) :
    monomial K M ∈
      Submodule.span K { f | ∃ M' : PartialMatching m v, M'.size = M.size ∧
        boardWeight M' < boardWeight M ∧ f = monomial K M' } ⊔
      (if M.size = 0 then ⊥ else boardFilt K m v (M.size - 1)) ⊔
      vacIdeal K m v M.size := by
  have heT : e.swap ∈ M.transpose.edges := Finset.mem_image_of_mem Prod.swap he
  have hfailT : earlierUnusedCols M.transpose e.swap < chainHeight M.transpose e.swap := by
    rw [transposeBoard_earlierUnusedCols, transposeBoard_chainHeight]; exact hfail
  have hcol := monomial_mem_lighter_of_col_failure (K := K) M.transpose heT hfailT
  have hmap : transposeBoard K v m (monomial K M.transpose) = monomial K M := by
    rw [transposeBoard_monomial, PartialMatching.transpose_transpose]
  rw [← hmap]
  have hle :
      (Submodule.span K { f | ∃ M' : PartialMatching v m, M'.size = M.transpose.size ∧
          boardWeight M' < boardWeight M.transpose ∧ f = monomial K M' } ⊔
        (if M.transpose.size = 0 then ⊥ else boardFilt K v m (M.transpose.size - 1)) ⊔
        vacIdeal K v m M.transpose.size).map (transposeBoard K v m) ≤
      Submodule.span K { f | ∃ M' : PartialMatching m v, M'.size = M.size ∧
        boardWeight M' < boardWeight M ∧ f = monomial K M' } ⊔
      (if M.size = 0 then ⊥ else boardFilt K m v (M.size - 1)) ⊔
      vacIdeal K m v M.size := by
    rw [Submodule.map_sup, Submodule.map_sup]
    refine sup_le (sup_le ?_ ?_) ?_
    · refine le_trans ?_ (le_sup_left.trans le_sup_left)
      rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨M', hsz, hwt, rfl⟩
      show transposeBoard K v m (monomial K M') ∈
        Submodule.span K { f | ∃ M'' : PartialMatching m v, M''.size = M.size ∧
          boardWeight M'' < boardWeight M ∧ f = monomial K M'' }
      rw [transposeBoard_monomial]
      refine Submodule.subset_span ⟨M'.transpose, ?_, ?_, rfl⟩
      · rw [transposeBoard_size, hsz, transposeBoard_size]
      · rw [transposeBoard_boardWeight, ← transposeBoard_boardWeight M]; exact hwt
    · refine le_trans ?_ (le_sup_right.trans le_sup_left)
      rw [transposeBoard_size]
      split_ifs
      · simp
      · exact transposeBoard_maps_boardFilt _
    · refine le_trans ?_ le_sup_right
      rw [transposeBoard_size]
      exact transposeBoard_maps_vacIdeal _
  exact hle ⟨_, hcol, rfl⟩

/-- **Good-Matching Spanning Theorem (`93S` §1 lines 15–18):**
Every element of `B_k` is a linear combination of good matching monomials of size `≤ k` modulo `I_k`. -/
theorem good_matchings_span_boardFilt {K : Type*} [Field K] (m v k : ℕ) :
    boardFilt K m v k ≤
      Submodule.span K { f | ∃ M : PartialMatching m v, M.size ≤ k ∧ IsGoodMatching M ∧
        f = monomial K M } ⊔ vacIdeal K m v k := by
  let GoodSpan (d : ℕ) : Submodule K (BoardFunc K m v) :=
    Submodule.span K { f | ∃ M : PartialMatching m v, M.size ≤ d ∧ IsGoodMatching M ∧
      f = monomial K M }
  have hmain : ∀ d : ℕ, ∀ w : ℕ, ∀ M : PartialMatching m v,
      M.size ≤ d → boardWeight M ≤ w →
      monomial K M ∈ GoodSpan d ⊔ vacIdeal K m v d := by
    intro d
    induction d with
    | zero =>
      intro _ M hM _
      have hM0 : M = ∅ := by
        ext e; simp only [PartialMatching.empty_edges, Finset.notMem_empty, iff_false]
        intro he
        have hpos : 0 < M.size := Finset.card_pos.mpr ⟨e, he⟩
        omega
      subst hM0
      refine Submodule.mem_sup_left (Submodule.subset_span ⟨∅, le_rfl, ?_, rfl⟩)
      intro e he; exact absurd he (Finset.notMem_empty e)
    | succ d ihd =>
      intro w
      induction w with
      | zero =>
        intro M hMd hMw
        by_cases hgood : IsGoodMatching M
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨M, hMd, hgood, rfl⟩)
        · -- Any nonempty matching has positive weight, while empty matching is good.
          exfalso
          apply hgood
          intro e he
          have hpos : 0 < edgeWeight m v e :=
            Nat.mul_pos (Nat.sub_pos_of_lt e.1.isLt) (Nat.sub_pos_of_lt e.2.isLt)
          have hle : edgeWeight m v e ≤ boardWeight M :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) he
          omega
      | succ w ihw =>
        intro M hMd hMw
        by_cases hlt_d : M.size ≤ d
        · have hprev := ihd (boardWeight M) M hlt_d le_rfl
          have hmono : GoodSpan d ⊔ vacIdeal K m v d ≤ GoodSpan (d + 1) ⊔ vacIdeal K m v (d + 1) :=
            sup_le_sup (Submodule.span_mono (by rintro _ ⟨M', h, hg, rfl⟩; exact ⟨M', by omega, hg, rfl⟩))
              (vacIdeal_mono (Nat.le_succ d))
          exact hmono hprev
        · have hMeq : M.size = d + 1 := by omega
          by_cases hgood : IsGoodMatching M
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨M, hMd, hgood, rfl⟩)
          · unfold IsGoodMatching at hgood
            push Not at hgood
            rcases hgood with ⟨e, he, hfail_or⟩
            have hred :
                monomial K M ∈
                  Submodule.span K { f | ∃ M' : PartialMatching m v, M'.size = M.size ∧
                    boardWeight M' < boardWeight M ∧ f = monomial K M' } ⊔
                  (if M.size = 0 then ⊥ else boardFilt K m v (M.size - 1)) ⊔
                  vacIdeal K m v M.size := by
              by_cases hrow : earlierUnusedRows M e < chainHeight M e
              · exact monomial_mem_lighter_of_row_failure M he hrow
              · push Not at hrow
                exact monomial_mem_lighter_of_col_failure M he (hfail_or hrow)
            rw [hMeq] at hred
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel] at hred
            have hle_target :
                Submodule.span K { f | ∃ M' : PartialMatching m v, M'.size = d + 1 ∧
                  boardWeight M' < boardWeight M ∧ f = monomial K M' } ⊔
                boardFilt K m v d ⊔ vacIdeal K m v (d + 1) ≤
                GoodSpan (d + 1) ⊔ vacIdeal K m v (d + 1) := by
              refine sup_le (sup_le ?_ ?_) le_sup_right
              · refine Submodule.span_le.mpr ?_
                rintro _ ⟨M', hM'sz, hM'wt, rfl⟩
                exact ihw M' (by omega) (by omega)
              · refine Submodule.span_le.mpr ?_
                rintro _ ⟨M', hM'sz, rfl⟩
                have hmono : GoodSpan d ⊔ vacIdeal K m v d ≤
                    GoodSpan (d + 1) ⊔ vacIdeal K m v (d + 1) :=
                  sup_le_sup (Submodule.span_mono (by rintro _ ⟨M'', h, hg, rfl⟩; exact ⟨M'', by omega, hg, rfl⟩))
                    (vacIdeal_mono (Nat.le_succ d))
                exact hmono (ihd (boardWeight M') M' hM'sz le_rfl)
            exact hle_target hred
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hmain k (boardWeight M) M hM le_rfl

end GoodMatchings

/-! ### 1D. `(p + 1)`-Color Blowup Cancellation over `ZMod p` (`93S` §1 line 20) -/

section BlowupCancellation

/-- Old objects of the `m × v` board: edges, row vacancies, and column vacancies (`93S` §1). -/
inductive OldObj (m v : ℕ) where
  | edge (e : Fin m × Fin v)
  | vacRow (i : Fin m)
  | vacCol (j : Fin v)
  deriving DecidableEq

instance oldObjFintype (m v : ℕ) : Fintype (OldObj m v) :=
  Fintype.ofEquiv ((Fin m × Fin v) ⊕ (Fin m ⊕ Fin v))
    { toFun := fun x => match x with
        | Sum.inl e => OldObj.edge e
        | Sum.inr (Sum.inl i) => OldObj.vacRow i
        | Sum.inr (Sum.inr j) => OldObj.vacCol j
      invFun := fun o => match o with
        | OldObj.edge e => Sum.inl e
        | OldObj.vacRow i => Sum.inr (Sum.inl i)
        | OldObj.vacCol j => Sum.inr (Sum.inr j)
      left_inv := by rintro (e | (i | j)) <;> rfl
      right_inv := by rintro (e | i | j) <;> rfl }

/-- Predicate: whether an old object is a vertex vacancy. -/
def OldObj.isVac {m v : ℕ} : OldObj m v → Prop
  | OldObj.edge _ => False
  | OldObj.vacRow _ => True
  | OldObj.vacCol _ => True

/-- Board indicator `y_o` of an old object `o : OldObj m v`. -/
def oldObjInd (K : Type*) [Field K] {m v : ℕ} : OldObj m v → BoardFunc K m v
  | OldObj.edge e => edgeInd K e
  | OldObj.vacRow i => rowVac K i
  | OldObj.vacCol j => colVac K j

theorem oldObjInd_sq {K : Type*} [Field K] {m v : ℕ} (o : OldObj m v) :
    oldObjInd K o * oldObjInd K o = oldObjInd K o := by
  cases o with
  | edge e => exact edgeInd_sq e
  | vacRow i => exact rowVac_sq i
  | vacCol j => exact colVac_sq j

theorem oldObjInd_mem_boardFilt {K : Type*} [Field K] {m v : ℕ} (o : OldObj m v) :
    oldObjInd K o ∈ boardFilt K m v 1 := by
  cases o with
  | edge e => exact edgeInd_mem_boardFilt e le_rfl
  | vacRow i => exact vertexVac_mem_boardFilt (Sum.inl i) le_rfl
  | vacCol j => exact vertexVac_mem_boardFilt (Sum.inr j) le_rfl

theorem oldObjInd_mem_vacIdeal {K : Type*} [Field K] {m v : ℕ} {o : OldObj m v} (ho : o.isVac) :
    oldObjInd K o ∈ vacIdeal K m v 1 := by
  cases o with
  | edge e => exact absurd ho id
  | vacRow i => simpa [oldObjInd, vertexVac] using vertexVac_mul_mem_vacIdeal (K := K) (Sum.inl i) (one_mem_boardFilt 0)
  | vacCol j => simpa [oldObjInd, vertexVac] using vertexVac_mul_mem_vacIdeal (K := K) (Sum.inr j) (one_mem_boardFilt 0)

/-- Color indicator `z_{i}(c) = 1_{c ≠ i}` over `ZMod p` (`93S` §1 line 20). -/
def colorNotEq (p : ℕ) (i c : Fin (p + 1)) : ZMod p :=
  if c ≠ i then 1 else 0

/-- Mass preservation in `ZMod p`: `∑_{c : Fin (p + 1)} 1 = 1` in `ZMod p`. -/
theorem sum_one_fin_succ_zmod (p : ℕ) [NeZero p] :
    (∑ _c : Fin (p + 1), (1 : ZMod p)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  simp

/-- **Singleton Color Cancellation in `ZMod p` (`93S` §1 line 20):**
`∑_{c : Fin (p + 1)} 1_{c ≠ i} = p = 0` in `ZMod p`. -/
theorem sum_colorNotEq_eq_zero (p : ℕ) [NeZero p] (i : Fin (p + 1)) :
    (∑ c : Fin (p + 1), colorNotEq p i c) = 0 := by
  unfold colorNotEq
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  have hrest :
      (∑ c ∈ Finset.univ.erase i, if c ≠ i then (1 : ZMod p) else 0) =
        ∑ _c ∈ Finset.univ.erase i, (1 : ZMod p) :=
    Finset.sum_congr rfl fun c hc => by simp [Finset.ne_of_mem_erase hc]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, ZMod.natCast_self]

/-- **Blowup Color-Sum Cancellation Lemma (`93S` §1 line 20):**
For any prime `p` and any list `L` of `≤ 2 * D + 1` pairs `(o, i)` containing at least one vacancy
object `o`, the color-averaged product `∑_{col} ∏_{(o, i) ∈ L} (y_o * z_{o, i}(col))` lies in
`I_D` of the old `m × v` board! -/
theorem color_product_sum_mem_vacIdeal (p : ℕ) [Fact p.Prime] {m v D : ℕ}
    (L : List (OldObj m v × Fin (p + 1)))
    (hLen : L.length ≤ 2 * D + 1)
    (hVac : ∃ x ∈ L, x.1.isVac) :
    (∑ col : OldObj m v → Fin (p + 1),
      (L.map (fun x => (colorNotEq p x.2 (col x.1)) • oldObjInd (ZMod p) x.1)).prod) ∈
    vacIdeal (ZMod p) m v D := by
  -- Pull out the board product `P_board` (which depends only on the distinct objects in `L`)
  -- and factor the scalar sum over `col : OldObj m v → Fin (p + 1)` by object `o`!
  let objs : Finset (OldObj m v) := (L.map Prod.fst).toFinset
  have hprod_split : ∀ col : OldObj m v → Fin (p + 1),
      (L.map (fun x => (colorNotEq p x.2 (col x.1)) • oldObjInd (ZMod p) x.1)).prod =
        (∏ o : OldObj m v, ((L.filter (fun x => decide (x.1 = o))).map (fun x => colorNotEq p x.2 (col o))).prod) •
        (∏ o ∈ objs, oldObjInd (ZMod p) o) := by
    intro col
    have hsep : ∀ (l : List (OldObj m v × Fin (p + 1))),
        (l.map (fun x => (colorNotEq p x.2 (col x.1)) • oldObjInd (ZMod p) x.1)).prod =
          (l.map (fun x => colorNotEq p x.2 (col x.1))).prod •
          (l.map (fun x => oldObjInd (ZMod p) x.1)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.prod_cons, iht, smul_mul_smul_comm]
    rw [hsep L]
    congr 1
    · have hgrp : ∀ (l : List (OldObj m v × Fin (p + 1))),
          (l.map (fun x => colorNotEq p x.2 (col x.1))).prod =
            ∏ o : OldObj m v, ((l.filter (fun x => decide (x.1 = o))).map
              (fun x => colorNotEq p x.2 (col o))).prod := by
        intro l
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.map_cons, List.prod_cons, iht]
          have hhead : ((a :: t).filter (fun x => decide (x.1 = a.1))).map
              (fun x => colorNotEq p x.2 (col a.1)) =
              colorNotEq p a.2 (col a.1) ::
                ((t.filter (fun x => decide (x.1 = a.1))).map (fun x => colorNotEq p x.2 (col a.1))) := by
            simp
          have htail :
              (∏ o ∈ Finset.univ.erase a.1,
                (((a :: t).filter (fun x => decide (x.1 = o))).map (fun x => colorNotEq p x.2 (col o))).prod) =
              ∏ o ∈ Finset.univ.erase a.1,
                ((t.filter (fun x => decide (x.1 = o))).map (fun x => colorNotEq p x.2 (col o))).prod := by
            refine Finset.prod_congr rfl fun o ho => ?_
            have hne : a.1 ≠ o := (Finset.ne_of_mem_erase ho).symm
            simp [hne]
          conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a.1)]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a.1)]
          rw [hhead, List.prod_cons, htail, mul_assoc]
      exact hgrp L
    · have hidem : ∀ (l : List (OldObj m v)),
          (l.map (oldObjInd (ZMod p))).prod = ∏ o ∈ l.toFinset, oldObjInd (ZMod p) o := by
        intro l
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.map_cons, List.prod_cons, iht, List.toFinset_cons]
          by_cases ha : a ∈ t.toFinset
          · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha, ← mul_assoc,
              oldObjInd_sq a]
          · rw [Finset.prod_insert ha]
      have hmap : (L.map Prod.fst).map (oldObjInd (ZMod p)) = L.map (fun x => oldObjInd (ZMod p) x.1) := by
        rw [List.map_map]; rfl
      rw [← hmap]
      exact hidem (L.map Prod.fst)
  simp_rw [hprod_split]
  rw [← Finset.sum_smul]
  -- Factor the sum of products over `col : OldObj m v → Fin (p + 1)` via `Fintype.prod_sum`!
  let φ : OldObj m v → Fin (p + 1) → ZMod p := fun o c =>
    ((L.filter (fun x => decide (x.1 = o))).map (fun x => colorNotEq p x.2 c)).prod
  have hsum_factor :
      (∑ col : OldObj m v → Fin (p + 1), ∏ o : OldObj m v, φ o (col o)) =
      ∏ o : OldObj m v, ∑ c : Fin (p + 1), φ o c :=
    (Fintype.prod_sum φ).symm
  change (∑ col : OldObj m v → Fin (p + 1), ∏ o : OldObj m v, φ o (col o)) •
      (∏ o ∈ objs, oldObjInd (ZMod p) o) ∈ vacIdeal (ZMod p) m v D
  rw [hsum_factor]
  -- Case split: does some object `o ∈ objs` appear with multiplicity exactly 1?
  by_cases hsing : ∃ o ∈ objs, (L.filter (fun x => decide (x.1 = o))).length = 1
  · rcases hsing with ⟨o₀, _, hlen1⟩
    obtain ⟨x₀, hx₀eq⟩ := List.length_eq_one_iff.mp hlen1
    have hzero_o₀ :
        (∑ c : Fin (p + 1),
          ((L.filter (fun x => decide (x.1 = o₀))).map (fun x => colorNotEq p x.2 c)).prod) = 0 := by
      rw [hx₀eq]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact sum_colorNotEq_eq_zero p x₀.2
    have hprod0 :
        (∏ o : OldObj m v, ∑ c : Fin (p + 1),
          ((L.filter (fun x => decide (x.1 = o))).map (fun x => colorNotEq p x.2 c)).prod) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ o₀) hzero_o₀
    rw [hprod0, zero_smul]
    exact Submodule.zero_mem _
  · -- No singletons! Every `o ∈ objs` appears `≥ 2` times, so `2 * |objs| ≤ L.length ≤ 2D + 1`,
    -- hence `|objs| ≤ D`!
    push Not at hsing
    have hge2 : ∀ o ∈ objs, 2 ≤ (L.filter (fun x => decide (x.1 = o))).length := by
      intro o ho
      have hpos : 1 ≤ (L.filter (fun x => decide (x.1 = o))).length := by
        have hmemL : ∃ x ∈ L, x.1 = o := by
          have := List.mem_toFinset.mp ho
          rcases List.mem_map.mp this with ⟨x, hxL, hxo⟩
          exact ⟨x, hxL, hxo⟩
        rcases hmemL with ⟨x, hxL, hxo⟩
        have hxfilt : x ∈ L.filter (fun y => decide (y.1 = o)) :=
          List.mem_filter.mpr ⟨hxL, by simp [hxo]⟩
        exact List.length_pos_of_mem hxfilt
      have hne1 := hsing o ho
      omega
    have hsum_len :
        (∑ o ∈ objs, (L.filter (fun x => decide (x.1 = o))).length) = L.length := by
      have hgen_len : ∀ (l : List (OldObj m v × Fin (p + 1))),
          (l.map Prod.fst).toFinset ⊆ objs →
          (∑ o ∈ objs, (l.filter (fun x => decide (x.1 = o))).length) = l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t iht =>
          intro hsub
          have ha_mem : a.1 ∈ objs := hsub (List.mem_toFinset.mpr (by simp))
          have ht_sub : (t.map Prod.fst).toFinset ⊆ objs := by
            intro o ho; exact hsub (List.mem_toFinset.mpr (by
              have := List.mem_toFinset.mp ho; exact List.mem_cons_of_mem _ this))
          rw [← Finset.add_sum_erase objs _ ha_mem]
          have hhead : ((a :: t).filter (fun x => decide (x.1 = a.1))).length =
              (t.filter (fun x => decide (x.1 = a.1))).length + 1 := by
            simp
          have htail :
              (∑ o ∈ objs.erase a.1, ((a :: t).filter (fun x => decide (x.1 = o))).length) =
              ∑ o ∈ objs.erase a.1, (t.filter (fun x => decide (x.1 = o))).length := by
            refine Finset.sum_congr rfl fun o ho => ?_
            have hne : a.1 ≠ o := (Finset.ne_of_mem_erase ho).symm
            simp [hne]
          rw [hhead, htail, add_right_comm,
            Finset.add_sum_erase objs (fun o => (t.filter (fun x => decide (x.1 = o))).length) ha_mem,
            iht ht_sub, List.length_cons]
      exact hgen_len L (Finset.Subset.refl _)
    have hcard_le_D : objs.card ≤ D := by
      have h2 : 2 * objs.card ≤ ∑ o ∈ objs, (L.filter (fun x => decide (x.1 = o))).length := by
        calc
          2 * objs.card = ∑ _o ∈ objs, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ o ∈ objs, (L.filter (fun x => decide (x.1 = o))).length := Finset.sum_le_sum hge2
      omega
    -- And `objs` contains a vacancy object `o_vac`, so `∏ o ∈ objs, y_o ∈ I_{|objs|} ≤ I_D`!
    rcases hVac with ⟨x_vac, hx_vac_mem, hx_vac_is⟩
    have ho_mem : x_vac.1 ∈ objs := List.mem_toFinset.mpr (List.mem_map_of_mem hx_vac_mem)
    refine Submodule.smul_mem _ _ ?_
    rw [← Finset.mul_prod_erase objs _ ho_mem]
    have hrest_mem : (∏ o ∈ objs.erase x_vac.1, oldObjInd (ZMod p) o) ∈
        boardFilt (ZMod p) m v (objs.card - 1) := by
      have hprod_filt : ∀ (S : Finset (OldObj m v)),
          (∏ o ∈ S, oldObjInd (ZMod p) o) ∈ boardFilt (ZMod p) m v S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [one_mem_boardFilt]
        | insert a s has ihs =>
          rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
          simpa [Nat.add_comm] using mul_mem_boardFilt (oldObjInd_mem_boardFilt a) ihs
      have hcard_erase : (objs.erase x_vac.1).card = objs.card - 1 :=
        Finset.card_erase_of_mem ho_mem
      rw [← hcard_erase]
      exact hprod_filt (objs.erase x_vac.1)
    have hmem_objs : oldObjInd (ZMod p) x_vac.1 * (∏ o ∈ objs.erase x_vac.1, oldObjInd (ZMod p) o) ∈
        vacIdeal (ZMod p) m v objs.card := by
      have hpos : 1 ≤ objs.card := Finset.card_pos.mpr ⟨x_vac.1, ho_mem⟩
      rw [show objs.card = 1 + (objs.card - 1) by omega]
      exact mul_mem_vacIdeal_right (oldObjInd_mem_vacIdeal hx_vac_is) hrest_mem
    exact vacIdeal_mono hcard_le_D hmem_objs

/-- Canonical row indexing equivalence `(Fin m × Fin (p + 1)) ⊕ Fin v ≃ Fin ((p + 1) * m + v)`. -/
def blowupRowEquiv (p m v : ℕ) : (Fin m × Fin (p + 1)) ⊕ Fin v ≃ Fin ((p + 1) * m + v) :=
  Equiv.sumCongr ((Equiv.prodComm (Fin m) (Fin (p + 1))).trans finProdFinEquiv) (Equiv.refl (Fin v))
    |>.trans finSumFinEquiv

/-- Canonical column indexing equivalence `(Fin v × Fin (p + 1)) ⊕ Fin m ≃ Fin ((p + 1) * v + m)`. -/
def blowupColEquiv (p m v : ℕ) : (Fin v × Fin (p + 1)) ⊕ Fin m ≃ Fin ((p + 1) * v + m) :=
  Equiv.sumCongr ((Equiv.prodComm (Fin v) (Fin (p + 1))).trans finProdFinEquiv) (Equiv.refl (Fin m))
    |>.trans finSumFinEquiv

/-- Exact edge predicate of the `(p + 1)`-color blowup matching (`93S` §1 line 20). -/
def isBlowupEdge {p m v : ℕ} (M : PartialMatching m v) (col : OldObj m v → Fin (p + 1)) :
    ((Fin m × Fin (p + 1)) ⊕ Fin v) → ((Fin v × Fin (p + 1)) ⊕ Fin m) → Prop
  | Sum.inl (r, i), Sum.inl (c, j) => i = j ∧ (r, c) ∈ M.edges ∧ col (OldObj.edge (r, c)) ≠ i
  | Sum.inl (r, i), Sum.inr r' =>
      r = r' ∧ ((∃ c : Fin v, (r, c) ∈ M.edges ∧ col (OldObj.edge (r, c)) = i) ∨
        (r ∉ M.rows ∧ col (OldObj.vacRow r) = i))
  | Sum.inr c, Sum.inl (c', j) =>
      c = c' ∧ ((∃ r : Fin m, (r, c) ∈ M.edges ∧ col (OldObj.edge (r, c)) = j) ∨
        (c ∉ M.cols ∧ col (OldObj.vacCol c) = j))
  | Sum.inr _, Sum.inr _ => False

/-- The `(p + 1)`-color blowup matching on `((p + 1) * m + v) × ((p + 1) * v + m)` (`93S` §1). -/
noncomputable def blowupMatching (p : ℕ) {m v : ℕ}
    (M : PartialMatching m v) (col : OldObj m v → Fin (p + 1)) :
    PartialMatching ((p + 1) * m + v) ((p + 1) * v + m) := by
  classical
  let eR := blowupRowEquiv p m v
  let eC := blowupColEquiv p m v
  refine
    { edges := Finset.univ.filter (fun p' => isBlowupEdge M col (eR.symm p'.1) (eC.symm p'.2))
      row_inj := ?_
      col_inj := ?_ }
  · intro p₁ h₁ p₂ h₂ hr
    have hb₁ := (Finset.mem_filter.mp h₁).2
    have hb₂ := (Finset.mem_filter.mp h₂).2
    rw [hr] at hb₁
    suffices hcol : eC.symm p₁.2 = eC.symm p₂.2 from Prod.ext hr (eC.symm.injective hcol)
    generalize eR.symm p₂.1 = a at hb₁ hb₂
    generalize eC.symm p₁.2 = b₁ at hb₁
    generalize eC.symm p₂.2 = b₂ at hb₂
    cases a with
    | inl ri =>
      rcases ri with ⟨r, i⟩
      cases b₁ with
      | inl cj₁ =>
        rcases cj₁ with ⟨c₁, j₁⟩
        rcases hb₁ with ⟨rfl, hrc₁, hcol₁⟩
        cases b₂ with
        | inl cj₂ =>
          rcases cj₂ with ⟨c₂, j₂⟩
          rcases hb₂ with ⟨rfl, hrc₂, _⟩
          have hc_eq : c₁ = c₂ := congrArg Prod.snd (M.row_inj (r, c₁) hrc₁ (r, c₂) hrc₂ rfl)
          rw [hc_eq]
        | inr r' =>
          rcases hb₂ with ⟨rfl, (⟨c₂, hrc₂, heq⟩ | ⟨hnot, _⟩)⟩
          · have hc_eq : c₁ = c₂ := congrArg Prod.snd (M.row_inj (r, c₁) hrc₁ (r, c₂) hrc₂ rfl)
            rw [hc_eq] at hcol₁
            exact absurd heq hcol₁
          · exact absurd (PartialMatching.mem_rows_iff.mpr ⟨c₁, hrc₁⟩) hnot
      | inr r₁ =>
        rcases hb₁ with ⟨rfl, h1⟩
        cases b₂ with
        | inl cj₂ =>
          rcases cj₂ with ⟨c₂, j₂⟩
          rcases hb₂ with ⟨rfl, hrc₂, hcol₂⟩
          rcases h1 with ⟨c₁, hrc₁, heq⟩ | ⟨hnot, _⟩
          · have hc_eq : c₁ = c₂ := congrArg Prod.snd (M.row_inj (r, c₁) hrc₁ (r, c₂) hrc₂ rfl)
            rw [hc_eq] at heq
            exact absurd heq hcol₂
          · exact absurd (PartialMatching.mem_rows_iff.mpr ⟨c₂, hrc₂⟩) hnot
        | inr r₂ =>
          rcases hb₂ with ⟨rfl, _⟩; rfl
    | inr c =>
      cases b₁ with
      | inl cj₁ =>
        rcases cj₁ with ⟨c₁, j₁⟩
        rcases hb₁ with ⟨rfl, h1⟩
        cases b₂ with
        | inl cj₂ =>
          rcases cj₂ with ⟨c₂, j₂⟩
          rcases hb₂ with ⟨rfl, h2⟩
          congr 1; congr 1
          rcases h1 with ⟨r₁, hr₁, heq₁⟩ | ⟨hnot₁, heq₁⟩
          · rcases h2 with ⟨r₂, hr₂, heq₂⟩ | ⟨hnot₂, _⟩
            · have hr_eq : r₁ = r₂ := congrArg Prod.fst (M.col_inj (r₁, c) hr₁ (r₂, c) hr₂ rfl)
              rw [hr_eq] at heq₁
              exact heq₁.symm.trans heq₂
            · exact absurd (PartialMatching.mem_cols_iff.mpr ⟨r₁, hr₁⟩) hnot₂
          · rcases h2 with ⟨r₂, hr₂, _⟩ | ⟨_, heq₂⟩
            · exact absurd (PartialMatching.mem_cols_iff.mpr ⟨r₂, hr₂⟩) hnot₁
            · exact heq₁.symm.trans heq₂
        | inr _ => exact absurd hb₂ id
      | inr _ => exact absurd hb₁ id
  · intro p₁ h₁ p₂ h₂ hc
    have hb₁ := (Finset.mem_filter.mp h₁).2
    have hb₂ := (Finset.mem_filter.mp h₂).2
    rw [hc] at hb₁
    suffices hrow : eR.symm p₁.1 = eR.symm p₂.1 from Prod.ext (eR.symm.injective hrow) hc
    generalize eC.symm p₂.2 = b at hb₁ hb₂
    generalize eR.symm p₁.1 = a₁ at hb₁
    generalize eR.symm p₂.1 = a₂ at hb₂
    cases b with
    | inl cj =>
      rcases cj with ⟨c, j⟩
      cases a₁ with
      | inl ri₁ =>
        rcases ri₁ with ⟨r₁, i₁⟩
        rcases hb₁ with ⟨rfl, hrc₁, hcol₁⟩
        cases a₂ with
        | inl ri₂ =>
          rcases ri₂ with ⟨r₂, i₂⟩
          rcases hb₂ with ⟨rfl, hrc₂, _⟩
          have hr_eq : r₁ = r₂ := congrArg Prod.fst (M.col_inj (r₁, c) hrc₁ (r₂, c) hrc₂ rfl)
          rw [hr_eq]
        | inr c' =>
          rcases hb₂ with ⟨rfl, (⟨r₂, hrc₂, heq⟩ | ⟨hnot, _⟩)⟩
          · have hr_eq : r₁ = r₂ := congrArg Prod.fst (M.col_inj (r₁, c') hrc₁ (r₂, c') hrc₂ rfl)
            rw [hr_eq] at hcol₁
            exact absurd heq hcol₁
          · exact absurd (PartialMatching.mem_cols_iff.mpr ⟨r₁, hrc₁⟩) hnot
      | inr c₁ =>
        rcases hb₁ with ⟨rfl, h1⟩
        cases a₂ with
        | inl ri₂ =>
          rcases ri₂ with ⟨r₂, i₂⟩
          rcases hb₂ with ⟨rfl, hrc₂, hcol₂⟩
          rcases h1 with ⟨r₁, hrc₁, heq⟩ | ⟨hnot, _⟩
          · have hr_eq : r₁ = r₂ := congrArg Prod.fst (M.col_inj (r₁, c₁) hrc₁ (r₂, c₁) hrc₂ rfl)
            rw [hr_eq] at heq
            exact absurd heq hcol₂
          · exact absurd (PartialMatching.mem_cols_iff.mpr ⟨r₂, hrc₂⟩) hnot
        | inr c₂ =>
          rcases hb₂ with ⟨rfl, _⟩; rfl
    | inr r =>
      cases a₁ with
      | inl ri₁ =>
        rcases ri₁ with ⟨r₁, i₁⟩
        rcases hb₁ with ⟨rfl, h1⟩
        cases a₂ with
        | inl ri₂ =>
          rcases ri₂ with ⟨r₂, i₂⟩
          rcases hb₂ with ⟨rfl, h2⟩
          congr 1; congr 1
          rcases h1 with ⟨c₁, hc₁, heq₁⟩ | ⟨hnot₁, heq₁⟩
          · rcases h2 with ⟨c₂, hc₂, heq₂⟩ | ⟨hnot₂, _⟩
            · have hc_eq : c₁ = c₂ := congrArg Prod.snd (M.row_inj (r₂, c₁) hc₁ (r₂, c₂) hc₂ rfl)
              rw [hc_eq] at heq₁
              exact heq₁.symm.trans heq₂
            · exact absurd (PartialMatching.mem_rows_iff.mpr ⟨c₁, hc₁⟩) hnot₂
          · rcases h2 with ⟨c₂, hc₂, _⟩ | ⟨_, heq₂⟩
            · exact absurd (PartialMatching.mem_rows_iff.mpr ⟨c₂, hc₂⟩) hnot₁
            · exact heq₁.symm.trans heq₂
        | inr _ => exact absurd hb₂ id
      | inr _ => exact absurd hb₁ id

/-- Color-summed blowup pullback map `BoardFunc (ZMod p) m' v' →ₗ[ZMod p] BoardFunc (ZMod p) m v`
(`93S` §1 line 20). -/
noncomputable def blowupPullback (p : ℕ) [Fact p.Prime] (m v : ℕ) :
    BoardFunc (ZMod p) ((p + 1) * m + v) ((p + 1) * v + m) →ₗ[ZMod p] BoardFunc (ZMod p) m v where
  toFun f M := ∑ col : OldObj m v → Fin (p + 1), f (blowupMatching p M col)
  map_add' f g := by ext M; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext M; simp [Finset.mul_sum]

/-- Mass preservation of `blowupPullback`: `blowupPullback 1 = 1` in `ZMod p`. -/
theorem blowupPullback_one (p : ℕ) [Fact p.Prime] (m v : ℕ) :
    blowupPullback p m v 1 = 1 := by
  ext M
  simp only [blowupPullback, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply]
  have hprod :
      (∑ _col : OldObj m v → Fin (p + 1), (1 : ZMod p)) =
        ∏ _o : OldObj m v, ∑ _c : Fin (p + 1), (1 : ZMod p) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, mul_one,
      Finset.prod_const, Finset.card_univ, sum_one_fin_succ_zmod, one_pow]
    rw [Fintype.card_fin]
    push_cast
    simp
  rw [hprod]
  exact Finset.prod_eq_one fun _ _ => sum_one_fin_succ_zmod p

/-- Submodule of color-parameterized board functions generated by products of `≤ d` old-object
color factors `y_o * z_{o, i}(col)`. -/
private def blowupColorSpan (p : ℕ) [Fact p.Prime] (m v d : ℕ) :
    Submodule (ZMod p) ((OldObj m v → Fin (p + 1)) → BoardFunc (ZMod p) m v) :=
  Submodule.span (ZMod p)
    { F | ∃ L : List (OldObj m v × Fin (p + 1)), L.length ≤ d ∧
      F = fun col => (L.map (fun x => (colorNotEq p x.2 (col x.1)) • oldObjInd (ZMod p) x.1)).prod }

/-- Submodule of color-parameterized board functions generated by products of `≤ d` old-object
color factors containing at least one vacancy object. -/
private def blowupVacColorSpan (p : ℕ) [Fact p.Prime] (m v d : ℕ) :
    Submodule (ZMod p) ((OldObj m v → Fin (p + 1)) → BoardFunc (ZMod p) m v) :=
  Submodule.span (ZMod p)
    { F | ∃ L : List (OldObj m v × Fin (p + 1)), L.length ≤ d ∧ (∃ x ∈ L, x.1.isVac) ∧
      F = fun col => (L.map (fun x => (colorNotEq p x.2 (col x.1)) • oldObjInd (ZMod p) x.1)).prod }

private lemma blowupColorSpan_mul {p m v d₁ d₂ : ℕ} [Fact p.Prime]
    {F G : (OldObj m v → Fin (p + 1)) → BoardFunc (ZMod p) m v}
    (hF : F ∈ blowupColorSpan p m v d₁) (hG : G ∈ blowupColorSpan p m v d₂) :
    F * G ∈ blowupColorSpan p m v (d₁ + d₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨L₁, hL₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hG
    · rintro _ ⟨L₂, hL₂, rfl⟩
      refine Submodule.subset_span ⟨L₁ ++ L₂, by simp; omega, ?_⟩
      ext col M
      simp [List.map_append, List.prod_append]
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma blowupVacColorSpan_mul {p m v d₁ d₂ : ℕ} [Fact p.Prime]
    {F G : (OldObj m v → Fin (p + 1)) → BoardFunc (ZMod p) m v}
    (hF : F ∈ blowupVacColorSpan p m v d₁) (hG : G ∈ blowupColorSpan p m v d₂) :
    F * G ∈ blowupVacColorSpan p m v (d₁ + d₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨L₁, hL₁, hV₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hG
    · rintro _ ⟨L₂, hL₂, rfl⟩
      rcases hV₁ with ⟨x, hx, hxv⟩
      refine Submodule.subset_span ⟨L₁ ++ L₂, by simp; omega, ⟨x, List.mem_append_left L₂ hx, hxv⟩, ?_⟩
      ext col M
      simp [List.map_append, List.prod_append]
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma one_mem_blowupColorSpan {p m v d : ℕ} [Fact p.Prime] :
    (1 : (OldObj m v → Fin (p + 1)) → BoardFunc (ZMod p) m v) ∈ blowupColorSpan p m v d :=
  Submodule.subset_span ⟨[], Nat.zero_le d, by ext col M; simp⟩

private lemma single_mem_blowupColorSpan {p m v : ℕ} [Fact p.Prime]
    (o : OldObj m v) (i : Fin (p + 1)) :
    (fun col => colorNotEq p i (col o) • oldObjInd (ZMod p) o) ∈ blowupColorSpan p m v 1 :=
  Submodule.subset_span ⟨[(o, i)], le_rfl, by ext col M; simp⟩

private lemma single_mem_blowupVacColorSpan {p m v : ℕ} [Fact p.Prime]
    {o : OldObj m v} (ho : o.isVac) (i : Fin (p + 1)) :
    (fun col => colorNotEq p i (col o) • oldObjInd (ZMod p) o) ∈ blowupVacColorSpan p m v 1 :=
  Submodule.subset_span ⟨[(o, i)], le_rfl, ⟨(o, i), List.mem_singleton_self _, ho⟩, by ext col M; simp⟩

/-- **Blowup Pullback Ideal Contraction (`93S` §1 line 20):**
`blowupPullback` maps `I_{2 * D + 1}` of the blown-up board into `I_D` of the old board! -/
theorem blowupPullback_maps_vacIdeal (p : ℕ) [Fact p.Prime] (m v D : ℕ)
    {f : BoardFunc (ZMod p) ((p + 1) * m + v) ((p + 1) * v + m)}
    (hf : f ∈ vacIdeal (ZMod p) ((p + 1) * m + v) ((p + 1) * v + m) (2 * D + 1)) :
    blowupPullback p m v f ∈ vacIdeal (ZMod p) m v D := by
  classical
  let eR := blowupRowEquiv p m v
  let eC := blowupColEquiv p m v
  let lift (g : BoardFunc (ZMod p) ((p + 1) * m + v) ((p + 1) * v + m)) :
      (OldObj m v → Fin (p + 1)) → BoardFunc (ZMod p) m v :=
    fun col M => g (blowupMatching p M col)
  -- Step 1: Every new edge indicator lifts into `blowupColorSpan p m v 1`.
  have hEdge_lift : ∀ e' : Fin ((p + 1) * m + v) × Fin ((p + 1) * v + m),
      lift (edgeInd (ZMod p) e') ∈ blowupColorSpan p m v 1 := by
    intro ⟨a', b'⟩
    -- Express `lift (edgeInd (a', b'))` by cases on `eR.symm a'` and `eC.symm b'`.
    have heq_apply : ∀ col M, lift (edgeInd (ZMod p) (a', b')) col M =
        if isBlowupEdge M col (eR.symm a') (eC.symm b') then (1 : ZMod p) else 0 := by
      intro col M
      simp [lift, edgeInd, blowupMatching, eR, eC]
    rcases ha : eR.symm a' with ⟨r, i⟩ | c <;> rcases hb : eC.symm b' with ⟨c', j⟩ | r'
    · -- Copy-row `(r, i)` to copy-col `(c', j)`: `0` if `i ≠ j`, else `y_{r, c'} * z_{r, c', i}`.
      by_cases hij : i = j
      · subst hij
        have heq : lift (edgeInd (ZMod p) (a', b')) =
            fun col => colorNotEq p i (col (OldObj.edge (r, c'))) • oldObjInd (ZMod p) (OldObj.edge (r, c')) := by
          ext col M
          rw [heq_apply, ha, hb]
          simp only [isBlowupEdge, true_and, Pi.smul_apply, smul_eq_mul, oldObjInd, edgeInd,
            colorNotEq]
          by_cases h1 : (r, c') ∈ M.edges <;> by_cases h2 : col (OldObj.edge (r, c')) ≠ i <;>
            simp [h1, h2]
        rw [heq]
        exact single_mem_blowupColorSpan (OldObj.edge (r, c')) i
      · have h0 : lift (edgeInd (ZMod p) (a', b')) = 0 := by
          ext col M; rw [heq_apply, ha, hb]; simp [isBlowupEdge, hij]
        rw [h0]; exact Submodule.zero_mem _
    · -- Copy-row `(r, i)` to center-col `r'`: `0` if `r ≠ r'`, else `1 - (y_{vacRow r} z + ∑_c y_{r,c} z)`.
      by_cases hrr : r = r'
      · subst hrr
        have heq : lift (edgeInd (ZMod p) (a', b')) =
            1 - ((fun col => colorNotEq p i (col (OldObj.vacRow r)) • oldObjInd (ZMod p) (OldObj.vacRow r)) +
              ∑ c : Fin v, fun col => colorNotEq p i (col (OldObj.edge (r, c))) • oldObjInd (ZMod p) (OldObj.edge (r, c))) := by
          ext col M
          rw [heq_apply, ha, hb]
          simp only [isBlowupEdge, true_and, Pi.sub_apply, Pi.one_apply, Pi.add_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, oldObjInd, rowVac_apply, edgeInd, colorNotEq]
          by_cases hrM : r ∈ M.rows
          · rcases PartialMatching.mem_rows_iff.mp hrM with ⟨c₀, hc₀⟩
            have hsum :
                (∑ c : Fin v, (if col (OldObj.edge (r, c)) ≠ i then (1 : ZMod p) else 0) *
                  (if (r, c) ∈ M.edges then 1 else 0)) =
                if col (OldObj.edge (r, c₀)) ≠ i then 1 else 0 := by
              rw [Finset.sum_eq_single c₀]
              · simp [hc₀]
              · intro c _ hcne
                have hnot : (r, c) ∉ M.edges := fun hm =>
                  hcne (congrArg Prod.snd (M.row_inj (r, c) hm (r, c₀) hc₀ rfl))
                simp [hnot]
              · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
            rw [hsum]
            have hex_iff : (∃ c, (r, c) ∈ M.edges ∧ col (OldObj.edge (r, c)) = i) ↔
                col (OldObj.edge (r, c₀)) = i := by
              constructor
              · rintro ⟨c, hc, hcol⟩
                have hc_eq : c = c₀ := congrArg Prod.snd (M.row_inj (r, c) hc (r, c₀) hc₀ rfl)
                rwa [hc_eq] at hcol
              · intro hcol; exact ⟨c₀, hc₀, hcol⟩
            simp only [hrM, not_true_eq_false, false_and, or_false, hex_iff, ↓reduceIte, mul_zero, zero_add]
            by_cases hcol : col (OldObj.edge (r, c₀)) = i <;> simp [hcol]
          · have hsum :
                (∑ c : Fin v, (if col (OldObj.edge (r, c)) ≠ i then (1 : ZMod p) else 0) *
                  (if (r, c) ∈ M.edges then 1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun c _ => ?_
              have hnot : (r, c) ∉ M.edges := fun hm => hrM (PartialMatching.mem_rows_iff.mpr ⟨c, hm⟩)
              simp [hnot]
            rw [hsum]
            have hno : ¬ ∃ c, (r, c) ∈ M.edges ∧ col (OldObj.edge (r, c)) = i := by
              rintro ⟨c, hc, _⟩; exact hrM (PartialMatching.mem_rows_iff.mpr ⟨c, hc⟩)
            simp only [hrM, not_false_eq_true, true_and, hno, false_or, ↓reduceIte, mul_one, add_zero]
            by_cases hcol : col (OldObj.vacRow r) = i <;> simp [hcol]
        rw [heq]
        refine Submodule.sub_mem _ one_mem_blowupColorSpan
          (Submodule.add_mem _ (single_mem_blowupColorSpan (OldObj.vacRow r) i)
            (Submodule.sum_mem _ fun c _ => single_mem_blowupColorSpan (OldObj.edge (r, c)) i))
      · have h0 : lift (edgeInd (ZMod p) (a', b')) = 0 := by
          ext col M; rw [heq_apply, ha, hb]; simp [isBlowupEdge, hrr]
        rw [h0]; exact Submodule.zero_mem _
    · -- Center-row `c` to copy-col `(c', j)`: `0` if `c ≠ c'`, else `1 - (y_{vacCol c} z + ∑_r y_{r,c} z)`.
      by_cases hcc : c = c'
      · subst hcc
        have heq : lift (edgeInd (ZMod p) (a', b')) =
            1 - ((fun col => colorNotEq p j (col (OldObj.vacCol c)) • oldObjInd (ZMod p) (OldObj.vacCol c)) +
              ∑ r : Fin m, fun col => colorNotEq p j (col (OldObj.edge (r, c))) • oldObjInd (ZMod p) (OldObj.edge (r, c))) := by
          ext col M
          rw [heq_apply, ha, hb]
          simp only [isBlowupEdge, true_and, Pi.sub_apply, Pi.one_apply, Pi.add_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, oldObjInd, colVac_apply, edgeInd, colorNotEq]
          by_cases hcM : c ∈ M.cols
          · rcases PartialMatching.mem_cols_iff.mp hcM with ⟨r₀, hr₀⟩
            have hsum :
                (∑ r : Fin m, (if col (OldObj.edge (r, c)) ≠ j then (1 : ZMod p) else 0) *
                  (if (r, c) ∈ M.edges then 1 else 0)) =
                if col (OldObj.edge (r₀, c)) ≠ j then 1 else 0 := by
              rw [Finset.sum_eq_single r₀]
              · simp [hr₀]
              · intro r _ hrne
                have hnot : (r, c) ∉ M.edges := fun hm =>
                  hrne (congrArg Prod.fst (M.col_inj (r, c) hm (r₀, c) hr₀ rfl))
                simp [hnot]
              · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
            rw [hsum]
            have hex_iff : (∃ r, (r, c) ∈ M.edges ∧ col (OldObj.edge (r, c)) = j) ↔
                col (OldObj.edge (r₀, c)) = j := by
              constructor
              · rintro ⟨r, hr, hcol⟩
                have hr_eq : r = r₀ := congrArg Prod.fst (M.col_inj (r, c) hr (r₀, c) hr₀ rfl)
                rwa [hr_eq] at hcol
              · intro hcol; exact ⟨r₀, hr₀, hcol⟩
            simp only [hcM, not_true_eq_false, false_and, or_false, hex_iff, ↓reduceIte, mul_zero, zero_add]
            by_cases hcol : col (OldObj.edge (r₀, c)) = j <;> simp [hcol]
          · have hsum :
                (∑ r : Fin m, (if col (OldObj.edge (r, c)) ≠ j then (1 : ZMod p) else 0) *
                  (if (r, c) ∈ M.edges then 1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun r _ => ?_
              have hnot : (r, c) ∉ M.edges := fun hm => hcM (PartialMatching.mem_cols_iff.mpr ⟨r, hm⟩)
              simp [hnot]
            rw [hsum]
            have hno : ¬ ∃ r, (r, c) ∈ M.edges ∧ col (OldObj.edge (r, c)) = j := by
              rintro ⟨r, hr, _⟩; exact hcM (PartialMatching.mem_cols_iff.mpr ⟨r, hr⟩)
            simp only [hcM, not_false_eq_true, true_and, hno, false_or, ↓reduceIte, mul_one, add_zero]
            by_cases hcol : col (OldObj.vacCol c) = j <;> simp [hcol]
        rw [heq]
        refine Submodule.sub_mem _ one_mem_blowupColorSpan
          (Submodule.add_mem _ (single_mem_blowupColorSpan (OldObj.vacCol c) j)
            (Submodule.sum_mem _ fun r _ => single_mem_blowupColorSpan (OldObj.edge (r, c)) j))
      · have h0 : lift (edgeInd (ZMod p) (a', b')) = 0 := by
          ext col M; rw [heq_apply, ha, hb]; simp [isBlowupEdge, hcc]
        rw [h0]; exact Submodule.zero_mem _
    · -- Center-row to center-col: identically `0`.
      have h0 : lift (edgeInd (ZMod p) (a', b')) = 0 := by
        ext col M; rw [heq_apply, ha, hb]; simp [isBlowupEdge]
      rw [h0]; exact Submodule.zero_mem _
  -- Step 2: Every `g ∈ B_d` lifts into `blowupColorSpan p m v d`.
  have hFilt_lift : ∀ d g, g ∈ boardFilt (ZMod p) ((p + 1) * m + v) ((p + 1) * v + m) d →
      lift g ∈ blowupColorSpan p m v d := by
    intro d g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨M', hM'd, rfl⟩
      have hprod_eq : lift (monomial (ZMod p) M') = ∏ e' ∈ M'.edges, lift (edgeInd (ZMod p) e') := by
        ext col M; simp [lift, monomial, Finset.prod_apply]
      rw [hprod_eq]
      have hS_lift : ∀ S : Finset (Fin ((p + 1) * m + v) × Fin ((p + 1) * v + m)),
          (∏ e' ∈ S, lift (edgeInd (ZMod p) e')) ∈ blowupColorSpan p m v S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [one_mem_blowupColorSpan]
        | insert a s has ihs =>
          rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
          simpa [Nat.add_comm] using blowupColorSpan_mul (hEdge_lift a) ihs
      have hmono : ∀ {a b : ℕ}, a ≤ b → blowupColorSpan p m v a ≤ blowupColorSpan p m v b :=
        fun hab => Submodule.span_mono (by rintro _ ⟨L, hL, rfl⟩; exact ⟨L, hL.trans hab, rfl⟩)
      exact hmono hM'd (hS_lift M'.edges)
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; exact Submodule.smul_mem _ c hx
  -- Step 3: Every new vertex vacancy lifts into `blowupVacColorSpan p m v 1`.
  have hVac_lift : ∀ x' : Fin ((p + 1) * m + v) ⊕ Fin ((p + 1) * v + m),
      lift (vertexVac (ZMod p) x') ∈ blowupVacColorSpan p m v 1 := by
    intro x'
    cases x' with
    | inl a' =>
      rcases ha : eR.symm a' with ⟨r, i⟩ | c
      · -- Copy-row `(r, i)`: vacant iff `r ∉ M.rows ∧ col (vacRow r) ≠ i`!
        have heq : lift (vertexVac (ZMod p) (Sum.inl a')) =
            fun col => colorNotEq p i (col (OldObj.vacRow r)) • oldObjInd (ZMod p) (OldObj.vacRow r) := by
          ext col M
          simp only [lift, vertexVac, rowVac_apply, Pi.smul_apply, smul_eq_mul, oldObjInd, colorNotEq]
          have hiff : a' ∉ (blowupMatching p M col).rows ↔
              r ∉ M.rows ∧ col (OldObj.vacRow r) ≠ i := by
            have hmem_row : a' ∈ (blowupMatching p M col).rows ↔
                ∃ b', isBlowupEdge M col (Sum.inl (r, i)) (eC.symm b') := by
              simp [PartialMatching.mem_rows_iff, blowupMatching, eR, eC, ha]
            rw [hmem_row]
            constructor
            · intro hno
              refine ⟨?_, ?_⟩
              · intro hrM
                rcases PartialMatching.mem_rows_iff.mp hrM with ⟨c₀, hc₀⟩
                by_cases hcol : col (OldObj.edge (r, c₀)) = i
                · exact hno ⟨eC (Sum.inr r), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, Or.inl ⟨c₀, hc₀, hcol⟩⟩⟩
                · exact hno ⟨eC (Sum.inl (c₀, i)), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, hc₀, hcol⟩⟩
              · intro hcol
                by_cases hrM : r ∈ M.rows
                · rcases PartialMatching.mem_rows_iff.mp hrM with ⟨c₀, hc₀⟩
                  by_cases hcol2 : col (OldObj.edge (r, c₀)) = i
                  · exact hno ⟨eC (Sum.inr r), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, Or.inl ⟨c₀, hc₀, hcol2⟩⟩⟩
                  · exact hno ⟨eC (Sum.inl (c₀, i)), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, hc₀, hcol2⟩⟩
                · exact hno ⟨eC (Sum.inr r), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, Or.inr ⟨hrM, hcol⟩⟩⟩
            · rintro ⟨hrnot, hcolne⟩ ⟨b', hb'⟩
              rcases hb : eC.symm b' with ⟨c', j⟩ | r'
              · rw [hb] at hb'
                simp only [isBlowupEdge] at hb'
                exact hrnot (PartialMatching.mem_rows_iff.mpr ⟨c', hb'.2.1⟩)
              · rw [hb] at hb'
                simp only [isBlowupEdge] at hb'
                rcases hb' with ⟨rfl, (⟨c', hrc', _⟩ | ⟨_, hcol⟩)⟩
                · exact hrnot (PartialMatching.mem_rows_iff.mpr ⟨c', hrc'⟩)
                · exact hcolne hcol
          by_cases h1 : r ∉ M.rows <;> by_cases h2 : col (OldObj.vacRow r) ≠ i <;>
            simp [hiff, h1, h2]
        rw [heq]
        exact single_mem_blowupVacColorSpan (o := OldObj.vacRow r) trivial i
      · -- Center-row `c`: NEVER vacant!
        have h0 : lift (vertexVac (ZMod p) (Sum.inl a')) = 0 := by
          ext col M
          simp only [lift, vertexVac, rowVac_apply, Pi.zero_apply]
          have hmem : a' ∈ (blowupMatching p M col).rows := by
            rw [PartialMatching.mem_rows_iff]
            by_cases hcM : c ∈ M.cols
            · rcases PartialMatching.mem_cols_iff.mp hcM with ⟨r₀, hr₀⟩
              exact ⟨eC (Sum.inl (c, col (OldObj.edge (r₀, c)))),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change isBlowupEdge M col (eR.symm a') (eC.symm (eC (Sum.inl (c, col (OldObj.edge (r₀, c))))))
                  rw [ha, Equiv.symm_apply_apply]
                  exact ⟨rfl, Or.inl ⟨r₀, hr₀, rfl⟩⟩⟩⟩
            · exact ⟨eC (Sum.inl (c, col (OldObj.vacCol c))),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change isBlowupEdge M col (eR.symm a') (eC.symm (eC (Sum.inl (c, col (OldObj.vacCol c)))))
                  rw [ha, Equiv.symm_apply_apply]
                  exact ⟨rfl, Or.inr ⟨hcM, rfl⟩⟩⟩⟩
          simp [hmem]
        rw [h0]; exact Submodule.zero_mem _
    | inr b' =>
      rcases hb : eC.symm b' with ⟨c, j⟩ | r
      · -- Copy-col `(c, j)`: vacant iff `c ∉ M.cols ∧ col (vacCol c) ≠ j`!
        have heq : lift (vertexVac (ZMod p) (Sum.inr b')) =
            fun col => colorNotEq p j (col (OldObj.vacCol c)) • oldObjInd (ZMod p) (OldObj.vacCol c) := by
          ext col M
          simp only [lift, vertexVac, colVac_apply, Pi.smul_apply, smul_eq_mul, oldObjInd, colorNotEq]
          have hiff : b' ∉ (blowupMatching p M col).cols ↔
              c ∉ M.cols ∧ col (OldObj.vacCol c) ≠ j := by
            have hmem_col : b' ∈ (blowupMatching p M col).cols ↔
                ∃ a', isBlowupEdge M col (eR.symm a') (Sum.inl (c, j)) := by
              simp [PartialMatching.mem_cols_iff, blowupMatching, eR, eC, hb]
            rw [hmem_col]
            constructor
            · intro hno
              refine ⟨?_, ?_⟩
              · intro hcM
                rcases PartialMatching.mem_cols_iff.mp hcM with ⟨r₀, hr₀⟩
                by_cases hcol : col (OldObj.edge (r₀, c)) = j
                · exact hno ⟨eR (Sum.inr c), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, Or.inl ⟨r₀, hr₀, hcol⟩⟩⟩
                · exact hno ⟨eR (Sum.inl (r₀, j)), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, hr₀, hcol⟩⟩
              · intro hcol
                by_cases hcM : c ∈ M.cols
                · rcases PartialMatching.mem_cols_iff.mp hcM with ⟨r₀, hr₀⟩
                  by_cases hcol2 : col (OldObj.edge (r₀, c)) = j
                  · exact hno ⟨eR (Sum.inr c), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, Or.inl ⟨r₀, hr₀, hcol2⟩⟩⟩
                  · exact hno ⟨eR (Sum.inl (r₀, j)), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, hr₀, hcol2⟩⟩
                · exact hno ⟨eR (Sum.inr c), by rw [Equiv.symm_apply_apply]; exact ⟨rfl, Or.inr ⟨hcM, hcol⟩⟩⟩
            · rintro ⟨hcnot, hcolne⟩ ⟨a', ha'⟩
              rcases ha : eR.symm a' with ⟨r', i⟩ | c'
              · rw [ha] at ha'
                simp only [isBlowupEdge] at ha'
                exact hcnot (PartialMatching.mem_cols_iff.mpr ⟨r', ha'.2.1⟩)
              · rw [ha] at ha'
                simp only [isBlowupEdge] at ha'
                rcases ha' with ⟨rfl, (⟨r', hrc', _⟩ | ⟨_, hcol⟩)⟩
                · exact hcnot (PartialMatching.mem_cols_iff.mpr ⟨r', hrc'⟩)
                · exact hcolne hcol
          by_cases h1 : c ∉ M.cols <;> by_cases h2 : col (OldObj.vacCol c) ≠ j <;>
            simp [hiff, h1, h2]
        rw [heq]
        exact single_mem_blowupVacColorSpan (o := OldObj.vacCol c) trivial j
      · -- Center-col `r`: NEVER vacant!
        have h0 : lift (vertexVac (ZMod p) (Sum.inr b')) = 0 := by
          ext col M
          simp only [lift, vertexVac, colVac_apply, Pi.zero_apply]
          have hmem : b' ∈ (blowupMatching p M col).cols := by
            rw [PartialMatching.mem_cols_iff]
            by_cases hrM : r ∈ M.rows
            · rcases PartialMatching.mem_rows_iff.mp hrM with ⟨c₀, hc₀⟩
              exact ⟨eR (Sum.inl (r, col (OldObj.edge (r, c₀)))),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change isBlowupEdge M col (eR.symm (eR (Sum.inl (r, col (OldObj.edge (r, c₀)))))) (eC.symm b')
                  rw [hb, Equiv.symm_apply_apply]
                  exact ⟨rfl, Or.inl ⟨c₀, hc₀, rfl⟩⟩⟩⟩
            · exact ⟨eR (Sum.inl (r, col (OldObj.vacRow r))),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change isBlowupEdge M col (eR.symm (eR (Sum.inl (r, col (OldObj.vacRow r))))) (eC.symm b')
                  rw [hb, Equiv.symm_apply_apply]
                  exact ⟨rfl, Or.inr ⟨hrM, rfl⟩⟩⟩⟩
          simp [hmem]
        rw [h0]; exact Submodule.zero_mem _
  -- Step 4: Every `f ∈ I_{2D + 1}` lifts into `blowupVacColorSpan p m v (2 * D + 1)`.
  have hf_lift : lift f ∈ blowupVacColorSpan p m v (2 * D + 1) := by
    let liftLin : BoardFunc (ZMod p) ((p + 1) * m + v) ((p + 1) * v + m) →ₗ[ZMod p]
        ((OldObj m v → Fin (p + 1)) → BoardFunc (ZMod p) m v) :=
      { toFun := lift, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hle : vacIdeal (ZMod p) ((p + 1) * m + v) ((p + 1) * v + m) (2 * D + 1) ≤
        Submodule.comap liftLin (blowupVacColorSpan p m v (2 * D + 1)) := by
      refine iSup_le fun x' => ?_
      rintro _ ⟨g, hg, rfl⟩
      show lift (vertexVac (ZMod p) x' * g) ∈ blowupVacColorSpan p m v (2 * D + 1)
      have hmul : lift (vertexVac (ZMod p) x' * g) = lift (vertexVac (ZMod p) x') * lift g := rfl
      rw [hmul, show 2 * D + 1 = 1 + 2 * D by omega]
      exact blowupVacColorSpan_mul (hVac_lift x') (hFilt_lift (2 * D) g hg)
    exact hle hf
  -- Step 5: Summing over `col` maps `blowupVacColorSpan p m v (2 * D + 1)` into `I_D`!
  have hsum_eq : blowupPullback p m v f = ∑ col : OldObj m v → Fin (p + 1), lift f col := by
    ext M; simp [blowupPullback, lift, Finset.sum_apply]
  rw [hsum_eq]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf_lift
  · rintro _ ⟨L, hLen, hVac, rfl⟩
    exact color_product_sum_mem_vacIdeal p L hLen hVac
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    simp only [Pi.smul_apply, ← Finset.smul_sum]
    exact Submodule.smul_mem _ c hx

/-- Iterated blowup board dimensions `(m_s, v_s)` starting from `(A, 0)` (`93S` §1 line 20). -/
def blowupDims (p A : ℕ) : ℕ → ℕ × ℕ
  | 0 => (A, 0)
  | s + 1 =>
      let (m, v) := blowupDims p A s
      ((p + 1) * m + v, (p + 1) * v + m)

/-- Exact total vertex scaling `m_s + v_s = A * (p + 2)^s` (`93S` §1 line 20). -/
theorem blowupDims_sum (p A s : ℕ) :
    (blowupDims p A s).1 + (blowupDims p A s).2 = A * (p + 2) ^ s := by
  induction s with
  | zero => simp [blowupDims]
  | succ s ih =>
    simp only [blowupDims]
    have : ((p + 1) * (blowupDims p A s).1 + (blowupDims p A s).2) +
        ((p + 1) * (blowupDims p A s).2 + (blowupDims p A s).1) =
        (p + 2) * ((blowupDims p A s).1 + (blowupDims p A s).2) := by ring
    rw [this, ih, pow_succ]; ring

/-- Exact surplus scaling `m_s = v_s + A * p^s` (`93S` §1 line 20). -/
theorem blowupDims_surplus (p A s : ℕ) :
    (blowupDims p A s).1 = (blowupDims p A s).2 + A * p ^ s := by
  induction s with
  | zero => simp [blowupDims]
  | succ s ih =>
    simp only [blowupDims]
    rw [ih, pow_succ]
    ring

/-- **Iterated `s`-Step Blowup Evaluation Functional (`93S` §1 line 20):**
For every prime `p`, `A : ℕ`, and `s : ℕ`, at dimensions `(m_s, v_s) = blowupDims p A s`
(with `m_s + v_s = A (p + 2)^s` and surplus `m_s - v_s = A p^s`), there exists a mass-one
`ZMod p`-linear functional `Φ` on `BoardFunc (ZMod p) m_s v_s` killing `I_{2^s - 1}`! -/
theorem exists_blowup_functional (p : ℕ) [Fact p.Prime] (A s : ℕ) :
    ∃ Φ : BoardFunc (ZMod p) (blowupDims p A s).1 (blowupDims p A s).2 →ₗ[ZMod p] ZMod p,
      Φ 1 = 1 ∧
      ∀ f ∈ vacIdeal (ZMod p) (blowupDims p A s).1 (blowupDims p A s).2 (2 ^ s - 1), Φ f = 0 := by
  induction s with
  | zero =>
    refine ⟨{ toFun := fun f => f ∅, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      rfl, ?_⟩
    intro f hf
    simp only [pow_zero, Nat.sub_self, vacIdeal, Submodule.mem_bot] at hf
    simp [hf]
  | succ s ih =>
    rcases ih with ⟨Φ, hΦ1, hΦkill⟩
    let m := (blowupDims p A s).1
    let v := (blowupDims p A s).2
    refine ⟨Φ.comp (blowupPullback p m v), ?_, ?_⟩
    · change Φ (blowupPullback p m v 1) = 1
      rw [blowupPullback_one, hΦ1]
    · intro f hf
      have hdeg : 2 ^ (s + 1) - 1 = 2 * (2 ^ s - 1) + 1 := by
        have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [pow_succ']
        omega
      rw [hdeg] at hf
      exact hΦkill _ (blowupPullback_maps_vacIdeal p m v (2 ^ s - 1) hf)

/-- Explicit `p = 2` instantiation (`93S` §1 line 20): at surplus `g = a * 6^s`, `b = a * 12^s`. -/
theorem blowup_p2_instantiation (a s : ℕ) :
    let A := a * 3 ^ s
    (blowupDims 2 A s).1 + (blowupDims 2 A s).2 = a * 12 ^ s ∧
    (blowupDims 2 A s).1 = (blowupDims 2 A s).2 + a * 6 ^ s ∧
    ∃ Φ : BoardFunc (ZMod 2) (blowupDims 2 A s).1 (blowupDims 2 A s).2 →ₗ[ZMod 2] ZMod 2,
      Φ 1 = 1 ∧
      ∀ f ∈ vacIdeal (ZMod 2) (blowupDims 2 A s).1 (blowupDims 2 A s).2 (2 ^ s - 1), Φ f = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, exists_blowup_functional 2 (a * 3 ^ s) s⟩
  · rw [blowupDims_sum]; ring_nf; rw [mul_assoc, ← mul_pow]; norm_num
  · rw [blowupDims_surplus]; ring_nf; rw [mul_assoc, ← mul_pow]; norm_num

/-- Explicit `p = 3` instantiation (`93S` §1 line 20): at surplus `g = a * 6^s`, `b = a * 10^s`. -/
theorem blowup_p3_instantiation (a s : ℕ) :
    let A := a * 2 ^ s
    (blowupDims 3 A s).1 + (blowupDims 3 A s).2 = a * 10 ^ s ∧
    (blowupDims 3 A s).1 = (blowupDims 3 A s).2 + a * 6 ^ s ∧
    ∃ Φ : BoardFunc (ZMod 3) (blowupDims 3 A s).1 (blowupDims 3 A s).2 →ₗ[ZMod 3] ZMod 3,
      Φ 1 = 1 ∧
      ∀ f ∈ vacIdeal (ZMod 3) (blowupDims 3 A s).1 (blowupDims 3 A s).2 (2 ^ s - 1), Φ f = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ?_, exists_blowup_functional 3 (a * 2 ^ s) s⟩
  · rw [blowupDims_sum]; ring_nf; rw [mul_assoc, ← mul_pow]; norm_num
  · rw [blowupDims_surplus]; ring_nf; rw [mul_assoc, ← mul_pow]; norm_num

end BlowupCancellation

/-! ### 1E. Simultaneous Dual-Prime Overlap & Rank Bound (`93S` §1 lines 28–30) -/

section DualPrimeOverlap

/-- **Unit-Vector Support-Projection Overlap Lemma (`93S` §1 line 30):**
If `w_r, w_m, w_v` are unit vectors on a finite index set `ι` with `⟨w_r, w_m⟩ ≥ 7/8` and
`⟨w_r, w_v⟩ ≥ 7/8`, then restricting to any `S` containing `supp(w_r)` preserves
`⟨w_m, w_v⟩_S ≥ (49 - 15) / 64 > 1 / 2`. -/
theorem unit_vec_support_overlap {ι : Type*} [Fintype ι]
    (w_r w_m w_v : ι → ℝ) (S : Finset ι)
    (hsupp : ∀ x, w_r x ≠ 0 → x ∈ S)
    (hr : ∑ x : ι, (w_r x) ^ 2 = 1)
    (hm : ∑ x : ι, (w_m x) ^ 2 = 1)
    (hv : ∑ x : ι, (w_v x) ^ 2 = 1)
    (hrm : (7 / 8 : ℝ) ≤ ∑ x : ι, w_r x * w_m x)
    (hrv : (7 / 8 : ℝ) ≤ ∑ x : ι, w_r x * w_v x) :
    (49 - 15 : ℝ) / 64 ≤ ∑ x ∈ S, w_m x * w_v x ∧
      (1 / 2 : ℝ) < ∑ x ∈ S, w_m x * w_v x := by
  let α : ℝ := ∑ x : ι, w_r x * w_m x
  let β : ℝ := ∑ x : ι, w_r x * w_v x
  let u_m : ι → ℝ := fun x => w_m x - α * w_r x
  let u_v : ι → ℝ := fun x => w_v x - β * w_r x
  have horth_m : ∑ x : ι, w_r x * u_m x = 0 := by
    have h : ∑ x : ι, w_r x * u_m x =
        (∑ x : ι, w_r x * w_m x) - α * (∑ x : ι, (w_r x) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp [u_m]; ring
    rw [h, hr]; dsimp [α]; ring
  have horth_v : ∑ x : ι, w_r x * u_v x = 0 := by
    have h : ∑ x : ι, w_r x * u_v x =
        (∑ x : ι, w_r x * w_v x) - β * (∑ x : ι, (w_r x) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp [u_v]; ring
    rw [h, hr]; dsimp [β]; ring
  have hnorm_um : ∑ x : ι, (u_m x) ^ 2 = 1 - α ^ 2 := by
    have h : ∑ x : ι, (u_m x) ^ 2 =
        (∑ x : ι, (w_m x) ^ 2) - 2 * α * (∑ x : ι, w_r x * w_m x) +
          α ^ 2 * (∑ x : ι, (w_r x) ^ 2) := by
      have hexp : ∀ x : ι, (u_m x) ^ 2 = (w_m x) ^ 2 - (2 * α) * (w_r x * w_m x) + α ^ 2 * (w_r x) ^ 2 := by
        intro x; dsimp [u_m]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h, hm, hr]; dsimp [α]; ring
  have hnorm_uv : ∑ x : ι, (u_v x) ^ 2 = 1 - β ^ 2 := by
    have h : ∑ x : ι, (u_v x) ^ 2 =
        (∑ x : ι, (w_v x) ^ 2) - 2 * β * (∑ x : ι, w_r x * w_v x) +
          β ^ 2 * (∑ x : ι, (w_r x) ^ 2) := by
      have hexp : ∀ x : ι, (u_v x) ^ 2 = (w_v x) ^ 2 - (2 * β) * (w_r x * w_v x) + β ^ 2 * (w_r x) ^ 2 := by
        intro x; dsimp [u_v]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h, hv, hr]; dsimp [β]; ring
  -- Restriction to `S` keeps `w_r` unchanged!
  have hrS : ∑ x ∈ S, (w_r x) ^ 2 = 1 := by
    rw [← hr]
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have h0 : w_r x = 0 := by_contra fun h => hx (hsupp x h)
    simp [h0]
  have horth_mS : ∑ x ∈ S, w_r x * u_m x = 0 := by
    rw [← horth_m]
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have h0 : w_r x = 0 := by_contra fun h => hx (hsupp x h)
    simp [h0]
  have horth_vS : ∑ x ∈ S, w_r x * u_v x = 0 := by
    rw [← horth_v]
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have h0 : w_r x = 0 := by_contra fun h => hx (hsupp x h)
    simp [h0]
  have hdecomp : ∑ x ∈ S, w_m x * w_v x = α * β + ∑ x ∈ S, u_m x * u_v x := by
    have h : ∑ x ∈ S, w_m x * w_v x =
        α * β * (∑ x ∈ S, (w_r x) ^ 2) + α * (∑ x ∈ S, w_r x * u_v x) +
          β * (∑ x ∈ S, w_r x * u_m x) + ∑ x ∈ S, u_m x * u_v x := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp [u_m, u_v]; ring
    rw [h, hrS, horth_mS, horth_vS]; ring
  have hcs : (∑ x ∈ S, u_m x * u_v x) ^ 2 ≤ (15 / 64 : ℝ) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S u_m u_v
    have hmS : ∑ x ∈ S, (u_m x) ^ 2 ≤ 15 / 64 := by
      have hle : ∑ x ∈ S, (u_m x) ^ 2 ≤ ∑ x : ι, (u_m x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
      rw [hnorm_um] at hle
      nlinarith
    have hvS : ∑ x ∈ S, (u_v x) ^ 2 ≤ 15 / 64 := by
      have hle : ∑ x ∈ S, (u_v x) ^ 2 ≤ ∑ x : ι, (u_v x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
      rw [hnorm_uv] at hle
      nlinarith
    have hm0 : 0 ≤ ∑ x ∈ S, (u_m x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv0 : 0 ≤ ∑ x ∈ S, (u_v x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have herr : -(15 / 64 : ℝ) ≤ ∑ x ∈ S, u_m x * u_v x := by nlinarith
  have hαβ : (49 / 64 : ℝ) ≤ α * β := by nlinarith
  constructor <;> linarith

/-- Falling factorial dominates truncated power: `((y - q)_+)^q ≤ (y)_q`. -/
theorem truncated_pow_le_descFactorial (y q : ℕ) (hq : 1 ≤ q) :
    (max ((y : ℝ) - (q : ℝ)) 0) ^ q ≤ (Nat.descFactorial y q : ℝ) := by
  by_cases hyq : y < q
  · have hle : (y : ℝ) - (q : ℝ) ≤ 0 := by
      have : (y : ℝ) < (q : ℝ) := by exact_mod_cast hyq
      linarith
    rw [max_eq_right hle, zero_pow (by omega)]
    exact Nat.cast_nonneg _
  · push Not at hyq
    have hnn : 0 ≤ (y : ℝ) - (q : ℝ) := by
      have : (q : ℝ) ≤ (y : ℝ) := by exact_mod_cast hyq
      linarith
    rw [max_eq_left hnn]
    have hnat : (y - q) ^ q ≤ Nat.descFactorial y q := by
      rw [Nat.descFactorial_eq_prod_range]
      calc
        (y - q) ^ q = ∏ _i ∈ Finset.range q, (y - q) := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range q, (y - i) := by
          refine Finset.prod_le_prod fun i hi => ?_
          have hiq : i < q := Finset.mem_range.mp hi
          omega
    have hcast : ((y - q : ℕ) : ℝ) ^ q ≤ (Nat.descFactorial y q : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hyq] at hcast

/-- **Moment-Order Inequality (`93S` §1 line 29):**
For a finite probability law `prob` on `Ω`, random variable `Y : Ω → ℕ`, integer `q ≥ 2`, and
`L > 0, P ≥ 0` satisfying `∑ ω, prob ω * (Y ω)_q ≤ L^q * P`, we have
`L * P^{1/q} ≥ ‖(Y - q)_+‖_q ≥ ‖Y‖_2 - q`. -/
theorem moment_order_ineq {Ω : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (hprob_nn : ∀ ω, 0 ≤ prob ω) (hprob_sum : ∑ ω : Ω, prob ω = 1)
    (Y : Ω → ℕ) {q : ℕ} (hq : 2 ≤ q) {L P : ℝ} (hL : 0 < L) (hP : 0 ≤ P)
    (hord : ∑ ω : Ω, prob ω * (Nat.descFactorial (Y ω) q : ℝ) ≤ L ^ q * P) :
    let Z : Ω → ℝ := fun ω => max ((Y ω : ℝ) - (q : ℝ)) 0
    Real.sqrt (∑ ω : Ω, prob ω * (Y ω : ℝ) ^ 2) - (q : ℝ) ≤
      (∑ ω : Ω, prob ω * (Z ω) ^ q) ^ (1 / (q : ℝ)) ∧
    (∑ ω : Ω, prob ω * (Z ω) ^ q) ^ (1 / (q : ℝ)) ≤ L * P ^ (1 / (q : ℝ)) := by
  intro Z
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hZnn : ∀ ω, 0 ≤ Z ω := fun ω => le_max_right _ _
  have hZq_nn : 0 ≤ ∑ ω : Ω, prob ω * (Z ω) ^ q :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hprob_nn ω) (pow_nonneg (hZnn ω) q)
  have hZ2_nn : 0 ≤ ∑ ω : Ω, prob ω * (Z ω) ^ 2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hprob_nn ω) (sq_nonneg _)
  -- Part 1: `‖Y‖_2 - q ≤ ‖Z‖_2 ≤ ‖Z‖_q`.
  have hL2_tri : Real.sqrt (∑ ω : Ω, prob ω * (Y ω : ℝ) ^ 2) ≤
      Real.sqrt (∑ ω : Ω, prob ω * (Z ω) ^ 2) + (q : ℝ) := by
    have hYle : ∀ ω, (Y ω : ℝ) ≤ Z ω + (q : ℝ) := fun ω => by
      dsimp [Z]; linarith [le_max_left ((Y ω : ℝ) - (q : ℝ)) 0]
    have hsq_le : ∑ ω : Ω, prob ω * (Y ω : ℝ) ^ 2 ≤
        (Real.sqrt (∑ ω : Ω, prob ω * (Z ω) ^ 2) + (q : ℝ)) ^ 2 := by
      have h1 : ∑ ω : Ω, prob ω * (Y ω : ℝ) ^ 2 ≤
          ∑ ω : Ω, prob ω * (Z ω + (q : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hprob_nn ω)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hYle ω) 2
      have h2 : ∑ ω : Ω, prob ω * (Z ω + (q : ℝ)) ^ 2 =
          (∑ ω : Ω, prob ω * (Z ω) ^ 2) + 2 * (q : ℝ) * (∑ ω : Ω, prob ω * Z ω) + (q : ℝ) ^ 2 := by
        have hq2 : ∑ ω : Ω, prob ω * (q : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
          rw [← Finset.sum_mul, hprob_sum, one_mul]
        rw [← hq2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      have hcs : ∑ ω : Ω, prob ω * Z ω ≤ Real.sqrt (∑ ω : Ω, prob ω * (Z ω) ^ 2) := by
        have hcs2 : (∑ ω : Ω, prob ω * Z ω) ^ 2 ≤ ∑ ω : Ω, prob ω * (Z ω) ^ 2 := by
          have := Real.pow_arith_mean_le_arith_mean_pow Finset.univ prob Z
            (fun ω _ => hprob_nn ω) hprob_sum (fun ω _ => hZnn ω) 2
          exact this
        have hnn : 0 ≤ ∑ ω : Ω, prob ω * Z ω :=
          Finset.sum_nonneg fun ω _ => mul_nonneg (hprob_nn ω) (hZnn ω)
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt hcs2
      rw [add_sq, Real.sq_sqrt hZ2_nn]
      nlinarith
    calc
      Real.sqrt (∑ ω : Ω, prob ω * (Y ω : ℝ) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ ω : Ω, prob ω * (Z ω) ^ 2) + (q : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (∑ ω : Ω, prob ω * (Z ω) ^ 2) + (q : ℝ) :=
            Real.sqrt_sq (by positivity)
  have hL2_le_Lq : Real.sqrt (∑ ω : Ω, prob ω * (Z ω) ^ 2) ≤
      (∑ ω : Ω, prob ω * (Z ω) ^ q) ^ (1 / (q : ℝ)) := by
    have hq2 : (1 : ℝ) ≤ (q : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ prob (fun ω => (Z ω) ^ 2)
      (fun ω _ => hprob_nn ω) hprob_sum (fun ω _ => sq_nonneg _) hq2
    have hsimp_rhs :
        (∑ ω : Ω, prob ω * ((Z ω) ^ 2) ^ ((q : ℝ) / 2)) = ∑ ω : Ω, prob ω * (Z ω) ^ q := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
      rw [← Real.rpow_natCast (Z ω) 2, ← Real.rpow_mul (hZnn ω)]
      have hexp : ((2 : ℕ) : ℝ) * ((q : ℝ) / 2) = (q : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rw [hsimp_rhs] at hj
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hZ2_nn _) hj (by positivity : 0 ≤ 1 / (q : ℝ))
    rw [← Real.rpow_mul hZ2_nn] at hpow
    have hexp2 : (q : ℝ) / 2 * (1 / (q : ℝ)) = 1 / 2 := by field_simp
    rw [hexp2, ← Real.sqrt_eq_rpow] at hpow
    exact hpow
  -- Part 2: `‖Z‖_q ≤ L * P^{1/q}`.
  have hZq_le : ∑ ω : Ω, prob ω * (Z ω) ^ q ≤ L ^ q * P := by
    calc
      ∑ ω : Ω, prob ω * (Z ω) ^ q
        ≤ ∑ ω : Ω, prob ω * (Nat.descFactorial (Y ω) q : ℝ) := by
          refine Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (truncated_pow_le_descFactorial (Y ω) q (by omega)) (hprob_nn ω)
      _ ≤ L ^ q * P := hord
  have hLq_le_LP : (∑ ω : Ω, prob ω * (Z ω) ^ q) ^ (1 / (q : ℝ)) ≤ L * P ^ (1 / (q : ℝ)) := by
    calc
      (∑ ω : Ω, prob ω * (Z ω) ^ q) ^ (1 / (q : ℝ))
        ≤ (L ^ q * P) ^ (1 / (q : ℝ)) := Real.rpow_le_rpow hZq_nn hZq_le (by positivity)
      _ = (L ^ q) ^ (1 / (q : ℝ)) * P ^ (1 / (q : ℝ)) :=
          Real.mul_rpow (pow_nonneg (le_of_lt hL) q) hP
      _ = L * P ^ (1 / (q : ℝ)) := by
          rw [← Real.rpow_natCast L q, ← Real.rpow_mul (le_of_lt hL)]
          have : (q : ℝ) * (1 / (q : ℝ)) = 1 := by field_simp
          rw [this, Real.rpow_one]
  exact ⟨by linarith, hLq_le_LP⟩

/-- **Bernoulli Overlap Threshold (`93S` §1 line 30):**
For `b_* ≥ 1`, `2 ≤ q ≤ b_*`, `r ≥ 16^4 * b_*^6`, and `L = ⌈√q * r^{3/4}⌉`, we have
`1 - L / (2 r) - q √r / L ≥ 1 - 2 √q r^{-1/4}` and `(1 - 2 √q r^{-1/4})^q ≥ 7 / 8`. -/
theorem bernoulli_overlap_ge_seven_eighths {bstar q r : ℕ}
    (hb : 1 ≤ bstar) (hq2 : 2 ≤ q) (hqb : q ≤ bstar) (hr : 16 ^ 4 * bstar ^ 6 ≤ r) :
    let L : ℕ := Nat.ceil (Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ))
    1 - 2 * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      1 - (L : ℝ) / (2 * (r : ℝ)) - (q : ℝ) * Real.sqrt (r : ℝ) / (L : ℝ) ∧
    (7 / 8 : ℝ) ≤ (1 - 2 * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ))) ^ q := by
  intro L
  have hbpos : (1 : ℝ) ≤ (bstar : ℝ) := by exact_mod_cast hb
  have hqpos : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hqbR : (q : ℝ) ≤ (bstar : ℝ) := by exact_mod_cast hqb
  have hr_ge : (16 : ℝ) ^ 4 * (bstar : ℝ) ^ 6 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ge_16_4 : (65536 : ℝ) ≤ (r : ℝ) := by
    have : (1 : ℝ) ≤ (bstar : ℝ) ^ 6 := one_le_pow₀ hbpos
    nlinarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hq_sqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hL_ge : Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_lt : (L : ℝ) < Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
  -- Bound `L / (2 r) ≤ (1/2) √q r^{-1/4} + 1 / (2 r)`.
  have hpow_34 : (r : ℝ) ^ (3 / 4 : ℝ) / (r : ℝ) = (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      (r : ℝ) ^ (3 / 4 : ℝ) / (r : ℝ) = (r : ℝ) ^ (3 / 4 : ℝ) / (r : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (r : ℝ) ^ ((3 / 4 : ℝ) - 1) := (Real.rpow_sub hrpos _ _).symm
      _ = (r : ℝ) ^ (-(1 / 4 : ℝ)) := by norm_num
  have hpow_12_34 : Real.sqrt (r : ℝ) / (r : ℝ) ^ (3 / 4 : ℝ) = (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hrpos]
    norm_num
  have hterm1 : (L : ℝ) / (2 * (r : ℝ)) ≤
      (1 / 2) * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) + 1 / (2 * (r : ℝ)) := by
    have h1 : (L : ℝ) / (2 * (r : ℝ)) ≤
        (Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ) + 1) / (2 * (r : ℝ)) :=
      div_le_div_of_nonneg_right (le_of_lt hL_lt) (by positivity)
    have h2 : (Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ) + 1) / (2 * (r : ℝ)) =
        (1 / 2) * Real.sqrt (q : ℝ) * ((r : ℝ) ^ (3 / 4 : ℝ) / (r : ℝ)) + 1 / (2 * (r : ℝ)) := by
      field_simp
    rw [h2, hpow_34] at h1
    exact h1
  -- Bound `q √r / L ≤ √q r^{-1/4}`.
  have hterm2 : (q : ℝ) * Real.sqrt (r : ℝ) / (L : ℝ) ≤
      Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h1 : (q : ℝ) * Real.sqrt (r : ℝ) / (L : ℝ) ≤
        (q : ℝ) * Real.sqrt (r : ℝ) / (Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge
    have hq_eq : (q : ℝ) = Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) :=
      (Real.mul_self_sqrt (by positivity)).symm
    have h2 : (q : ℝ) * Real.sqrt (r : ℝ) / (Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ)) =
        Real.sqrt (q : ℝ) * (Real.sqrt (r : ℝ) / (r : ℝ) ^ (3 / 4 : ℝ)) := by
      have hne : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt hq_sqrt_pos
      have hr34 : (r : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hrpos _)
      field_simp
      conv_lhs => rw [hq_eq]
      ring
    rw [h2, hpow_12_34] at h1
    exact h1
  -- Show `1 / (2 r) ≤ (1/2) √q r^{-1/4}` since `r^{3/4} ≥ 1` and `√q ≥ 1`.
  have hterm3 : 1 / (2 * (r : ℝ)) ≤ (1 / 2) * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hr34_ge1 : 1 ≤ (r : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hq_ge1 : 1 ≤ Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hmul : 1 ≤ Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ) := by nlinarith
    have h1 : 1 / (2 * (r : ℝ)) ≤ (Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ)) / (2 * (r : ℝ)) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    have h2 : (Real.sqrt (q : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ)) / (2 * (r : ℝ)) =
        (1 / 2) * Real.sqrt (q : ℝ) * ((r : ℝ) ^ (3 / 4 : ℝ) / (r : ℝ)) := by field_simp
    rw [h2, hpow_34] at h1
    exact h1
  refine ⟨by linarith, ?_⟩
  -- Bernoulli bound: `(1 - 2 √q r^{-1/4})^q ≥ 1 - 2 q √q r^{-1/4} ≥ 7/8`.
  have h16 : (16 : ℝ) * ((q : ℝ) * Real.sqrt (q : ℝ)) ≤ (r : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow4 : ((16 : ℝ) * ((q : ℝ) * Real.sqrt (q : ℝ))) ^ 4 ≤ (r : ℝ) := by
      have hsq : (Real.sqrt (q : ℝ)) ^ 4 = (q : ℝ) ^ 2 := by
        have h1 : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
        calc
          (Real.sqrt (q : ℝ)) ^ 4 = ((Real.sqrt (q : ℝ)) ^ 2) ^ 2 := by ring
          _ = (q : ℝ) ^ 2 := by rw [h1]
      have hLHS : ((16 : ℝ) * ((q : ℝ) * Real.sqrt (q : ℝ))) ^ 4 = (16 : ℝ) ^ 4 * (q : ℝ) ^ 6 := by
        calc
          ((16 : ℝ) * ((q : ℝ) * Real.sqrt (q : ℝ))) ^ 4
            = (16 : ℝ) ^ 4 * (q : ℝ) ^ 4 * (Real.sqrt (q : ℝ)) ^ 4 := by ring
          _ = (16 : ℝ) ^ 4 * (q : ℝ) ^ 4 * (q : ℝ) ^ 2 := by rw [hsq]
          _ = (16 : ℝ) ^ 4 * (q : ℝ) ^ 6 := by ring
      rw [hLHS]
      have hq6 : (q : ℝ) ^ 6 ≤ (bstar : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hqbR 6
      nlinarith
    calc
      (16 : ℝ) * ((q : ℝ) * Real.sqrt (q : ℝ))
        = (((16 : ℝ) * ((q : ℝ) * Real.sqrt (q : ℝ))) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
      _ ≤ (r : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
  have hprod_le : 2 * (q : ℝ) * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 8 := by
    rw [Real.rpow_neg (le_of_lt hrpos)]
    have hr14_pos : 0 < (r : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hrpos _
    have hmul : 2 * (q : ℝ) * Real.sqrt (q : ℝ) * ((r : ℝ) ^ (1 / 4 : ℝ))⁻¹ =
        (2 * (q : ℝ) * Real.sqrt (q : ℝ)) / (r : ℝ) ^ (1 / 4 : ℝ) := by ring
    rw [hmul, div_le_iff₀ hr14_pos]
    linarith
  have hbase_ge : -2 ≤ -(2 * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ))) := by
    have h1 : 2 * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        2 * (q : ℝ) * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have : (0 : ℝ) ≤ 2 * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
      nlinarith
    linarith
  have hbern := one_add_mul_le_pow hbase_ge q
  have hsub_eq : (1 : ℝ) + -(2 * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ))) =
      1 - 2 * Real.sqrt (q : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  rw [hsub_eq] at hbern
  linarith

/-- **Simultaneous Common-Size Pigeonhole (`93S` §1 line 30):**
If nonnegative counts `c : Fin v → ℝ` sum to `> F / 2` (`v ≥ 1`), then there exists a common
size `k : Fin v` with `c k ≥ F / (2 * v)`. -/
theorem simultaneous_common_size_pigeonhole {v : ℕ} (hv : 1 ≤ v) {F : ℝ}
    (c : Fin v → ℝ) (hsum : F / 2 < ∑ k : Fin v, c k) :
    ∃ k : Fin v, F / (2 * (v : ℝ)) ≤ c k := by
  by_contra hall
  push Not at hall
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hle : ∑ k : Fin v, c k < ∑ _k : Fin v, (F / (2 * (v : ℝ))) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun k _ => hall k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have heq : (v : ℝ) * (F / (2 * (v : ℝ))) = F / 2 := by field_simp
  rw [heq] at hle
  linarith

end DualPrimeOverlap

/-! ### 1F. Exact Vanishing Obstruction at `q = p^{ord_p g}` (`93S` §1 line 32) -/

section VanishingObstruction

/-- **Freshman's Dream Coefficient Comparison (`93S` §1 line 32):**
For prime `p`, `g ≥ 1`, `v : ℕ`, `m = v + g`, and `q = p ^ (g.factorization p)`, we have
`((m.choose q : ZMod p) - (v.choose q : ZMod p)) = ((g / q : ℕ) : ZMod p) ≠ 0`. -/
theorem choose_sub_choose_ord_pow_eq (p : ℕ) [Fact p.Prime] {v g : ℕ} (hg : 1 ≤ g) :
    let q := p ^ (g.factorization p)
    ((v + g).choose q : ZMod p) - (v.choose q : ZMod p) = ((g / q : ℕ) : ZMod p) ∧
    ((g / q : ℕ) : ZMod p) ≠ 0 := by
  intro q
  have hp : p.Prime := Fact.out
  have hqdvd : q ∣ g := Nat.ordProj_dvd g p
  let d := g / q
  have hgd : g = q * d := (Nat.mul_div_cancel' hqdvd).symm
  have hnotdvd : ¬ (p ∣ d) := Nat.not_dvd_ordCompl hp (by omega)
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h0
    exact hnotdvd ((ZMod.natCast_eq_zero_iff d p).mp h0)
  have hqpos : 1 ≤ q := Nat.one_le_pow _ _ hp.pos
  -- Work in `(ZMod p)[X]`: `(1 + X)^g = (1 + X^q)^d` via `add_pow_char_pow`!
  open Polynomial in
  have hfresh : (1 + (X : Polynomial (ZMod p))) ^ g = (1 + (X : Polynomial (ZMod p)) ^ q) ^ d := by
    rw [hgd, pow_mul]
    congr 1
    simpa [one_pow] using add_pow_char_pow (1 : Polynomial (ZMod p)) X p (g.factorization p)
  -- Coefficients of `(1 + X^q)^d` at index `0`, `0 < j < q`, and `q`.
  open Polynomial in
  have hcoeff_poly : ∀ n : ℕ,
      (((1 + (X : Polynomial (ZMod p)) ^ q) ^ n).coeff 0 = 1) ∧
      (∀ j : ℕ, 0 < j → j < q → ((1 + (X : Polynomial (ZMod p)) ^ q) ^ n).coeff j = 0) ∧
      (((1 + (X : Polynomial (ZMod p)) ^ q) ^ n).coeff q = (n : ZMod p)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, fun j hj _ => ?_, ?_⟩
      · simp [Polynomial.coeff_one, ne_of_gt hj]
      · simp [Polynomial.coeff_one]; omega
    | succ n ih =>
      rcases ih with ⟨ih0, ihmid, ihq⟩
      rw [pow_succ, mul_add, mul_one]
      have hmulXq : ∀ k : ℕ,
          (((1 + (X : Polynomial (ZMod p)) ^ q) ^ n * (X : Polynomial (ZMod p)) ^ q).coeff k) =
            if q ≤ k then ((1 + (X : Polynomial (ZMod p)) ^ q) ^ n).coeff (k - q) else 0 := by
        intro k
        rw [Polynomial.coeff_mul_X_pow']
      refine ⟨?_, ?_, ?_⟩
      · rw [Polynomial.coeff_add, ih0, hmulXq 0]; simp [show ¬ q ≤ 0 by omega]
      · intro j hj0 hjq
        rw [Polynomial.coeff_add, ihmid j hj0 hjq, hmulXq j]; simp [show ¬ q ≤ j by omega]
      · rw [Polynomial.coeff_add, ihq, hmulXq q]; simp [ih0]
  -- Compare coefficient of `X^q` in `(1 + X)^(v + g) = (1 + X)^v * (1 + X)^g`!
  open Polynomial in
  have hcoeff_choose : ∀ (n k : ℕ),
      ((1 + (X : Polynomial (ZMod p))) ^ n).coeff k = (n.choose k : ZMod p) := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero => simp
      | succ k => simp [Polynomial.coeff_one]
    | succ n ih =>
      intro k
      rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add]
      cases k with
      | zero => simp [ih 0]
      | succ k =>
        rw [Polynomial.coeff_mul_X, ih (k + 1), ih k, Nat.choose_succ_succ, Nat.cast_add, add_comm]
  open Polynomial in
  have hprod_coeff :
      ((1 + (X : Polynomial (ZMod p))) ^ (v + g)).coeff q =
        ((1 + (X : Polynomial (ZMod p))) ^ v).coeff q + (d : ZMod p) := by
    rw [pow_add, hfresh, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((1 + (X : Polynomial (ZMod p))) ^ v).coeff a *
        ((1 + (X : Polynomial (ZMod p)) ^ q) ^ d).coeff b) q,
      Finset.sum_range_succ]
    have hlast :
        ((1 + (X : Polynomial (ZMod p))) ^ v).coeff q *
          ((1 + (X : Polynomial (ZMod p)) ^ q) ^ d).coeff (q - q) =
        ((1 + (X : Polynomial (ZMod p))) ^ v).coeff q := by
      rw [Nat.sub_self, (hcoeff_poly d).1, mul_one]
    have hrest :
        (∑ k ∈ Finset.range q,
          ((1 + (X : Polynomial (ZMod p))) ^ v).coeff k *
            ((1 + (X : Polynomial (ZMod p)) ^ q) ^ d).coeff (q - k)) = (d : ZMod p) := by
      rw [Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, (hcoeff_poly d).2.2, hcoeff_choose v 0, Nat.choose_zero_right,
          Nat.cast_one, one_mul]
      · intro k hk hkne
        have hkq : k < q := Finset.mem_range.mp hk
        rw [(hcoeff_poly d).2.1 (q - k) (by omega) (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega : 0 < q)) hnot
    rw [hlast, hrest, add_comm]
  rw [hcoeff_choose (v + g) q, hcoeff_choose v q] at hprod_coeff
  refine ⟨?_, hd_ne⟩
  rw [hprod_coeff]
  ring

/-- Degree-`q` row elementary symmetric function `e_q(1 - u_row)` on the `m × v` board. -/
def rowElemSym (K : Type*) [Field K] (m v q : ℕ) : BoardFunc K m v :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard q, ∏ i ∈ S, (1 - rowVac K i)

/-- Degree-`q` column elementary symmetric function `e_q(1 - u_col)` on the `m × v` board. -/
def colElemSym (K : Type*) [Field K] (m v q : ℕ) : BoardFunc K m v :=
  ∑ T ∈ (Finset.univ : Finset (Fin v)).powersetCard q, ∏ j ∈ T, (1 - colVac K j)

/-- Both `rowElemSym q` and `colElemSym q` count `q`-submatchings, hence are IDENTICALLY equal! -/
theorem rowElemSym_eq_colElemSym (K : Type*) [Field K] (m v q : ℕ) :
    rowElemSym K m v q = colElemSym K m v q := by
  ext N
  have hrow : rowElemSym K m v q N = (N.size.choose q : K) := by
    unfold rowElemSym
    rw [Finset.sum_apply]
    have hterm : ∀ S : Finset (Fin m),
        (∏ i ∈ S, (1 - rowVac K i)) N = if S ⊆ N.rows then (1 : K) else 0 := by
      intro S
      rw [Finset.prod_apply]
      have hfac : ∀ i : Fin m, (1 - rowVac K i) N = if i ∈ N.rows then (1 : K) else 0 := by
        intro i; simp only [Pi.sub_apply, Pi.one_apply, rowVac_apply]
        by_cases h : i ∈ N.rows <;> simp [h]
      simp_rw [hfac]
      by_cases hsub : S ⊆ N.rows
      · simp only [hsub, ↓reduceIte]; exact Finset.prod_eq_one fun i hi => by simp [hsub hi]
      · simp only [hsub, ↓reduceIte]
        rcases Finset.not_subset.mp hsub with ⟨i, hiS, hiN⟩
        exact Finset.prod_eq_zero hiS (by simp [hiN])
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : ((Finset.univ : Finset (Fin m)).powersetCard q).filter (fun S => S ⊆ N.rows) =
        N.rows.powersetCard q := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    rw [hfilt, Finset.card_powersetCard, N.card_rows]
  have hcol : colElemSym K m v q N = (N.size.choose q : K) := by
    unfold colElemSym
    rw [Finset.sum_apply]
    have hterm : ∀ T : Finset (Fin v),
        (∏ j ∈ T, (1 - colVac K j)) N = if T ⊆ N.cols then (1 : K) else 0 := by
      intro T
      rw [Finset.prod_apply]
      have hfac : ∀ j : Fin v, (1 - colVac K j) N = if j ∈ N.cols then (1 : K) else 0 := by
        intro j; simp only [Pi.sub_apply, Pi.one_apply, colVac_apply]
        by_cases h : j ∈ N.cols <;> simp [h]
      simp_rw [hfac]
      by_cases hsub : T ⊆ N.cols
      · simp only [hsub, ↓reduceIte]; exact Finset.prod_eq_one fun j hj => by simp [hsub hj]
      · simp only [hsub, ↓reduceIte]
        rcases Finset.not_subset.mp hsub with ⟨j, hjT, hjN⟩
        exact Finset.prod_eq_zero hjT (by simp [hjN])
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : ((Finset.univ : Finset (Fin v)).powersetCard q).filter (fun T => T ⊆ N.cols) =
        N.cols.powersetCard q := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    rw [hfilt, Finset.card_powersetCard, N.card_cols]
  rw [hrow, hcol]

private lemma prod_one_sub_vertexVac_sub_one_mem_vacIdeal {K : Type*} [Field K] {m v : ℕ}
    (S : Finset (Fin m ⊕ Fin v)) :
    (∏ x ∈ S, (1 - vertexVac K x)) - 1 ∈ vacIdeal K m v S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have hP_filt : (∏ x ∈ s, (1 - vertexVac K x)) ∈ boardFilt K m v s.card := by
      clear ih has
      induction s using Finset.induction_on with
      | empty => simp [one_mem_boardFilt]
      | insert b t hbt iht =>
        rw [Finset.prod_insert hbt, Finset.card_insert_of_notMem hbt]
        have h1 : 1 - vertexVac K b ∈ boardFilt K m v 1 :=
          Submodule.sub_mem _ (one_mem_boardFilt 1) (vertexVac_mem_boardFilt b le_rfl)
        simpa [Nat.add_comm] using mul_mem_boardFilt h1 iht
    have hident :
        (1 - vertexVac K a) * (∏ x ∈ s, (1 - vertexVac K x)) - 1 =
          ((∏ x ∈ s, (1 - vertexVac K x)) - 1) -
            vertexVac K a * (∏ x ∈ s, (1 - vertexVac K x)) := by ring
    rw [hident]
    exact Submodule.sub_mem _ (vacIdeal_mono (Nat.le_succ _) ih)
      (vertexVac_mul_mem_vacIdeal a hP_filt)

/-- Modulo `I_q`, `rowElemSym q ≡ C(m, q) • 1` and `colElemSym q ≡ C(v, q) • 1`. -/
theorem rowElemSym_sub_choose_mem_vacIdeal (K : Type*) [Field K] (m v q : ℕ) :
    rowElemSym K m v q - (m.choose q : K) • (1 : BoardFunc K m v) ∈ vacIdeal K m v q := by
  unfold rowElemSym
  have hcard : ((Finset.univ : Finset (Fin m)).powersetCard q).card = m.choose q := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hconst : (m.choose q : K) • (1 : BoardFunc K m v) =
      ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard q, (1 : BoardFunc K m v) := by
    ext N; simp [Finset.sum_apply, hcard]
  rw [hconst, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun S hS => ?_
  have hSq : S.card = q := (Finset.mem_powersetCard.mp hS).2
  have hprod : (∏ i ∈ S, (1 - rowVac K (v := v) i)) =
      ∏ x ∈ S.image (Sum.inl : Fin m → Fin m ⊕ Fin v), (1 - vertexVac K x) := by
    rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]; rfl
  rw [hprod, ← hSq]
  have himg_card : (S.image (Sum.inl : Fin m → Fin m ⊕ Fin v)).card = S.card :=
    Finset.card_image_of_injective S Sum.inl_injective
  rw [← himg_card]
  exact prod_one_sub_vertexVac_sub_one_mem_vacIdeal (S.image (Sum.inl : Fin m → Fin m ⊕ Fin v))

theorem colElemSym_sub_choose_mem_vacIdeal (K : Type*) [Field K] (m v q : ℕ) :
    colElemSym K m v q - (v.choose q : K) • (1 : BoardFunc K m v) ∈ vacIdeal K m v q := by
  unfold colElemSym
  have hcard : ((Finset.univ : Finset (Fin v)).powersetCard q).card = v.choose q := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hconst : (v.choose q : K) • (1 : BoardFunc K m v) =
      ∑ _T ∈ (Finset.univ : Finset (Fin v)).powersetCard q, (1 : BoardFunc K m v) := by
    ext N; simp [Finset.sum_apply, hcard]
  rw [hconst, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun T hT => ?_
  have hTq : T.card = q := (Finset.mem_powersetCard.mp hT).2
  have hprod : (∏ j ∈ T, (1 - colVac K (m := m) j)) =
      ∏ x ∈ T.image (Sum.inr : Fin v → Fin m ⊕ Fin v), (1 - vertexVac K x) := by
    rw [Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]; rfl
  rw [hprod, ← hTq]
  have himg_card : (T.image (Sum.inr : Fin v → Fin m ⊕ Fin v)).card = T.card :=
    Finset.card_image_of_injective T Sum.inr_injective
  rw [← himg_card]
  exact prod_one_sub_vertexVac_sub_one_mem_vacIdeal (T.image (Sum.inr : Fin v → Fin m ⊕ Fin v))

/-- **Exact Vanishing Obstruction Theorem (`93S` §1 line 32):**
Over `K = ZMod p` (`[Fact p.Prime]`), for any board `(v + g) × v` with surplus `g ≥ 1`, at
increment `q = p ^ (g.factorization p)` we have `1 ∈ I_q`, and therefore the board transition rank
vanishes identically: `ρ(k, k + q) = 0` for every `k : ℕ`! -/
theorem exact_vanishing_obstruction (p : ℕ) [Fact p.Prime] {v g : ℕ} (hg : 1 ≤ g) :
    let q := p ^ (g.factorization p)
    (1 : BoardFunc (ZMod p) (v + g) v) ∈ vacIdeal (ZMod p) (v + g) v q ∧
    ∀ k : ℕ, boardRank (ZMod p) (v + g) v (Nat.le_add_right k q) = 0 := by
  intro q
  have h1 := rowElemSym_sub_choose_mem_vacIdeal (ZMod p) (v + g) v q
  have h2 := colElemSym_sub_choose_mem_vacIdeal (ZMod p) (v + g) v q
  have hdiff := Submodule.sub_mem _ h2 h1
  rw [rowElemSym_eq_colElemSym] at hdiff
  have hsimp :
      (colElemSym (ZMod p) (v + g) v q - (v.choose q : ZMod p) • (1 : BoardFunc (ZMod p) (v + g) v)) -
        (colElemSym (ZMod p) (v + g) v q - ((v + g).choose q : ZMod p) • (1 : BoardFunc (ZMod p) (v + g) v)) =
      (((v + g).choose q : ZMod p) - (v.choose q : ZMod p)) • (1 : BoardFunc (ZMod p) (v + g) v) := by
    rw [sub_smul]; abel
  rw [hsimp] at hdiff
  obtain ⟨hchoose_eq, hd_ne⟩ := choose_sub_choose_ord_pow_eq p (v := v) hg
  rw [hchoose_eq] at hdiff
  have h1mem : (1 : BoardFunc (ZMod p) (v + g) v) ∈ vacIdeal (ZMod p) (v + g) v q := by
    have hsmul := Submodule.smul_mem _ (((g / q : ℕ) : ZMod p))⁻¹ hdiff
    rwa [smul_smul, inv_mul_cancel₀ hd_ne, one_smul] at hsmul
  exact ⟨h1mem, fun k => boardRank_eq_zero_of_one_mem_vacIdeal h1mem k⟩

end VanishingObstruction

end OPHPBoardAlgebra

/-! ## Section 2: Generalized Multi-Miss Alarm-Score Walk & 6-Valued Density Engine (`93S` §§4–5) -/

section AlarmScoreWalkAndDensity

/-! ### 2A. Relative Complements & Markov Batching -/

private lemma exists_subspace_rel_complement {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A B : Subspace K V) :
    ∃ C : Subspace K V, C ≤ A ∧ C ⊓ B = ⊥ ∧ B ⊔ C = B ⊔ A ∧
      Module.finrank K C = Module.finrank K A - Module.finrank K ↥(A ⊓ B) := by
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl ((A ⊓ B).comap A.subtype)
  let C : Subspace K V := C0.map A.subtype
  have hCA : C ≤ A := Submodule.map_subtype_le A C0
  have hinf_AB : C ⊓ (A ⊓ B) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxC, hxAB⟩
    rcases hxC with ⟨y, hyC0, rfl⟩
    have hy_comap : y ∈ (A ⊓ B).comap A.subtype := hxAB
    have hy_bot : y ∈ C0 ⊓ (A ⊓ B).comap A.subtype := ⟨hyC0, hy_comap⟩
    rw [hC0.symm.inf_eq_bot, Submodule.mem_bot] at hy_bot
    simp [hy_bot]
  have hCB : C ⊓ B = ⊥ := by
    have heq : C ⊓ B = C ⊓ (A ⊓ B) := by
      apply le_antisymm
      · exact le_inf inf_le_left (le_inf (inf_le_left.trans hCA) inf_le_right)
      · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    rw [heq, hinf_AB]
  have hsup_A : (A ⊓ B) ⊔ C = A := by
    apply le_antisymm (sup_le inf_le_left hCA)
    intro x hxA
    have hy : (⟨x, hxA⟩ : A) ∈ (A ⊓ B).comap A.subtype ⊔ C0 := by
      rw [hC0.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, w, hw, huw⟩
    have hval : (u : V) + (w : V) = x := congrArg Subtype.val huw
    rw [← hval]
    exact Submodule.add_mem_sup hu ⟨w, hw, rfl⟩
  have hBC : B ⊔ C = B ⊔ A := by
    have hBinf : B ⊔ (A ⊓ B) = B := sup_eq_left.mpr inf_le_right
    calc
      B ⊔ C = (B ⊔ (A ⊓ B)) ⊔ C := by rw [hBinf]
      _ = B ⊔ ((A ⊓ B) ⊔ C) := sup_assoc _ _ _
      _ = B ⊔ A := by rw [hsup_A]
  have hdim : Module.finrank K C = Module.finrank K A - Module.finrank K ↥(A ⊓ B) := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) C
    rw [hsup_A, inf_comm, hinf_AB, finrank_bot, add_zero] at hmod
    omega
  exact ⟨C, hCA, hCB, hBC, hdim⟩

/-- **Relative Complement Lemma on `ProdLattice` (`93S` §4 line 74):**
For any `V, W : ProdLattice K₂ V₂ K₃ V₃`, there exists `Z ≤ V` disjoint from `W` such that
`W ⊔ Z = W ⊔ V` and `jointDim Z = relDim V W` (`D` generators of `V` modulo `W`). -/
theorem exists_rel_complement {K₂ V₂ K₃ V₃ : Type*}
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    [Field K₃] [AddCommGroup V₃] [Module K₃ V₃] [Module.Finite K₃ V₃]
    (V W : ProdLattice K₂ V₂ K₃ V₃) :
    ∃ Z : ProdLattice K₂ V₂ K₃ V₃,
      Z ≤ V ∧ Z ⊓ W = ⊥ ∧ W ⊔ Z = W ⊔ V ∧ jointDim Z = relDim V W := by
  obtain ⟨Z₁, hZ₁V, hZ₁W, hWZ₁, hdim₁⟩ := exists_subspace_rel_complement V.1 W.1
  obtain ⟨Z₂, hZ₂V, hZ₂W, hWZ₂, hdim₂⟩ := exists_subspace_rel_complement V.2 W.2
  refine ⟨(Z₁, Z₂), ⟨hZ₁V, hZ₂V⟩, Prod.ext hZ₁W hZ₂W, Prod.ext hWZ₁ hWZ₂, ?_⟩
  have hle1 : Module.finrank K₂ ↥(V.1 ⊓ W.1) ≤ Module.finrank K₂ V.1 :=
    Submodule.finrank_mono inf_le_left
  have hle2 : Module.finrank K₃ ↥(V.2 ⊓ W.2) ≤ Module.finrank K₃ V.2 :=
    Submodule.finrank_mono inf_le_left
  unfold jointDim relDim
  change Module.finrank K₂ Z₁ + Module.finrank K₃ Z₂ =
    (Module.finrank K₂ V.1 + Module.finrank K₃ V.2) -
      (Module.finrank K₂ ↥(V.1 ⊓ W.1) + Module.finrank K₃ ↥(V.2 ⊓ W.2))
  omega

/-- **Markov Alarm Batching Lemma (`93S` §4 line 70):**
Given a finite probability distribution `prob` on `Ω` and a piece list `L` with
`4 * L.card < 2 ^ δ`, if every piece `p ∈ L` has nonnegative base score `f₀ p ≥ 0` and nonnegative
extension score `f₁ ω p ≥ 0` satisfying `𝔼[f₁ · p] ≤ 4 * f₀ p`, then there exists `ω` with
`prob ω > 0` simultaneously obeying `f₁ ω p ≤ 2^δ * f₀ p` for every `p ∈ L`. -/
theorem markov_alarm_batching {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (prob : Ω → ℝ) (hprob_nn : ∀ ω, 0 ≤ prob ω) (hprob_sum : ∑ ω : Ω, prob ω = 1)
    (L : Finset ι) {δ : ℕ} (hcard : 4 * (L.card : ℝ) < (2 : ℝ) ^ δ)
    (f₀ : ι → ℝ) (f₁ : Ω → ι → ℝ)
    (hf₀ : ∀ p ∈ L, 0 ≤ f₀ p) (hf₁ : ∀ ω, ∀ p ∈ L, 0 ≤ f₁ ω p)
    (hmarkov : ∀ p ∈ L, ∑ ω : Ω, prob ω * f₁ ω p ≤ 4 * f₀ p) :
    ∃ ω : Ω, 0 < prob ω ∧ ∀ p ∈ L, f₁ ω p ≤ (2 : ℝ) ^ δ * f₀ p := by
  let L_pos := L.filter (fun p => 0 < f₀ p)
  let ratio : Ω → ℝ := fun ω => ∑ p ∈ L_pos, f₁ ω p / ((2 : ℝ) ^ δ * f₀ p)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ δ := by positivity
  have hexp_lt : ∑ ω : Ω, prob ω * ratio ω < 1 := by
    have hswap :
        ∑ ω : Ω, prob ω * ratio ω =
          ∑ p ∈ L_pos, (∑ ω : Ω, prob ω * f₁ ω p) / ((2 : ℝ) ^ δ * f₀ p) := by
      calc
        ∑ ω : Ω, prob ω * ratio ω
          = ∑ ω : Ω, ∑ p ∈ L_pos, prob ω * (f₁ ω p / ((2 : ℝ) ^ δ * f₀ p)) := by
              refine Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
        _ = ∑ p ∈ L_pos, ∑ ω : Ω, prob ω * (f₁ ω p / ((2 : ℝ) ^ δ * f₀ p)) := Finset.sum_comm
        _ = ∑ p ∈ L_pos, (∑ ω : Ω, prob ω * f₁ ω p) / ((2 : ℝ) ^ δ * f₀ p) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hswap]
    have hterm_le : ∀ p ∈ L_pos,
        (∑ ω : Ω, prob ω * f₁ ω p) / ((2 : ℝ) ^ δ * f₀ p) ≤ 4 / (2 : ℝ) ^ δ := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpL, hppos⟩
      have hmk := hmarkov p hpL
      have hdenom : 0 < (2 : ℝ) ^ δ * f₀ p := mul_pos h2pos hppos
      rw [div_le_div_iff₀ hdenom h2pos]
      nlinarith
    calc
      ∑ p ∈ L_pos, (∑ ω : Ω, prob ω * f₁ ω p) / ((2 : ℝ) ^ δ * f₀ p)
        ≤ ∑ _p ∈ L_pos, (4 / (2 : ℝ) ^ δ) := Finset.sum_le_sum hterm_le
      _ = (L_pos.card : ℝ) * (4 / (2 : ℝ) ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L.card : ℝ) * (4 / (2 : ℝ) ^ δ) := by
          have hsub : (L_pos.card : ℝ) ≤ (L.card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
          exact mul_le_mul_of_nonneg_right hsub (by positivity)
      _ = (4 * (L.card : ℝ)) / (2 : ℝ) ^ δ := by ring
      _ < 1 := by rw [div_lt_one h2pos]; exact hcard
  have hex_good : ∃ ω : Ω, 0 < prob ω ∧ ratio ω < 1 := by
    by_contra hall
    push Not at hall
    have hge1 : 1 ≤ ∑ ω : Ω, prob ω * ratio ω := by
      rw [← hprob_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      rcases eq_or_lt_of_le (hprob_nn ω) with h0 | hpos
      · rw [← h0, zero_mul]
      · exact le_mul_of_one_le_right (le_of_lt hpos) (hall ω hpos)
    linarith
  rcases hex_good with ⟨ω, hωpos, hratio_lt⟩
  refine ⟨ω, hωpos, fun p hpL => ?_⟩
  by_cases hp0 : 0 < f₀ p
  · have hp_mem : p ∈ L_pos := Finset.mem_filter.mpr ⟨hpL, hp0⟩
    have hsingle : f₁ ω p / ((2 : ℝ) ^ δ * f₀ p) ≤ ratio ω := by
      dsimp only [ratio]
      refine Finset.single_le_sum (f := fun q => f₁ ω q / ((2 : ℝ) ^ δ * f₀ q)) (fun q hq => ?_) hp_mem
      rcases Finset.mem_filter.mp hq with ⟨hqL, hqpos⟩
      exact div_nonneg (hf₁ ω q hqL) (mul_nonneg (le_of_lt h2pos) (le_of_lt hqpos))
    have hlt1 : f₁ ω p / ((2 : ℝ) ^ δ * f₀ p) < 1 := lt_of_le_of_lt hsingle hratio_lt
    have hdenom : 0 < (2 : ℝ) ^ δ * f₀ p := mul_pos h2pos hp0
    exact le_of_lt ((div_lt_one hdenom).mp hlt1)
  · have hf0eq : f₀ p = 0 := le_antisymm (not_lt.mp hp0) (hf₀ p hpL)
    have hsum0 : ∑ ω' : Ω, prob ω' * f₁ ω' p ≤ 0 := by linarith [hmarkov p hpL]
    have hsingle : prob ω * f₁ ω p ≤ ∑ ω' : Ω, prob ω' * f₁ ω' p :=
      Finset.single_le_sum (fun ω' _ => mul_nonneg (hprob_nn ω') (hf₁ ω' p hpL)) (Finset.mem_univ ω)
    have hmul0 : prob ω * f₁ ω p ≤ 0 := hsingle.trans hsum0
    have hf1_0 : f₁ ω p ≤ 0 := by nlinarith [hf₁ ω p hpL]
    rw [hf0eq, mul_zero]
    exact hf1_0

/-- When `2 ≤ w` and `δ = (h + 3) * w`, any list of size `≤ 2 ^ ((h + 1) * w)` satisfies
`4 * L.card < 2 ^ δ` (strict Markov batching threshold, `93S` §4 line 70). -/
theorem four_mul_card_lt_two_pow_delta {h w cardL : ℕ} (hw : 2 ≤ w)
    (hcard : cardL ≤ 2 ^ ((h + 1) * w)) :
    4 * (cardL : ℝ) < (2 : ℝ) ^ ((h + 3) * w) := by
  have hnat : 4 * cardL < 2 ^ ((h + 3) * w) := by
    have h1 : 4 * cardL ≤ 2 ^ ((h + 1) * w + 2) := by
      calc
        4 * cardL ≤ 4 * 2 ^ ((h + 1) * w) := Nat.mul_le_mul_left 4 hcard
        _ = 2 ^ ((h + 1) * w + 2) := by rw [pow_add]; ring
    have hexp : (h + 1) * w + 2 < (h + 3) * w := by
      have : (h + 3) * w = (h + 1) * w + 2 * w := by ring
      omega
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) hexp)
  exact_mod_cast hnat

/-! ### 2B. Generalized Multi-Miss Alarm-Score Closure Game & Walk Induction (`93S` §4) -/

/-- Abstract Generalized Multi-Miss Alarm-Score Closure Game (`93S` §4 lines 62–83):
generalizes `Seam92S.ClosureGame` to nonnegative alarm-score functions `f_B(Q) ≥ 0` with
`f_B(⊥) = 1`, growth factor `≤ 2^{2 d(Q' | Q)}`, Markov extension bound
`𝔼 f_B(Q ⊓ W) ≤ 4 f_B(Q ⊓ U)`, and full alarm score `≥ 2^r` (`r = 4 h w δ`). -/
structure AlarmScoreGame (K₂ V₂ K₃ V₃ : Type*)
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    [Field K₃] [AddCommGroup V₃] [Module K₃ V₃] [Module.Finite K₃ V₃] where
  h : ℕ
  w : ℕ
  δ : ℕ
  m : ℕ
  β : ℕ
  b₀ : ℕ
  L_cap : ℕ
  hh : 2 ≤ h
  hhw : h ≤ w
  hδ : 1 ≤ δ
  hδ_batch : 4 * (2 : ℝ) ^ ((h + 1) * w) < (2 : ℝ) ^ δ
  hm_ge_r : walkRSmall h w δ ≤ m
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
  dim_H_le : ∀ C, jointDim (H C) ≤ m
  isAlarm : Line → Prop
  root : Line
  H_root : H root = ⊥
  not_alarm_root : ¬ isAlarm root
  isBaseLine : Line → Prop
  dagDepth : Line → ℕ
  dagDepth_root : dagDepth root = 0
  baseLine_of_depth_ge : ∀ C, ¬ isAlarm C → 2 ^ h ≤ dagDepth C → isBaseLine C
  GoodAssgn : Type
  dom : GoodAssgn → ProdLattice K₂ V₂ K₃ V₃
  matchesLine : GoodAssgn → Line → Prop
  baseLine_consistent : ∀ ρ C, matchesLine ρ C → ¬ isBaseLine C
  score : GoodAssgn → Line → ProdLattice K₂ V₂ K₃ V₃ → ℝ
  score_nonneg : ∀ ρ B Q, 0 ≤ score ρ B Q
  score_bot : ∀ ρ B, score ρ B ⊥ = 1
  score_growth : ∀ ρ B Q Q', Q ≤ Q' → Q' ≤ dom ρ →
    score ρ B Q' ≤ (2 : ℝ) ^ (2 * relDim Q' Q) * score ρ B Q
  alarm_full_score : ∀ ρ B, isAlarm B → matchesLine ρ B → H B ≤ dom ρ →
    (2 : ℝ) ^ (walkRSmall h w δ) ≤ score ρ B (H B)
  emptyAssgn : GoodAssgn
  dom_emptyAssgn : dom emptyAssgn = cl ⊥
  matches_root_empty : matchesLine emptyAssgn root
  exists_restrict : ∀ (ρ : GoodAssgn) (Z : ProdLattice K₂ V₂ K₃ V₃),
    jointDim Z ≤ L_cap → cl Z ≤ dom ρ →
    ∃ ρ' : GoodAssgn, dom ρ' = cl Z ∧
      (∀ C, H C ≤ cl Z → (matchesLine ρ' C ↔ matchesLine ρ C)) ∧
      (∀ B Q, Q ≤ cl Z → score ρ' B Q = score ρ B Q)
  /-- Random good extension obeying the Markov expectation bound `𝔼 f_B(Q ⊓ W) ≤ 4 f_B(Q ⊓ U)`. -/
  markov_extend : ∀ (ρ : GoodAssgn) (X Y : ProdLattice K₂ V₂ K₃ V₃),
    jointDim X ≤ L_cap → jointDim Y ≤ L_cap → X ≤ Y → dom ρ = cl X →
    ∃ (Ω : Type) (_ : Fintype Ω) (prob : Ω → ℝ) (ext : Ω → GoodAssgn),
      (∀ ω, 0 ≤ prob ω) ∧ (∑ ω : Ω, prob ω = 1) ∧
      (∀ ω, dom (ext ω) = cl Y) ∧
      (∀ ω C, H C ≤ cl X → (matchesLine (ext ω) C ↔ matchesLine ρ C)) ∧
      (∀ ω B Q, Q ≤ cl X → score (ext ω) B Q = score ρ B Q) ∧
      (∀ B Q, isAlarm B → Q ≤ H B →
        ∑ ω : Ω, prob ω * score (ext ω) B (Q ⊓ cl Y) ≤ 4 * score ρ B (Q ⊓ cl X))
  /-- Base step (`j = 0`): from a matched non-alarm non-base line `A` on `cl X`, batching into
  the closure of `X` plus all premise memories finds a missed premise `C` with score increase
  `≤ 2^δ` on every piece `(B, Q) ∈ L` contained in `cl (X ⊔ H C)`. -/
  base_step_batch : ∀ (ρ : GoodAssgn) (X : ProdLattice K₂ V₂ K₃ V₃) (A : Line)
    (L : Finset (Line × ProdLattice K₂ V₂ K₃ V₃)),
    jointDim X + b₀ * m ≤ L_cap →
    dom ρ = cl X → ¬ isAlarm A → ¬ isBaseLine A → matchesLine ρ A →
    (∀ pq ∈ L, isAlarm pq.1 ∧ pq.2 ≤ H pq.1) →
    L.card ≤ 2 ^ ((h + 1) * w) →
    ∃ (C : Line) (ρ' : GoodAssgn),
      dagDepth A + 1 ≤ dagDepth C ∧
      dom ρ' = cl (X ⊔ H C) ∧
      matchesLine ρ' C ∧
      (∀ B Q, Q ≤ cl X → score ρ' B Q = score ρ B Q) ∧
      (∀ pq ∈ L, pq.2 ≤ cl (X ⊔ H C) →
        score ρ' pq.1 pq.2 ≤ (2 : ℝ) ^ δ * score ρ' pq.1 (pq.2 ⊓ cl X))

namespace AlarmScoreGame

open scoped Classical

variable {K₂ V₂ K₃ V₃ : Type*}
  [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
  [Field K₃] [AddCommGroup V₃] [Module K₃ V₃] [Module.Finite K₃ V₃]

/-- Finset of alarm lines. -/
noncomputable def alarms (G : AlarmScoreGame K₂ V₂ K₃ V₃) : Finset G.Line :=
  (@Finset.univ G.Line G.lineFintype).filter G.isAlarm

/-- Target rank threshold `r = 4 h w δ`. -/
def r (G : AlarmScoreGame K₂ V₂ K₃ V₃) : ℕ := walkRSmall G.h G.w G.δ

/-- Closure-step budget `R = 2 β m` (`93S` §4 line 72). -/
def R (G : AlarmScoreGame K₂ V₂ K₃ V₃) : ℕ := 2 * G.β * G.m

/-- Preparation cost cap `K = 12 h R / δ` (`93S` §4 line 72). -/
noncomputable def K_real (G : AlarmScoreGame K₂ V₂ K₃ V₃) : ℝ :=
  12 * (G.h : ℝ) * (G.R : ℝ) / (G.δ : ℝ)

/-- Amortized cost `c(X) = d(X) / m - d(cl X) / R` (`93S` §4 line 72). -/
noncomputable def cost (G : AlarmScoreGame K₂ V₂ K₃ V₃) (X : ProdLattice K₂ V₂ K₃ V₃) : ℝ :=
  (jointDim X : ℝ) / (G.m : ℝ) - (jointDim (G.cl X) : ℝ) / (G.R : ℝ)

/-- Positive log₂ score increase of piece `Q` of alarm `B` from `Q ⊓ U` to `Q` (`93S` §4 line 70). -/
noncomputable def pieceLogGain (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (B : G.Line) (U Q : ProdLattice K₂ V₂ K₃ V₃) : ℝ :=
  if 0 < G.score ρ B (Q ⊓ U) ∧ G.score ρ B (Q ⊓ U) < G.score ρ B Q then
    Real.logb 2 (G.score ρ B Q / G.score ρ B (Q ⊓ U))
  else 0

/-- Filtered pieces of alarm `B` lying inside `P`. -/
noncomputable def piecesIn (G : AlarmScoreGame K₂ V₂ K₃ V₃)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (P : ProdLattice K₂ V₂ K₃ V₃) (B : G.Line) :
    Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃) :=
  L.filter (fun pq => pq.1 = B ∧ pq.2 ≤ P)

/-- Generalized alarm gain `g_B(P | U)` over piece list `L` (`93S` §4 line 70). -/
noncomputable def gain (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U P : ProdLattice K₂ V₂ K₃ V₃) (B : G.Line) : ℝ :=
  if hne : (G.piecesIn L P B).Nonempty then
    (G.piecesIn L P B).sup' hne (fun pq => G.pieceLogGain ρ B U pq.2)
  else 0

theorem r_pos (G : AlarmScoreGame K₂ V₂ K₃ V₃) : 0 < G.r := by
  unfold r walkRSmall
  have hh0 : 0 < G.h := by have := G.hh; omega
  have hw0 : 0 < G.w := by have := G.hh; have := G.hhw; omega
  have hδ0 : 0 < G.δ := by have := G.hδ; omega
  positivity

theorem m_pos (G : AlarmScoreGame K₂ V₂ K₃ V₃) : 0 < G.m :=
  lt_of_lt_of_le G.r_pos G.hm_ge_r

theorem R_pos (G : AlarmScoreGame K₂ V₂ K₃ V₃) : 0 < G.R := by
  unfold R
  have hβ0 : 0 < G.β := by have := G.hβ; omega
  have hm0 := G.m_pos
  positivity

theorem two_m_le_R (G : AlarmScoreGame K₂ V₂ K₃ V₃) : 2 * (G.m : ℝ) ≤ (G.R : ℝ) := by
  unfold R
  have hβ : (1 : ℝ) ≤ (G.β : ℝ) := by exact_mod_cast G.hβ
  have hm : (0 : ℝ) ≤ (G.m : ℝ) := by positivity
  push_cast; nlinarith

theorem K_real_pos (G : AlarmScoreGame K₂ V₂ K₃ V₃) : 0 < G.K_real := by
  unfold K_real
  have := G.hh; have := G.hδ; have := G.R_pos
  positivity

theorem cl_bot_eq_bot (G : AlarmScoreGame K₂ V₂ K₃ V₃) : G.cl ⊥ = ⊥ := by
  have hdim : jointDim (G.cl ⊥) ≤ G.β * jointDim (⊥ : ProdLattice K₂ V₂ K₃ V₃) :=
    G.dim_cl_le ⊥ (by simp)
  rw [jointDim_bot, mul_zero] at hdim
  exact (eq_of_le_of_jointDim_eq bot_le (by rw [jointDim_bot]; omega)).symm

/-- `d(X) / (2 m) ≤ c(X)` (`93S` §4 line 72). -/
theorem jointDim_le_two_m_mul_cost (G : AlarmScoreGame K₂ V₂ K₃ V₃)
    {X : ProdLattice K₂ V₂ K₃ V₃} (hX : jointDim X ≤ G.L_cap) :
    (jointDim X : ℝ) ≤ 2 * (G.m : ℝ) * G.cost X := by
  unfold cost R
  have hmpos : (0 : ℝ) < (G.m : ℝ) := by exact_mod_cast G.m_pos
  have hβpos : (0 : ℝ) < (G.β : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by have := G.hβ; omega))
  have hdim : (jointDim (G.cl X) : ℝ) ≤ (G.β : ℝ) * (jointDim X : ℝ) := by
    exact_mod_cast G.dim_cl_le X hX
  have hdiv : (jointDim (G.cl X) : ℝ) / ((2 * G.β * G.m : ℕ) : ℝ) ≤
      (jointDim X : ℝ) / (2 * (G.m : ℝ)) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdiff : (jointDim X : ℝ) / (2 * (G.m : ℝ)) ≤
      (jointDim X : ℝ) / (G.m : ℝ) - (jointDim (G.cl X) : ℝ) / ((2 * G.β * G.m : ℕ) : ℝ) := by
    have : (jointDim X : ℝ) / (G.m : ℝ) - (jointDim X : ℝ) / (2 * (G.m : ℝ)) =
        (jointDim X : ℝ) / (2 * (G.m : ℝ)) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 2 * (G.m : ℝ))
  have hcancel : 2 * (G.m : ℝ) * ((jointDim X : ℝ) / (2 * (G.m : ℝ))) = (jointDim X : ℝ) := by
    field_simp
  linarith

theorem cost_sup_le (G : AlarmScoreGame K₂ V₂ K₃ V₃)
    {X Z : ProdLattice K₂ V₂ K₃ V₃}
    (hX : jointDim X ≤ G.L_cap) (hXZ : jointDim (X ⊔ Z) ≤ G.L_cap) :
    G.cost (X ⊔ Z) ≤
      G.cost X + (jointDim Z : ℝ) / (G.m : ℝ) -
        (relDim (G.cl (X ⊔ Z)) (G.cl X) : ℝ) / (G.R : ℝ) := by
  unfold cost
  have hmpos : (0 : ℝ) < (G.m : ℝ) := by exact_mod_cast G.m_pos
  have hRpos : (0 : ℝ) < (G.R : ℝ) := by exact_mod_cast G.R_pos
  have hcl_le : G.cl X ≤ G.cl (X ⊔ Z) :=
    G.cl_mono_of_le_cl X (X ⊔ Z) hX hXZ (le_sup_left.trans (G.le_cl _ hXZ))
  have hrel : relDim (G.cl (X ⊔ Z)) (G.cl X) = jointDim (G.cl (X ⊔ Z)) - jointDim (G.cl X) :=
    relDim_of_le hcl_le
  have hdim_cl : (jointDim (G.cl (X ⊔ Z)) : ℝ) =
      (jointDim (G.cl X) : ℝ) + (relDim (G.cl (X ⊔ Z)) (G.cl X) : ℝ) := by
    have hle := jointDim_mono hcl_le
    rw [hrel]
    have : jointDim (G.cl X) + (jointDim (G.cl (X ⊔ Z)) - jointDim (G.cl X)) =
        jointDim (G.cl (X ⊔ Z)) := by omega
    exact_mod_cast this.symm
  have hdim_sup : (jointDim (X ⊔ Z) : ℝ) ≤ (jointDim X : ℝ) + (jointDim Z : ℝ) := by
    exact_mod_cast jointDim_sup_le X Z
  have hdiv1 : (jointDim (X ⊔ Z) : ℝ) / (G.m : ℝ) ≤
      (jointDim X : ℝ) / (G.m : ℝ) + (jointDim Z : ℝ) / (G.m : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hdim_sup (le_of_lt hmpos)
  have hdiv2 : (jointDim (G.cl (X ⊔ Z)) : ℝ) / (G.R : ℝ) =
      (jointDim (G.cl X) : ℝ) / (G.R : ℝ) + (relDim (G.cl (X ⊔ Z)) (G.cl X) : ℝ) / (G.R : ℝ) := by
    rw [hdim_cl, add_div]
  linarith

theorem cost_sup_H_le (G : AlarmScoreGame K₂ V₂ K₃ V₃)
    {X : ProdLattice K₂ V₂ K₃ V₃} (C : G.Line)
    (hX : jointDim X ≤ G.L_cap) (hXC : jointDim (X ⊔ G.H C) ≤ G.L_cap) :
    G.cost (X ⊔ G.H C) ≤
      G.cost X + 1 - (relDim (G.cl (X ⊔ G.H C)) (G.cl X) : ℝ) / (G.R : ℝ) := by
  have hstep := G.cost_sup_le hX hXC
  have hmpos : (0 : ℝ) < (G.m : ℝ) := by exact_mod_cast G.m_pos
  have hH : (jointDim (G.H C) : ℝ) / (G.m : ℝ) ≤ 1 := by
    rw [div_le_one hmpos]
    exact_mod_cast G.dim_H_le C
  linarith

/-- Nonnegativity of `pieceLogGain`. -/
theorem pieceLogGain_nonneg (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (B : G.Line) (U Q : ProdLattice K₂ V₂ K₃ V₃) :
    0 ≤ G.pieceLogGain ρ B U Q := by
  unfold pieceLogGain
  split_ifs with h
  · exact le_of_lt (Real.logb_pos (by norm_num) ((one_lt_div h.1).mpr h.2))
  · exact le_rfl

/-- Growth upper bound `pieceLogGain ρ B U Q ≤ 2 * d(Q | U)` (`93S` §4 line 70). -/
theorem pieceLogGain_le_two_relDim (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (B : G.Line) (U Q : ProdLattice K₂ V₂ K₃ V₃) (hQdom : Q ≤ G.dom ρ) :
    G.pieceLogGain ρ B U Q ≤ 2 * (relDim Q U : ℝ) := by
  unfold pieceLogGain
  split_ifs with h
  · have hgrow := G.score_growth ρ B (Q ⊓ U) Q inf_le_left hQdom
    have hrel_eq : relDim Q (Q ⊓ U) = relDim Q U := by
      unfold relDim
      have hinf : Q ⊓ (Q ⊓ U) = Q ⊓ U := by rw [← inf_assoc, inf_idem]
      rw [hinf]
    rw [hrel_eq] at hgrow
    have hdiv : G.score ρ B Q / G.score ρ B (Q ⊓ U) ≤ (2 : ℝ) ^ (2 * relDim Q U) :=
      (div_le_iff₀ h.1).mpr hgrow
    have hpos : 0 < G.score ρ B Q / G.score ρ B (Q ⊓ U) := div_pos (lt_trans h.1 h.2) h.1
    calc
      Real.logb 2 (G.score ρ B Q / G.score ρ B (Q ⊓ U))
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 * relDim Q U)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos hdiv
      _ = ((2 * relDim Q U : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ = 2 * (relDim Q U : ℝ) := by push_cast; ring
  · positivity

/-- Score ratio `≤ 2^c` implies `pieceLogGain ≤ c`. -/
theorem pieceLogGain_le_of_score_le (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (B : G.Line) (U Q : ProdLattice K₂ V₂ K₃ V₃) {c : ℕ}
    (hle : G.score ρ B Q ≤ (2 : ℝ) ^ c * G.score ρ B (Q ⊓ U)) :
    G.pieceLogGain ρ B U Q ≤ (c : ℝ) := by
  unfold pieceLogGain
  split_ifs with h
  · have hdiv : G.score ρ B Q / G.score ρ B (Q ⊓ U) ≤ (2 : ℝ) ^ c := (div_le_iff₀ h.1).mpr hle
    have hpos : 0 < G.score ρ B Q / G.score ρ B (Q ⊓ U) := div_pos (lt_trans h.1 h.2) h.1
    calc
      Real.logb 2 (G.score ρ B Q / G.score ρ B (Q ⊓ U))
        ≤ Real.logb 2 ((2 : ℝ) ^ c) := Real.logb_le_logb_of_le (by norm_num) hpos hdiv
      _ = (c : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  · positivity

/-- Positive score descends along subspaces inside `dom ρ`. -/
private lemma score_pos_of_le (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (B : G.Line) {Q₁ Q₂ : ProdLattice K₂ V₂ K₃ V₃}
    (hle : Q₁ ≤ Q₂) (hdom : Q₂ ≤ G.dom ρ) (hpos : 0 < G.score ρ B Q₂) :
    0 < G.score ρ B Q₁ := by
  by_contra hnot
  have h0 : G.score ρ B Q₁ = 0 := le_antisymm (not_lt.mp hnot) (G.score_nonneg ρ B Q₁)
  have hgrow := G.score_growth ρ B Q₁ Q₂ hle hdom
  rw [h0, mul_zero] at hgrow
  linarith

private lemma logb_ratio_le_pieceLogGain (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (B : G.Line) (U Q : ProdLattice K₂ V₂ K₃ V₃)
    (h1 : 0 < G.score ρ B (Q ⊓ U)) (h2 : 0 < G.score ρ B Q) :
    Real.logb 2 (G.score ρ B Q / G.score ρ B (Q ⊓ U)) ≤ G.pieceLogGain ρ B U Q := by
  unfold pieceLogGain
  by_cases hlt : G.score ρ B (Q ⊓ U) < G.score ρ B Q
  · simp [h1, hlt]
  · simp only [h1, hlt, and_false, ↓reduceIte]
    have hdiv_le : G.score ρ B Q / G.score ρ B (Q ⊓ U) ≤ 1 := (div_le_one h1).mpr (not_lt.mp hlt)
    exact Real.logb_nonpos (by norm_num) (le_of_lt (div_pos h2 h1)) hdiv_le

/-- **Two-step `pieceLogGain` telescoping along `U ≤ W` (`93S` §4 line 80):**
`pieceLogGain ρ B U Q ≤ pieceLogGain ρ B U (Q ⊓ W) + pieceLogGain ρ B W Q`. -/
theorem pieceLogGain_two_step (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (B : G.Line) {U W Q : ProdLattice K₂ V₂ K₃ V₃}
    (hUW : U ≤ W) (hQdom : Q ≤ G.dom ρ) :
    G.pieceLogGain ρ B U Q ≤
      G.pieceLogGain ρ B U (Q ⊓ W) + G.pieceLogGain ρ B W Q := by
  by_cases h : 0 < G.score ρ B (Q ⊓ U) ∧ G.score ρ B (Q ⊓ U) < G.score ρ B Q
  · have hQpos : 0 < G.score ρ B Q := lt_trans h.1 h.2
    have hQWpos : 0 < G.score ρ B (Q ⊓ W) := G.score_pos_of_le ρ B inf_le_left hQdom hQpos
    have hQWU : (Q ⊓ W) ⊓ U = Q ⊓ U := by rw [inf_assoc, inf_eq_right.mpr hUW]
    have hratio :
        G.score ρ B Q / G.score ρ B (Q ⊓ U) =
          (G.score ρ B (Q ⊓ W) / G.score ρ B ((Q ⊓ W) ⊓ U)) *
            (G.score ρ B Q / G.score ρ B (Q ⊓ W)) := by
      rw [hQWU]
      have hne : G.score ρ B (Q ⊓ W) ≠ 0 := ne_of_gt hQWpos
      field_simp
    have hlog_eq :
        G.pieceLogGain ρ B U Q =
          Real.logb 2 (G.score ρ B (Q ⊓ W) / G.score ρ B ((Q ⊓ W) ⊓ U)) +
          Real.logb 2 (G.score ρ B Q / G.score ρ B (Q ⊓ W)) := by
      unfold pieceLogGain
      simp only [h.1, h.2, and_self, ↓reduceIte]
      rw [hratio, Real.logb_mul (ne_of_gt (div_pos hQWpos (hQWU.symm ▸ h.1)))
        (ne_of_gt (div_pos hQpos hQWpos))]
    rw [hlog_eq]
    exact add_le_add
      (G.logb_ratio_le_pieceLogGain ρ B U (Q ⊓ W) (hQWU.symm ▸ h.1) hQWpos)
      (G.logb_ratio_le_pieceLogGain ρ B W Q hQWpos hQpos)
  · unfold pieceLogGain
    simp only [h, ↓reduceIte]
    exact add_nonneg (G.pieceLogGain_nonneg ρ B U (Q ⊓ W)) (G.pieceLogGain_nonneg ρ B W Q)

/-- **Three-step `pieceLogGain` telescoping along `U ≤ W ≤ W₁` (`93S` §4 line 80):**
`pieceLogGain ρ B U Q ≤ pieceLogGain ρ B U (Q ⊓ W) + pieceLogGain ρ B W (Q ⊓ W₁) + pieceLogGain ρ B W₁ Q`. -/
theorem pieceLogGain_three_step (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (B : G.Line) {U W W₁ Q : ProdLattice K₂ V₂ K₃ V₃}
    (hUW : U ≤ W) (hWW₁ : W ≤ W₁) (hQdom : Q ≤ G.dom ρ) :
    G.pieceLogGain ρ B U Q ≤
      G.pieceLogGain ρ B U (Q ⊓ W) +
      G.pieceLogGain ρ B W (Q ⊓ W₁) +
      G.pieceLogGain ρ B W₁ Q := by
  have h1 := G.pieceLogGain_two_step ρ B hUW hQdom
  have h2 := G.pieceLogGain_two_step ρ B hWW₁ hQdom
  linarith

theorem gain_nonneg (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U P : ProdLattice K₂ V₂ K₃ V₃) (B : G.Line) :
    0 ≤ G.gain ρ L U P B := by
  unfold gain
  split_ifs with hne
  · rcases hne with ⟨pq, hpq⟩
    exact (G.pieceLogGain_nonneg ρ B U pq.2).trans
      (Finset.le_sup' (fun pq => G.pieceLogGain ρ B U pq.2) hpq)
  · exact le_rfl

theorem le_gain_of_mem (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U P : ProdLattice K₂ V₂ K₃ V₃) {B : G.Line} {Q : ProdLattice K₂ V₂ K₃ V₃}
    (hmem : (B, Q) ∈ L) (hQP : Q ≤ P) :
    G.pieceLogGain ρ B U Q ≤ G.gain ρ L U P B := by
  have hfilt : (B, Q) ∈ G.piecesIn L P B := Finset.mem_filter.mpr ⟨hmem, rfl, hQP⟩
  unfold gain
  have hne : (G.piecesIn L P B).Nonempty := ⟨(B, Q), hfilt⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun pq => G.pieceLogGain ρ B U pq.2) hfilt

theorem gain_mono_P (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U : ProdLattice K₂ V₂ K₃ V₃) {P₁ P₂ : ProdLattice K₂ V₂ K₃ V₃} (hP : P₁ ≤ P₂)
    (B : G.Line) : G.gain ρ L U P₁ B ≤ G.gain ρ L U P₂ B := by
  have hsub : G.piecesIn L P₁ B ⊆ G.piecesIn L P₂ B := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hmem, hB, hQ1⟩
    exact Finset.mem_filter.mpr ⟨hmem, hB, hQ1.trans hP⟩
  unfold gain
  by_cases h1 : (G.piecesIn L P₁ B).Nonempty
  · have h2 : (G.piecesIn L P₂ B).Nonempty := h1.mono hsub
    simp only [h1, h2, ↓reduceDIte]
    refine Finset.sup'_le h1 _ fun pq hpq => ?_
    exact Finset.le_sup' (fun pq => G.pieceLogGain ρ B U pq.2) (hsub hpq)
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (G.piecesIn L P₂ B).Nonempty
    · simp only [h2, ↓reduceDIte]
      rcases h2 with ⟨pq, hpq⟩
      exact (G.pieceLogGain_nonneg ρ B U pq.2).trans
        (Finset.le_sup' (fun pq => G.pieceLogGain ρ B U pq.2) hpq)
    · simp only [h2, ↓reduceDIte]
      exact le_rfl

theorem gain_le_two_relDim (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U P : ProdLattice K₂ V₂ K₃ V₃) (hPdom : P ≤ G.dom ρ) (B : G.Line) :
    G.gain ρ L U P B ≤ 2 * (relDim P U : ℝ) := by
  unfold gain
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun pq hpq => ?_
    rcases Finset.mem_filter.mp hpq with ⟨_, rfl, hQP⟩
    exact (G.pieceLogGain_le_two_relDim ρ pq.1 U pq.2 (hQP.trans hPdom)).trans
      (by exact_mod_cast Nat.mul_le_mul_left 2 (relDim_mono_left U hQP))
  · positivity

theorem exists_maximizing_piece (G : AlarmScoreGame K₂ V₂ K₃ V₃) (ρ : G.GoodAssgn)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (U P : ProdLattice K₂ V₂ K₃ V₃) (B : G.Line)
    (hpos : 0 < G.gain ρ L U P B) :
    ∃ Q, (B, Q) ∈ L ∧ Q ≤ P ∧ G.pieceLogGain ρ B U Q = G.gain ρ L U P B := by
  have hne : (G.piecesIn L P B).Nonempty := by
    by_contra hempty
    unfold gain at hpos
    simp only [hempty, ↓reduceDIte] at hpos
    linarith
  obtain ⟨⟨B', Q⟩, hpq, hmax⟩ :=
    Finset.exists_mem_eq_sup' hne (fun pq => G.pieceLogGain ρ B U pq.2)
  rcases Finset.mem_filter.mp hpq with ⟨hmem, rfl, hQP⟩
  refine ⟨Q, hmem, hQP, ?_⟩
  unfold gain
  simp only [hne, ↓reduceDIte]
  exact hmax.symm

/-- **Derived Batch Extension from Markov Extension (`93S` §4 line 70):**
Given `ρ` on `cl X`, `X ≤ Y`, and piece list `L` of size `≤ 2^{(h + 1) w}`, there exists a good
extension `ρ'` on `cl Y` preserving all scores/matches on `cl X` and keeping every piece score
growth from `Q ⊓ cl X` to `Q ⊓ cl Y` within factor `2^δ` (log-gain `≤ δ`). -/
theorem batch_extend (G : AlarmScoreGame K₂ V₂ K₃ V₃)
    (ρ : G.GoodAssgn) (X Y : ProdLattice K₂ V₂ K₃ V₃)
    (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃))
    (hX : jointDim X ≤ G.L_cap) (hY : jointDim Y ≤ G.L_cap) (hXY : X ≤ Y)
    (hdom : G.dom ρ = G.cl X)
    (hLvalid : ∀ pq ∈ L, G.isAlarm pq.1 ∧ pq.2 ≤ G.H pq.1)
    (hLcard : L.card ≤ 2 ^ ((G.h + 1) * G.w)) :
    ∃ ρ' : G.GoodAssgn,
      G.dom ρ' = G.cl Y ∧
      (∀ C, G.H C ≤ G.cl X → (G.matchesLine ρ' C ↔ G.matchesLine ρ C)) ∧
      (∀ B Q, Q ≤ G.cl X → G.score ρ' B Q = G.score ρ B Q) ∧
      (∀ pq ∈ L, G.pieceLogGain ρ' pq.1 (G.cl X) (pq.2 ⊓ G.cl Y) ≤ (G.δ : ℝ)) := by
  obtain ⟨Ω, hFin, prob, ext, hprob_nn, hprob_sum, hdomY, hmatchX, hscoreX, hmarkov⟩ :=
    G.markov_extend ρ X Y hX hY hXY hdom
  have hcard_lt : 4 * (L.card : ℝ) < (2 : ℝ) ^ G.δ := by
    have h1 : (L.card : ℝ) ≤ (2 : ℝ) ^ ((G.h + 1) * G.w) := by exact_mod_cast hLcard
    linarith [G.hδ_batch]
  obtain ⟨ω, _, hbound⟩ := markov_alarm_batching prob hprob_nn hprob_sum L hcard_lt
    (fun pq => G.score ρ pq.1 (pq.2 ⊓ G.cl X))
    (fun ω pq => G.score (ext ω) pq.1 (pq.2 ⊓ G.cl Y))
    (fun pq _ => G.score_nonneg ρ pq.1 _)
    (fun ω pq _ => G.score_nonneg (ext ω) pq.1 _)
    (fun pq hpq => hmarkov pq.1 pq.2 (hLvalid pq hpq).1 (hLvalid pq hpq).2)
  have hclXY : G.cl X ≤ G.cl Y :=
    G.cl_mono_of_le_cl X Y hX hY (hXY.trans (G.le_cl Y hY))
  refine ⟨ext ω, hdomY ω, hmatchX ω, hscoreX ω, fun pq hpq => ?_⟩
  have hle := hbound pq hpq
  have hinf : (pq.2 ⊓ G.cl Y) ⊓ G.cl X = pq.2 ⊓ G.cl X := by
    rw [inf_assoc, inf_eq_right.mpr hclXY]
  have hscore_eq : G.score (ext ω) pq.1 ((pq.2 ⊓ G.cl Y) ⊓ G.cl X) =
      G.score ρ pq.1 (pq.2 ⊓ G.cl X) := by
    rw [hinf]
    exact hscoreX ω pq.1 (pq.2 ⊓ G.cl X) inf_le_right
  rw [← hscore_eq] at hle
  exact G.pieceLogGain_le_of_score_le (ext ω) pq.1 (G.cl X) (pq.2 ⊓ G.cl Y) hle

/-- Weighted intersection potential `Φ(Y) = ∑_{B ∈ alarms} p_B * d(H_B ⊓ cl Y)` for Preparation. -/
private noncomputable def prepPotential (G : AlarmScoreGame K₂ V₂ K₃ V₃)
    (p : G.Line → ℝ) (Y : ProdLattice K₂ V₂ K₃ V₃) : ℝ :=
  ∑ B ∈ G.alarms, p B * (jointDim (G.H B ⊓ G.cl Y) : ℝ)

private lemma prepPotential_le (G : AlarmScoreGame K₂ V₂ K₃ V₃) (p : G.Line → ℝ)
    (hp : ∀ B ∈ G.alarms, 0 ≤ p B) (Y : ProdLattice K₂ V₂ K₃ V₃) :
    G.prepPotential p Y ≤ (G.m : ℝ) * (∑ B ∈ G.alarms, p B) := by
  unfold prepPotential
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B hB => ?_
  have hle : (jointDim (G.H B ⊓ G.cl Y) : ℝ) ≤ (G.m : ℝ) := by
    exact_mod_cast le_trans (jointDim_inf_le_left (G.H B) (G.cl Y)) (G.dim_H_le B)
  rw [mul_comm (G.m : ℝ)]
  exact mul_le_mul_of_nonneg_left hle (hp B hB)

/-- **Generalized Preparation Lemma (`93S` §4 lines 72–74):**
Given `X` with `c(X) ≤ (h - 1) * (K_real + 1)` and nonnegative alarm weights `p` of mass `M`, under
the room budget `2 m h (K_real + 1) + R + (b₀ + 1) m ≤ L_cap`, there exists `Y ≥ X` with
`jointDim Y ≤ L_cap` and `c(Y) ≤ c(X) + K_real` such that:
1. For every line `C`, `d(cl (Y ⊔ H C) | cl Y) ≤ R`, and
2. For EVERY subspace `V` of relative rank `D = d(V | cl Y) ≤ R`,
   `∑_{B ∈ alarms, d(H B ⊓ V | cl Y) > δ / 2} p B ≤ M * D / (6 h R)`. -/
theorem alarm_prepare (G : AlarmScoreGame K₂ V₂ K₃ V₃)
    (hRoom : 2 * (G.m : ℝ) * (G.h : ℝ) * (G.K_real + 1) + (G.R : ℝ) +
      ((G.b₀ + 1 : ℕ) : ℝ) * (G.m : ℝ) ≤ (G.L_cap : ℝ))
    {X : ProdLattice K₂ V₂ K₃ V₃} (hXdim : jointDim X ≤ G.L_cap)
    (hXcost : G.cost X ≤ ((G.h - 1 : ℕ) : ℝ) * (G.K_real + 1))
    (p : G.Line → ℝ) (hp : ∀ B ∈ G.alarms, 0 ≤ p B) :
    let M := ∑ B ∈ G.alarms, p B
    ∃ Y : ProdLattice K₂ V₂ K₃ V₃,
      X ≤ Y ∧
      jointDim Y ≤ G.L_cap ∧
      G.cost Y ≤ G.cost X + G.K_real ∧
      (∀ C : G.Line, jointDim (Y ⊔ G.H C) ≤ G.L_cap) ∧
      (∀ C : G.Line, relDim (G.cl (Y ⊔ G.H C)) (G.cl Y) ≤ G.R) ∧
      (∀ V : ProdLattice K₂ V₂ K₃ V₃, relDim V (G.cl Y) ≤ G.R →
        (∑ B ∈ G.alarms.filter (fun B => (G.δ : ℝ) / 2 < (relDim (G.H B ⊓ V) (G.cl Y) : ℝ)),
          p B) ≤ M * (relDim V (G.cl Y) : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) := by
  intro M
  have hMnn : 0 ≤ M := Finset.sum_nonneg hp
  have hhpos : (0 : ℝ) < (G.h : ℝ) := by exact_mod_cast (by have := G.hh; omega : 0 < G.h)
  have hmpos : (0 : ℝ) < (G.m : ℝ) := by exact_mod_cast G.m_pos
  have hRpos : (0 : ℝ) < (G.R : ℝ) := by exact_mod_cast G.R_pos
  have hδpos : (0 : ℝ) < (G.δ : ℝ) := by exact_mod_cast (by have := G.hδ; omega : 0 < G.δ)
  have hKpos : 0 < G.K_real := G.K_real_pos
  -- Strong induction on `rem = d(⊤) - d(cl Y)` tracking cumulative weight-step cost `Δc ≥ 0`.
  have hmain :
      ∀ (rem : ℕ) (Y : ProdLattice K₂ V₂ K₃ V₃) (Δc : ℝ),
        jointDim (⊤ : ProdLattice K₂ V₂ K₃ V₃) - jointDim (G.cl Y) ≤ rem →
        X ≤ Y →
        jointDim Y ≤ G.L_cap →
        G.cost Y ≤ G.cost X + Δc →
        0 ≤ Δc →
        Δc ≤ G.K_real →
        Δc * ((G.m : ℝ) * M / G.K_real) ≤ G.prepPotential p Y →
        (0 < Δc → Δc * ((G.m : ℝ) * M / G.K_real) < G.prepPotential p Y) →
        ∃ Y' : ProdLattice K₂ V₂ K₃ V₃,
          X ≤ Y' ∧
          jointDim Y' ≤ G.L_cap ∧
          G.cost Y' ≤ G.cost X + G.K_real ∧
          (∀ C : G.Line, jointDim (Y' ⊔ G.H C) ≤ G.L_cap) ∧
          (∀ C : G.Line, relDim (G.cl (Y' ⊔ G.H C)) (G.cl Y') ≤ G.R) ∧
          (∀ V : ProdLattice K₂ V₂ K₃ V₃, relDim V (G.cl Y') ≤ G.R →
            (∑ B ∈ G.alarms.filter (fun B => (G.δ : ℝ) / 2 < (relDim (G.H B ⊓ V) (G.cl Y') : ℝ)),
              p B) ≤ M * (relDim V (G.cl Y') : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) := by
    intro rem
    induction rem with
    | zero =>
      intro Y Δc hrem hXY hYdim hYcost _ hΔcK _ _
      have htop_eq : G.cl Y = ⊤ :=
        eq_of_le_of_jointDim_eq le_top (by
          have := jointDim_mono (le_top : G.cl Y ≤ ⊤)
          omega)
      have hY_cost_le : G.cost Y ≤ G.cost X + G.K_real := by linarith
      have hY_dim_cap : (jointDim Y : ℝ) ≤ 2 * (G.m : ℝ) * (G.h : ℝ) * (G.K_real + 1) := by
        have h1 := G.jointDim_le_two_m_mul_cost hYdim
        have hh1 : ((G.h - 1 : ℕ) : ℝ) + 1 = (G.h : ℝ) := by
          have := G.hh; rw [Nat.cast_sub (by omega : 1 ≤ G.h), Nat.cast_one]; ring
        have hcost_h : G.cost Y ≤ (G.h : ℝ) * (G.K_real + 1) := by nlinarith
        nlinarith
      have hYC_dim : ∀ C : G.Line, jointDim (Y ⊔ G.H C) ≤ G.L_cap := by
        intro C
        have hsup : (jointDim (Y ⊔ G.H C) : ℝ) ≤ (jointDim Y : ℝ) + (G.m : ℝ) := by
          exact_mod_cast le_trans (jointDim_sup_le Y (G.H C)) (Nat.add_le_add_left (G.dim_H_le C) _)
        have hb0 : (1 : ℝ) ≤ ((G.b₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ G.b₀ + 1)
        have hcap : (jointDim (Y ⊔ G.H C) : ℝ) ≤ (G.L_cap : ℝ) := by nlinarith
        exact_mod_cast hcap
      refine ⟨Y, hXY, hYdim, hY_cost_le, hYC_dim, ?_, ?_⟩
      · intro C; rw [htop_eq, relDim_eq_sup_sub, sup_top_eq, Nat.sub_self]; exact Nat.zero_le _
      · intro V _
        have hfilt :
            G.alarms.filter (fun B => (G.δ : ℝ) / 2 < (relDim (G.H B ⊓ V) (G.cl Y) : ℝ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro B _
          rw [htop_eq, relDim_eq_sup_sub, sup_top_eq, Nat.sub_self, Nat.cast_zero]
          linarith
        rw [hfilt, Finset.sum_empty]
        positivity
    | succ rem ih =>
      intro Y Δc hrem hXY hYdim hYcost hΔc0 hΔcK hpot_le hpot_lt
      have hY_cost_le : G.cost Y ≤ G.cost X + G.K_real := by linarith
      have hY_dim_cap : (jointDim Y : ℝ) ≤ 2 * (G.m : ℝ) * (G.h : ℝ) * (G.K_real + 1) := by
        have h1 := G.jointDim_le_two_m_mul_cost hYdim
        have hh1 : ((G.h - 1 : ℕ) : ℝ) + 1 = (G.h : ℝ) := by
          have := G.hh; rw [Nat.cast_sub (by omega : 1 ≤ G.h), Nat.cast_one]; ring
        have hcost_h : G.cost Y ≤ (G.h : ℝ) * (G.K_real + 1) := by nlinarith
        nlinarith
      have hYC_dim : ∀ C : G.Line, jointDim (Y ⊔ G.H C) ≤ G.L_cap := by
        intro C
        have hsup : (jointDim (Y ⊔ G.H C) : ℝ) ≤ (jointDim Y : ℝ) + (G.m : ℝ) := by
          exact_mod_cast le_trans (jointDim_sup_le Y (G.H C)) (Nat.add_le_add_left (G.dim_H_le C) _)
        have hb0 : (1 : ℝ) ≤ ((G.b₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ G.b₀ + 1)
        have hcap : (jointDim (Y ⊔ G.H C) : ℝ) ≤ (G.L_cap : ℝ) := by nlinarith
        exact_mod_cast hcap
      -- Case 1: Size violation `∃ C, R < d(cl (Y ⊔ H C) | cl Y)`.
      by_cases hsize : ∃ C : G.Line, G.R < relDim (G.cl (Y ⊔ G.H C)) (G.cl Y)
      · rcases hsize with ⟨C, hCsize⟩
        let Y' := Y ⊔ G.H C
        have hY'dim : jointDim Y' ≤ G.L_cap := hYC_dim C
        have hcl_le : G.cl Y ≤ G.cl Y' :=
          G.cl_mono_of_le_cl Y Y' hYdim hY'dim (le_sup_left.trans (G.le_cl Y' hY'dim))
        have hcl_lt : jointDim (G.cl Y) < jointDim (G.cl Y') := by
          have hrel := relDim_of_le hcl_le
          have := G.R_pos
          change G.R < relDim (G.cl Y') (G.cl Y) at hCsize
          omega
        have hrem' : jointDim (⊤ : ProdLattice K₂ V₂ K₃ V₃) - jointDim (G.cl Y') ≤ rem := by
          have := jointDim_mono (le_top : G.cl Y' ≤ ⊤)
          omega
        have hcost' : G.cost Y' ≤ G.cost X + Δc := by
          have hstep := G.cost_sup_H_le C hYdim hY'dim
          have hgt1 : (1 : ℝ) < (relDim (G.cl Y') (G.cl Y) : ℝ) / (G.R : ℝ) := by
            rw [lt_div_iff₀ hRpos, one_mul]; exact_mod_cast hCsize
          linarith
        have hpot_mono : G.prepPotential p Y ≤ G.prepPotential p Y' := by
          unfold prepPotential
          refine Finset.sum_le_sum fun B hB =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast jointDim_mono (inf_le_inf_left (G.H B) hcl_le))
              (hp B hB)
        exact ih Y' Δc hrem' (hXY.trans le_sup_left) hY'dim hcost' hΔc0 hΔcK
          (hpot_le.trans hpot_mono) (fun h => lt_of_lt_of_le (hpot_lt h) hpot_mono)
      · push Not at hsize
        -- Case 2: Weight violation for some `V` of relative rank `D = d(V | cl Y) ≤ R`.
        by_cases hwt : ∃ V : ProdLattice K₂ V₂ K₃ V₃, relDim V (G.cl Y) ≤ G.R ∧
            M * (relDim V (G.cl Y) : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ)) <
              ∑ B ∈ G.alarms.filter (fun B => (G.δ : ℝ) / 2 < (relDim (G.H B ⊓ V) (G.cl Y) : ℝ)), p B
        · rcases hwt with ⟨V, hVD_le, hVwt⟩
          let D := relDim V (G.cl Y)
          obtain ⟨Z, hZV, _, hWZ, hZdim⟩ := exists_rel_complement V (G.cl Y)
          let Y' := Y ⊔ Z
          have hY'dim : jointDim Y' ≤ G.L_cap := by
            have hsup : (jointDim Y' : ℝ) ≤ (jointDim Y : ℝ) + (G.R : ℝ) := by
              have h1 := jointDim_sup_le Y Z
              have h2 : jointDim Z ≤ G.R := hZdim ▸ hVD_le
              exact_mod_cast le_trans h1 (Nat.add_le_add_left h2 _)
            have hcap : (jointDim Y' : ℝ) ≤ (G.L_cap : ℝ) := by
              have : (0 : ℝ) ≤ ((G.b₀ + 1 : ℕ) : ℝ) * (G.m : ℝ) := by positivity
              linarith
            exact_mod_cast hcap
          have hcl_le : G.cl Y ≤ G.cl Y' :=
            G.cl_mono_of_le_cl Y Y' hYdim hY'dim (le_sup_left.trans (G.le_cl Y' hY'dim))
          have hV_clY' : V ≤ G.cl Y' := by
            have hle1 : G.cl Y ⊔ Z ≤ G.cl Y' := sup_le hcl_le (le_sup_right.trans (G.le_cl Y' hY'dim))
            rw [hWZ] at hle1
            exact le_sup_right.trans hle1
          let S := G.alarms.filter (fun B => (G.δ : ℝ) / 2 < (relDim (G.H B ⊓ V) (G.cl Y) : ℝ))
          have hSne : S.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have h0 : (∑ B ∈ S, p B) = 0 := by rw [hempty, Finset.sum_empty]
            have hnn : 0 ≤ M * (D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ)) := by positivity
            linarith
          have hcl_lt : jointDim (G.cl Y) < jointDim (G.cl Y') := by
            rcases hSne with ⟨B₀, hB₀⟩
            have hgt : (G.δ : ℝ) / 2 < (relDim (G.H B₀ ⊓ V) (G.cl Y) : ℝ) := (Finset.mem_filter.mp hB₀).2
            have hpos_rel : 0 < relDim (G.H B₀ ⊓ V) (G.cl Y) := by
              by_contra h0; have : relDim (G.H B₀ ⊓ V) (G.cl Y) = 0 := by omega
              rw [this, Nat.cast_zero] at hgt; linarith
            have hle_rel : relDim (G.H B₀ ⊓ V) (G.cl Y) ≤ relDim (G.cl Y') (G.cl Y) :=
              relDim_mono_left (G.cl Y) (inf_le_right.trans hV_clY')
            have hrel_eq := relDim_of_le hcl_le
            omega
          have hDpos : 0 < D := by
            rcases hSne with ⟨B₀, hB₀⟩
            have hgt : (G.δ : ℝ) / 2 < (relDim (G.H B₀ ⊓ V) (G.cl Y) : ℝ) := (Finset.mem_filter.mp hB₀).2
            have hle_D : relDim (G.H B₀ ⊓ V) (G.cl Y) ≤ D := relDim_mono_left (G.cl Y) inf_le_right
            by_contra h0; have : D = 0 := by omega
            have : relDim (G.H B₀ ⊓ V) (G.cl Y) = 0 := by omega
            rw [this, Nat.cast_zero] at hgt; linarith
          have hrem' : jointDim (⊤ : ProdLattice K₂ V₂ K₃ V₃) - jointDim (G.cl Y') ≤ rem := by
            have := jointDim_mono (le_top : G.cl Y' ≤ ⊤); omega
          let Δc' : ℝ := Δc + (D : ℝ) / (G.m : ℝ)
          have hΔc'_pos : 0 < Δc' := by
            have : (0 : ℝ) < (D : ℝ) / (G.m : ℝ) := div_pos (by exact_mod_cast hDpos) hmpos
            linarith
          have hcost' : G.cost Y' ≤ G.cost X + Δc' := by
            have hstep := G.cost_sup_le hYdim hY'dim
            rw [hZdim] at hstep
            have hnn : 0 ≤ (relDim (G.cl Y') (G.cl Y) : ℝ) / (G.R : ℝ) := by positivity
            dsimp [Δc']; linarith
          have hpot_inc :
              G.prepPotential p Y + ((D : ℝ) / (G.m : ℝ)) * ((G.m : ℝ) * M / G.K_real) <
                G.prepPotential p Y' := by
            have hdiff :
                G.prepPotential p Y' - G.prepPotential p Y =
                  ∑ B ∈ G.alarms, p B * (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) := by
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
              rw [hsub]; ring
            have hgeS :
                ((G.δ : ℝ) / 2) * (∑ B ∈ S, p B) ≤
                  ∑ B ∈ G.alarms, p B * (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) := by
              calc
                ((G.δ : ℝ) / 2) * (∑ B ∈ S, p B)
                  = ∑ B ∈ S, p B * ((G.δ : ℝ) / 2) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
                _ ≤ ∑ B ∈ S, p B * (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) := by
                      refine Finset.sum_le_sum fun B hB => ?_
                      rcases Finset.mem_filter.mp hB with ⟨hBa, hBgt⟩
                      have hmono : (relDim (G.H B ⊓ V) (G.cl Y) : ℝ) ≤
                          (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) := by
                        exact_mod_cast relDim_mono_left (G.cl Y) (inf_le_inf_left (G.H B) hV_clY')
                      exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hBgt hmono)) (hp B hBa)
                _ ≤ ∑ B ∈ G.alarms, p B * (relDim (G.H B ⊓ G.cl Y') (G.cl Y) : ℝ) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                        (fun B hB _ => mul_nonneg (hp B hB) (by positivity))
            have hident :
                ((D : ℝ) / (G.m : ℝ)) * ((G.m : ℝ) * M / G.K_real) =
                  ((G.δ : ℝ) / 2) * (M * (D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) := by
              unfold K_real
              have hne1 : (G.m : ℝ) ≠ 0 := ne_of_gt hmpos
              have hne2 : (G.h : ℝ) ≠ 0 := ne_of_gt hhpos
              have hne3 : (G.R : ℝ) ≠ 0 := ne_of_gt hRpos
              have hne4 : (G.δ : ℝ) ≠ 0 := ne_of_gt hδpos
              field_simp; ring
            have hstrict : ((G.δ : ℝ) / 2) * (M * (D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) <
                ((G.δ : ℝ) / 2) * (∑ B ∈ S, p B) :=
              mul_lt_mul_of_pos_left hVwt (by positivity)
            linarith
          have hpot_lt' : Δc' * ((G.m : ℝ) * M / G.K_real) < G.prepPotential p Y' := by
            have : Δc' * ((G.m : ℝ) * M / G.K_real) =
                Δc * ((G.m : ℝ) * M / G.K_real) + ((D : ℝ) / (G.m : ℝ)) * ((G.m : ℝ) * M / G.K_real) := by
              dsimp [Δc']; ring
            linarith
          have hΔc'_le : Δc' ≤ G.K_real := by
            have hupper := G.prepPotential_le p hp Y'
            have hMpos : 0 < M := by
              by_contra hle0
              have hM0 : M = 0 := le_antisymm (not_lt.mp hle0) hMnn
              have hSle : ∑ B ∈ S, p B ≤ M :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun B hB _ => hp B hB)
              rw [hM0, zero_mul, zero_div] at hVwt
              linarith
            have hfac_pos : 0 < (G.m : ℝ) * M / G.K_real := by positivity
            have hKeq : G.K_real * ((G.m : ℝ) * M / G.K_real) = (G.m : ℝ) * M := by
              have hKne : G.K_real ≠ 0 := ne_of_gt hKpos
              field_simp
            have hlt : Δc' * ((G.m : ℝ) * M / G.K_real) < G.K_real * ((G.m : ℝ) * M / G.K_real) := by
              linarith
            exact le_of_lt (lt_of_mul_lt_mul_right hlt (le_of_lt hfac_pos))
          exact ih Y' Δc' hrem' (hXY.trans le_sup_left) hY'dim hcost' (le_of_lt hΔc'_pos) hΔc'_le
            (le_of_lt hpot_lt') (fun _ => hpot_lt')
        · push Not at hwt
          exact ⟨Y, hXY, hYdim, hY_cost_le, hYC_dim, hsize, hwt⟩
  refine hmain (jointDim (⊤ : ProdLattice K₂ V₂ K₃ V₃) - jointDim (G.cl X)) X 0
    le_rfl le_rfl hXdim (by simp) le_rfl (le_of_lt hKpos) ?_ (by intro h; linarith)
  rw [zero_mul]
  exact Finset.sum_nonneg fun B hB => mul_nonneg (hp B hB) (by positivity)

/-- **Full Generalized Score Walk Induction Theorem (`93S` §4 lines 76–82):**
Reusing `Seam92S`'s `walkU`, `walkLam`, `walkPhi`, `walkEta`, `walkU_five_sub_sq_le`,
`walk_weight_inflation_bound`, `walk_pointwise_split`, and `walkEta_recurrence`, proves the `2^j`-step
backward walk with simultaneous potential bound `∑ p_B φ(g_B(P | cl X)) ≤ η_j M d(P | cl X)` over
every intermediate `cl X ≤ P ≤ cl (X ⊔ H C)`. -/
theorem alarm_walk_induction (G : AlarmScoreGame K₂ V₂ K₃ V₃)
    (hRoom : 2 * (G.m : ℝ) * (G.h : ℝ) * (G.K_real + 1) + (G.R : ℝ) +
      ((G.b₀ + 1 : ℕ) : ℝ) * (G.m : ℝ) ≤ (G.L_cap : ℝ)) :
    ∀ (j : ℕ), j ≤ G.h →
      ∀ (X : ProdLattice K₂ V₂ K₃ V₃) (A : G.Line) (ρ : G.GoodAssgn)
        (L : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃)) (p : G.Line → ℝ),
        jointDim X ≤ G.L_cap →
        G.cost X ≤ ((G.h - j : ℕ) : ℝ) * (G.K_real + 1) →
        G.dom ρ = G.cl X →
        G.H A ≤ G.cl X →
        G.matchesLine ρ A →
        (∀ pq ∈ L, G.isAlarm pq.1 ∧ pq.2 ≤ G.H pq.1) →
        L.card ≤ 2 ^ ((G.h - j + 1) * G.w) →
        (∀ B ∈ G.alarms, 0 ≤ p B) →
        ∃ (C : G.Line) (ρ' : G.GoodAssgn),
          jointDim (X ⊔ G.H C) ≤ G.L_cap ∧
          G.dom ρ' = G.cl (X ⊔ G.H C) ∧
          G.matchesLine ρ' C ∧
          (∀ B Q, Q ≤ G.cl X → G.score ρ' B Q = G.score ρ B Q) ∧
          (G.isAlarm A → C = A) ∧
          (¬ G.isAlarm C → G.dagDepth A + 2 ^ j ≤ G.dagDepth C) ∧
          (∀ P : ProdLattice K₂ V₂ K₃ V₃,
            G.cl X ≤ P → P ≤ G.cl (X ⊔ G.H C) →
              (∑ B ∈ G.alarms, p B * walkPhi G.h G.δ (G.gain ρ' L (G.cl X) P B)) ≤
                walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (relDim P (G.cl X) : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro _ X A ρ L p hXdim hXcost hdom hHA hmatchA hLvalid hLcard hp
    have hX_bound : jointDim X + G.b₀ * G.m ≤ G.L_cap := by
      have h1 := G.jointDim_le_two_m_mul_cost hXdim
      simp only [Nat.sub_zero] at hXcost
      have hm0 : (0 : ℝ) ≤ (G.m : ℝ) := by positivity
      have hXle : (jointDim X : ℝ) ≤ 2 * (G.m : ℝ) * (G.h : ℝ) * (G.K_real + 1) := by nlinarith
      have hcap : (jointDim X : ℝ) + (G.b₀ : ℝ) * (G.m : ℝ) ≤ (G.L_cap : ℝ) := by
        have hRnn : (0 : ℝ) ≤ (G.R : ℝ) := by positivity
        have h1m : (G.b₀ : ℝ) * (G.m : ℝ) ≤ ((G.b₀ + 1 : ℕ) : ℝ) * (G.m : ℝ) := by
          push_cast; nlinarith
        linarith
      exact_mod_cast hcap
    have hLcard' : L.card ≤ 2 ^ ((G.h + 1) * G.w) := by simpa [Nat.sub_zero] using hLcard
    by_cases hAalarm : G.isAlarm A
    · have hXA_dim : jointDim (X ⊔ G.H A) ≤ G.L_cap := by
        have hsup := jointDim_sup_le X (G.H A)
        have hH := G.dim_H_le A
        have hb1 := G.hb₀
        have : G.m ≤ G.b₀ * G.m := Nat.le_mul_of_pos_left G.m (by omega)
        omega
      have hcl_eq : G.cl (X ⊔ G.H A) = G.cl X :=
        le_antisymm
          (G.cl_mono_of_le_cl (X ⊔ G.H A) X hXA_dim hXdim (sup_le (G.le_cl X hXdim) hHA))
          (G.cl_mono_of_le_cl X (X ⊔ G.H A) hXdim hXA_dim (le_sup_left.trans (G.le_cl _ hXA_dim)))
      refine ⟨A, ρ, hXA_dim, by rw [hcl_eq, hdom], hmatchA, fun _ _ _ => rfl,
        fun _ => rfl, fun hnot => absurd hAalarm hnot, ?_⟩
      intro P hXP hPX
      rw [hcl_eq] at hPX
      have hPeq : P = G.cl X := le_antisymm hPX hXP
      subst hPeq
      rw [walkEta_zero, zero_mul, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun B _ => ?_)
      have hg0 : G.gain ρ L (G.cl X) (G.cl X) B ≤ 0 := by
        have := G.gain_le_two_relDim ρ L (G.cl X) (G.cl X) (by rw [hdom]) B
        rw [relDim_self, Nat.cast_zero, mul_zero] at this
        exact this
      have h2δ : G.gain ρ L (G.cl X) (G.cl X) B ≤ 2 * (G.δ : ℝ) := by
        have : (0 : ℝ) ≤ 2 * (G.δ : ℝ) := by positivity
        linarith
      rw [walkPhi_eq_zero_of_le_two_delta G.hδ h2δ, mul_zero]
    · have hnotBase : ¬ G.isBaseLine A := G.baseLine_consistent ρ A hmatchA
      obtain ⟨C, ρ', hdepth, hdom', hmatchC, hscoreX, hbatch⟩ :=
        G.base_step_batch ρ X A L hX_bound hdom hAalarm hnotBase hmatchA hLvalid hLcard'
      have hXC_dim : jointDim (X ⊔ G.H C) ≤ G.L_cap := by
        have hsup := jointDim_sup_le X (G.H C)
        have hH := G.dim_H_le C
        have hb1 := G.hb₀
        have : G.m ≤ G.b₀ * G.m := Nat.le_mul_of_pos_left G.m (by omega)
        omega
      refine ⟨C, ρ', hXC_dim, hdom', hmatchC, hscoreX, fun h => absurd h hAalarm,
        fun _ => by simpa using hdepth, ?_⟩
      intro P _ hPX
      rw [walkEta_zero, zero_mul, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun B _ => ?_)
      have hg_le : G.gain ρ' L (G.cl X) P B ≤ (G.δ : ℝ) := by
        by_cases h0 : G.gain ρ' L (G.cl X) P B ≤ 0
        · have : (0 : ℝ) ≤ (G.δ : ℝ) := by positivity
          linarith
        · obtain ⟨Q, hQmem, hQP, hQeq⟩ :=
            G.exists_maximizing_piece ρ' L (G.cl X) P B (not_le.mp h0)
          rw [← hQeq]
          exact G.pieceLogGain_le_of_score_le ρ' B (G.cl X) Q (hbatch (B, Q) hQmem (hQP.trans hPX))
      have hg_two : G.gain ρ' L (G.cl X) P B ≤ 2 * (G.δ : ℝ) := by
        have : (0 : ℝ) ≤ (G.δ : ℝ) := by positivity
        linarith
      rw [walkPhi_eq_zero_of_le_two_delta G.hδ hg_two, mul_zero]
  | succ j ih =>
    intro hj1 X A ρ L p hXdim hXcost hdom hHA hmatchA hLvalid hLcard hp
    -- Step 1: Prepare `Y ≥ X` with cost increase `≤ K_real`.
    have hXcost_prep : G.cost X ≤ ((G.h - 1 : ℕ) : ℝ) * (G.K_real + 1) := by
      have hle_sub : ((G.h - (j + 1) : ℕ) : ℝ) ≤ ((G.h - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : G.h - (j + 1) ≤ G.h - 1)
      have hK1 : 0 ≤ G.K_real + 1 := by linarith [G.K_real_pos]
      exact hXcost.trans (mul_le_mul_of_nonneg_right hle_sub hK1)
    obtain ⟨Y, hXY, hYdim, hYcost_add, hYC_dim, hSizeBound, hWtBound⟩ :=
      G.alarm_prepare hRoom hXdim hXcost_prep p hp
    let U := G.cl X
    let W := G.cl Y
    have hUW : U ≤ W := G.cl_mono_of_le_cl X Y hXdim hYdim (hXY.trans (G.le_cl Y hYdim))
    -- Step 2: Batch `L` from `U` to `W` via `batch_extend` (derived from Markov!).
    have hLcard_batch : L.card ≤ 2 ^ ((G.h + 1) * G.w) := by
      refine hLcard.trans (Nat.pow_le_pow_right (by norm_num) ?_)
      exact Nat.mul_le_mul_right G.w (by omega)
    obtain ⟨ρW, hdomW, hlineW, hscoreW, hbatchW⟩ :=
      G.batch_extend ρ X Y L hXdim hYdim hXY hdom hLvalid hLcard_batch
    have hmatchA_W : G.matchesLine ρW A := (hlineW A hHA).mpr hmatchA
    -- Step 3: Build first-half piece list `L₁ = {(B, Q ⊓ W_D) | (B, Q) ∈ L, D : Line}`.
    let _ : Fintype G.Line := G.lineFintype
    let _ : DecidableEq G.Line := G.lineDecEq
    let L₁ : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃) :=
      (L ×ˢ Finset.univ).image (fun pD => (pD.1.1, pD.1.2 ⊓ G.cl (Y ⊔ G.H pD.2)))
    have hL₁_valid : ∀ pq ∈ L₁, G.isAlarm pq.1 ∧ pq.2 ≤ G.H pq.1 := by
      intro pq hpq
      rcases Finset.mem_image.mp hpq with ⟨⟨⟨B, Q⟩, D⟩, hmem, rfl⟩
      have hBQ := hLvalid (B, Q) (Finset.mem_product.mp hmem).1
      exact ⟨hBQ.1, inf_le_left.trans hBQ.2⟩
    have hL₁_card : L₁.card ≤ 2 ^ ((G.h - j + 1) * G.w) := by
      calc
        L₁.card ≤ (L ×ˢ (Finset.univ : Finset G.Line)).card := Finset.card_image_le
        _ = L.card * Fintype.card G.Line := by rw [Finset.card_product, Finset.card_univ]
        _ ≤ 2 ^ ((G.h - (j + 1) + 1) * G.w) * 2 ^ G.w := Nat.mul_le_mul hLcard G.card_line_le
        _ = 2 ^ ((G.h - (j + 1) + 1) * G.w + G.w) := (pow_add 2 _ _).symm
        _ = 2 ^ ((G.h - j + 1) * G.w) := by
            congr 1
            have : G.h - (j + 1) + 1 + 1 = G.h - j + 1 := by omega
            calc
              (G.h - (j + 1) + 1) * G.w + G.w = (G.h - (j + 1) + 1 + 1) * G.w := by ring
              _ = (G.h - j + 1) * G.w := by rw [this]
    -- Step 4: First half (`j` steps) from `Y` with `(L₁, p)`.
    have hYcost_j : G.cost Y ≤ ((G.h - j : ℕ) : ℝ) * (G.K_real + 1) - 1 := by
      have hsub : ((G.h - j : ℕ) : ℝ) = ((G.h - (j + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : G.h - j = G.h - (j + 1) + 1)
      rw [hsub]; linarith
    obtain ⟨E, ρ₁, hYE_dim, hdom₁, hmatchE, hscore₁, hEalarm, hEdepth, hPhi₁⟩ :=
      ih (by omega) Y A ρW L₁ p hYdim (by linarith) hdomW (hHA.trans hUW) hmatchA_W
        hL₁_valid hL₁_card hp
    let W₁ := G.cl (Y ⊔ G.H E)
    have hWW₁ : W ≤ W₁ :=
      G.cl_mono_of_le_cl Y (Y ⊔ G.H E) hYdim hYE_dim (le_sup_left.trans (G.le_cl _ hYE_dim))
    -- Step 5: Reweight `p'_B = p_B * λ^{a_B}` and apply `Seam92S.walk_weight_inflation_bound`.
    let a : G.Line → ℝ := fun B => G.gain ρ₁ L₁ W W₁ B
    let p' : G.Line → ℝ := fun B => p B * (walkLam G.h G.δ) ^ (a B)
    have hp' : ∀ B ∈ G.alarms, 0 ≤ p' B := fun B hB =>
      mul_nonneg (hp B hB) (le_of_lt (Real.rpow_pos_of_pos (walkLam_pos G.h G.δ) _))
    have hPhi₁_W₁ :
        (∑ B ∈ G.alarms, p B * walkPhi G.h G.δ (a B)) ≤
          walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (G.R : ℝ) := by
      have hW₁_bound := hPhi₁ W₁ hWW₁ le_rfl
      have hrelR : (relDim W₁ W : ℝ) ≤ (G.R : ℝ) := by exact_mod_cast hSizeBound E
      have hpref : 0 ≤ walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) :=
        mul_nonneg (walkEta_nonneg (by positivity) j) (Finset.sum_nonneg hp)
      exact hW₁_bound.trans (mul_le_mul_of_nonneg_left hrelR hpref)
    have hp'_sum_le :
        (∑ B ∈ G.alarms, p' B) ≤ (walkU G.h) ^ 3 * (∑ B ∈ G.alarms, p B) := by
      have hinf := walk_weight_inflation_bound G.alarms (by have := G.hh; omega : 1 ≤ G.h)
        (by omega : j ≤ G.h) (by exact_mod_cast G.R_pos) p a hp hPhi₁_W₁
      exact hinf.1.trans hinf.2
    -- Step 6: Second half (`j` steps) from `Y ⊔ H E` with `(L, p')`.
    have hYE_cost : G.cost (Y ⊔ G.H E) ≤ ((G.h - j : ℕ) : ℝ) * (G.K_real + 1) := by
      have hstep := G.cost_sup_H_le E hYdim hYE_dim
      have hnn : 0 ≤ (relDim W₁ W : ℝ) / (G.R : ℝ) := by positivity
      linarith
    have hLcard_j : L.card ≤ 2 ^ ((G.h - j + 1) * G.w) := by
      refine hLcard.trans (Nat.pow_le_pow_right (by norm_num) ?_)
      exact Nat.mul_le_mul_right G.w (by omega)
    have hHE_W₁ : G.H E ≤ W₁ := le_sup_right.trans (G.le_cl (Y ⊔ G.H E) hYE_dim)
    obtain ⟨C, ρ₂, hYEC_dim, hdom₂, hmatchC₂, hscore₂, hCalarm, hCdepth, hPhi₂⟩ :=
      ih (by omega) (Y ⊔ G.H E) E ρ₁ L p' hYE_dim hYE_cost hdom₁ hHE_W₁ hmatchE
        hLvalid hLcard_j hp'
    -- Step 7: Restrict `ρ₂` from `cl (Y ⊔ H E ⊔ H C)` to `cl (X ⊔ H C)`.
    have hXC_le_YEC : X ⊔ G.H C ≤ Y ⊔ G.H E ⊔ G.H C :=
      sup_le_sup_right (hXY.trans le_sup_left) (G.H C)
    have hXC_dim : jointDim (X ⊔ G.H C) ≤ G.L_cap := (jointDim_mono hXC_le_YEC).trans hYEC_dim
    have hclXC_le : G.cl (X ⊔ G.H C) ≤ G.cl (Y ⊔ G.H E ⊔ G.H C) :=
      G.cl_mono_of_le_cl (X ⊔ G.H C) (Y ⊔ G.H E ⊔ G.H C) hXC_dim hYEC_dim
        (hXC_le_YEC.trans (G.le_cl _ hYEC_dim))
    obtain ⟨ρC, hdomC, hlineC, hscoreC⟩ :=
      G.exists_restrict ρ₂ (X ⊔ G.H C) hXC_dim (hclXC_le.trans_eq hdom₂.symm)
    have hHC_clXC : G.H C ≤ G.cl (X ⊔ G.H C) := le_sup_right.trans (G.le_cl _ hXC_dim)
    have hmatchC : G.matchesLine ρC C := (hlineC C hHC_clXC).mpr hmatchC₂
    have hU_clXC : U ≤ G.cl (X ⊔ G.H C) :=
      G.cl_mono_of_le_cl X (X ⊔ G.H C) hXdim hXC_dim (le_sup_left.trans (G.le_cl _ hXC_dim))
    have hscore_U : ∀ B Q, Q ≤ U → G.score ρC B Q = G.score ρ B Q := by
      intro B Q hQU
      rw [hscoreC B Q (hQU.trans hU_clXC), hscore₂ B Q (hQU.trans (hUW.trans hWW₁)),
        hscore₁ B Q (hQU.trans hUW), hscoreW B Q hQU]
    have hAbsorb : G.isAlarm A → C = A := fun hAt => by
      have hEA := hEalarm hAt; rw [hEA] at hCalarm; exact hCalarm hAt
    have hDepthProg : ¬ G.isAlarm C → G.dagDepth A + 2 ^ (j + 1) ≤ G.dagDepth C := by
      intro hCnot
      have hEnot : ¬ G.isAlarm E := fun hEt => hCnot (by rw [hCalarm hEt]; exact hEt)
      have h1 := hEdepth hEnot; have h2 := hCdepth hCnot; rw [pow_succ']; omega
    -- Step 8: Potential bound for every `U ≤ P ≤ cl (X ⊔ H C)`.
    refine ⟨C, ρC, hXC_dim, hdomC, hmatchC, hscore_U, hAbsorb, hDepthProg, ?_⟩
    intro P hUP hP_clXC
    let D := relDim P U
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
    let g : G.Line → ℝ := fun B => G.gain ρC L U P B
    let g₁ : G.Line → ℝ := fun B => G.gain ρ₁ L₁ W P₁ B
    let g₂ : G.Line → ℝ := fun B => G.gain ρ₂ L W₁ P₂ B
    -- Active alarms `B` where `2 * δ < g B` (non-active alarms contribute `0` to `φ(g B)`).
    let S_act := G.alarms.filter (fun B => 2 * (G.δ : ℝ) < g B)
    have hP_relW_le_R : relDim P W ≤ G.R := by
      have hclXC_WC : G.cl (X ⊔ G.H C) ≤ G.cl (Y ⊔ G.H C) :=
        G.cl_mono_of_le_cl (X ⊔ G.H C) (Y ⊔ G.H C) hXC_dim (hYC_dim C)
          ((sup_le_sup_right hXY (G.H C)).trans (G.le_cl _ (hYC_dim C)))
      exact (relDim_mono_left W (hP_clXC.trans hclXC_WC)).trans (hSizeBound C)
    -- Every active alarm `B ∈ S_act` obeys `δ / 2 < d(H B ⊓ P | W)`!
    have hSact_sub :
        S_act ⊆ G.alarms.filter (fun B => (G.δ : ℝ) / 2 < (relDim (G.H B ⊓ P) W : ℝ)) := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBalarm, hg_big⟩
      refine Finset.mem_filter.mpr ⟨hBalarm, ?_⟩
      have hδpos : (0 : ℝ) < (G.δ : ℝ) := by exact_mod_cast (by have := G.hδ; omega : 0 < G.δ)
      obtain ⟨Q, hQmem, hQP, hQeq⟩ := G.exists_maximizing_piece ρC L U P B (by linarith)
      have hQ_HB : Q ≤ G.H B := (hLvalid (B, Q) hQmem).2
      have hQ_dom2 : Q ≤ G.dom ρ₂ := hQP.trans (hP_clXC.trans (hclXC_le.trans_eq hdom₂.symm))
      have hQ_eq2 : G.pieceLogGain ρC B U Q = G.pieceLogGain ρ₂ B U Q := by
        unfold pieceLogGain
        rw [hscoreC B Q (hQP.trans hP_clXC), hscoreC B (Q ⊓ U) (inf_le_left.trans (hQP.trans hP_clXC))]
      have h2step := G.pieceLogGain_two_step ρ₂ B hUW hQ_dom2
      have hQW_eq : G.pieceLogGain ρ₂ B U (Q ⊓ W) = G.pieceLogGain ρW B U (Q ⊓ W) := by
        unfold pieceLogGain
        rw [hscore₂ B (Q ⊓ W) (inf_le_right.trans hWW₁), hscore₁ B (Q ⊓ W) inf_le_right,
          hscore₂ B ((Q ⊓ W) ⊓ U) (inf_le_right.trans (hUW.trans hWW₁)),
          hscore₁ B ((Q ⊓ W) ⊓ U) (inf_le_right.trans hUW)]
      have hbatch_Q : G.pieceLogGain ρ₂ B U (Q ⊓ W) ≤ (G.δ : ℝ) := by
        rw [hQW_eq]; exact hbatchW (B, Q) hQmem
      have hgrow_Q : G.pieceLogGain ρ₂ B W Q ≤ 2 * (relDim Q W : ℝ) :=
        G.pieceLogGain_le_two_relDim ρ₂ B W Q hQ_dom2
      have hQW_gt : (G.δ : ℝ) / 2 < (relDim Q W : ℝ) := by linarith
      have hmono : (relDim Q W : ℝ) ≤ (relDim (G.H B ⊓ P) W : ℝ) := by
        exact_mod_cast relDim_mono_left W (le_inf hQ_HB hQP)
      exact lt_of_lt_of_le hQW_gt hmono
    -- Pointwise gain splitting on `S_act`: `g B ≤ δ + g₁ B + g₂ B` and `g₁ B ≤ a B`.
    have hSplitActive : ∀ B ∈ S_act, g B ≤ (G.δ : ℝ) + g₁ B + g₂ B := by
      intro B hB
      have hg_big : 2 * (G.δ : ℝ) < g B := (Finset.mem_filter.mp hB).2
      have hδpos : (0 : ℝ) < (G.δ : ℝ) := by exact_mod_cast (by have := G.hδ; omega : 0 < G.δ)
      obtain ⟨Q, hQmem, hQP, hQeq⟩ := G.exists_maximizing_piece ρC L U P B (by linarith)
      have hQ_dom2 : Q ≤ G.dom ρ₂ := hQP.trans (hP_clXC.trans (hclXC_le.trans_eq hdom₂.symm))
      have hQ_eq2 : G.pieceLogGain ρC B U Q = G.pieceLogGain ρ₂ B U Q := by
        unfold pieceLogGain
        rw [hscoreC B Q (hQP.trans hP_clXC), hscoreC B (Q ⊓ U) (inf_le_left.trans (hQP.trans hP_clXC))]
      have h3step := G.pieceLogGain_three_step ρ₂ B hUW hWW₁ hQ_dom2
      have hterm1 : G.pieceLogGain ρ₂ B U (Q ⊓ W) ≤ (G.δ : ℝ) := by
        have hQW_eq : G.pieceLogGain ρ₂ B U (Q ⊓ W) = G.pieceLogGain ρW B U (Q ⊓ W) := by
          unfold pieceLogGain
          rw [hscore₂ B (Q ⊓ W) (inf_le_right.trans hWW₁), hscore₁ B (Q ⊓ W) inf_le_right,
            hscore₂ B ((Q ⊓ W) ⊓ U) (inf_le_right.trans (hUW.trans hWW₁)),
            hscore₁ B ((Q ⊓ W) ⊓ U) (inf_le_right.trans hUW)]
        rw [hQW_eq]; exact hbatchW (B, Q) hQmem
      have hterm2 : G.pieceLogGain ρ₂ B W (Q ⊓ W₁) ≤ g₁ B := by
        have hQW₁_eq : G.pieceLogGain ρ₂ B W (Q ⊓ W₁) = G.pieceLogGain ρ₁ B W (Q ⊓ W₁) := by
          unfold pieceLogGain
          rw [hscore₂ B (Q ⊓ W₁) inf_le_right, hscore₂ B ((Q ⊓ W₁) ⊓ W) (inf_le_right.trans hWW₁)]
        rw [hQW₁_eq]
        have hQW₁_mem : (B, Q ⊓ W₁) ∈ L₁ :=
          Finset.mem_image.mpr ⟨((B, Q), E), Finset.mem_product.mpr ⟨hQmem, Finset.mem_univ E⟩, rfl⟩
        have hQW₁_le_P₁ : Q ⊓ W₁ ≤ P₁ := le_inf (inf_le_left.trans (hQP.trans le_sup_left)) inf_le_right
        exact G.le_gain_of_mem ρ₁ L₁ W P₁ hQW₁_mem hQW₁_le_P₁
      have hterm3 : G.pieceLogGain ρ₂ B W₁ Q ≤ g₂ B :=
        G.le_gain_of_mem ρ₂ L W₁ P₂ hQmem (hQP.trans le_sup_left)
      linarith
    have hg₁_le_a : ∀ B : G.Line, g₁ B ≤ a B :=
      fun B => G.gain_mono_P ρ₁ L₁ W hP₁_W₁ B
    -- Active weight mass bound from `alarm_prepare` applied at `V = P`!
    have hActMass :
        (∑ B ∈ S_act, p B) ≤
          ((D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.alarms, p B) := by
      have h1 : (∑ B ∈ S_act, p B) ≤
          ∑ B ∈ G.alarms.filter (fun B => (G.δ : ℝ) / 2 < (relDim (G.H B ⊓ P) W : ℝ)), p B :=
        Finset.sum_le_sum_of_subset_of_nonneg hSact_sub (fun B hB _ => hp B (Finset.mem_filter.mp hB).1)
      have h2 := hWtBound P hP_relW_le_R
      have hrel_le : (relDim P W : ℝ) ≤ (D : ℝ) := by exact_mod_cast hChain.2
      have hMnn : 0 ≤ ∑ B ∈ G.alarms, p B := Finset.sum_nonneg hp
      have h3 : (∑ B ∈ G.alarms, p B) * (relDim P W : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ)) ≤
          ((D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.alarms, p B) := by
        have hden : (0 : ℝ) < 6 * (G.h : ℝ) * (G.R : ℝ) := by
          have := G.hh; have := G.R_pos; positivity
        rw [show ((D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.alarms, p B) =
            (∑ B ∈ G.alarms, p B) * (D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrel_le hMnn) (le_of_lt hden)
      exact h1.trans (h2.trans h3)
    -- Sum `walk_pointwise_split` over `S_act`, apply IH₁, IH₂, `walkU_five_sub_sq_le`, `walkEta_recurrence`!
    have hSumActiveEq :
        (∑ B ∈ G.alarms, p B * walkPhi G.h G.δ (g B)) = ∑ B ∈ S_act, p B * walkPhi G.h G.δ (g B) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun B hB hnot => ?_
      have hle : g B ≤ 2 * (G.δ : ℝ) := by
        by_contra hgt; push Not at hgt
        exact hnot (Finset.mem_filter.mpr ⟨hB, hgt⟩)
      rw [walkPhi_eq_zero_of_le_two_delta G.hδ hle, mul_zero]
    have hSplitSum :
        (∑ B ∈ S_act, p B * walkPhi G.h G.δ (g B)) ≤
          ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * (∑ B ∈ S_act, p B) +
          (walkU G.h) ^ 3 * (∑ B ∈ G.alarms, p B * walkPhi G.h G.δ (g₁ B)) +
          walkU G.h * (∑ B ∈ G.alarms, p' B * walkPhi G.h G.δ (g₂ B)) := by
      calc
        ∑ B ∈ S_act, p B * walkPhi G.h G.δ (g B)
          ≤ ∑ B ∈ S_act, (((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * p B +
              (walkU G.h) ^ 3 * p B * walkPhi G.h G.δ (g₁ B) +
              walkU G.h * p' B * walkPhi G.h G.δ (g₂ B)) := by
              refine Finset.sum_le_sum fun B hB => ?_
              exact walk_pointwise_split G.hδ (hp B (Finset.mem_filter.mp hB).1)
                (hSplitActive B hB) (hg₁_le_a B)
        _ = ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * (∑ B ∈ S_act, p B) +
              (walkU G.h) ^ 3 * (∑ B ∈ S_act, p B * walkPhi G.h G.δ (g₁ B)) +
              walkU G.h * (∑ B ∈ S_act, p' B * walkPhi G.h G.δ (g₂ B)) := by
              simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        _ ≤ ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * (∑ B ∈ S_act, p B) +
              (walkU G.h) ^ 3 * (∑ B ∈ G.alarms, p B * walkPhi G.h G.δ (g₁ B)) +
              walkU G.h * (∑ B ∈ G.alarms, p' B * walkPhi G.h G.δ (g₂ B)) := by
              have hsub1 : (∑ B ∈ S_act, p B * walkPhi G.h G.δ (g₁ B)) ≤
                  ∑ B ∈ G.alarms, p B * walkPhi G.h G.δ (g₁ B) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun B hB _ => mul_nonneg (hp B hB) (walkPhi_nonneg _ _ (g₁ B)))
              have hsub2 : (∑ B ∈ S_act, p' B * walkPhi G.h G.δ (g₂ B)) ≤
                  ∑ B ∈ G.alarms, p' B * walkPhi G.h G.δ (g₂ B) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun B hB _ => mul_nonneg (hp' B hB) (walkPhi_nonneg _ _ (g₂ B)))
              have hu0 : 0 ≤ walkU G.h := le_of_lt (walkU_pos G.h)
              have hu3 : 0 ≤ (walkU G.h) ^ 3 := pow_nonneg hu0 3
              linarith [mul_le_mul_of_nonneg_left hsub1 hu3, mul_le_mul_of_nonneg_left hsub2 hu0]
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
            (∑ B ∈ G.alarms, p B) * (D : ℝ) := by
      calc
        ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) * (∑ B ∈ S_act, p B)
          ≤ ((walkU G.h) ^ 5 - (walkU G.h) ^ 2) *
              (((D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.alarms, p B)) :=
                mul_le_mul_of_nonneg_left hActMass hu52_nn
        _ ≤ ((walkU G.h) ^ 4 - 1) *
              (((D : ℝ) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.alarms, p B)) :=
                mul_le_mul_of_nonneg_right hu52_le (mul_nonneg (by positivity) (Finset.sum_nonneg hp))
        _ = (((walkU G.h) ^ 4 - 1) / (6 * (G.h : ℝ) * (G.R : ℝ))) *
              (∑ B ∈ G.alarms, p B) * (D : ℝ) := by ring
    have htermB :
        (walkU G.h) ^ 3 * (∑ B ∈ G.alarms, p B * walkPhi G.h G.δ (g₁ B)) ≤
          (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (relDim P₁ W : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hIH1 (pow_nonneg hu0 3)
      have h34 : (walkU G.h) ^ 3 ≤ (walkU G.h) ^ 4 := pow_le_pow_right₀ hu1 (by omega)
      have hnn : 0 ≤ walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (relDim P₁ W : ℝ) :=
        mul_nonneg (mul_nonneg (walkEta_nonneg (by positivity) j) (Finset.sum_nonneg hp)) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h34 hnn
      linarith
    have htermC :
        walkU G.h * (∑ B ∈ G.alarms, p' B * walkPhi G.h G.δ (g₂ B)) ≤
          (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (relDim P₂ W₁ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hIH2 hu0
      have h2 :
          walkU G.h * (walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p' B) * (relDim P₂ W₁ : ℝ)) ≤
            walkU G.h * (walkEta G.h (G.R : ℝ) j * ((walkU G.h) ^ 3 * (∑ B ∈ G.alarms, p B)) *
              (relDim P₂ W₁ : ℝ)) := by
        have hnn1 : 0 ≤ walkU G.h * walkEta G.h (G.R : ℝ) j * (relDim P₂ W₁ : ℝ) :=
          mul_nonneg (mul_nonneg hu0 (walkEta_nonneg (by positivity) j)) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hp'_sum_le hnn1
        linarith
      have hring :
          walkU G.h * (walkEta G.h (G.R : ℝ) j * ((walkU G.h) ^ 3 * (∑ B ∈ G.alarms, p B)) *
              (relDim P₂ W₁ : ℝ)) =
            (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (relDim P₂ W₁ : ℝ) := by
        ring
      linarith
    have hCombine :
        (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (relDim P₁ W : ℝ) +
          (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (relDim P₂ W₁ : ℝ) ≤
          (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (D : ℝ) := by
      have hnn : 0 ≤ (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) :=
        mul_nonneg (mul_nonneg (pow_nonneg hu0 4) (walkEta_nonneg (by positivity) j)) (Finset.sum_nonneg hp)
      have hmul := mul_le_mul_of_nonneg_left hDsum hnn
      linarith
    have hRec := walkEta_recurrence G.h (G.R : ℝ) j
    have hFinalEq :
        (((walkU G.h) ^ 4 - 1) / (6 * (G.h : ℝ) * (G.R : ℝ))) * (∑ B ∈ G.alarms, p B) * (D : ℝ) +
          (walkU G.h) ^ 4 * walkEta G.h (G.R : ℝ) j * (∑ B ∈ G.alarms, p B) * (D : ℝ) =
        walkEta G.h (G.R : ℝ) (j + 1) * (∑ B ∈ G.alarms, p B) * (D : ℝ) := by
      rw [← hRec]; ring
    rw [hSumActiveEq]
    linarith

/-- **Generalized Score Walk Room Bound (`93S` §4 lines 74, 82):**
Every valid alarm-score closure-game refutation of size `≤ 2^w` and depth `≤ 2^h` MUST satisfy
`L_cap < 2 m h (K_real + 1) + R + (b₀ + 1) m`! -/
theorem alarm_room_lt (G : AlarmScoreGame K₂ V₂ K₃ V₃) :
    (G.L_cap : ℝ) <
      2 * (G.m : ℝ) * (G.h : ℝ) * (G.K_real + 1) + (G.R : ℝ) + ((G.b₀ + 1 : ℕ) : ℝ) * (G.m : ℝ) := by
  let _ : Fintype G.Line := G.lineFintype
  let _ : DecidableEq G.Line := G.lineDecEq
  by_contra hge
  push Not at hge
  let L0 : Finset (G.Line × ProdLattice K₂ V₂ K₃ V₃) := G.alarms.image (fun B => (B, G.H B))
  have hL0_valid : ∀ pq ∈ L0, G.isAlarm pq.1 ∧ pq.2 ≤ G.H pq.1 := by
    intro pq hpq
    rcases Finset.mem_image.mp hpq with ⟨B, hB, rfl⟩
    exact ⟨(Finset.mem_filter.mp hB).2, le_rfl⟩
  have hL0_card : L0.card ≤ 2 ^ ((G.h - G.h + 1) * G.w) := by
    simp only [Nat.sub_self, zero_add, one_mul]
    calc
      L0.card ≤ G.alarms.card := Finset.card_image_le
      _ ≤ @Fintype.card G.Line G.lineFintype := Finset.card_filter_le _ _
      _ ≤ 2 ^ G.w := G.card_line_le
  have hcost0 : G.cost ⊥ ≤ ((G.h - G.h : ℕ) : ℝ) * (G.K_real + 1) := by
    simp [cost, G.cl_bot_eq_bot]
  obtain ⟨C, ρ', hCdim, hdom', hmatchC, _, _, hCdepth, hPhi⟩ :=
    G.alarm_walk_induction hge G.h le_rfl ⊥ G.root G.emptyAssgn L0 (fun _ => (1 : ℝ))
      (by simp) hcost0 G.dom_emptyAssgn (by rw [G.H_root]; exact bot_le) G.matches_root_empty
      hL0_valid hL0_card (fun _ _ => zero_le_one)
  have hCalarm : G.isAlarm C := by
    by_contra hnot
    have hdp : 2 ^ G.h ≤ G.dagDepth C := by
      have := hCdepth hnot
      rw [G.dagDepth_root, zero_add] at this
      exact this
    exact G.baseLine_consistent ρ' C hmatchC (G.baseLine_of_depth_ge C hnot hdp)
  have hHC_mem : C ∈ G.alarms := Finset.mem_filter.mpr ⟨Finset.mem_univ C, hCalarm⟩
  have hP_le : G.H C ≤ G.cl (⊥ ⊔ G.H C) := le_sup_right.trans (G.le_cl _ hCdim)
  have hbound := hPhi (G.H C) (by rw [G.cl_bot_eq_bot]; exact bot_le) hP_le
  rw [G.cl_bot_eq_bot, relDim_bot_right] at hbound
  -- Lower-bound LHS by `φ(r) = 2^w - u^2` using `alarm_full_score` (`score ≥ 2^r`) and `score_bot = 1`!
  have hgain_ge : (G.r : ℝ) ≤ G.gain ρ' L0 ⊥ (G.H C) C := by
    have hmem : (C, G.H C) ∈ L0 := Finset.mem_image.mpr ⟨C, hHC_mem, rfl⟩
    have hle := G.le_gain_of_mem ρ' L0 ⊥ (G.H C) hmem le_rfl
    have hfull : (2 : ℝ) ^ G.r ≤ G.score ρ' C (G.H C) :=
      G.alarm_full_score ρ' C hCalarm hmatchC (hP_le.trans_eq hdom'.symm)
    have h1lt : (1 : ℝ) < (2 : ℝ) ^ G.r := one_lt_pow₀ (by norm_num) (ne_of_gt G.r_pos)
    have hbot : G.score ρ' C (G.H C ⊓ ⊥) = 1 := by rw [inf_bot_eq]; exact G.score_bot ρ' C
    have hpiece : (G.r : ℝ) ≤ G.pieceLogGain ρ' C ⊥ (G.H C) := by
      unfold pieceLogGain
      have hlt1 : 1 < G.score ρ' C (G.H C) := lt_of_lt_of_le h1lt hfull
      simp only [hbot, div_one, zero_lt_one, hlt1, and_self, ↓reduceIte]
      calc
        (G.r : ℝ) = Real.logb 2 ((2 : ℝ) ^ G.r) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (G.score ρ' C (G.H C)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hfull
    exact hpiece.trans hle
  have hphi_r : (2 : ℝ) ^ G.w - (walkU G.h) ^ 2 ≤ walkPhi G.h G.δ (G.gain ρ' L0 ⊥ (G.H C) C) := by
    have hmono := walkPhi_mono G.h G.δ hgain_ge
    have hlam_r : (walkLam G.h G.δ) ^ (G.r : ℝ) = (2 : ℝ) ^ G.w :=
      walkLam_rpow_four_h_w_delta (by have := G.hh; omega) G.hδ
    have hphi_eq : (2 : ℝ) ^ G.w - (walkU G.h) ^ 2 ≤ walkPhi G.h G.δ (G.r : ℝ) := by
      unfold walkPhi; rw [hlam_r]; exact le_max_left _ _
    exact hphi_eq.trans hmono
  have hLHS : (2 : ℝ) ^ G.w - (walkU G.h) ^ 2 ≤
      ∑ B ∈ G.alarms, (1 : ℝ) * walkPhi G.h G.δ (G.gain ρ' L0 ⊥ (G.H C) B) := by
    have hsingle := Finset.single_le_sum
      (f := fun B => (1 : ℝ) * walkPhi G.h G.δ (G.gain ρ' L0 ⊥ (G.H C) B))
      (fun B _ => mul_nonneg zero_le_one (walkPhi_nonneg _ _ _)) hHC_mem
    linarith
  have hcard_le : (∑ _B ∈ G.alarms, (1 : ℝ)) ≤ (2 : ℝ) ^ G.w := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_filter_le _ _).trans G.card_line_le
  have hdimHC : (jointDim (G.H C) : ℝ) ≤ (G.m : ℝ) := by exact_mod_cast G.dim_H_le C
  have hRHS :
      walkEta G.h (G.R : ℝ) G.h * (∑ _B ∈ G.alarms, (1 : ℝ)) * (jointDim (G.H C) : ℝ) ≤
        walkEta G.h (G.R : ℝ) G.h * (2 : ℝ) ^ G.w * (G.m : ℝ) := by
    have hη := walkEta_nonneg (h := G.h) (by positivity : (0 : ℝ) ≤ (G.R : ℝ)) G.h
    have h2w : (0 : ℝ) ≤ (2 : ℝ) ^ G.w := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcard_le hη
    exact mul_le_mul h1 hdimHC (by positivity) (mul_nonneg hη h2w)
  exact walk_terminal_contradiction G.hh G.hhw (by exact_mod_cast G.m_pos) G.two_m_le_R
    (hLHS.trans (hbound.trans hRHS))

end AlarmScoreGame

/-- **Concrete Rung-2 Width-2 `2^{Ω(N^{1/24})}` Scaling Theorem (`93S` §§4–5 line 101):**
Under `h = w ≥ 2`, `δ = (w + 3) * w`, `r = 4 w^2 δ`, memory bound `m ≤ C_m * r^3` (`C_m ≥ 1`),
closure factor `β ≥ 1`, fan-in `b₀ ≤ 6`, the generalized walk room bound forces
`(L_cap : ℝ) < 5 * 10^7 * β * C_m^2 * w^{24}` (hence `w = Ω(L_cap^{1/24})`). -/
theorem rung2_width2_scaling {w m β b₀ L_cap : ℕ} {C_m : ℝ}
    (hw : 2 ≤ w) (hβ : 1 ≤ β) (hb₀ : b₀ ≤ 6) (hCm : 1 ≤ C_m)
    (hm : (m : ℝ) ≤ C_m * (walkRSmall w w ((w + 3) * w) : ℝ) ^ 3)
    (hRoom : (L_cap : ℝ) <
      2 * (m : ℝ) * (w : ℝ) * (12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ) + 1) +
        ((2 * β * m : ℕ) : ℝ) + ((b₀ + 1 : ℕ) : ℝ) * (m : ℝ)) :
    (L_cap : ℝ) < 5 * (10 : ℝ) ^ 7 * (β : ℝ) * C_m ^ 2 * (w : ℝ) ^ 24 := by
  have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hβR : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  have hb₀R : (b₀ : ℝ) ≤ 6 := by exact_mod_cast hb₀
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  -- Step 1: `r = 4 * w^2 * ((w + 3) * w) ≤ 10 * w^4`.
  have hr_le : (walkRSmall w w ((w + 3) * w) : ℝ) ≤ 10 * (w : ℝ) ^ 4 := by
    unfold walkRSmall
    push_cast
    have hw3 : (w : ℝ) + 3 ≤ (5 / 2 : ℝ) * (w : ℝ) := by linarith
    have h1 : 4 * (w : ℝ) * (w : ℝ) * (((w : ℝ) + 3) * (w : ℝ)) ≤
        4 * (w : ℝ) * (w : ℝ) * (((5 / 2 : ℝ) * (w : ℝ)) * (w : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw3 (by positivity))
        (by positivity)
    linarith
  have hm_le : (m : ℝ) ≤ 1000 * C_m * (w : ℝ) ^ 12 := by
    have hr0 : (0 : ℝ) ≤ (walkRSmall w w ((w + 3) * w) : ℝ) := Nat.cast_nonneg _
    have h3 : (walkRSmall w w ((w + 3) * w) : ℝ) ^ 3 ≤ (10 * (w : ℝ) ^ 4) ^ 3 :=
      pow_le_pow_left₀ hr0 hr_le 3
    have hpow : (10 * (w : ℝ) ^ 4) ^ 3 = 1000 * (w : ℝ) ^ 12 := by ring
    nlinarith
  -- Step 2: `12 * w * (2 * β * m) / ((w + 3) * w) ≤ 24 * β * m / w`.
  have hK_le : 12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ) ≤
      24 * (β : ℝ) * (m : ℝ) / (w : ℝ) := by
    push_cast
    have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
    have hw3pos : (0 : ℝ) < ((w : ℝ) + 3) * (w : ℝ) := by positivity
    rw [div_le_div_iff₀ hw3pos hwpos]
    have h1 : (w : ℝ) ≤ (w : ℝ) + 3 := by linarith
    have h2 : 0 ≤ 24 * (β : ℝ) * (m : ℝ) * (w : ℝ) := by positivity
    nlinarith
  -- Step 3: Multiply out `2 * m * w * K ≤ 48 * β * m^2`.
  have hmain_term :
      2 * (m : ℝ) * (w : ℝ) * (12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ)) ≤
        48 * (β : ℝ) * (m : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 2 * (m : ℝ) * (w : ℝ))
    have hcancel : 2 * (m : ℝ) * (w : ℝ) * (24 * (β : ℝ) * (m : ℝ) / (w : ℝ)) =
        48 * (β : ℝ) * (m : ℝ) ^ 2 := by
      have hwne : (w : ℝ) ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hm2_le : (m : ℝ) ^ 2 ≤ 10 ^ 6 * C_m ^ 2 * (w : ℝ) ^ 24 := by
    have hsq := pow_le_pow_left₀ hm0 hm_le 2
    have : (1000 * C_m * (w : ℝ) ^ 12) ^ 2 = 10 ^ 6 * C_m ^ 2 * (w : ℝ) ^ 24 := by ring
    linarith
  have hterm1 : 48 * (β : ℝ) * (m : ℝ) ^ 2 ≤ 48 * 10 ^ 6 * (β : ℝ) * C_m ^ 2 * (w : ℝ) ^ 24 := by
    nlinarith
  -- Step 4: Bound lower-order terms `2 m w + 2 β m + (b₀ + 1) m ≤ 10^6 β C_m^2 w^24`.
  have hlower :
      2 * (m : ℝ) * (w : ℝ) + ((2 * β * m : ℕ) : ℝ) + ((b₀ + 1 : ℕ) : ℝ) * (m : ℝ) ≤
        2 * 10 ^ 6 * (β : ℝ) * C_m ^ 2 * (w : ℝ) ^ 24 := by
    push_cast
    have h1 : 2 * (m : ℝ) * (w : ℝ) + 2 * (β : ℝ) * (m : ℝ) + ((b₀ : ℝ) + 1) * (m : ℝ) ≤
        11 * (β : ℝ) * (m : ℝ) * (w : ℝ) := by
      have : (m : ℝ) ≤ (β : ℝ) * (m : ℝ) := by nlinarith
      have : (β : ℝ) * (m : ℝ) ≤ (β : ℝ) * (m : ℝ) * (w : ℝ) := by nlinarith
      nlinarith
    have hw13 : (w : ℝ) ^ 13 ≤ (w : ℝ) ^ 24 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hCm1 : C_m ≤ C_m ^ 2 := by nlinarith
    have h2 : 11 * (β : ℝ) * (m : ℝ) * (w : ℝ) ≤ 11000 * (β : ℝ) * C_m * (w : ℝ) ^ 13 := by
      have hstep : 11 * (β : ℝ) * ((m : ℝ) * (w : ℝ)) ≤
          11 * (β : ℝ) * ((1000 * C_m * (w : ℝ) ^ 12) * (w : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm_le (by positivity : (0 : ℝ) ≤ (w : ℝ)))
          (by positivity : (0 : ℝ) ≤ 11 * (β : ℝ))
      have hL : 11 * (β : ℝ) * (m : ℝ) * (w : ℝ) = 11 * (β : ℝ) * ((m : ℝ) * (w : ℝ)) := by ring
      have hR : 11 * (β : ℝ) * ((1000 * C_m * (w : ℝ) ^ 12) * (w : ℝ)) =
          11000 * (β : ℝ) * C_m * (w : ℝ) ^ 13 := by ring
      linarith
    have h3 : 11000 * (β : ℝ) * C_m * (w : ℝ) ^ 13 ≤ 2 * 10 ^ 6 * (β : ℝ) * C_m ^ 2 * (w : ℝ) ^ 24 := by
      have : (β : ℝ) * C_m * (w : ℝ) ^ 13 ≤ (β : ℝ) * C_m ^ 2 * (w : ℝ) ^ 24 := by
        have h1' : C_m * (w : ℝ) ^ 13 ≤ C_m ^ 2 * (w : ℝ) ^ 24 :=
          mul_le_mul hCm1 hw13 (by positivity) (by positivity)
        have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ (β : ℝ))
        linarith
      nlinarith
    linarith
  have hRHS_expand :
      2 * (m : ℝ) * (w : ℝ) * (12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ) + 1) +
        ((2 * β * m : ℕ) : ℝ) + ((b₀ + 1 : ℕ) : ℝ) * (m : ℝ) =
      2 * (m : ℝ) * (w : ℝ) * (12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ)) +
        (2 * (m : ℝ) * (w : ℝ) + ((2 * β * m : ℕ) : ℝ) + ((b₀ + 1 : ℕ) : ℝ) * (m : ℝ)) := by ring
  linarith

/-! ### 2C. 3-Inner-Product-Majority 6-Valued Density-Ratio Engine (`93S` §5) -/

section InnerProductDensityEngine

/-- Binary inner product `x · y` on `(Fin B → ZMod 2)`. -/
def binIP {B : ℕ} (x y : Fin B → ZMod 2) : ZMod 2 :=
  ∑ i : Fin B, x i * y i

/-- Real sign character `(-1)^a` on `ZMod 2`. -/
def zmod2Sign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl
theorem zmod2Sign_one : zmod2Sign 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmod2Sign, h10]

theorem zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp only [h11, add_zero, zero_add, zmod2Sign_zero, zmod2Sign_one] <;>
    norm_num

theorem zmod2Sign_sq (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [zmod2Sign_zero, zmod2Sign_one]

theorem abs_zmod2Sign (a : ZMod 2) : |zmod2Sign a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [zmod2Sign_zero, zmod2Sign_one]

/-- Orthogonality of linear sign characters on `(Fin B → ZMod 2)`:
`∑ y, (-1)^{v · y} = if v = 0 then 2^B else 0`. -/
theorem sum_zmod2Sign_binIP {B : ℕ} (v : Fin B → ZMod 2) :
    (∑ y : Fin B → ZMod 2, zmod2Sign (binIP v y)) = if v = 0 then (2 : ℝ) ^ B else 0 := by
  have hprod : ∀ y : Fin B → ZMod 2,
      zmod2Sign (binIP v y) = ∏ i : Fin B, zmod2Sign (v i * y i) := by
    intro y
    unfold binIP
    have hgen : ∀ S : Finset (Fin B),
        zmod2Sign (∑ i ∈ S, v i * y i) = ∏ i ∈ S, zmod2Sign (v i * y i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [zmod2Sign]
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.prod_insert has, zmod2Sign_add, ih]
    exact hgen Finset.univ
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin B) (r : ZMod 2) => zmod2Sign (v i * r))]
  have hcoord : ∀ i : Fin B, (∑ r : ZMod 2, zmod2Sign (v i * r)) = if v i = 0 then 2 else 0 := by
    intro i
    have hsum2 : (∑ r : ZMod 2, zmod2Sign (v i * r)) =
        zmod2Sign (v i * 0) + zmod2Sign (v i * 1) := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rw [hsum2]
    rcases zmod2_eq_zero_or_one (v i) with h0 | h1
    · rw [h0]; norm_num [zmod2Sign_zero]
    · rw [h1]; norm_num [zmod2Sign_zero, zmod2Sign_one]
  simp_rw [hcoord]
  by_cases hv : v = 0
  · subst hv
    simp [Finset.prod_const]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i : Fin B, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Conditioned inner-product fiber `F_b = { (x, y) | x · y = b }` on `(Fin B → ZMod 2)^2`. -/
def ipFiber (B : ℕ) (b : ZMod 2) : Finset ((Fin B → ZMod 2) × (Fin B → ZMod 2)) :=
  Finset.univ.filter (fun p => binIP p.1 p.2 = b)

/-- Indicator identity on `ZMod 2`: `1_{a = b} = (1 + (-1)^b (-1)^a) / 2`. -/
theorem zmod2_indicator_eq (a b : ZMod 2) :
    (if a = b then (1 : ℝ) else 0) = (1 + zmod2Sign b * zmod2Sign a) / 2 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    norm_num [zmod2Sign_zero, zmod2Sign_one, h10, h01]

/-- Exact fiber cardinality `|F_b| = 2^{B - 1} (2^B + (-1)^b)` (`93S` §5 line 92). -/
theorem card_ipFiber {B : ℕ} (hB : 1 ≤ B) (b : ZMod 2) :
    ((ipFiber B b).card : ℝ) = (2 : ℝ) ^ (B - 1) * ((2 : ℝ) ^ B + zmod2Sign b) := by
  have hsum :
      ((ipFiber B b).card : ℝ) =
        ∑ p : (Fin B → ZMod 2) × (Fin B → ZMod 2),
          (1 + zmod2Sign b * zmod2Sign (binIP p.1 p.2)) / 2 := by
    unfold ipFiber
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simpa using zmod2_indicator_eq (binIP p.1 p.2) b
  rw [hsum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card 2, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Fintype.sum_prod_type]
  simp_rw [sum_zmod2Sign_binIP]
  have hsum0 : (∑ x : Fin B → ZMod 2, if x = 0 then (2 : ℝ) ^ B else 0) = (2 : ℝ) ^ B := by
    rw [Finset.sum_eq_single (0 : Fin B → ZMod 2)]
    · simp
    · intro x _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum0]
  have hpow : (2 : ℝ) ^ B = 2 * (2 : ℝ) ^ (B - 1) := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ]
    ring
  push_cast
  rw [hpow]
  ring

/-- **Exact Signed-IP Character Mean Bound (`93S` §5 line 92):**
For any `B ≥ 1`, fiber bit `b : ZMod 2`, and nonconstant linear character `(u, v) ≠ (0, 0)`,
`|𝔼[(-1)^{u·x + v·y} | x·y = b]| = 1 / (2^B + (-1)^b) ≤ 1 / (2^B - 1)`. -/
theorem signed_ip_char_mean_le {B : ℕ} (hB : 1 ≤ B) (b : ZMod 2)
    (u v : Fin B → ZMod 2) (huv : (u, v) ≠ (0, 0)) :
    |(∑ p ∈ ipFiber B b, zmod2Sign (binIP u p.1 + binIP v p.2)) / ((ipFiber B b).card : ℝ)| =
      1 / ((2 : ℝ) ^ B + zmod2Sign b) ∧
    1 / ((2 : ℝ) ^ B + zmod2Sign b) ≤ 1 / ((2 : ℝ) ^ B - 1) := by
  -- Step 1: Compute exact character sum on `ipFiber B b`.
  have hsum_eq :
      (∑ p ∈ ipFiber B b, zmod2Sign (binIP u p.1 + binIP v p.2)) =
        (2 : ℝ) ^ (B - 1) * zmod2Sign b * zmod2Sign (binIP u v) := by
    unfold ipFiber
    rw [Finset.sum_filter]
    have hterm : ∀ p : (Fin B → ZMod 2) × (Fin B → ZMod 2),
        (if binIP p.1 p.2 = b then zmod2Sign (binIP u p.1 + binIP v p.2) else 0) =
        (1 / 2 : ℝ) * (zmod2Sign (binIP u p.1) * zmod2Sign (binIP v p.2)) +
        (1 / 2 : ℝ) * zmod2Sign b *
          (zmod2Sign (binIP u p.1) * zmod2Sign (binIP (v + p.1) p.2)) := by
      intro ⟨x, y⟩
      have hind := zmod2_indicator_eq (binIP x y) b
      have hite : (if binIP x y = b then zmod2Sign (binIP u x + binIP v y) else 0) =
          (if binIP x y = b then (1 : ℝ) else 0) * zmod2Sign (binIP u x + binIP v y) := by
        split_ifs <;> ring
      rw [hite, hind, zmod2Sign_add]
      have hlin : binIP (v + x) y = binIP v y + binIP x y := by
        unfold binIP
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
      rw [hlin, zmod2Sign_add]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    -- First sum vanishes since `(u, v) ≠ (0, 0)`!
    have hfirst :
        (∑ x : Fin B → ZMod 2, ∑ y : Fin B → ZMod 2, zmod2Sign (binIP u x) * zmod2Sign (binIP v y)) = 0 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_zmod2Sign_binIP]
      by_cases hu : u = 0
      · have hv : v ≠ 0 := fun hv0 => huv (Prod.ext hu hv0)
        simp [hu, hv]
      · simp [hu]
    -- Second sum picks out `x = v` (since `v + x = 0 ↔ x = v` over `ZMod 2`)!
    have hsecond :
        (∑ x : Fin B → ZMod 2, ∑ y : Fin B → ZMod 2,
          zmod2Sign (binIP u x) * zmod2Sign (binIP (v + x) y)) =
        (2 : ℝ) ^ B * zmod2Sign (binIP u v) := by
      simp_rw [← Finset.mul_sum, sum_zmod2Sign_binIP]
      have hchar2 : ∀ x : Fin B → ZMod 2, v + x = 0 ↔ x = v := by
        intro x
        constructor
        · intro h; ext i
          have hi := congrFun h i
          simp only [Pi.add_apply, Pi.zero_apply] at hi
          rcases zmod2_eq_zero_or_one (v i) with hv | hv <;>
            rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
            simp_all
        · rintro rfl; ext i
          simp only [Pi.add_apply, Pi.zero_apply]
          rcases zmod2_eq_zero_or_one (x i) with hx | hx <;> rw [hx] <;> decide
      rw [Finset.sum_eq_single v]
      · simp [(hchar2 v).mpr rfl, mul_comm]
      · intro x _ hne
        have : ¬ v + x = 0 := fun h => hne ((hchar2 x).mp h)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
    rw [hfirst, hsecond]
    have hpow : (2 : ℝ) ^ B = 2 * (2 : ℝ) ^ (B - 1) := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]; ring
  -- Step 2: Divide by `|ipFiber B b|` and bound!
  have h2B_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ B := by
    have : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    exact_mod_cast this
  have hz_ge : (-1 : ℝ) ≤ zmod2Sign b := by
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num [zmod2Sign_zero, zmod2Sign_one]
  have hden_pos : 0 < (2 : ℝ) ^ B + zmod2Sign b := by linarith
  have hden_ge : (2 : ℝ) ^ B - 1 ≤ (2 : ℝ) ^ B + zmod2Sign b := by linarith
  have hden_sub_pos : 0 < (2 : ℝ) ^ B - 1 := by linarith
  rw [hsum_eq, card_ipFiber hB b]
  have h2Bm1_ne : (2 : ℝ) ^ (B - 1) ≠ 0 := by positivity
  have hcancel :
      (2 : ℝ) ^ (B - 1) * zmod2Sign b * zmod2Sign (binIP u v) /
        ((2 : ℝ) ^ (B - 1) * ((2 : ℝ) ^ B + zmod2Sign b)) =
      (zmod2Sign b * zmod2Sign (binIP u v)) / ((2 : ℝ) ^ B + zmod2Sign b) := by
    field_simp
  rw [hcancel, abs_div, abs_mul, abs_zmod2Sign, abs_zmod2Sign, mul_one, abs_of_pos hden_pos]
  exact ⟨rfl, one_div_le_one_div_of_le hden_sub_pos hden_ge⟩

/-- **Character-Expansion vs Conditioning Split Bound (`93S` §5 line 93):**
For any `ε > 0`, `B ≥ 2` with `4 / ε ≤ B` and `16 / ε ^ 2 ≤ 2 ^ B`, and EVERY `q : ℕ`:
`min (1 + (2^q - 1) / (2^B - 1)) (2 / (1 - 2^{-B})) ≤ 2^{ε q}`. -/
theorem density_ratio_split_bound {ε : ℝ} (hε : 0 < ε) {B : ℕ} (hB2 : 2 ≤ B)
    (hB_lin : 4 / ε ≤ (B : ℝ)) (hB_exp : 16 / ε ^ 2 ≤ (2 : ℝ) ^ B) (q : ℕ) :
    min (1 + ((2 : ℝ) ^ q - 1) / ((2 : ℝ) ^ B - 1))
        (2 / (1 - (2 : ℝ) ^ (-(B : ℤ)))) ≤ (2 : ℝ) ^ (ε * (q : ℝ)) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine min_le_of_left_le ?_
    simp
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
    have h2B_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ B := by
      have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB2
      exact_mod_cast this
    by_cases hsplit : 2 * q ≤ B
    · -- Small `q ≤ B / 2`: use character-expansion bound `1 + (2^q - 1) / (2^B - 1)`.
      refine min_le_of_left_le ?_
      have h2q_le : (2 : ℝ) ^ q ≤ Real.sqrt ((2 : ℝ) ^ B) := by
        have hsq : ((2 : ℝ) ^ q) ^ 2 ≤ (2 : ℝ) ^ B := by
          rw [← pow_mul, mul_comm]
          exact pow_le_pow_right₀ (by norm_num) hsplit
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q)]
        exact Real.sqrt_le_sqrt hsq
      have hsqrt_ge : 4 / ε ≤ Real.sqrt ((2 : ℝ) ^ B) := by
        have hsq : (4 / ε) ^ 2 ≤ (2 : ℝ) ^ B := by
          have : (4 / ε) ^ 2 = 16 / ε ^ 2 := by ring
          linarith
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / ε)]
        exact Real.sqrt_le_sqrt hsq
      have hden_ge : (2 : ℝ) ^ B / 2 ≤ (2 : ℝ) ^ B - 1 := by linarith
      have hfrac_le : ((2 : ℝ) ^ q - 1) / ((2 : ℝ) ^ B - 1) ≤ ε / 2 := by
        have h1 : ((2 : ℝ) ^ q - 1) / ((2 : ℝ) ^ B - 1) ≤ Real.sqrt ((2 : ℝ) ^ B) / ((2 : ℝ) ^ B / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
        have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ B) := Real.sqrt_pos.mpr (by positivity)
        have h2B_eq : (2 : ℝ) ^ B = Real.sqrt ((2 : ℝ) ^ B) * Real.sqrt ((2 : ℝ) ^ B) :=
          (Real.mul_self_sqrt (by positivity)).symm
        have h2 : Real.sqrt ((2 : ℝ) ^ B) / ((2 : ℝ) ^ B / 2) = 2 / Real.sqrt ((2 : ℝ) ^ B) := by
          have h2Bne : (2 : ℝ) ^ B ≠ 0 := by positivity
          have hne : Real.sqrt ((2 : ℝ) ^ B) ≠ 0 := ne_of_gt hsqrt_pos
          field_simp
          rw [Real.sq_sqrt (by positivity)]
        have h3 : 2 / Real.sqrt ((2 : ℝ) ^ B) ≤ 2 / (4 / ε) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
        have h4 : 2 / (4 / ε) = ε / 2 := by field_simp; ring
        linarith
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2eq : (2 : ℝ) ^ (ε * (q : ℝ)) = Real.exp (Real.log 2 * (ε * (q : ℝ))) :=
        Real.rpow_def_of_pos (by norm_num) _
      have hexp_ge : 1 + Real.log 2 * (ε * (q : ℝ)) ≤ Real.exp (Real.log 2 * (ε * (q : ℝ))) := by
        linarith [Real.add_one_le_exp (Real.log 2 * (ε * (q : ℝ)))]
      have hlin : ε / 2 ≤ Real.log 2 * (ε * (q : ℝ)) := by
        have hεq : ε ≤ ε * (q : ℝ) := le_mul_of_one_le_right (le_of_lt hε) hq1
        nlinarith
      linarith
    · -- Large `q > B / 2`: use conditioning bound `2 / (1 - 2^{-B}) ≤ 4 = 2^2 ≤ 2^{ε q}`.
      refine min_le_of_right_le ?_
      have hq_gt : (B : ℝ) / 2 < (q : ℝ) := by
        have hlt : B < 2 * q := Nat.lt_of_not_ge hsplit
        have : (B : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hlt
        linarith
      have h2neg : (2 : ℝ) ^ (-(B : ℤ)) ≤ 1 / 4 := by
        rw [zpow_neg, zpow_natCast]
        have : ((2 : ℝ) ^ B)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2B_ge4
        linarith
      have hcond_le : 2 / (1 - (2 : ℝ) ^ (-(B : ℤ))) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hexp_ge2 : (2 : ℝ) ≤ ε * (q : ℝ) := by
        have h1 : 4 ≤ (B : ℝ) * ε := (div_le_iff₀ hε).mp hB_lin
        nlinarith
      have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (ε * (q : ℝ)) := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (ε * (q : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge2
      linarith

/-- **Linearly Independent `q`-Equation Density Bound on Conditioned IP Fiber (`93S` §5 line 93):**
For `q` linearly independent binary rows `A` over `ZMod 2` on `(Fin B → ZMod 2)^2` (`B ≥ 1`) and
any target `t : Fin q → ZMod 2`, the conditioned fiber hitting probability `P_hit` obeys both the
character-expansion bound and the conditioning bound, hence `P_hit ≤ 2^{ε q} / 2^q` whenever
`B` meets the explicit `ε`-threshold! -/
theorem conditioned_ip_equations_density_le {B q : ℕ} (hB : 1 ≤ B) (b : ZMod 2)
    (A : Fin q → (Fin B → ZMod 2) × (Fin B → ZMod 2))
    (hli : LinearIndependent (ZMod 2) A)
    (t : Fin q → ZMod 2) :
    let hitCount := ((ipFiber B b).filter (fun p =>
      ∀ i : Fin q, binIP (A i).1 p.1 + binIP (A i).2 p.2 = t i)).card
    let P_hit : ℝ := (hitCount : ℝ) / ((ipFiber B b).card : ℝ)
    P_hit ≤ (1 + ((2 : ℝ) ^ q - 1) / ((2 : ℝ) ^ B - 1)) / (2 : ℝ) ^ q ∧
    P_hit ≤ (2 / (1 - (2 : ℝ) ^ (-(B : ℤ)))) / (2 : ℝ) ^ q := by
  intro hitCount P_hit
  have h2B_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ B := by
    have : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB; exact_mod_cast this
  have hfib_pos : (0 : ℝ) < ((ipFiber B b).card : ℝ) := by
    rw [card_ipFiber hB b]
    have : 0 < (2 : ℝ) ^ B + zmod2Sign b := by
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [zmod2Sign_zero, zmod2Sign_one] <;> linarith
    positivity
  -- Exact Fourier expansion of `1_{∀ i, A_i · p = t_i}` via `c : Fin q → ZMod 2`.
  have hlin_comb : ∀ (c : Fin q → ZMod 2) (p : (Fin B → ZMod 2) × (Fin B → ZMod 2)),
      (∑ i : Fin q, c i * (binIP (A i).1 p.1 + binIP (A i).2 p.2)) =
        binIP (∑ i : Fin q, c i • (A i).1) p.1 + binIP (∑ i : Fin q, c i • (A i).2) p.2 := by
    intro c p
    unfold binIP
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> rw [Finset.sum_comm] <;>
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hind_eq : ∀ p : (Fin B → ZMod 2) × (Fin B → ZMod 2),
      (if ∀ i : Fin q, binIP (A i).1 p.1 + binIP (A i).2 p.2 = t i then (1 : ℝ) else 0) =
      (1 / (2 : ℝ) ^ q) * ∑ c : Fin q → ZMod 2,
        zmod2Sign (binIP c t) *
          zmod2Sign (binIP (∑ i : Fin q, c i • (A i).1) p.1 +
                     binIP (∑ i : Fin q, c i • (A i).2) p.2) := by
    intro p
    let err : Fin q → ZMod 2 := fun i => (binIP (A i).1 p.1 + binIP (A i).2 p.2) + t i
    have herr_iff : (∀ i : Fin q, binIP (A i).1 p.1 + binIP (A i).2 p.2 = t i) ↔ err = 0 := by
      constructor
      · intro h; ext i; dsimp [err]; rw [h i]
        rcases zmod2_eq_zero_or_one (t i) with ht | ht <;> rw [ht] <;> decide
      · intro h i
        have hi := congrFun h i
        dsimp [err] at hi
        rcases zmod2_eq_zero_or_one (binIP (A i).1 p.1 + binIP (A i).2 p.2) with hL | hL <;>
          rcases zmod2_eq_zero_or_one (t i) with hR | hR <;>
          simp_all
    have hsum_err := sum_zmod2Sign_binIP (B := q) err
    have hcomm_ip : ∀ c : Fin q → ZMod 2, binIP err c = binIP c err := by
      intro c; unfold binIP; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hexpand : ∀ c : Fin q → ZMod 2,
        zmod2Sign (binIP err c) =
          zmod2Sign (binIP c t) *
            zmod2Sign (binIP (∑ i : Fin q, c i • (A i).1) p.1 +
                       binIP (∑ i : Fin q, c i • (A i).2) p.2) := by
      intro c
      rw [hcomm_ip, ← hlin_comb c p]
      have hadd : binIP c err =
          binIP c t + ∑ i : Fin q, c i * (binIP (A i).1 p.1 + binIP (A i).2 p.2) := by
        dsimp only [err]
        simp only [binIP, mul_add, Finset.sum_add_distrib]
        rw [add_comm]
      rw [hadd, zmod2Sign_add]
    simp_rw [← hexpand]
    rw [hsum_err]
    by_cases h0 : err = 0
    · have h1 : ∀ i : Fin q, binIP (A i).1 p.1 + binIP (A i).2 p.2 = t i := herr_iff.mpr h0
      simp only [h0, h1, implies_true, ↓reduceIte]
      have hne : (2 : ℝ) ^ q ≠ 0 := by positivity
      field_simp
    · have h1 : ¬ ∀ i : Fin q, binIP (A i).1 p.1 + binIP (A i).2 p.2 = t i :=
        fun h => h0 (herr_iff.mp h)
      simp [h0, h1]
  -- Part 1: Character expansion bound on `P_hit`!
  have hP_char : P_hit ≤ (1 + ((2 : ℝ) ^ q - 1) / ((2 : ℝ) ^ B - 1)) / (2 : ℝ) ^ q := by
    have hP_eq :
        P_hit = (1 / (2 : ℝ) ^ q) *
          ∑ c : Fin q → ZMod 2,
            zmod2Sign (binIP c t) *
              ((∑ p ∈ ipFiber B b,
                zmod2Sign (binIP (∑ i : Fin q, c i • (A i).1) p.1 +
                           binIP (∑ i : Fin q, c i • (A i).2) p.2)) / ((ipFiber B b).card : ℝ)) := by
      dsimp [P_hit, hitCount]
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hind_eq]
      rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hP_eq,
      show (1 + ((2 : ℝ) ^ q - 1) / ((2 : ℝ) ^ B - 1)) / (2 : ℝ) ^ q =
          (1 / (2 : ℝ) ^ q) * (1 + ((2 : ℝ) ^ q - 1) / ((2 : ℝ) ^ B - 1)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin q → ZMod 2))]
    have h0term :
        zmod2Sign (binIP (0 : Fin q → ZMod 2) t) *
          ((∑ p ∈ ipFiber B b,
            zmod2Sign (binIP (∑ i : Fin q, (0 : ZMod 2) • (A i).1) p.1 +
                       binIP (∑ i : Fin q, (0 : ZMod 2) • (A i).2) p.2)) / ((ipFiber B b).card : ℝ)) = 1 := by
      have hzero_ip : ∀ x : Fin B → ZMod 2, binIP 0 x = 0 := fun x => by simp [binIP]
      have hzero_ipq : binIP (0 : Fin q → ZMod 2) t = 0 := by simp [binIP]
      simp only [zero_smul, Finset.sum_const_zero, hzero_ip, hzero_ipq, add_zero, zmod2Sign_zero,
        one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact div_self (ne_of_gt hfib_pos)
    simp only [Pi.zero_apply]
    rw [h0term]
    refine add_le_add le_rfl ?_
    have hrest_le :
        (∑ c ∈ Finset.univ.erase (0 : Fin q → ZMod 2),
          zmod2Sign (binIP c t) *
            ((∑ p ∈ ipFiber B b,
              zmod2Sign (binIP (∑ i : Fin q, c i • (A i).1) p.1 +
                         binIP (∑ i : Fin q, c i • (A i).2) p.2)) / ((ipFiber B b).card : ℝ))) ≤
        ∑ _c ∈ Finset.univ.erase (0 : Fin q → ZMod 2), (1 / ((2 : ℝ) ^ B - 1)) := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hcne : c ≠ 0 := Finset.ne_of_mem_erase hc
      have hcomb_ne : (∑ i : Fin q, c i • (A i).1, ∑ i : Fin q, c i • (A i).2) ≠ (0, 0) := by
        intro h0
        have hsum0 : ∑ i : Fin q, c i • A i = 0 := by
          have hf : (∑ i : Fin q, c i • A i).1 = 0 := by
            simpa [Prod.fst_sum] using congrArg Prod.fst h0
          have hs : (∑ i : Fin q, c i • A i).2 = 0 := by
            simpa [Prod.snd_sum] using congrArg Prod.snd h0
          exact Prod.ext hf hs
        exact hcne (funext ((Fintype.linearIndependent_iff.mp hli) c hsum0))
      have hmean := signed_ip_char_mean_le hB b _ _ hcomb_ne
      calc
        zmod2Sign (binIP c t) * _
          ≤ |zmod2Sign (binIP c t) * _| := le_abs_self _
        _ = |zmod2Sign (binIP c t)| * |_| := abs_mul _ _
        _ = |_| := by rw [abs_zmod2Sign, one_mul]
        _ ≤ 1 / ((2 : ℝ) ^ B - 1) := hmean.1.trans_le hmean.2
    calc
      _ ≤ ∑ _c ∈ Finset.univ.erase (0 : Fin q → ZMod 2), (1 / ((2 : ℝ) ^ B - 1)) := hrest_le
      _ = (((Finset.univ.erase (0 : Fin q → ZMod 2)).card : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ B - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 : ℝ) ^ q - 1) / ((2 : ℝ) ^ B - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, ZMod.card 2, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow,
            Nat.cast_ofNat, Nat.cast_one]
          ring
  -- Part 2: Conditioning bound on `P_hit` (`hitCount ≤ totalSolutions = 2^{2B - q}`!).
  have hP_cond : P_hit ≤ (2 / (1 - (2 : ℝ) ^ (-(B : ℤ)))) / (2 : ℝ) ^ q := by
    have htotal_sol :
        ((Finset.univ.filter (fun p : (Fin B → ZMod 2) × (Fin B → ZMod 2) =>
          ∀ i : Fin q, binIP (A i).1 p.1 + binIP (A i).2 p.2 = t i)).card : ℝ) =
        (2 : ℝ) ^ (2 * B) / (2 : ℝ) ^ q := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hind_eq]
      rw [← Finset.mul_sum, Finset.sum_comm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin q → ZMod 2))]
      have h0sum :
          (∑ _p : (Fin B → ZMod 2) × (Fin B → ZMod 2),
            zmod2Sign (binIP (0 : Fin q → ZMod 2) t) *
              zmod2Sign (binIP (∑ i : Fin q, (0 : ZMod 2) • (A i).1) _p.1 +
                         binIP (∑ i : Fin q, (0 : ZMod 2) • (A i).2) _p.2)) = (2 : ℝ) ^ (2 * B) := by
        have hzero_ip : ∀ x : Fin B → ZMod 2, binIP 0 x = 0 := fun x => by simp [binIP]
        have hzero_ipq : binIP (0 : Fin q → ZMod 2) t = 0 := by simp [binIP]
        simp only [zero_smul, Finset.sum_const_zero, hzero_ip, hzero_ipq, add_zero, zmod2Sign_zero,
          mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, ZMod.card 2, nsmul_eq_mul]
        push_cast; rw [← pow_add, two_mul]
      have hrest0 :
          (∑ c ∈ Finset.univ.erase (0 : Fin q → ZMod 2),
            ∑ p : (Fin B → ZMod 2) × (Fin B → ZMod 2),
              zmod2Sign (binIP c t) *
                zmod2Sign (binIP (∑ i : Fin q, c i • (A i).1) p.1 +
                           binIP (∑ i : Fin q, c i • (A i).2) p.2)) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hcne : c ≠ 0 := Finset.ne_of_mem_erase hc
        have hcomb_ne : (∑ i : Fin q, c i • (A i).1, ∑ i : Fin q, c i • (A i).2) ≠ (0, 0) := by
          intro h0
          have hsum0 : ∑ i : Fin q, c i • A i = 0 :=
            Prod.ext (by simpa [Prod.fst_sum] using congrArg Prod.fst h0)
              (by simpa [Prod.snd_sum] using congrArg Prod.snd h0)
          exact hcne (funext ((Fintype.linearIndependent_iff.mp hli) c hsum0))
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        simp_rw [zmod2Sign_add, ← Finset.mul_sum, ← Finset.sum_mul, sum_zmod2Sign_binIP]
        by_cases h1 : (∑ i : Fin q, c i • (A i).1) = 0
        · have h2 : (∑ i : Fin q, c i • (A i).2) ≠ 0 := fun h2 => hcomb_ne (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
      simp only [Pi.zero_apply]
      rw [h0sum, hrest0, add_zero]; ring
    have hhit_le : (hitCount : ℝ) ≤ (2 : ℝ) ^ (2 * B) / (2 : ℝ) ^ q := by
      rw [← htotal_sol]
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_univ (ipFiber B b)))
    have hfib_ge : (2 : ℝ) ^ (2 * B) * ((1 - (2 : ℝ) ^ (-(B : ℤ))) / 2) ≤ ((ipFiber B b).card : ℝ) := by
      rw [card_ipFiber hB b, zpow_neg, zpow_natCast]
      have hden_ge : (2 : ℝ) ^ B - 1 ≤ (2 : ℝ) ^ B + zmod2Sign b := by
        have hz_ge : (-1 : ℝ) ≤ zmod2Sign b := by
          rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num [zmod2Sign_zero, zmod2Sign_one]
        linarith
      have hpow : (2 : ℝ) ^ (2 * B) * ((1 - ((2 : ℝ) ^ B)⁻¹) / 2) =
          (2 : ℝ) ^ (B - 1) * ((2 : ℝ) ^ B - 1) := by
        have h2B_eq : (2 : ℝ) ^ B = 2 * (2 : ℝ) ^ (B - 1) := by
          conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ]
          ring
        have h22B : (2 : ℝ) ^ (2 * B) = (2 : ℝ) ^ B * (2 : ℝ) ^ B := by rw [two_mul, pow_add]
        have hne : (2 : ℝ) ^ B ≠ 0 := by positivity
        rw [h22B]; field_simp; rw [h2B_eq]; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-(B : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      have : ((2 : ℝ) ^ B)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2B_ge2
      linarith
    calc
      P_hit = (hitCount : ℝ) / ((ipFiber B b).card : ℝ) := rfl
      _ ≤ ((2 : ℝ) ^ (2 * B) / (2 : ℝ) ^ q) /
            ((2 : ℝ) ^ (2 * B) * ((1 - (2 : ℝ) ^ (-(B : ℤ))) / 2)) :=
          div_le_div₀ (by positivity) hhit_le (by positivity) hfib_ge
      _ = (2 / (1 - (2 : ℝ) ^ (-(B : ℤ)))) / (2 : ℝ) ^ q := by
          have hne1 : (2 : ℝ) ^ (2 * B) ≠ 0 := by positivity
          have hne2 : 1 - (2 : ℝ) ^ (-(B : ℤ)) ≠ 0 := ne_of_gt h1sub_pos
          have hne3 : (2 : ℝ) ^ q ≠ 0 := by positivity
          field_simp
  exact ⟨hP_char, hP_cond⟩

/-- **Alarm-Event Formal Uniform Probability Contraction (`93S` §5 line 100):**
If `(1 - 3^{-k}) * 2^{ε (k + 1)} ≤ 2^{-3^{-k}}`, then `t` independent width-`k` misses have
density-boosted formal probability `(1 - 3^{-k})^t * 2^{ε (k + 1) t} ≤ 2^{-t / 3^k}`. -/
theorem alarm_event_prob_contraction {k t : ℕ} {ε : ℝ}
    (hstep : (1 - (3 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ (ε * ((k + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(1 / (3 : ℝ) ^ k))) :
    (1 - (3 : ℝ)⁻¹ ^ k) ^ t * (2 : ℝ) ^ (ε * (((k + 1) * t : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(t : ℝ) / (3 : ℝ) ^ k) := by
  have h1nn : 0 ≤ 1 - (3 : ℝ)⁻¹ ^ k := by
    have : ((3 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hbase_nn : 0 ≤ (1 - (3 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ (ε * ((k + 1 : ℕ) : ℝ)) := by positivity
  have hpow := pow_le_pow_left₀ hbase_nn hstep t
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (ε * ((k + 1 : ℕ) : ℝ))) t,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / (3 : ℝ) ^ k))) t,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
  have hexpL : ε * ((k + 1 : ℕ) : ℝ) * (t : ℝ) = ε * (((k + 1) * t : ℕ) : ℝ) := by push_cast; ring
  have hexpR : -(1 / (3 : ℝ) ^ k) * (t : ℝ) = -(t : ℝ) / (3 : ℝ) ^ k := by ring
  rwa [hexpL, hexpR] at hpow

/-- **Tower-Averaging Alarm-Score Expectation Bound (`93S` §5 line 101):**
Given alarm events `e ∈ E` with spaces `J_e`, base subspaces `U ≤ W`, query subspace `Q`,
formal uniform event probabilities obeying the tower law `∑_y p_unif_ext(y) * P_e(y) = P_e(y₀)`,
and actual extension law `p_act(y) ≤ 4 * 2^{ε * d(J_e ⊓ Q ⊓ W | J_e ⊓ Q ⊓ U)} * p_unif_ext(y)`,
the normalized alarm score `f_B(Q) = (1 / Z₀) * ∑_{e ∈ E} P_e * 2^{ε d(J_e | Q)}` satisfies
`𝔼_{p_act} [f_B(Q ⊓ W)] ≤ 4 * f_B(Q ⊓ U)`! -/
theorem alarm_score_tower_expectation {K₂ V₂ K₃ V₃ : Type*}
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    [Field K₃] [AddCommGroup V₃] [Module K₃ V₃] [Module.Finite K₃ V₃]
    {E Ω : Type*} [Fintype Ω] (events : Finset E)
    (J : E → ProdLattice K₂ V₂ K₃ V₃) (U W Q : ProdLattice K₂ V₂ K₃ V₃) (hUW : U ≤ W)
    {ε Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    (p_act : Ω → ℝ) (p_unif_ext : E → Ω → ℝ)
    (P_base : E → ℝ) (P_ext : E → Ω → ℝ)
    (hP_ext_nn : ∀ e ∈ events, ∀ ω, 0 ≤ P_ext e ω)
    (htower : ∀ e ∈ events, ∑ ω : Ω, p_unif_ext e ω * P_ext e ω = P_base e)
    (hdens : ∀ e ∈ events, ∀ ω : Ω,
      p_act ω ≤ 4 * (2 : ℝ) ^ (ε * (relDim (J e ⊓ (Q ⊓ W)) (Q ⊓ U) : ℝ)) * p_unif_ext e ω) :
    let f_base : ℝ := (1 / Z₀) * ∑ e ∈ events, P_base e * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ U) : ℝ))
    let f_ext : Ω → ℝ := fun ω =>
      (1 / Z₀) * ∑ e ∈ events, P_ext e ω * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ W) : ℝ))
    ∑ ω : Ω, p_act ω * f_ext ω ≤ 4 * f_base := by
  intro f_base f_ext
  -- Relative dimension identity: `d(J_e | Q ⊓ U) = d(J_e ⊓ Q ⊓ W | Q ⊓ U) + d(J_e | Q ⊓ W)`.
  have hdim_split : ∀ e : E,
      relDim (J e) (Q ⊓ U) = relDim (J e ⊓ (Q ⊓ W)) (Q ⊓ U) + relDim (J e) (Q ⊓ W) := by
    intro e
    exact relDim_two_step_split (inf_le_inf_left Q hUW) (J e)
  -- Swap sums over `ω` and `e` and bound termwise!
  have hswap :
      ∑ ω : Ω, p_act ω * f_ext ω =
        (1 / Z₀) * ∑ e ∈ events,
          (∑ ω : Ω, p_act ω * P_ext e ω) * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ W) : ℝ)) := by
    dsimp [f_ext]
    calc
      ∑ ω : Ω, p_act ω * ((1 / Z₀) * ∑ e ∈ events, P_ext e ω * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ W) : ℝ)))
        = (1 / Z₀) * ∑ ω : Ω, ∑ e ∈ events,
            p_act ω * P_ext e ω * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ W) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [← mul_assoc, mul_comm (p_act ω), mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun e _ => by ring
      _ = (1 / Z₀) * ∑ e ∈ events, ∑ ω : Ω,
            p_act ω * P_ext e ω * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ W) : ℝ)) := by
            congr 1; exact Finset.sum_comm
      _ = (1 / Z₀) * ∑ e ∈ events,
            (∑ ω : Ω, p_act ω * P_ext e ω) * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ W) : ℝ)) := by
            congr 1; refine Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]
  have hRHS :
      4 * f_base = (1 / Z₀) * ∑ e ∈ events,
        4 * P_base e * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ U) : ℝ)) := by
    dsimp [f_base]
    rw [← mul_assoc, mul_comm 4, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hRHS]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) (by positivity)
  have hinner :
      (∑ ω : Ω, p_act ω * P_ext e ω) ≤
        4 * (2 : ℝ) ^ (ε * (relDim (J e ⊓ (Q ⊓ W)) (Q ⊓ U) : ℝ)) * P_base e := by
    calc
      ∑ ω : Ω, p_act ω * P_ext e ω
        ≤ ∑ ω : Ω, (4 * (2 : ℝ) ^ (ε * (relDim (J e ⊓ (Q ⊓ W)) (Q ⊓ U) : ℝ)) * p_unif_ext e ω) *
            P_ext e ω :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (hdens e he ω) (hP_ext_nn e he ω)
      _ = 4 * (2 : ℝ) ^ (ε * (relDim (J e ⊓ (Q ⊓ W)) (Q ⊓ U) : ℝ)) *
            ∑ ω : Ω, p_unif_ext e ω * P_ext e ω := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
      _ = 4 * (2 : ℝ) ^ (ε * (relDim (J e ⊓ (Q ⊓ W)) (Q ⊓ U) : ℝ)) * P_base e := by
            rw [htower e he]
  calc
    (∑ ω : Ω, p_act ω * P_ext e ω) * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ W) : ℝ))
      ≤ (4 * (2 : ℝ) ^ (ε * (relDim (J e ⊓ (Q ⊓ W)) (Q ⊓ U) : ℝ)) * P_base e) *
          (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ W) : ℝ)) :=
          mul_le_mul_of_nonneg_right hinner (by positivity)
    _ = 4 * P_base e *
          ((2 : ℝ) ^ (ε * (relDim (J e ⊓ (Q ⊓ W)) (Q ⊓ U) : ℝ)) *
           (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ W) : ℝ))) := by ring
    _ = 4 * P_base e * (2 : ℝ) ^ (ε * (relDim (J e) (Q ⊓ U) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hdim_split e]
          congr 2; push_cast; ring

end InnerProductDensityEngine

end AlarmScoreWalkAndDensity

/-! ## Section 3: `ℤ/6ℤ` Entropic Marton/PFR Inverse, Matroid Supermartingale & Constant-`T` Master Scaling (`93S` §6) -/

section EntropicPFRAndConstTBoolean

/-! ### 3A. Self-Contained Finite Shannon Entropy & KL Divergence Library -/

/-- Finite discrete probability distribution on a `Fintype α`. -/
structure FinDist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ a, 0 ≤ pmf a
  sum_eq_one : ∑ a : α, pmf a = 1

namespace FinDist

theorem ext {α : Type*} [Fintype α] {P Q : FinDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr 1; exact funext h

theorem pmf_le_one {α : Type*} [Fintype α] (P : FinDist α) (a : α) : P.pmf a ≤ 1 := by
  rw [← P.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ a)

/-- Support of a finite probability distribution: `{ a | P.pmf a ≠ 0 }`. -/
noncomputable def supp {α : Type*} [Fintype α] (P : FinDist α) : Finset α := by
  classical exact Finset.univ.filter (fun a => P.pmf a ≠ 0)

theorem mem_supp_iff {α : Type*} [Fintype α] (P : FinDist α) (a : α) :
    a ∈ P.supp ↔ P.pmf a ≠ 0 := by
  classical simp [supp]

theorem pmf_pos_of_mem_supp {α : Type*} [Fintype α] (P : FinDist α) {a : α} (ha : a ∈ P.supp) :
    0 < P.pmf a :=
  lt_of_le_of_ne (P.nonneg a) (Ne.symm ((P.mem_supp_iff a).mp ha))

theorem mem_supp_of_pos {α : Type*} [Fintype α] (P : FinDist α) {a : α} (ha : 0 < P.pmf a) :
    a ∈ P.supp :=
  (P.mem_supp_iff a).mpr (ne_of_gt ha)

theorem sum_supp_eq_one {α : Type*} [Fintype α] (P : FinDist α) :
    ∑ a ∈ P.supp, P.pmf a = 1 := by
  rw [← P.sum_eq_one]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
  by_contra hne
  exact ha ((P.mem_supp_iff a).mpr hne)

theorem supp_nonempty {α : Type*} [Fintype α] (P : FinDist α) : P.supp.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have h1 := P.sum_supp_eq_one
  rw [hempty, Finset.sum_empty] at h1
  linarith

/-- Uniform distribution on a nonempty `Finset S`. -/
noncomputable def uniform {α : Type*} [Fintype α] (S : Finset α) (hS : S.Nonempty) : FinDist α where
  pmf a := by classical exact if a ∈ S then 1 / (S.card : ℝ) else 0
  nonneg a := by
    classical
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    classical
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have hpos : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
    field_simp

theorem uniform_pmf {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (a : α) :
    (uniform S hS).pmf a = if a ∈ S then 1 / (S.card : ℝ) else 0 := by
  classical
  unfold uniform
  dsimp only
  by_cases ha : a ∈ S <;> simp [ha]

private lemma sum_fiberwise_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (g : α → ℝ) :
    (∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), g a) = ∑ a : α, g a := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- Pushforward distribution `f_* P`. -/
def map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : FinDist α) : FinDist β where
  pmf b := ∑ a ∈ Finset.univ.filter (fun a => f a = b), P.pmf a
  nonneg b := Finset.sum_nonneg fun a _ => P.nonneg a
  sum_eq_one := by
    rw [sum_fiberwise_univ, P.sum_eq_one]

theorem map_id {α : Type*} [Fintype α] [DecidableEq α] (P : FinDist α) :
    P.map id = P := by
  apply ext; intro a
  simp only [map, id_eq]
  rw [Finset.sum_filter]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem map_comp' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (g : β → γ) (f : α → β) (P : FinDist α) :
    (P.map f).map g = P.map (g ∘ f) := by
  apply ext; intro c
  simp only [map, Function.comp_apply, Finset.sum_filter]
  have hpush :
      (∑ b : β, if g b = c then ∑ a : α, (if f a = b then P.pmf a else 0) else 0) =
        ∑ b : β, ∑ a : α, (if g b = c then (if f a = b then P.pmf a else 0) else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [hpush, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne
    have hne' : f a ≠ b := hne.symm
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ (f a)) h

theorem map_pmf_of_inj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (P : FinDist α) (a : α) :
    (P.map f).pmf (f a) = P.pmf a := by
  simp only [map, Finset.sum_filter]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hne
    have : f x ≠ f a := fun h => hne (hf h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem map_pmf_eq_zero_of_not_mem_range {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : FinDist α) {b : β} (hb : b ∉ Set.range f) :
    (P.map f).pmf b = 0 := by
  simp only [map, Finset.sum_filter]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hne : f a ≠ b := fun h => hb ⟨a, h⟩
  simp [hne]

theorem map_equiv_pmf {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : FinDist α) (b : β) :
    (P.map e).pmf b = P.pmf (e.symm b) := by
  have h := map_pmf_of_inj e.injective P (e.symm b)
  simpa using h

/-- Independent product distribution `P × Q`. -/
def prod {α β : Type*} [Fintype α] [Fintype β] (P : FinDist α) (Q : FinDist β) :
    FinDist (α × β) where
  pmf p := P.pmf p.1 * Q.pmf p.2
  nonneg p := mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_eq_one, mul_one, P.sum_eq_one]

/-- First marginal of a joint distribution `J : FinDist (α × β)`. -/
def fst {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) : FinDist α where
  pmf a := ∑ b : β, J.pmf (a, b)
  nonneg a := Finset.sum_nonneg fun b _ => J.nonneg (a, b)
  sum_eq_one := by rw [← Fintype.sum_prod_type, J.sum_eq_one]

/-- Second marginal of a joint distribution `J : FinDist (α × β)`. -/
def snd {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) : FinDist β where
  pmf b := ∑ a : α, J.pmf (a, b)
  nonneg b := Finset.sum_nonneg fun a _ => J.nonneg (a, b)
  sum_eq_one := by rw [← Fintype.sum_prod_type_right, J.sum_eq_one]

theorem fst_eq_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (J : FinDist (α × β)) :
    J.fst = J.map Prod.fst := by
  apply ext; intro a
  simp only [fst, map, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem snd_eq_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (J : FinDist (α × β)) :
    J.snd = J.map Prod.snd := by
  apply ext; intro b
  simp only [snd, map, Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b]
  · simp
  · intro y _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ b) h

theorem prod_fst {α β : Type*} [Fintype α] [Fintype β] (P : FinDist α) (Q : FinDist β) :
    (P.prod Q).fst = P := by
  apply ext; intro a
  simp only [fst, prod, ← Finset.mul_sum, Q.sum_eq_one, mul_one]

theorem prod_snd {α β : Type*} [Fintype α] [Fintype β] (P : FinDist α) (Q : FinDist β) :
    (P.prod Q).snd = Q := by
  apply ext; intro b
  simp only [snd, prod, ← Finset.sum_mul, P.sum_eq_one, one_mul]

/-- Swapped joint distribution `(Y, X)`. -/
def swap {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) : FinDist (β × α) where
  pmf p := J.pmf (p.2, p.1)
  nonneg p := J.nonneg (p.2, p.1)
  sum_eq_one := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_prod_type_right, J.sum_eq_one]

theorem swap_fst {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    J.swap.fst = J.snd := rfl

theorem swap_snd {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    J.swap.snd = J.fst := rfl

theorem pmf_eq_zero_of_snd_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (J : FinDist (α × β)) {a : α} {b : β} (hb : J.snd.pmf b = 0) :
    J.pmf (a, b) = 0 := by
  have hle : J.pmf (a, b) ≤ J.snd.pmf b :=
    Finset.single_le_sum (f := fun x => J.pmf (x, b)) (fun x _ => J.nonneg (x, b)) (Finset.mem_univ a)
  linarith [J.nonneg (a, b)]

theorem pmf_eq_zero_of_fst_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (J : FinDist (α × β)) {a : α} {b : β} (ha : J.fst.pmf a = 0) :
    J.pmf (a, b) = 0 := by
  have hle : J.pmf (a, b) ≤ J.fst.pmf a :=
    Finset.single_le_sum (f := fun y => J.pmf (a, y)) (fun y _ => J.nonneg (a, y)) (Finset.mem_univ b)
  linarith [J.nonneg (a, b)]

/-- Conditional distribution `X | (Y = b)` when `J.snd.pmf b > 0`. -/
noncomputable def condOnSnd {α β : Type*} [Fintype α] [Fintype β]
    (J : FinDist (α × β)) (b : β) (hb : 0 < J.snd.pmf b) : FinDist α where
  pmf a := J.pmf (a, b) / J.snd.pmf b
  nonneg a := div_nonneg (J.nonneg (a, b)) (le_of_lt hb)
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hb)

/-- Conditionally i.i.d. copy `(U, U', V)` given `V` from a joint law `J` of `(U, V)`. -/
noncomputable def condCopy {α β : Type*} [Fintype α] [Fintype β]
    (J : FinDist (α × β)) : FinDist ((α × α) × β) where
  pmf t := if J.snd.pmf t.2 = 0 then 0 else J.pmf (t.1.1, t.2) * J.pmf (t.1.2, t.2) / J.snd.pmf t.2
  nonneg t := by
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (J.nonneg _) (J.nonneg _)) (J.snd.nonneg t.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ b : β,
        (∑ p : α × α, if J.snd.pmf b = 0 then 0 else J.pmf (p.1, b) * J.pmf (p.2, b) / J.snd.pmf b) =
        J.snd.pmf b := by
      intro b
      by_cases hb : J.snd.pmf b = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        rw [← Finset.sum_div, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        have h1 : (∑ a₁ : α, J.pmf (a₁, b) * ∑ a₂ : α, J.pmf (a₂, b)) = J.snd.pmf b * J.snd.pmf b := by
          rw [← Finset.sum_mul]; rfl
        rw [h1]
        field_simp
    simp_rw [hinner]
    exact J.snd.sum_eq_one

theorem condCopy_snd {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    J.condCopy.snd = J.snd := by
  apply ext; intro b
  change (∑ p : α × α, if J.snd.pmf b = 0 then 0 else J.pmf (p.1, b) * J.pmf (p.2, b) / J.snd.pmf b) =
    J.snd.pmf b
  by_cases hb : J.snd.pmf b = 0
  · simp only [hb, ↓reduceIte, Finset.sum_const_zero]
  · simp only [hb, ↓reduceIte]
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h1 : (∑ a₁ : α, J.pmf (a₁, b) * ∑ a₂ : α, J.pmf (a₂, b)) = J.snd.pmf b * J.snd.pmf b := by
      rw [← Finset.sum_mul]; rfl
    rw [h1]
    field_simp

theorem condCopy_condOnSnd {α β : Type*} [Fintype α] [Fintype β]
    (J : FinDist (α × β)) (b : β) (hb : 0 < J.snd.pmf b) :
    J.condCopy.condOnSnd b (by rw [condCopy_snd]; exact hb) =
      (J.condOnSnd b hb).prod (J.condOnSnd b hb) := by
  apply ext; intro ⟨a₁, a₂⟩
  have hne : J.snd.pmf b ≠ 0 := ne_of_gt hb
  change (if J.snd.pmf b = 0 then 0 else J.pmf (a₁, b) * J.pmf (a₂, b) / J.snd.pmf b) /
      J.condCopy.snd.pmf b = (J.pmf (a₁, b) / J.snd.pmf b) * (J.pmf (a₂, b) / J.snd.pmf b)
  rw [condCopy_snd]
  simp only [hne, ↓reduceIte]
  field_simp

/-- Independent finite-indexed product distribution `∏ i, P i` on `(ι → α)`. -/
def piProd {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (P : ι → FinDist α) : FinDist (ι → α) where
  pmf f := ∏ i : ι, (P i).pmf (f i)
  nonneg f := Finset.prod_nonneg fun i _ => (P i).nonneg (f i)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i a => (P i).pmf a)]
    simp only [FinDist.sum_eq_one, Finset.prod_const_one]

theorem piProd_map_coordwise {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq β]
    (P : ι → FinDist α) (g : ι → α → β) :
    (piProd P).map (fun f i => g i (f i)) = piProd (fun i => (P i).map (g i)) := by
  apply ext; intro y
  simp only [map, piProd, Finset.sum_filter]
  have hterm : ∀ f : ι → α,
      (if (fun i => g i (f i)) = y then ∏ i : ι, (P i).pmf (f i) else 0) =
        ∏ i : ι, (if g i (f i) = y i then (P i).pmf (f i) else 0) := by
    intro f
    by_cases h : (fun i => g i (f i)) = y
    · simp only [h, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : g i (f i) = y i := congrFun h i
      simp [hi]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : ι, g i (f i) ≠ y i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i a => if g i a = y i then (P i).pmf a else 0)]

theorem piProd_proj {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (Q : ι → FinDist α) (j₀ : ι) :
    (piProd Q).map (fun F => F j₀) = Q j₀ := by
  apply ext; intro a
  simp only [map, piProd, Finset.sum_filter]
  have hterm : ∀ F : ι → α,
      (if F j₀ = a then ∏ i : ι, (Q i).pmf (F i) else 0) =
        ∏ i : ι, (if i = j₀ then (if F i = a then (Q i).pmf (F i) else 0) else (Q i).pmf (F i)) := by
    intro F
    by_cases hF : F j₀ = a
    · simp only [hF, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = j₀
      · subst hi; simp [hF]
      · simp [hi]
    · simp only [hF, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hF])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (x : α) => if i = j₀ then (if x = a then (Q i).pmf x else 0) else (Q i).pmf x)]
  rw [Finset.prod_eq_single j₀]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro i _ hne
    simp only [hne, ↓reduceIte, (Q i).sum_eq_one]
  · intro h; exact absurd (Finset.mem_univ j₀) h

end FinDist

/-- Single base-2 entropy term `p ↦ -p log₂ p` (with `0 ↦ 0`). -/
noncomputable def entTerm (p : ℝ) : ℝ :=
  if p = 0 then 0 else -p * Real.logb 2 p

theorem entTerm_zero : entTerm 0 = 0 := by simp [entTerm]
theorem entTerm_one : entTerm 1 = 0 := by simp [entTerm]

theorem entTerm_eq (p : ℝ) : entTerm p = -(p * Real.log p) / Real.log 2 := by
  unfold entTerm
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte, Real.logb]
    ring

theorem continuous_entTerm : Continuous entTerm := by
  have heq : entTerm = fun p => -(p * Real.log p) / Real.log 2 := funext entTerm_eq
  rw [heq]
  exact Real.continuous_mul_log.neg.div_const (Real.log 2)

theorem entTerm_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ entTerm p := by
  unfold entTerm
  by_cases h0 : p = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
    have hlog_le : Real.logb 2 p ≤ 0 := Real.logb_nonpos (by norm_num) hp0 hp1
    nlinarith

theorem entTerm_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    entTerm (p * q) = p * entTerm q + q * entTerm p := by
  by_cases hp0 : p = 0
  · simp [hp0, entTerm_zero]
  · by_cases hq0 : q = 0
    · simp [hq0, entTerm_zero]
    · have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have hpq0 : p * q ≠ 0 := mul_ne_zero hp0 hq0
      unfold entTerm
      simp only [hp0, hq0, hpq0, ↓reduceIte]
      rw [Real.logb_mul hp0 hq0]
      ring

/-- Base-2 Shannon entropy `H(P) = ∑ a, -P(a) log₂ P(a)`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (P : FinDist α) : ℝ :=
  ∑ a : α, entTerm (P.pmf a)

theorem shannonEntropy_nonneg {α : Type*} [Fintype α] (P : FinDist α) :
    0 ≤ shannonEntropy P :=
  Finset.sum_nonneg fun a _ => entTerm_nonneg (P.nonneg a) (P.pmf_le_one a)

theorem shannonEntropy_uniform {α : Type*} [Fintype α] (S : Finset α) (hS : S.Nonempty) :
    shannonEntropy (FinDist.uniform S hS) = Real.logb 2 (S.card : ℝ) := by
  classical
  unfold shannonEntropy
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hterm : ∀ a : α, entTerm ((FinDist.uniform S hS).pmf a) =
      if a ∈ S then Real.logb 2 (S.card : ℝ) / (S.card : ℝ) else 0 := by
    intro a
    rw [FinDist.uniform_pmf]
    split_ifs with ha
    · unfold entTerm
      have hne : (1 / (S.card : ℝ)) ≠ 0 := by positivity
      simp only [hne, ↓reduceIte]
      rw [one_div, Real.logb_inv]
      ring
    · exact entTerm_zero
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Absolute continuity `P ≪ Q` on finite alphabets. -/
def AbsCont {α : Type*} [Fintype α] (P Q : FinDist α) : Prop :=
  ∀ a : α, P.pmf a ≠ 0 → Q.pmf a ≠ 0

/-- Base-2 Kullback-Leibler divergence `D(P ‖ Q) = ∑_{P(a) > 0} P(a) log₂ (P(a) / Q(a))`. -/
noncomputable def klDiv {α : Type*} [Fintype α] (P Q : FinDist α) : ℝ :=
  ∑ a : α, if P.pmf a = 0 then 0 else P.pmf a * Real.logb 2 (P.pmf a / Q.pmf a)

/-- **Gibbs' Inequality (`D(P ‖ Q) ≥ 0`) with Exact Equality Characterization (`93S` §6 line 107):**
For `P ≪ Q`, `klDiv P Q ≥ 0`, and `klDiv P Q = 0 ↔ P = Q`. -/
theorem klDiv_nonneg_and_eq_zero_iff {α : Type*} [Fintype α] {P Q : FinDist α}
    (hAC : AbsCont P Q) :
    0 ≤ klDiv P Q ∧ (klDiv P Q = 0 ↔ P = Q) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Express `klDiv P Q * log 2` as `∑ a, g a` where each `g a ≥ P.pmf a - Q.pmf a` (strict unless `P a = Q a`).
  have hterm_ge : ∀ a : α,
      (if P.pmf a = 0 then (0 : ℝ) else P.pmf a * Real.log (P.pmf a / Q.pmf a)) ≥
        if P.pmf a = 0 then 0 else P.pmf a - Q.pmf a := by
    intro a
    by_cases hp0 : P.pmf a = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceIte]
      have hppos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hp0)
      have hqpos : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) (Ne.symm (hAC a hp0))
      have hlog : Real.log (Q.pmf a / P.pmf a) ≤ Q.pmf a / P.pmf a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqpos hppos)
      have hinv : Real.log (P.pmf a / Q.pmf a) = -Real.log (Q.pmf a / P.pmf a) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have hmul : P.pmf a * (Q.pmf a / P.pmf a - 1) = Q.pmf a - P.pmf a := by
        have : P.pmf a ≠ 0 := ne_of_gt hppos; field_simp
      nlinarith [mul_le_mul_of_nonneg_left hlog (le_of_lt hppos)]
  have hscale :
      klDiv P Q * Real.log 2 =
        ∑ a : α, if P.pmf a = 0 then (0 : ℝ) else P.pmf a * Real.log (P.pmf a / Q.pmf a) := by
    unfold klDiv
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with hp0
    · simp
    · simp only [Real.logb]
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
      field_simp
  have hsum_diff_nn : 0 ≤ ∑ a : α, if P.pmf a = 0 then (0 : ℝ) else P.pmf a - Q.pmf a := by
    have hPsum : (∑ a : α, if P.pmf a = 0 then (0 : ℝ) else P.pmf a) = 1 := by
      rw [← P.sum_eq_one]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h0
      · exact h0.symm
      · rfl
    have hQle : (∑ a : α, if P.pmf a = 0 then (0 : ℝ) else Q.pmf a) ≤ 1 := by
      rw [← Q.sum_eq_one]
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs
      · exact Q.nonneg a
      · exact le_rfl
    have hsplit :
        (∑ a : α, if P.pmf a = 0 then (0 : ℝ) else P.pmf a - Q.pmf a) =
          (∑ a : α, if P.pmf a = 0 then (0 : ℝ) else P.pmf a) -
          (∑ a : α, if P.pmf a = 0 then (0 : ℝ) else Q.pmf a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    linarith
  have hkl_mul_nn : 0 ≤ klDiv P Q * Real.log 2 := by
    rw [hscale]
    exact hsum_diff_nn.trans (Finset.sum_le_sum fun a _ => hterm_ge a)
  have hkl_nn : 0 ≤ klDiv P Q := by nlinarith
  refine ⟨hkl_nn, ?_⟩
  constructor
  · intro hkl0
    have hzero : klDiv P Q * Real.log 2 = 0 := by rw [hkl0, zero_mul]
    -- Every term with `P.pmf a ≠ 0` must have equality `P.pmf a = Q.pmf a`!
    have hEqOnSupp : ∀ a : α, P.pmf a ≠ 0 → P.pmf a = Q.pmf a := by
      intro a hp0
      by_contra hne
      have hppos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hp0)
      have hqpos : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) (Ne.symm (hAC a hp0))
      have hratio_ne : Q.pmf a / P.pmf a ≠ 1 := by
        intro h1
        have : Q.pmf a = P.pmf a := (div_eq_one_iff_eq (ne_of_gt hppos)).mp h1
        exact hne this.symm
      have hstrict_log : Real.log (Q.pmf a / P.pmf a) < Q.pmf a / P.pmf a - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hqpos hppos) hratio_ne
      have hinv : Real.log (P.pmf a / Q.pmf a) = -Real.log (Q.pmf a / P.pmf a) := by
        rw [← Real.log_inv, inv_div]
      have hmul : P.pmf a * (Q.pmf a / P.pmf a - 1) = Q.pmf a - P.pmf a := by
        have : P.pmf a ≠ 0 := ne_of_gt hppos; field_simp
      have hstrict_a :
          (if P.pmf a = 0 then (0 : ℝ) else P.pmf a - Q.pmf a) <
          (if P.pmf a = 0 then (0 : ℝ) else P.pmf a * Real.log (P.pmf a / Q.pmf a)) := by
        simp only [hp0, ↓reduceIte, hinv]
        nlinarith [mul_lt_mul_of_pos_left hstrict_log hppos]
      have hsum_lt :
          (∑ x : α, if P.pmf x = 0 then (0 : ℝ) else P.pmf x - Q.pmf x) <
          (∑ x : α, if P.pmf x = 0 then (0 : ℝ) else P.pmf x * Real.log (P.pmf x / Q.pmf x)) :=
        Finset.sum_lt_sum (fun x _ => hterm_ge x) ⟨a, Finset.mem_univ a, hstrict_a⟩
      linarith
    -- Now `∑_{P.pmf a = 0} Q.pmf a = 0`, so `Q.pmf a = 0` outside support as well!
    have hQ_supp : (∑ a : α, if P.pmf a = 0 then (0 : ℝ) else Q.pmf a) = 1 := by
      rw [← P.sum_eq_one]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h0
      · exact h0.symm
      · exact (hEqOnSupp a h0).symm
    have hQ_out : (∑ a : α, if P.pmf a = 0 then Q.pmf a else 0) = 0 := by
      have hadd :
          (∑ a : α, if P.pmf a = 0 then Q.pmf a else 0) +
          (∑ a : α, if P.pmf a = 0 then (0 : ℝ) else Q.pmf a) = ∑ a : α, Q.pmf a := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      linarith [Q.sum_eq_one]
    apply FinDist.ext; intro a
    by_cases hp0 : P.pmf a = 0
    · have hle : (if P.pmf a = 0 then Q.pmf a else 0) ≤
          ∑ x : α, if P.pmf x = 0 then Q.pmf x else 0 :=
        Finset.single_le_sum (f := fun x => if P.pmf x = 0 then Q.pmf x else 0)
          (fun x _ => by split_ifs; exact Q.nonneg x; exact le_rfl) (Finset.mem_univ a)
      simp only [hp0, ↓reduceIte] at hle
      linarith [Q.nonneg a]
    · exact hEqOnSupp a hp0
  · rintro rfl
    unfold klDiv
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with hp0
    · rfl
    · rw [div_self hp0, Real.logb_one, mul_zero]

theorem klDiv_nonneg {α : Type*} [Fintype α] {P Q : FinDist α} (hAC : AbsCont P Q) :
    0 ≤ klDiv P Q :=
  (klDiv_nonneg_and_eq_zero_iff hAC).1

theorem klDiv_eq_zero_iff {α : Type*} [Fintype α] {P Q : FinDist α} (hAC : AbsCont P Q) :
    klDiv P Q = 0 ↔ P = Q :=
  (klDiv_nonneg_and_eq_zero_iff hAC).2

/-- Upper bound `H(P) ≤ log₂ |supp P|` (with equality iff `P` is uniform on `P.supp`). -/
theorem shannonEntropy_le_logb_supp {α : Type*} [Fintype α] (P : FinDist α) :
    shannonEntropy P ≤ Real.logb 2 (P.supp.card : ℝ) := by
  classical
  let U := FinDist.uniform P.supp P.supp_nonempty
  have hAC : AbsCont P U := by
    intro a ha
    rw [FinDist.uniform_pmf]
    have hmem : a ∈ P.supp := (P.mem_supp_iff a).mpr ha
    simp only [hmem, ↓reduceIte]
    have hpos : (0 : ℝ) < (P.supp.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr P.supp_nonempty
    positivity
  have hkl := klDiv_nonneg hAC
  have hident : klDiv P U = Real.logb 2 (P.supp.card : ℝ) - shannonEntropy P := by
    unfold klDiv shannonEntropy
    have hcard_pos : (0 : ℝ) < (P.supp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr P.supp_nonempty
    have hterm : ∀ a : α,
        (if P.pmf a = 0 then (0 : ℝ) else P.pmf a * Real.logb 2 (P.pmf a / U.pmf a)) =
          P.pmf a * Real.logb 2 (P.supp.card : ℝ) - entTerm (P.pmf a) := by
      intro a
      by_cases hp0 : P.pmf a = 0
      · simp [hp0, entTerm_zero]
      · have hmem : a ∈ P.supp := (P.mem_supp_iff a).mpr hp0
        have hU : U.pmf a = 1 / (P.supp.card : ℝ) := by
          dsimp [U]; rw [FinDist.uniform_pmf]; simp [hmem]
        simp only [hp0, ↓reduceIte, hU, entTerm]
        have hdiv : P.pmf a / (1 / (P.supp.card : ℝ)) = P.pmf a * (P.supp.card : ℝ) := by field_simp
        rw [hdiv, Real.logb_mul hp0 (ne_of_gt hcard_pos)]
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_eq_one, one_mul]
  linarith

theorem shannonEntropy_le_logb_card {α : Type*} [Fintype α] [Nonempty α] (P : FinDist α) :
    shannonEntropy P ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  refine (shannonEntropy_le_logb_supp P).trans ?_
  have hle : (P.supp.card : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast Finset.card_le_univ P.supp
  have hpos : (0 : ℝ) < (P.supp.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr P.supp_nonempty
  exact Real.logb_le_logb_of_le (by norm_num) hpos hle

/-- Additivity of Shannon entropy on independent products: `H(P × Q) = H(P) + H(Q)`. -/
theorem shannonEntropy_prod {α β : Type*} [Fintype α] [Fintype β]
    (P : FinDist α) (Q : FinDist β) :
    shannonEntropy (P.prod Q) = shannonEntropy P + shannonEntropy Q := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a b, entTerm ((P.prod Q).pmf (a, b)) =
      P.pmf a * entTerm (Q.pmf b) + Q.pmf b * entTerm (P.pmf a) := fun a b =>
    entTerm_mul (P.nonneg a) (Q.nonneg b)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Q.sum_eq_one, one_mul]
  rw [P.sum_eq_one, one_mul]
  ring

theorem shannonEntropy_swap {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    shannonEntropy J.swap = shannonEntropy J := by
  unfold shannonEntropy FinDist.swap
  dsimp only
  rw [Fintype.sum_prod_type]
  exact (Fintype.sum_prod_type_right (fun p : α × β => entTerm (J.pmf p))).symm

/-- Injections preserve Shannon entropy: `H(f_* P) = H(P)`. -/
theorem shannonEntropy_map_eq_of_inj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (P : FinDist α) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  classical
  unfold shannonEntropy
  have himg :
      (∑ b : β, entTerm ((P.map f).pmf b)) =
        ∑ b ∈ Finset.univ.image f, entTerm ((P.map f).pmf b) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hnot => ?_
    have hnotr : b ∉ Set.range f := by
      rintro ⟨a, rfl⟩
      exact hnot (Finset.mem_image_of_mem f (Finset.mem_univ a))
    rw [FinDist.map_pmf_eq_zero_of_not_mem_range f P hnotr, entTerm_zero]
  rw [himg, Finset.sum_image (fun a₁ _ a₂ _ h => hf h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [FinDist.map_pmf_of_inj hf P a]

theorem shannonEntropy_map_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : FinDist α) :
    shannonEntropy (P.map e) = shannonEntropy P :=
  shannonEntropy_map_eq_of_inj e.injective P

/-- Deterministic pairs preserve entropy: `H(X, f(X)) = H(X)`. -/
theorem shannonEntropy_pair_eq_of_det {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : FinDist α) (f : α → β) :
    shannonEntropy (P.map (fun a => (a, f a))) = shannonEntropy P :=
  shannonEntropy_map_eq_of_inj (fun _ _ h => congrArg Prod.fst h) P

/-- Additivity of Shannon entropy on finite-indexed independent products `∏ i, P i`. -/
theorem shannonEntropy_piProd {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (P : ι → FinDist α) :
    shannonEntropy (FinDist.piProd P) = ∑ i : ι, shannonEntropy (P i) := by
  classical
  have hFin : ∀ (n : ℕ) (Q : Fin n → FinDist α),
      shannonEntropy (FinDist.piProd Q) = ∑ i : Fin n, shannonEntropy (Q i) := by
    intro n
    induction n with
    | zero =>
      intro Q
      unfold shannonEntropy FinDist.piProd
      simp only [Finset.univ_eq_empty, Finset.prod_empty, entTerm_one, Finset.sum_const_zero, Finset.sum_empty]
    | succ n ih =>
      intro Q
      let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext i; refine Fin.cases rfl (fun j => rfl) i
          right_inv := fun ⟨a, g⟩ => by ext <;> simp }
      have hmap : (FinDist.piProd Q).map e = (Q 0).prod (FinDist.piProd (fun i => Q i.succ)) := by
        apply FinDist.ext; intro ⟨a, g⟩
        rw [FinDist.map_equiv_pmf]
        simp only [FinDist.piProd, FinDist.prod, e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
      rw [← shannonEntropy_map_eq_of_equiv e, hmap, shannonEntropy_prod, ih, Fin.sum_univ_succ]
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eqvFun : (ι → α) ≃ (Fin (Fintype.card ι) → α) := Equiv.arrowCongr eqv.symm (Equiv.refl α)
  have hmap : (FinDist.piProd P).map eqvFun = FinDist.piProd (fun k => P (eqv k)) := by
    apply FinDist.ext; intro g
    rw [FinDist.map_equiv_pmf]
    simp only [FinDist.piProd, eqvFun, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm]
    exact (Equiv.prod_comp eqv (fun i => (P i).pmf (g (eqv.symm i)))).symm.trans
      (Finset.prod_congr rfl fun k _ => by simp)
  rw [← shannonEntropy_map_eq_of_equiv eqvFun, hmap, hFin]
  exact Equiv.sum_comp eqv (fun i => shannonEntropy (P i))

/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
noncomputable def condEntropy {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) : ℝ :=
  shannonEntropy J - shannonEntropy J.snd

/-- **Exact Chain Rule / Conditional Expectation Identity (`93S` §6 line 107):**
`H(X | Y) = ∑_{b ∈ supp Y} P(Y = b) * H(X | Y = b)`. -/
theorem condEntropy_eq_sum {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    condEntropy J =
      ∑ b : β, if h : 0 < J.snd.pmf b then J.snd.pmf b * shannonEntropy (J.condOnSnd b h) else 0 := by
  unfold condEntropy
  conv_lhs => unfold shannonEntropy
  rw [Fintype.sum_prod_type_right]
  have hfiber : ∀ b : β,
      (∑ a : α, entTerm (J.pmf (a, b))) =
        entTerm (J.snd.pmf b) +
          if h : 0 < J.snd.pmf b then J.snd.pmf b * shannonEntropy (J.condOnSnd b h) else 0 := by
    intro b
    by_cases hb : 0 < J.snd.pmf b
    · simp only [hb, ↓reduceDIte]
      have hterm : ∀ a : α, entTerm (J.pmf (a, b)) =
          J.snd.pmf b * entTerm ((J.condOnSnd b hb).pmf a) +
            (J.condOnSnd b hb).pmf a * entTerm (J.snd.pmf b) := by
        intro a
        have hfac : J.pmf (a, b) = J.snd.pmf b * (J.condOnSnd b hb).pmf a := by
          simp only [FinDist.condOnSnd]
          have hne : J.snd.pmf b ≠ 0 := ne_of_gt hb
          field_simp
        conv_lhs => rw [hfac]
        exact entTerm_mul (le_of_lt hb) ((J.condOnSnd b hb).nonneg a)
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (J.condOnSnd b hb).sum_eq_one, one_mul, add_comm]
      rfl
    · have hb0 : J.snd.pmf b = 0 := le_antisymm (not_lt.mp hb) (J.snd.nonneg b)
      simp only [hb, ↓reduceDIte]
      rw [hb0, entTerm_zero, add_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [J.pmf_eq_zero_of_snd_eq_zero hb0, entTerm_zero]
  simp_rw [hfiber]
  rw [Finset.sum_add_distrib]
  ring

theorem condEntropy_nonneg {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    0 ≤ condEntropy J := by
  rw [condEntropy_eq_sum]
  refine Finset.sum_nonneg fun b _ => ?_
  split_ifs with hb
  · exact mul_nonneg (le_of_lt hb) (shannonEntropy_nonneg _)
  · exact le_rfl

/-- Functions reduce entropy: `H(f(X)) ≤ H(X)`. -/
theorem shannonEntropy_map_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → β) (P : FinDist α) :
    shannonEntropy (P.map f) ≤ shannonEntropy P := by
  let J : FinDist (α × β) := P.map (fun a => (a, f a))
  have hH_J : shannonEntropy J = shannonEntropy P := shannonEntropy_pair_eq_of_det P f
  have hJsnd : J.snd = P.map f := by
    rw [FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hnn := condEntropy_nonneg J
  unfold condEntropy at hnn
  rw [hH_J, hJsnd] at hnn
  linarith

/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)`. -/
noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) : ℝ :=
  shannonEntropy J.fst + shannonEntropy J.snd - shannonEntropy J

theorem mutualInfo_symm {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    mutualInfo J.swap = mutualInfo J := by
  unfold mutualInfo
  rw [FinDist.swap_fst, FinDist.swap_snd, shannonEntropy_swap]
  ring

theorem absCont_prod_marginals {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    AbsCont J (J.fst.prod J.snd) := by
  intro ⟨a, b⟩ hne h0
  simp only [FinDist.prod] at h0
  rcases mul_eq_zero.mp h0 with ha | hb
  · exact hne (J.pmf_eq_zero_of_fst_eq_zero ha)
  · exact hne (J.pmf_eq_zero_of_snd_eq_zero hb)

theorem mutualInfo_eq_klDiv {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    mutualInfo J = klDiv J (J.fst.prod J.snd) := by
  have hAC := absCont_prod_marginals J
  unfold mutualInfo klDiv shannonEntropy
  have hfst : (∑ a : α, entTerm (J.fst.pmf a)) =
      ∑ p : α × β, if J.pmf p = 0 then 0 else -J.pmf p * Real.logb 2 (J.fst.pmf p.1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : J.fst.pmf a = 0
    · rw [ha, entTerm_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      have h0 := J.pmf_eq_zero_of_fst_eq_zero (b := b) ha
      simp [h0]
    · unfold entTerm
      simp only [ha, ↓reduceIte]
      have hsum : (∑ b : β, if J.pmf (a, b) = 0 then (0 : ℝ) else -J.pmf (a, b) * Real.logb 2 (J.fst.pmf a)) =
          -(∑ b : β, J.pmf (a, b)) * Real.logb 2 (J.fst.pmf a) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs with h0
        · simp [h0]
        · ring
      rw [hsum]; rfl
  have hsnd : (∑ b : β, entTerm (J.snd.pmf b)) =
      ∑ p : α × β, if J.pmf p = 0 then 0 else -J.pmf p * Real.logb 2 (J.snd.pmf p.2) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : J.snd.pmf b = 0
    · rw [hb, entTerm_zero]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 := J.pmf_eq_zero_of_snd_eq_zero (a := a) hb
      simp [h0]
    · unfold entTerm
      simp only [hb, ↓reduceIte]
      have hsum : (∑ a : α, if J.pmf (a, b) = 0 then (0 : ℝ) else -J.pmf (a, b) * Real.logb 2 (J.snd.pmf b)) =
          -(∑ a : α, J.pmf (a, b)) * Real.logb 2 (J.snd.pmf b) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h0
        · simp [h0]
        · ring
      rw [hsum]; rfl
  rw [hfst, hsnd, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : J.pmf p = 0
  · simp [hp, entTerm_zero]
  · have hprod_ne : J.fst.pmf p.1 * J.snd.pmf p.2 ≠ 0 := hAC p hp
    have h1ne : J.fst.pmf p.1 ≠ 0 := left_ne_zero_of_mul hprod_ne
    have h2ne : J.snd.pmf p.2 ≠ 0 := right_ne_zero_of_mul hprod_ne
    simp only [hp, ↓reduceIte, entTerm, FinDist.prod]
    rw [Real.logb_div hp hprod_ne, Real.logb_mul h1ne h2ne]
    ring

theorem mutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    0 ≤ mutualInfo J := by
  rw [mutualInfo_eq_klDiv]
  exact klDiv_nonneg (absCont_prod_marginals J)

theorem mutualInfo_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    mutualInfo J = 0 ↔ J = J.fst.prod J.snd := by
  rw [mutualInfo_eq_klDiv]
  exact klDiv_eq_zero_iff (absCont_prod_marginals J)

/-- Conditioning reduces entropy: `H(X | Y) ≤ H(X)`. -/
theorem condEntropy_le_fst {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    condEntropy J ≤ shannonEntropy J.fst := by
  have h := mutualInfo_nonneg J
  unfold mutualInfo at h; unfold condEntropy; linarith

/-- Subadditivity of joint entropy: `H(X, Y) ≤ H(X) + H(Y)`. -/
theorem shannonEntropy_le_fst_add_snd {α β : Type*} [Fintype α] [Fintype β] (J : FinDist (α × β)) :
    shannonEntropy J ≤ shannonEntropy J.fst + shannonEntropy J.snd := by
  have h := mutualInfo_nonneg J
  unfold mutualInfo at h; linarith

/-- Conditional mutual information `I(X; Y | Z) = H(X | Z) + H(Y | Z) - H(X, Y | Z)`. -/
noncomputable def condMutualInfo {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (T : FinDist ((α × β) × γ)) : ℝ :=
  condEntropy (T.map (fun t => (t.1.1, t.2))) +
  condEntropy (T.map (fun t => (t.1.2, t.2))) -
  condEntropy T

theorem condMutualInfo_eq_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (T : FinDist ((α × β) × γ)) :
    condMutualInfo T =
      ∑ c : γ, if h : 0 < T.snd.pmf c then T.snd.pmf c * mutualInfo (T.condOnSnd c h) else 0 := by
  let T1 : FinDist (α × γ) := T.map (fun t => (t.1.1, t.2))
  let T2 : FinDist (β × γ) := T.map (fun t => (t.1.2, t.2))
  have hT1_snd : T1.snd = T.snd := by
    rw [FinDist.snd_eq_map, FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hT2_snd : T2.snd = T.snd := by
    rw [FinDist.snd_eq_map, FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hT1_pmf : ∀ a c, T1.pmf (a, c) = ∑ b : β, T.pmf ((a, b), c) := by
    intro a c
    simp only [T1, FinDist.map, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro a' _ hne
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c' _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hT2_pmf : ∀ b c, T2.pmf (b, c) = ∑ a : α, T.pmf ((a, b), c) := by
    intro b c
    simp only [T2, FinDist.map, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro b' _ hne
      refine Finset.sum_eq_zero fun c' _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hcond1 : ∀ (c : γ) (hc : 0 < T.snd.pmf c),
      T1.condOnSnd c (by rw [hT1_snd]; exact hc) = (T.condOnSnd c hc).fst := by
    intro c hc
    apply FinDist.ext; intro a
    simp only [FinDist.condOnSnd, FinDist.fst, hT1_snd, hT1_pmf, Finset.sum_div]
  have hcond2 : ∀ (c : γ) (hc : 0 < T.snd.pmf c),
      T2.condOnSnd c (by rw [hT2_snd]; exact hc) = (T.condOnSnd c hc).snd := by
    intro c hc
    apply FinDist.ext; intro b
    change T2.pmf (b, c) / T2.snd.pmf c = ∑ a : α, T.pmf ((a, b), c) / T.snd.pmf c
    rw [hT2_snd, hT2_pmf, Finset.sum_div]
  unfold condMutualInfo
  change condEntropy T1 + condEntropy T2 - condEntropy T = _
  rw [condEntropy_eq_sum T1, condEntropy_eq_sum T2, condEntropy_eq_sum T,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : 0 < T.snd.pmf c
  · have hc1 : 0 < T1.snd.pmf c := by rw [hT1_snd]; exact hc
    have hc2 : 0 < T2.snd.pmf c := by rw [hT2_snd]; exact hc
    simp only [hc, ↓reduceDIte, hT1_snd, hT2_snd, hcond1 c hc, hcond2 c hc, mutualInfo]
    ring
  · have hc1 : ¬ 0 < T1.snd.pmf c := by rw [hT1_snd]; exact hc
    have hc2 : ¬ 0 < T2.snd.pmf c := by rw [hT2_snd]; exact hc
    simp only [hc, hc1, hc2, ↓reduceDIte]
    ring

theorem condMutualInfo_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (T : FinDist ((α × β) × γ)) :
    0 ≤ condMutualInfo T := by
  rw [condMutualInfo_eq_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  split_ifs with hc
  · exact mul_nonneg (le_of_lt hc) (mutualInfo_nonneg _)
  · exact le_rfl

/-- **Data Processing Inequality for Mutual Information (`93S` §6 line 107):**
`I(X; f(Y)) ≤ I(X; Y)` for every function `f : β → γ`. -/
theorem mutualInfo_map_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (J : FinDist (α × β)) (f : β → γ) :
    mutualInfo (J.map (fun p => (p.1, f p.2))) ≤ mutualInfo J := by
  let T : FinDist ((α × β) × γ) := J.map (fun p => ((p.1, p.2), f p.2))
  have hnn := condMutualInfo_nonneg T
  unfold condMutualInfo condEntropy at hnn
  have hT_H : shannonEntropy T = shannonEntropy J :=
    shannonEntropy_pair_eq_of_det J (fun p => f p.2)
  have hT_snd : T.snd = J.snd.map f := by
    rw [FinDist.snd_eq_map, FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']; rfl
  have hT1 : T.map (fun t => (t.1.1, t.2)) = J.map (fun p => (p.1, f p.2)) := by
    rw [FinDist.map_comp']; rfl
  have hT2 : T.map (fun t => (t.1.2, t.2)) = J.snd.map (fun b => (b, f b)) := by
    rw [FinDist.map_comp', FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hT1_snd : (T.map (fun t => (t.1.1, t.2))).snd = J.snd.map f := by
    rw [FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp', FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hT2_snd : (T.map (fun t => (t.1.2, t.2))).snd = J.snd.map f := by
    rw [FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp', FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hT2_H : shannonEntropy (T.map (fun t => (t.1.2, t.2))) = shannonEntropy J.snd := by
    rw [hT2]; exact shannonEntropy_pair_eq_of_det J.snd f
  have hJ1_fst : (J.map (fun p => (p.1, f p.2))).fst = J.fst := by
    rw [FinDist.fst_eq_map, FinDist.fst_eq_map, FinDist.map_comp']; rfl
  have hJ1_snd : (J.map (fun p => (p.1, f p.2))).snd = J.snd.map f := by
    rw [FinDist.snd_eq_map, FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']; rfl
  rw [hT_H, hT_snd, hT1_snd, hT2_snd, hT2_H, hT1] at hnn
  unfold mutualInfo
  rw [hJ1_fst, hJ1_snd]
  linarith

/-- **Data Processing Inequality for KL Divergence (`93S` §6 line 107):**
`D(f_* P ‖ f_* Q) ≤ D(P ‖ Q)` whenever `P ≪ Q`. -/
theorem klDiv_map_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {P Q : FinDist α} (hAC : AbsCont P Q) (f : α → β) :
    klDiv (P.map f) (Q.map f) ≤ klDiv P Q := by
  have hAC_map : AbsCont (P.map f) (Q.map f) := by
    intro b hb hq0
    apply hb
    simp only [FinDist.map] at hq0 ⊢
    refine Finset.sum_eq_zero fun a ha => ?_
    have hqa : Q.pmf a = 0 := by
      have hle : Q.pmf a ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = b), Q.pmf x :=
        Finset.single_le_sum (fun x _ => Q.nonneg x) ha
      linarith [Q.nonneg a]
    by_contra hpa
    exact hAC a hpa hqa
  -- Group `klDiv P Q - klDiv (P.map f) (Q.map f)` by fibers of `f`: each fiber `b` contributes `P'(b) * D(P|b ‖ Q|b) ≥ 0`!
  have hfiber_sum : ∀ b : β,
      (if (P.map f).pmf b = 0 then (0 : ℝ) else
        (P.map f).pmf b * Real.logb 2 ((P.map f).pmf b / (Q.map f).pmf b)) ≤
      ∑ a ∈ Finset.univ.filter (fun a => f a = b),
        if P.pmf a = 0 then (0 : ℝ) else P.pmf a * Real.logb 2 (P.pmf a / Q.pmf a) := by
    intro b
    by_cases hpb : (P.map f).pmf b = 0
    · simp only [hpb, ↓reduceIte]
      have hall0 : ∀ a ∈ Finset.univ.filter (fun a => f a = b), P.pmf a = 0 := by
        intro a ha
        have hle : P.pmf a ≤ (P.map f).pmf b :=
          Finset.single_le_sum (fun x _ => P.nonneg x) ha
        linarith [P.nonneg a]
      rw [Finset.sum_eq_zero fun a ha => by simp [hall0 a ha]]
    · simp only [hpb, ↓reduceIte]
      have hpb_pos : 0 < (P.map f).pmf b := lt_of_le_of_ne ((P.map f).nonneg b) (Ne.symm hpb)
      have hqb_pos : 0 < (Q.map f).pmf b := lt_of_le_of_ne ((Q.map f).nonneg b) (Ne.symm (hAC_map b hpb))
      let Pb : FinDist α :=
        { pmf := fun a => if f a = b then P.pmf a / (P.map f).pmf b else 0
          nonneg := fun a => by
            split_ifs
            · exact div_nonneg (P.nonneg a) (le_of_lt hpb_pos)
            · exact le_rfl
          sum_eq_one := by
            rw [← Finset.sum_filter, ← Finset.sum_div]
            exact div_self (ne_of_gt hpb_pos) }
      let Qb : FinDist α :=
        { pmf := fun a => if f a = b then Q.pmf a / (Q.map f).pmf b else 0
          nonneg := fun a => by
            split_ifs
            · exact div_nonneg (Q.nonneg a) (le_of_lt hqb_pos)
            · exact le_rfl
          sum_eq_one := by
            rw [← Finset.sum_filter, ← Finset.sum_div]
            exact div_self (ne_of_gt hqb_pos) }
      have hACb : AbsCont Pb Qb := by
        intro a ha
        dsimp only [Pb, Qb] at ha ⊢
        by_cases hfa : f a = b
        · simp only [hfa, ↓reduceIte] at ha ⊢
          have hpa : P.pmf a ≠ 0 := left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using ha)
          exact div_ne_zero (hAC a hpa) (ne_of_gt hqb_pos)
        · simp [hfa] at ha
      have hklb : 0 ≤ (P.map f).pmf b * klDiv Pb Qb := mul_nonneg (le_of_lt hpb_pos) (klDiv_nonneg hACb)
      have hident :
          (P.map f).pmf b * klDiv Pb Qb =
            (∑ a ∈ Finset.univ.filter (fun a => f a = b),
              if P.pmf a = 0 then (0 : ℝ) else P.pmf a * Real.logb 2 (P.pmf a / Q.pmf a)) -
            (P.map f).pmf b * Real.logb 2 ((P.map f).pmf b / (Q.map f).pmf b) := by
        unfold klDiv
        rw [Finset.mul_sum]
        have hfilt_eq :
            (∑ a : α, (P.map f).pmf b * if Pb.pmf a = 0 then (0 : ℝ) else Pb.pmf a * Real.logb 2 (Pb.pmf a / Qb.pmf a)) =
            ∑ a ∈ Finset.univ.filter (fun a => f a = b),
              ((if P.pmf a = 0 then (0 : ℝ) else P.pmf a * Real.logb 2 (P.pmf a / Q.pmf a)) -
              P.pmf a * Real.logb 2 ((P.map f).pmf b / (Q.map f).pmf b)) := by
          have hsub :
              (∑ a : α, (P.map f).pmf b * if Pb.pmf a = 0 then (0 : ℝ) else Pb.pmf a * Real.logb 2 (Pb.pmf a / Qb.pmf a)) =
              ∑ a ∈ Finset.univ.filter (fun a => f a = b),
                (P.map f).pmf b * if Pb.pmf a = 0 then (0 : ℝ) else Pb.pmf a * Real.logb 2 (Pb.pmf a / Qb.pmf a) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot => ?_
            have hfa : f a ≠ b := by simpa using hnot
            have hPb0 : Pb.pmf a = 0 := by simp [Pb, hfa]
            simp [hPb0]
          rw [hsub]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hfa : f a = b := (Finset.mem_filter.mp ha).2
          by_cases hpa : P.pmf a = 0
          · have hPb0 : Pb.pmf a = 0 := by simp [Pb, hfa, hpa]
            simp [hpa, hPb0]
          · have hqa : Q.pmf a ≠ 0 := hAC a hpa
            have hPb_val : Pb.pmf a = P.pmf a / (P.map f).pmf b := by simp [Pb, hfa]
            have hQb_val : Qb.pmf a = Q.pmf a / (Q.map f).pmf b := by simp [Qb, hfa]
            have hPb_ne : Pb.pmf a ≠ 0 := by rw [hPb_val]; exact div_ne_zero hpa (ne_of_gt hpb_pos)
            simp only [hpa, hPb_ne, ↓reduceIte]
            rw [hPb_val, hQb_val]
            have hratio : (P.pmf a / (P.map f).pmf b) / (Q.pmf a / (Q.map f).pmf b) =
                (P.pmf a / Q.pmf a) / ((P.map f).pmf b / (Q.map f).pmf b) := by
              have hne1 : (P.map f).pmf b ≠ 0 := ne_of_gt hpb_pos
              have hne2 : (Q.map f).pmf b ≠ 0 := ne_of_gt hqb_pos
              field_simp
            rw [hratio, Real.logb_div (div_ne_zero hpa hqa) (div_ne_zero (ne_of_gt hpb_pos) (ne_of_gt hqb_pos))]
            have hne1 : (P.map f).pmf b ≠ 0 := ne_of_gt hpb_pos
            field_simp
        rw [hfilt_eq, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      linarith
  unfold klDiv
  calc
    (∑ b : β, if (P.map f).pmf b = 0 then (0 : ℝ) else
        (P.map f).pmf b * Real.logb 2 ((P.map f).pmf b / (Q.map f).pmf b))
      ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b),
          if P.pmf a = 0 then (0 : ℝ) else P.pmf a * Real.logb 2 (P.pmf a / Q.pmf a) :=
        Finset.sum_le_sum fun b _ => hfiber_sum b
    _ = ∑ a : α, if P.pmf a = 0 then (0 : ℝ) else P.pmf a * Real.logb 2 (P.pmf a / Q.pmf a) :=
        FinDist.sum_fiberwise_univ f _

/-! ### 3B. Entropic Ruzsa Distance, Conditional-Copy Inequality, `6 × 6` Array & PFR Engine -/

section EntropicRuzsa

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Sum of independent laws `X + Y`. -/
def addDist (P Q : FinDist G) : FinDist G := (P.prod Q).map (fun p => p.1 + p.2)

/-- Difference of independent laws `X - Y`. -/
def subDist (P Q : FinDist G) : FinDist G := (P.prod Q).map (fun p => p.1 - p.2)

/-- Negated law `-X`. -/
def negDist (P : FinDist G) : FinDist G := P.map Neg.neg

/-- Translated law `X + g`. -/
def translateDist (P : FinDist G) (g : G) : FinDist G := P.map (· + g)

/-- **Entropic Ruzsa Distance (`93S` §6 line 109):**
`d(X, Y) = H(X - Y) - (H(X) + H(Y)) / 2` for independent copies `X ~ P, Y ~ Q`. -/
noncomputable def ruzsaDist (P Q : FinDist G) : ℝ :=
  shannonEntropy (subDist P Q) - (shannonEntropy P + shannonEntropy Q) / 2

theorem shannonEntropy_negDist (P : FinDist G) : shannonEntropy (negDist P) = shannonEntropy P :=
  shannonEntropy_map_eq_of_equiv (Equiv.neg G) P

theorem shannonEntropy_translateDist (P : FinDist G) (g : G) :
    shannonEntropy (translateDist P g) = shannonEntropy P :=
  shannonEntropy_map_eq_of_equiv (Equiv.addRight g) P

theorem addDist_comm (P Q : FinDist G) : addDist P Q = addDist Q P := by
  have heq : (P.prod Q).swap = Q.prod P := by
    apply FinDist.ext; intro ⟨y, x⟩; simp [FinDist.swap, FinDist.prod, mul_comm]
  unfold addDist
  have h1 : (P.prod Q).map (fun p : G × G => p.1 + p.2) =
      ((P.prod Q).map Prod.swap).map (fun p : G × G => p.1 + p.2) := by
    rw [FinDist.map_comp']
    congr 1; funext ⟨x, y⟩; exact add_comm x y
  have hsw : (P.prod Q).map Prod.swap = Q.prod P := by
    apply FinDist.ext; intro ⟨y, x⟩
    change ((P.prod Q).map (Equiv.prodComm G G)).pmf (y, x) = (Q.prod P).pmf (y, x)
    rw [FinDist.map_equiv_pmf (Equiv.prodComm G G)]
    simp [FinDist.prod, mul_comm]
  rw [h1, hsw]

theorem subDist_eq_addDist_neg (P Q : FinDist G) : subDist P Q = addDist P (negDist Q) := by
  unfold subDist addDist negDist
  have hprod : P.prod (Q.map Neg.neg) = (P.prod Q).map (fun p : G × G => (p.1, -p.2)) := by
    apply FinDist.ext; intro ⟨x, y⟩
    let e : G × G ≃ G × G := Equiv.prodCongr (Equiv.refl G) (Equiv.neg G)
    change P.pmf x * (Q.map (Equiv.neg G)).pmf y = ((P.prod Q).map e).pmf (x, y)
    rw [FinDist.map_equiv_pmf (Equiv.neg G), FinDist.map_equiv_pmf e]
    simp [FinDist.prod, e]
  rw [hprod, FinDist.map_comp']
  congr 1; ext ⟨x, y⟩; exact sub_eq_add_neg x y

theorem subDist_symm (P Q : FinDist G) : subDist P Q = negDist (subDist Q P) := by
  unfold subDist negDist
  rw [FinDist.map_comp']
  have hsw : (Q.prod P) = (P.prod Q).map (Equiv.prodComm G G) := by
    apply FinDist.ext; intro ⟨y, x⟩
    rw [FinDist.map_equiv_pmf (Equiv.prodComm G G)]
    simp [FinDist.prod, mul_comm]
  rw [hsw, FinDist.map_comp']
  congr 1; ext ⟨x, y⟩; simp [Function.comp_apply]

theorem ruzsaDist_symm (P Q : FinDist G) : ruzsaDist P Q = ruzsaDist Q P := by
  unfold ruzsaDist
  rw [subDist_symm P Q, shannonEntropy_negDist]
  ring

theorem subDist_translate_left (P Q : FinDist G) (g : G) :
    subDist (translateDist P g) Q = translateDist (subDist P Q) g := by
  unfold subDist translateDist
  rw [FinDist.map_comp']
  have hprod : (P.map (· + g)).prod Q = (P.prod Q).map (fun p : G × G => (p.1 + g, p.2)) := by
    apply FinDist.ext; intro ⟨x, y⟩
    let e : G × G ≃ G × G := Equiv.prodCongr (Equiv.addRight g) (Equiv.refl G)
    change (P.map (Equiv.addRight g)).pmf x * Q.pmf y = ((P.prod Q).map e).pmf (x, y)
    rw [FinDist.map_equiv_pmf (Equiv.addRight g), FinDist.map_equiv_pmf e]
    simp [FinDist.prod, e]
  rw [hprod, FinDist.map_comp']
  congr 1; ext ⟨x, y⟩; simp [Function.comp_apply]; abel

theorem ruzsaDist_translate_left (P Q : FinDist G) (g : G) :
    ruzsaDist (translateDist P g) Q = ruzsaDist P Q := by
  unfold ruzsaDist
  rw [subDist_translate_left, shannonEntropy_translateDist, shannonEntropy_translateDist]

theorem ruzsaDist_translate_right (P Q : FinDist G) (g : G) :
    ruzsaDist P (translateDist Q g) = ruzsaDist P Q := by
  rw [ruzsaDist_symm, ruzsaDist_translate_left, ruzsaDist_symm]

/-- Independent differences never decrease entropy: `H(X) ≤ H(X - Y)` and `H(Y) ≤ H(X - Y)`. -/
theorem shannonEntropy_le_subDist_left (P Q : FinDist G) :
    shannonEntropy P ≤ shannonEntropy (subDist P Q) := by
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨x, y⟩ => by ext <;> simp }
  let J := (P.prod Q).map e
  have hJ_H : shannonEntropy J = shannonEntropy P + shannonEntropy Q := by
    rw [shannonEntropy_map_eq_of_equiv e, shannonEntropy_prod]
  have hJ_fst : J.fst = subDist P Q := by
    rw [FinDist.fst_eq_map, FinDist.map_comp']; rfl
  have hJ_snd : J.snd = Q := by
    rw [FinDist.snd_eq_map, FinDist.map_comp']
    change (P.prod Q).map Prod.snd = Q
    rw [← FinDist.snd_eq_map, FinDist.prod_snd]
  have hle := condEntropy_le_fst J
  unfold condEntropy at hle
  rw [hJ_H, hJ_fst, hJ_snd] at hle
  linarith

theorem shannonEntropy_le_subDist_right (P Q : FinDist G) :
    shannonEntropy Q ≤ shannonEntropy (subDist P Q) := by
  rw [subDist_symm, shannonEntropy_negDist]
  exact shannonEntropy_le_subDist_left Q P

theorem shannonEntropy_le_addDist_left (P Q : FinDist G) :
    shannonEntropy P ≤ shannonEntropy (addDist P Q) := by
  have h := shannonEntropy_le_subDist_left P (negDist Q)
  have hneg : subDist P (negDist Q) = addDist P Q := by
    rw [subDist_eq_addDist_neg]
    congr 1
    unfold negDist
    rw [FinDist.map_comp']
    have : (Neg.neg ∘ Neg.neg : G → G) = id := funext neg_neg
    rw [this, FinDist.map_id]
  rwa [hneg] at h

theorem shannonEntropy_le_addDist_right (P Q : FinDist G) :
    shannonEntropy Q ≤ shannonEntropy (addDist P Q) := by
  rw [addDist_comm]; exact shannonEntropy_le_addDist_left Q P

/-- Nonnegativity of Entropic Ruzsa Distance: `0 ≤ d(X, Y)`. -/
theorem ruzsaDist_nonneg (P Q : FinDist G) : 0 ≤ ruzsaDist P Q := by
  unfold ruzsaDist
  linarith [shannonEntropy_le_subDist_left P Q, shannonEntropy_le_subDist_right P Q]

/-- Entropy difference bounded by twice Ruzsa distance: `|H(X) - H(Y)| ≤ 2 d(X, Y)`. -/
theorem abs_shannonEntropy_sub_le_two_ruzsaDist (P Q : FinDist G) :
    |shannonEntropy P - shannonEntropy Q| ≤ 2 * ruzsaDist P Q := by
  unfold ruzsaDist
  have h1 := shannonEntropy_le_subDist_left P Q
  have h2 := shannonEntropy_le_subDist_right P Q
  rw [abs_le]
  constructor <;> linarith

/-- **Core Data-Processing Projection Lemma for Independent Triples (`93S` §6 lines 109, 116, 126):**
Given ANY joint law `J` of `(A, B)` and a map `f : β → γ`,
`H(f(B)) + H(A, B) - H(B) ≤ H(A, f(B))`. -/
theorem entropy_dp_projection {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (J : FinDist (α × β)) (f : β → γ) :
    shannonEntropy (J.snd.map f) + shannonEntropy J - shannonEntropy J.snd ≤
      shannonEntropy (J.map (fun p => (p.1, f p.2))) := by
  have hdp := mutualInfo_map_le J f
  unfold mutualInfo at hdp
  have h1 : (J.map (fun p => (p.1, f p.2))).fst = J.fst := by
    rw [FinDist.fst_eq_map, FinDist.fst_eq_map, FinDist.map_comp']; rfl
  have h2 : (J.map (fun p => (p.1, f p.2))).snd = J.snd.map f := by
    rw [FinDist.snd_eq_map, FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']; rfl
  rw [h1, h2] at hdp
  linarith

/-- **Entropic Ruzsa Triangle Inequality (`93S` §6 line 109):**
`d(P, R) ≤ d(P, Q) + d(Q, R)` on any finite abelian group `G`. -/
theorem ruzsaDist_triangle (P Q R : FinDist G) :
    ruzsaDist P R ≤ ruzsaDist P Q + ruzsaDist Q R := by
  -- Independent triple `(X, Y, Z)` mapped to `J = ((X - Y, Y - Z), (X, Z))` and `f(x, z) = x - z`.
  let base : FinDist ((G × G) × G) := (P.prod Q).prod R
  let J : FinDist ((G × G) × (G × G)) :=
    base.map (fun t => ((t.1.1 - t.1.2, t.1.2 - t.2), (t.1.1, t.2)))
  let f : G × G → G := fun p => p.1 - p.2
  have hdp := entropy_dp_projection J f
  -- 1. `J` is an injective image of `base` (since `y = x - (x - y)`), so `H(J) = H(P) + H(Q) + H(R)`.
  have hJ_H : shannonEntropy J = shannonEntropy P + shannonEntropy Q + shannonEntropy R := by
    have hinj : Function.Injective (fun t : (G × G) × G => ((t.1.1 - t.1.2, t.1.2 - t.2), (t.1.1, t.2))) := by
      intro ⟨⟨x₁, y₁⟩, z₁⟩ ⟨⟨x₂, y₂⟩, z₂⟩ h
      have hx : x₁ = x₂ := congrArg (fun p => p.2.1) h
      have hz : z₁ = z₂ := congrArg (fun p => p.2.2) h
      have hxy : x₁ - y₁ = x₂ - y₂ := congrArg (fun p => p.1.1) h
      have hy : y₁ = y₂ := by subst hx; exact sub_right_inj.mp hxy
      subst hx hy hz; rfl
    rw [shannonEntropy_map_eq_of_inj hinj, shannonEntropy_prod, shannonEntropy_prod]
  -- 2. `J.snd = P.prod R`, so `H(J.snd) = H(P) + H(R)` and `J.snd.map f = subDist P R`.
  have hJsnd : J.snd = P.prod R := by
    rw [FinDist.snd_eq_map, FinDist.map_comp']
    apply FinDist.ext; intro ⟨x, z⟩
    simp only [base, FinDist.map, Function.comp_apply, FinDist.prod, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte]
        have h1 : (∑ y : G, P.pmf x * Q.pmf y * R.pmf z) =
            P.pmf x * (∑ y : G, Q.pmf y) * R.pmf z := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h1, Q.sum_eq_one, mul_one]
      · intro z' _ hne
        refine Finset.sum_eq_zero fun y _ => ?_; simp [hne]
      · intro h; exact absurd (Finset.mem_univ z) h
    · intro x' _ hne
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z' _ => ?_; simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hJsnd_H : shannonEntropy J.snd = shannonEntropy P + shannonEntropy R := by
    rw [hJsnd, shannonEntropy_prod]
  have hfB : J.snd.map f = subDist P R := by rw [hJsnd]; rfl
  -- 3. `(A, f(B))` is deterministically determined by `A = (X - Y, Y - Z)` since `x - z = (x - y) + (y - z)`!
  have hAfB_H : shannonEntropy (J.map (fun p => (p.1, f p.2))) ≤
      shannonEntropy (subDist P Q) + shannonEntropy (subDist Q R) := by
    have hcomp : J.map (fun p => (p.1, f p.2)) =
        (J.fst).map (fun a : G × G => (a, a.1 + a.2)) := by
      rw [FinDist.fst_eq_map, FinDist.map_comp', FinDist.map_comp', FinDist.map_comp']
      congr 1; funext ⟨⟨x, y⟩, z⟩
      simp only [Function.comp_apply, f, Prod.mk.injEq, true_and]
      abel
    rw [hcomp, shannonEntropy_pair_eq_of_det]
    have hsub := shannonEntropy_le_fst_add_snd J.fst
    have hfst1 : J.fst.fst = subDist P Q := by
      rw [FinDist.fst_eq_map, FinDist.fst_eq_map, FinDist.map_comp', FinDist.map_comp']
      have hmarg : base.map (fun t : (G × G) × G => t.1) = P.prod Q := by
        rw [← FinDist.fst_eq_map, FinDist.prod_fst]
      calc
        base.map _ = (base.map (fun t : (G × G) × G => t.1)).map (fun p : G × G => p.1 - p.2) := by
          rw [FinDist.map_comp']; rfl
        _ = subDist P Q := by rw [hmarg]; rfl
    have hfst2 : J.fst.snd = subDist Q R := by
      rw [FinDist.fst_eq_map, FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']
      have hmarg : base.map (fun t : (G × G) × G => (t.1.2, t.2)) = Q.prod R := by
        apply FinDist.ext; intro ⟨y, z⟩
        simp only [base, FinDist.map, FinDist.prod, Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        have hsum : (∑ y' : G, ∑ x : G, ∑ z' : G,
            if (y', z') = (y, z) then P.pmf x * Q.pmf y' * R.pmf z' else 0) =
            Q.pmf y * R.pmf z := by
          rw [Finset.sum_eq_single y]
          · have hinner : (∑ x : G, ∑ z' : G,
                if (y, z') = (y, z) then P.pmf x * Q.pmf y * R.pmf z' else 0) =
                ∑ x : G, P.pmf x * Q.pmf y * R.pmf z := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single z]
              · simp
              · intro z' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ z) h
            rw [hinner, ← Finset.sum_mul, ← Finset.sum_mul, P.sum_eq_one, one_mul]
          · intro y' _ hne
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z' _ => ?_
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        exact hsum
      calc
        base.map _ = (base.map (fun t : (G × G) × G => (t.1.2, t.2))).map (fun p : G × G => p.1 - p.2) := by
          rw [FinDist.map_comp']; rfl
        _ = subDist Q R := by rw [hmarg]; rfl
    rw [hfst1, hfst2] at hsub
    exact hsub
  rw [hJ_H, hJsnd_H, hfB] at hdp
  unfold ruzsaDist
  linarith

/-- **Conditioning Bound on Ruzsa Distance (`93S` §6 line 109):**
Averaging `d(X | Ω = ω, Q)` over `ω` increases `d(X, Q)` by at most `I(X; Ω) / 2`. -/
theorem cond_ruzsaDist_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (J : FinDist (G × Ω)) (Q : FinDist G) :
    (∑ ω : Ω, if h : 0 < J.snd.pmf ω then J.snd.pmf ω * ruzsaDist (J.condOnSnd ω h) Q else 0) ≤
      ruzsaDist J.fst Q + mutualInfo J / 2 := by
  let W : FinDist (G × Ω) := (J.prod Q).map (fun t => (t.1.1 - t.2, t.1.2))
  have hW_fst : W.fst = subDist J.fst Q := by
    rw [FinDist.fst_eq_map, FinDist.map_comp']
    have h1 : (J.prod Q).map (fun t : (G × Ω) × G => (t.1.1, t.2)) = J.fst.prod Q := by
      apply FinDist.ext; intro ⟨x, y⟩
      simp only [FinDist.map, FinDist.prod, FinDist.fst, Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_comm]
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte, ← Finset.sum_mul]
        · intro y' _ hne; refine Finset.sum_eq_zero fun ω _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ y) h
      · intro x' _ hne; refine Finset.sum_eq_zero fun ω _ => Finset.sum_eq_zero fun y' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ x) h
    calc
      (J.prod Q).map _ = ((J.prod Q).map (fun t : (G × Ω) × G => (t.1.1, t.2))).map (fun p => p.1 - p.2) := by
        rw [FinDist.map_comp']; rfl
      _ = subDist J.fst Q := by rw [h1]; rfl
  have hW_snd : W.snd = J.snd := by
    rw [FinDist.snd_eq_map, FinDist.map_comp']
    have h1 : (J.prod Q).map (fun t : (G × Ω) × G => t.1) = J := by
      rw [← FinDist.fst_eq_map, FinDist.prod_fst]
    calc
      (J.prod Q).map _ = ((J.prod Q).map (fun t : (G × Ω) × G => t.1)).map Prod.snd := by
        rw [FinDist.map_comp']; rfl
      _ = J.snd := by rw [h1, FinDist.snd_eq_map]
  have hW_cond : ∀ (ω : Ω) (hω : 0 < J.snd.pmf ω),
      W.condOnSnd ω (by rw [hW_snd]; exact hω) = subDist (J.condOnSnd ω hω) Q := by
    intro ω hω
    apply FinDist.ext; intro z
    change W.pmf (z, ω) / W.snd.pmf ω = (subDist (J.condOnSnd ω hω) Q).pmf z
    rw [hW_snd]
    simp only [W, subDist, FinDist.map, FinDist.prod, FinDist.condOnSnd,
      Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ω]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [Prod.mk.injEq, and_true]
      split_ifs with hxy
      · ring
      · exact zero_div _
    · intro ω' _ hne
      refine Finset.sum_eq_zero fun y' _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ ω) h
  have hW_le : condEntropy W ≤ shannonEntropy (subDist J.fst Q) := by
    rw [← hW_fst]; exact condEntropy_le_fst W
  -- Expand LHS using `condEntropy_eq_sum W` and `condEntropy_eq_sum J`!
  have hLHS :
      (∑ ω : Ω, if h : 0 < J.snd.pmf ω then J.snd.pmf ω * ruzsaDist (J.condOnSnd ω h) Q else 0) =
        condEntropy W - (condEntropy J + shannonEntropy Q) / 2 := by
    rw [condEntropy_eq_sum W, condEntropy_eq_sum J]
    have hQsum : shannonEntropy Q =
        ∑ ω : Ω, if 0 < J.snd.pmf ω then J.snd.pmf ω * shannonEntropy Q else 0 := by
      have h1 : (∑ ω : Ω, if 0 < J.snd.pmf ω then J.snd.pmf ω else 0) = 1 := by
        rw [← J.snd.sum_eq_one]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs with h
        · rfl
        · exact (le_antisymm (not_lt.mp h) (J.snd.nonneg ω)).symm
      calc
        shannonEntropy Q = 1 * shannonEntropy Q := (one_mul _).symm
        _ = (∑ ω : Ω, if 0 < J.snd.pmf ω then J.snd.pmf ω else 0) * shannonEntropy Q := by rw [h1]
        _ = ∑ ω : Ω, if 0 < J.snd.pmf ω then J.snd.pmf ω * shannonEntropy Q else 0 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hQsum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : 0 < J.snd.pmf ω
    · simp only [hω, ↓reduceDIte, ↓reduceIte, hW_snd, hW_cond ω hω, ruzsaDist]
      ring
    · have hωW : ¬ 0 < W.snd.pmf ω := by rw [hW_snd]; exact hω
      simp only [hω, hωW, ↓reduceDIte, ↓reduceIte]
      ring
  rw [hLHS]
  unfold ruzsaDist mutualInfo condEntropy
  unfold condEntropy at hW_le
  linarith

/-- **Diminishing Increments Lemma (`93S` §6 line 109):**
Adding independent noise `Y` decreases further entropy increments:
`H(X + Y + Z) - H(X + Y) ≤ H(X + Z) - H(X)` for independent `X, Y, Z`. -/
theorem diminishing_increments (P Q R : FinDist G) :
    shannonEntropy (addDist (addDist P Q) R) - shannonEntropy (addDist P Q) ≤
      shannonEntropy (addDist P R) - shannonEntropy P := by
  -- Apply `mutualInfo_map_le` to `J = (Z, (X + Z, Y))` and `f(u, y) = u + y`!
  let base : FinDist ((G × G) × G) := (P.prod Q).prod R
  let J : FinDist (G × (G × G)) := base.map (fun t => (t.2, (t.1.1 + t.2, t.1.2)))
  let f : G × G → G := fun p => p.1 + p.2
  have hdp := mutualInfo_map_le J f
  -- 1. `J` is an injective image of `base`, so `H(J) = H(P) + H(Q) + H(R)`.
  have hJ_H : shannonEntropy J = shannonEntropy P + shannonEntropy Q + shannonEntropy R := by
    have hinj : Function.Injective (fun t : (G × G) × G => (t.2, (t.1.1 + t.2, t.1.2))) := by
      intro ⟨⟨x₁, y₁⟩, z₁⟩ ⟨⟨x₂, y₂⟩, z₂⟩ h
      have hz : z₁ = z₂ := congrArg Prod.fst h
      have hy : y₁ = y₂ := congrArg (fun p => p.2.2) h
      have hxz : x₁ + z₁ = x₂ + z₂ := congrArg (fun p => p.2.1) h
      have hx : x₁ = x₂ := by subst hz; exact add_right_cancel hxz
      subst hx hy hz; rfl
    rw [shannonEntropy_map_eq_of_inj hinj, shannonEntropy_prod, shannonEntropy_prod]
  -- 2. `J.fst = R`.
  have hJ_fst : J.fst = R := by
    rw [FinDist.fst_eq_map, FinDist.map_comp']
    change base.map Prod.snd = R
    rw [← FinDist.snd_eq_map, FinDist.prod_snd]
  -- 3. `J.snd = (addDist P R).prod Q`, so `H(J.snd) = H(P + R) + H(Q)`.
  have hJ_snd : J.snd = (addDist P R).prod Q := by
    rw [FinDist.snd_eq_map, FinDist.map_comp']
    apply FinDist.ext; intro ⟨u, y⟩
    simp only [base, FinDist.map, Function.comp_apply, FinDist.prod, addDist,
      Finset.sum_filter, Fintype.sum_prod_type]
    have hL :
        (∑ x : G, ∑ y' : G, ∑ z : G, if (x + z, y') = (u, y) then P.pmf x * Q.pmf y' * R.pmf z else 0) =
        (∑ x : G, ∑ z : G, if x + z = u then P.pmf x * R.pmf z else 0) * Q.pmf y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [Prod.mk.injEq, and_true]
        split_ifs with h1 <;> ring
      · intro y' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ y) h
    exact hL
  -- 4. `J' := J.map (fun p => (p.1, f p.2))` has `(Z, X + Z + Y)`, which is in bijection with `(Z, X + Y)` (independent!).
  let J' := J.map (fun p => (p.1, f p.2))
  have hJ'_eq : J' = ((addDist P Q).prod R).map (fun p => (p.2, p.1 + p.2)) := by
    dsimp only [J', J, base]
    rw [FinDist.map_comp']
    have hstep : ((addDist P Q).prod R) = ((P.prod Q).prod R).map (fun t => (t.1.1 + t.1.2, t.2)) := by
      apply FinDist.ext; intro ⟨w, z⟩
      simp only [FinDist.prod, addDist, FinDist.map, Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single z]
      · split_ifs <;> simp_all
      · intro z' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hstep, FinDist.map_comp']
    congr 1; funext ⟨⟨x, y⟩, z⟩
    simp only [Function.comp_apply, f, Prod.mk.injEq, true_and]
    abel
  have hJ'_H : shannonEntropy J' = shannonEntropy (addDist P Q) + shannonEntropy R := by
    rw [hJ'_eq]
    have hinj : Function.Injective (fun p : G × G => (p.2, p.1 + p.2)) := by
      intro ⟨w₁, z₁⟩ ⟨w₂, z₂⟩ h
      have hz : z₁ = z₂ := congrArg Prod.fst h
      have hw : w₁ + z₁ = w₂ + z₂ := congrArg Prod.snd h
      subst hz; exact Prod.ext (add_right_cancel hw) rfl
    rw [shannonEntropy_map_eq_of_inj hinj, shannonEntropy_prod]
  have hJ'_fst : J'.fst = R := by
    rw [FinDist.fst_eq_map, hJ'_eq, FinDist.map_comp']
    change ((addDist P Q).prod R).map Prod.snd = R
    rw [← FinDist.snd_eq_map, FinDist.prod_snd]
  have hJ'_snd : J'.snd = addDist (addDist P Q) R := by
    rw [FinDist.snd_eq_map, hJ'_eq, FinDist.map_comp']; rfl
  unfold mutualInfo at hdp
  change shannonEntropy J'.fst + shannonEntropy J'.snd - shannonEntropy J' ≤
    shannonEntropy J.fst + shannonEntropy J.snd - shannonEntropy J at hdp
  rw [hJ'_fst, hJ'_snd, hJ'_H, hJ_fst, hJ_snd, shannonEntropy_prod, hJ_H] at hdp
  linarith

/-- **i.i.d. Sum-vs-Difference Bound (`93S` §6 line 113):**
For i.i.d. `X, Y, Z ~ A`, `H(A + A) ≤ H(A + A - A) ≤ 2 H(A - A) - H(A)`, hence
`H(A + A) - H(A) ≤ 2 d(A, A)`. -/
theorem iid_sum_le_two_diff (A : FinDist G) :
    shannonEntropy (addDist A A) ≤ shannonEntropy (addDist (addDist A A) (negDist A)) ∧
    shannonEntropy (addDist (addDist A A) (negDist A)) ≤ 2 * shannonEntropy (subDist A A) - shannonEntropy A ∧
    shannonEntropy (addDist A A) - shannonEntropy A ≤ 2 * ruzsaDist A A := by
  have h1 : shannonEntropy (addDist A A) ≤ shannonEntropy (addDist (addDist A A) (negDist A)) :=
    shannonEntropy_le_addDist_left (addDist A A) (negDist A)
  -- Apply `diminishing_increments (negDist A) A A`!
  have hdim := diminishing_increments (negDist A) A A
  have hperm : addDist (addDist (negDist A) A) A = addDist (addDist A A) (negDist A) := by
    -- Associativity + commutativity of `addDist` via `(A × A) × (-A)`!
    have hassoc : ∀ X Y Z : FinDist G, addDist (addDist X Y) Z = addDist X (addDist Y Z) := by
      intro X Y Z
      have hL : addDist (addDist X Y) Z = ((X.prod Y).prod Z).map (fun t => t.1.1 + t.1.2 + t.2) := by
        have hstep : (addDist X Y).prod Z = ((X.prod Y).prod Z).map (fun t => (t.1.1 + t.1.2, t.2)) := by
          apply FinDist.ext; intro ⟨w, z⟩
          simp only [FinDist.prod, addDist, FinDist.map, Finset.sum_filter, Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single z]
          · split_ifs <;> simp_all
          · intro z' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ z) h
        change ((addDist X Y).prod Z).map (fun p => p.1 + p.2) = _
        rw [hstep, FinDist.map_comp']; rfl
      have hR : addDist X (addDist Y Z) = ((X.prod Y).prod Z).map (fun t => t.1.1 + (t.1.2 + t.2)) := by
        have hstep : X.prod (addDist Y Z) = ((X.prod Y).prod Z).map (fun t => (t.1.1, t.1.2 + t.2)) := by
          apply FinDist.ext; intro ⟨x, w⟩
          symm
          simp only [FinDist.prod, addDist, FinDist.map, Finset.sum_filter, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [Prod.mk.injEq, true_and]
            split_ifs <;> ring
          · intro x' _ hne
            refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ x) h
        change (X.prod (addDist Y Z)).map (fun p => p.1 + p.2) = _
        rw [hstep, FinDist.map_comp']; rfl
      rw [hL, hR]
      congr 1; ext ⟨⟨x, y⟩, z⟩; exact add_assoc x y z
    rw [hassoc, addDist_comm]
  have hneg_add : addDist (negDist A) A = subDist A A := by
    rw [addDist_comm, ← subDist_eq_addDist_neg]
  rw [hperm, hneg_add, shannonEntropy_negDist] at hdim
  have h2 : shannonEntropy (addDist (addDist A A) (negDist A)) ≤
      2 * shannonEntropy (subDist A A) - shannonEntropy A := by linarith
  have h3 : shannonEntropy (addDist A A) - shannonEntropy A ≤ 2 * ruzsaDist A A := by
    unfold ruzsaDist; linarith
  exact ⟨h1, h2, h3⟩

/-- Sum of 6 independent laws `∑_{i : Fin 6} X_i`. -/
def sumSix (X : Fin 6 → FinDist G) : FinDist G :=
  (FinDist.piProd X).map (fun v => ∑ i : Fin 6, v i)

/-- **Six-Law Multi-Ruzsa Functional (`93S` §6 line 112):**
`D_*(X) = H(∑_{i : Fin 6} X_i) - (1 / 6) ∑_{i : Fin 6} H(X_i)`. -/
noncomputable def D_star (X : Fin 6 → FinDist G) : ℝ :=
  shannonEntropy (sumSix X) - (1 / 6 : ℝ) * ∑ i : Fin 6, shannonEntropy (X i)

theorem sumSix_eq_iterAdd (X : Fin 6 → FinDist G) :
    sumSix X = addDist (addDist (addDist (addDist (addDist (X 0) (X 1)) (X 2)) (X 3)) (X 4)) (X 5) := by
  -- Prove general `n`-step helper: `(piProd Y).map (∑)` equals iterated `addDist`!
  have hstep : ∀ (n : ℕ) (Y : Fin (n + 1) → FinDist G),
      (FinDist.piProd Y).map (fun v => ∑ i : Fin (n + 1), v i) =
      addDist ((FinDist.piProd (fun i : Fin n => Y i.castSucc)).map (fun v => ∑ i : Fin n, v i))
        (Y (Fin.last n)) := by
    intro n Y
    let e : (Fin (n + 1) → G) ≃ (Fin n → G) × G :=
      { toFun := fun v => (fun i => v i.castSucc, v (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        right_inv := fun ⟨u, g⟩ => by ext <;> simp }
    have hpi : (FinDist.piProd Y).map e =
        (FinDist.piProd (fun i : Fin n => Y i.castSucc)).prod (Y (Fin.last n)) := by
      apply FinDist.ext; intro ⟨u, g⟩
      rw [FinDist.map_equiv_pmf]
      simp only [FinDist.piProd, FinDist.prod, e, Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last]
    have hprod_map :
        ((FinDist.piProd (fun i : Fin n => Y i.castSucc)).map (fun v => ∑ i : Fin n, v i)).prod
          (Y (Fin.last n)) =
        ((FinDist.piProd (fun i : Fin n => Y i.castSucc)).prod (Y (Fin.last n))).map
          (fun p => (∑ i : Fin n, p.1 i, p.2)) := by
      apply FinDist.ext; intro ⟨s, g⟩
      simp only [FinDist.prod, FinDist.map, Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single g]
      · split_ifs <;> simp_all
      · intro g' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ g) h
    unfold addDist
    rw [hprod_map, ← hpi, FinDist.map_comp', FinDist.map_comp']
    congr 1; ext v
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.sum_univ_castSucc]
  have h1 : ∀ Y : Fin 1 → FinDist G, (FinDist.piProd Y).map (fun v => ∑ i : Fin 1, v i) = Y 0 := by
    intro Y
    let e : (Fin 1 → G) ≃ G := Equiv.funUnique (Fin 1) G
    have : (fun v : Fin 1 → G => ∑ i : Fin 1, v i) = e := by ext v; simp [e]
    rw [this]
    apply FinDist.ext; intro g
    rw [FinDist.map_equiv_pmf]
    simp [FinDist.piProd, e]
  unfold sumSix
  rw [hstep 5, hstep 4, hstep 3, hstep 2, hstep 1, h1]
  rfl

/-- **Six-Copy Multi-Ruzsa Bound (`93S` §6 line 113):**
`D_*(A, A, A, A, A, A) ≤ 10 * d(A, A)`! -/
theorem six_copy_Dstar_le_ten_ruzsaDist (A : FinDist G) :
    D_star (fun _ : Fin 6 => A) ≤ 10 * ruzsaDist A A := by
  have h2 := (iid_sum_le_two_diff A).2.2
  have hstep : ∀ B : FinDist G,
      shannonEntropy (addDist (addDist A B) A) - shannonEntropy (addDist A B) ≤ 2 * ruzsaDist A A := by
    intro B
    exact (diminishing_increments A B A).trans h2
  have hS2 : shannonEntropy (addDist A A) - shannonEntropy A ≤ 2 * ruzsaDist A A := h2
  have hS3 : shannonEntropy (addDist (addDist A A) A) - shannonEntropy (addDist A A) ≤ 2 * ruzsaDist A A :=
    hstep A
  have hS4 : shannonEntropy (addDist (addDist (addDist A A) A) A) -
      shannonEntropy (addDist (addDist A A) A) ≤ 2 * ruzsaDist A A := by
    have hcomm : addDist (addDist A A) A = addDist A (addDist A A) := addDist_comm _ _
    rw [hcomm]; exact hstep (addDist A A)
  have hS5 : shannonEntropy (addDist (addDist (addDist (addDist A A) A) A) A) -
      shannonEntropy (addDist (addDist (addDist A A) A) A) ≤ 2 * ruzsaDist A A := by
    have hcomm : addDist (addDist (addDist A A) A) A = addDist A (addDist (addDist A A) A) := addDist_comm _ _
    rw [hcomm]; exact hstep (addDist (addDist A A) A)
  have hS6 : shannonEntropy (addDist (addDist (addDist (addDist (addDist A A) A) A) A) A) -
      shannonEntropy (addDist (addDist (addDist (addDist A A) A) A) A) ≤ 2 * ruzsaDist A A := by
    have hcomm : addDist (addDist (addDist (addDist A A) A) A) A =
        addDist A (addDist (addDist (addDist A A) A) A) := addDist_comm _ _
    rw [hcomm]; exact hstep (addDist (addDist (addDist A A) A) A)
  unfold D_star
  rw [sumSix_eq_iterAdd]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Permuting the 6 summands preserves `sumSix`. -/
theorem sumSix_perm (X : Fin 6 → FinDist G) (σ : Equiv.Perm (Fin 6)) :
    sumSix (X ∘ σ) = sumSix X := by
  unfold sumSix
  let e : (Fin 6 → G) ≃ (Fin 6 → G) := Equiv.arrowCongr σ (Equiv.refl G)
  have hpi : (FinDist.piProd (X ∘ σ)).map e = FinDist.piProd X := by
    apply FinDist.ext; intro v
    rw [FinDist.map_equiv_pmf]
    simp only [FinDist.piProd, Function.comp_apply, e, Equiv.arrowCongr_symm,
      Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply]
    exact (Equiv.prod_comp σ (fun i => (X i).pmf (v i))).trans (Finset.prod_congr rfl fun i _ => rfl)
  rw [← hpi, FinDist.map_comp']
  congr 1; ext v
  simp only [Function.comp_apply, e, Equiv.arrowCongr_apply, Equiv.refl_apply]
  exact (Equiv.sum_comp σ.symm v).symm

/-- Each summand `X i` has entropy `≤ H(sumSix X)`, so `D_star X ≥ 0`. -/
theorem shannonEntropy_le_sumSix (X : Fin 6 → FinDist G) (i : Fin 6) :
    shannonEntropy (X i) ≤ shannonEntropy (sumSix X) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 i
  rw [← sumSix_perm X σ, sumSix_eq_iterAdd]
  have h0 : (X ∘ σ) 0 = X i := by simp [σ]
  have h1 := shannonEntropy_le_addDist_left ((X ∘ σ) 0) ((X ∘ σ) 1)
  have h2 := shannonEntropy_le_addDist_left (addDist ((X ∘ σ) 0) ((X ∘ σ) 1)) ((X ∘ σ) 2)
  have h3 := shannonEntropy_le_addDist_left (addDist (addDist ((X ∘ σ) 0) ((X ∘ σ) 1)) ((X ∘ σ) 2)) ((X ∘ σ) 3)
  have h4 := shannonEntropy_le_addDist_left
    (addDist (addDist (addDist ((X ∘ σ) 0) ((X ∘ σ) 1)) ((X ∘ σ) 2)) ((X ∘ σ) 3)) ((X ∘ σ) 4)
  have h5 := shannonEntropy_le_addDist_left
    (addDist (addDist (addDist (addDist ((X ∘ σ) 0) ((X ∘ σ) 1)) ((X ∘ σ) 2)) ((X ∘ σ) 3)) ((X ∘ σ) 4)) ((X ∘ σ) 5)
  have hle : shannonEntropy ((X ∘ σ) 0) ≤
      shannonEntropy (addDist (addDist (addDist (addDist (addDist ((X ∘ σ) 0) ((X ∘ σ) 1))
        ((X ∘ σ) 2)) ((X ∘ σ) 3)) ((X ∘ σ) 4)) ((X ∘ σ) 5)) := by linarith
  rwa [h0] at hle

theorem D_star_nonneg (X : Fin 6 → FinDist G) : 0 ≤ D_star X := by
  unfold D_star
  have hsum : (∑ i : Fin 6, shannonEntropy (X i)) ≤ ∑ _i : Fin 6, shannonEntropy (sumSix X) :=
    Finset.sum_le_sum fun i _ => shannonEntropy_le_sumSix X i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

/-- **Pairwise Entropy & Ruzsa Bounds from `b = D_*(X)` (`93S` §6 line 115):**
Each entropy obeys `h - 6 b ≤ H(X_i) ≤ h`, each distinct pair sum has `H(X_i + X_j) ≤ h`, and
every pair `(i, j)` obeys `d(X_i, X_j) ≤ 12 b`! -/
theorem D_star_pairwise_bounds (X : Fin 6 → FinDist G) :
    let b := D_star X
    let h := shannonEntropy (sumSix X)
    (∀ i : Fin 6, h - 6 * b ≤ shannonEntropy (X i) ∧ shannonEntropy (X i) ≤ h) ∧
    (∀ i j : Fin 6, i ≠ j → shannonEntropy (addDist (X i) (X j)) ≤ h) ∧
    (∀ i j : Fin 6, ruzsaDist (X i) (X j) ≤ 12 * b) := by
  intro b h
  have hle_i : ∀ i : Fin 6, shannonEntropy (X i) ≤ h := fun i => shannonEntropy_le_sumSix X i
  have hge_i : ∀ i : Fin 6, h - 6 * b ≤ shannonEntropy (X i) := by
    intro i
    have hsum_erase : (∑ j ∈ Finset.univ.erase i, shannonEntropy (X j)) ≤ 5 * h := by
      calc
        ∑ j ∈ Finset.univ.erase i, shannonEntropy (X j)
          ≤ ∑ _j ∈ Finset.univ.erase i, h := Finset.sum_le_sum fun j _ => hle_i j
        _ = 5 * h := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]
              norm_num
    have htot : shannonEntropy (X i) + ∑ j ∈ Finset.univ.erase i, shannonEntropy (X j) =
        ∑ j : Fin 6, shannonEntropy (X j) :=
      Finset.add_sum_erase Finset.univ (fun j => shannonEntropy (X j)) (Finset.mem_univ i)
    have hb_eq : 6 * b = 6 * h - ∑ j : Fin 6, shannonEntropy (X j) := by
      dsimp only [b, D_star, h]; ring
    linarith
  have hpair_add : ∀ i j : Fin 6, i ≠ j → shannonEntropy (addDist (X i) (X j)) ≤ h := by
    intro i j hij
    -- Build a permutation `σ` sending `0 ↦ i` and `1 ↦ j`!
    let σ1 : Equiv.Perm (Fin 6) := Equiv.swap 0 i
    let j' : Fin 6 := σ1.symm j
    have hj'_ne : j' ≠ 0 := by
      intro h0
      have : j = σ1 0 := by rw [← h0]; simp [j']
      simp [σ1] at this
      exact hij this.symm
    let σ : Equiv.Perm (Fin 6) := σ1.trans (Equiv.swap 1 j')
    -- Wait: compose `Equiv.swap 1 j'` FIRST then `σ1` so `σ 0 = σ1 (swap 1 j' 0) = σ1 0 = i` and `σ 1 = σ1 j' = j`!
    let τ : Equiv.Perm (Fin 6) := (Equiv.swap 1 j').trans σ1
    have hτ0 : τ 0 = i := by
      dsimp only [τ, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 6) ≠ 1) hj'_ne.symm]
      simp [σ1]
    have hτ1 : τ 1 = j := by
      dsimp only [τ, Equiv.trans_apply]
      rw [Equiv.swap_apply_left]
      simp [j']
    have heq : h = shannonEntropy (sumSix (X ∘ τ)) := by dsimp [h]; rw [sumSix_perm]
    have hX0 : (X ∘ τ) 0 = X i := by simp [hτ0]
    have hX1 : (X ∘ τ) 1 = X j := by simp [hτ1]
    have h2 := shannonEntropy_le_addDist_left (addDist ((X ∘ τ) 0) ((X ∘ τ) 1)) ((X ∘ τ) 2)
    have h3 := shannonEntropy_le_addDist_left (addDist (addDist ((X ∘ τ) 0) ((X ∘ τ) 1)) ((X ∘ τ) 2)) ((X ∘ τ) 3)
    have h4 := shannonEntropy_le_addDist_left
      (addDist (addDist (addDist ((X ∘ τ) 0) ((X ∘ τ) 1)) ((X ∘ τ) 2)) ((X ∘ τ) 3)) ((X ∘ τ) 4)
    have h5 := shannonEntropy_le_addDist_left
      (addDist (addDist (addDist (addDist ((X ∘ τ) 0) ((X ∘ τ) 1)) ((X ∘ τ) 2)) ((X ∘ τ) 3)) ((X ∘ τ) 4)) ((X ∘ τ) 5)
    have hle : shannonEntropy (addDist ((X ∘ τ) 0) ((X ∘ τ) 1)) ≤ shannonEntropy (sumSix (X ∘ τ)) := by
      rw [sumSix_eq_iterAdd]; linarith
    rw [heq]
    rwa [hX0, hX1] at hle
  have hneg_dist : ∀ i k : Fin 6, i ≠ k → ruzsaDist (X i) (negDist (X k)) ≤ 6 * b := by
    intro i k hik
    unfold ruzsaDist
    have hsub_eq : subDist (X i) (negDist (X k)) = addDist (X i) (X k) := by
      rw [subDist_eq_addDist_neg]
      congr 1; unfold negDist; rw [FinDist.map_comp']
      have : (Neg.neg ∘ Neg.neg : G → G) = id := funext neg_neg
      rw [this, FinDist.map_id]
    rw [hsub_eq, shannonEntropy_negDist]
    linarith [hpair_add i k hik, hge_i i, hge_i k]
  have hruzsa : ∀ i j : Fin 6, ruzsaDist (X i) (X j) ≤ 12 * b := by
    intro i j
    -- Pick a third index `k ∈ Fin 6` distinct from both `i` and `j`!
    have hex : ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by
      have hcard : (Finset.univ.filter (fun k : Fin 6 => k ≠ i ∧ k ≠ j)).Nonempty := by
        have hsub : (Finset.univ \ ({i, j} : Finset (Fin 6))) ⊆
            Finset.univ.filter (fun k : Fin 6 => k ≠ i ∧ k ≠ j) := by
          intro k hk
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        have hpos : 0 < (Finset.univ \ ({i, j} : Finset (Fin 6))).card := by
          have h1 : ({i, j} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
          have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) ({i, j} : Finset (Fin 6))
          have h3 : (Finset.univ ∩ ({i, j} : Finset (Fin 6))).card ≤ 2 := by
            rw [Finset.univ_inter]; exact h1
          have h4 : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
          omega
        exact (Finset.card_pos.mp hpos).mono hsub
      rcases hcard with ⟨k, hk⟩
      exact ⟨k, (Finset.mem_filter.mp hk).2⟩
    rcases hex with ⟨k, hki, hkj⟩
    have htri := ruzsaDist_triangle (X i) (negDist (X k)) (X j)
    rw [ruzsaDist_symm (negDist (X k)) (X j)] at htri
    linarith [hneg_dist i k hki.symm, hneg_dist j k hkj.symm]
  exact ⟨fun i => ⟨hge_i i, hle_i i⟩, hpair_add, hruzsa⟩

/-- **Signed-Sum Entropy Inequality (`93S` §6 line 116):**
For independent `X, Y, Z` on `G` and any integer `a : ℤ`,
`H(X + a • Y) ≤ H(X + (a - 1) • Y - Z) + H(Y + Z) - H(Z)`. -/
theorem signed_sum_entropy_le (P Q R : FinDist G) (a : ℤ) :
    let base : FinDist ((G × G) × G) := (P.prod Q).prod R
    shannonEntropy (base.map (fun t => t.1.1 + a • t.1.2)) ≤
      shannonEntropy (base.map (fun t => t.1.1 + (a - 1) • t.1.2 - t.2)) +
      shannonEntropy (addDist Q R) - shannonEntropy R := by
  intro base
  let J : FinDist ((G × G) × (G × G)) :=
    base.map (fun t => ((t.1.1 + (a - 1) • t.1.2 - t.2, t.1.2 + t.2), (t.1.1, t.1.2)))
  let f : G × G → G := fun p => p.1 + a • p.2
  have hdp := entropy_dp_projection J f
  -- 1. `J` is an injective image of `base` (since `z = (y + z) - y`), so `H(J) = H(P) + H(Q) + H(R)`.
  have hJ_H : shannonEntropy J = shannonEntropy P + shannonEntropy Q + shannonEntropy R := by
    have hinj : Function.Injective
        (fun t : (G × G) × G => ((t.1.1 + (a - 1) • t.1.2 - t.2, t.1.2 + t.2), (t.1.1, t.1.2))) := by
      intro ⟨⟨x₁, y₁⟩, z₁⟩ ⟨⟨x₂, y₂⟩, z₂⟩ h
      have hx : x₁ = x₂ := congrArg (fun p => p.2.1) h
      have hy : y₁ = y₂ := congrArg (fun p => p.2.2) h
      have hyz : y₁ + z₁ = y₂ + z₂ := congrArg (fun p => p.1.2) h
      have hz : z₁ = z₂ := by subst hy; exact add_left_cancel hyz
      subst hx hy hz; rfl
    rw [shannonEntropy_map_eq_of_inj hinj, shannonEntropy_prod, shannonEntropy_prod]
  -- 2. `J.snd = P.prod Q`.
  have hJsnd : J.snd = P.prod Q := by
    rw [FinDist.snd_eq_map, FinDist.map_comp']
    change base.map Prod.fst = P.prod Q
    rw [← FinDist.fst_eq_map, FinDist.prod_fst]
  have hfB : J.snd.map f = base.map (fun t => t.1.1 + a • t.1.2) := by
    rw [hJsnd]
    have h1 : base.map (fun t : (G × G) × G => t.1) = P.prod Q := by
      rw [← FinDist.fst_eq_map, FinDist.prod_fst]
    rw [← h1, FinDist.map_comp']; rfl
  -- 3. `(A, f(B))` is determined by `A` since `(x + (a - 1)•y - z) + (y + z) = x + a•y`!
  have hAfB : shannonEntropy (J.map (fun p => (p.1, f p.2))) ≤
      shannonEntropy (base.map (fun t => t.1.1 + (a - 1) • t.1.2 - t.2)) + shannonEntropy (addDist Q R) := by
    have hdet : J.map (fun p => (p.1, f p.2)) = J.fst.map (fun u : G × G => (u, u.1 + u.2)) := by
      rw [FinDist.fst_eq_map, FinDist.map_comp', FinDist.map_comp', FinDist.map_comp']
      congr 1; funext ⟨⟨x, y⟩, z⟩
      simp only [Function.comp_apply, f, Prod.mk.injEq, true_and]
      rw [sub_zsmul, one_zsmul]
      abel
    rw [hdet, shannonEntropy_pair_eq_of_det]
    have hsub := shannonEntropy_le_fst_add_snd J.fst
    have h1 : J.fst.fst = base.map (fun t => t.1.1 + (a - 1) • t.1.2 - t.2) := by
      rw [FinDist.fst_eq_map, FinDist.fst_eq_map, FinDist.map_comp', FinDist.map_comp']; rfl
    have h2 : J.fst.snd = addDist Q R := by
      rw [FinDist.fst_eq_map, FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']
      have hmarg : base.map (fun t : (G × G) × G => (t.1.2, t.2)) = Q.prod R := by
        apply FinDist.ext; intro ⟨y, z⟩
        simp only [base, FinDist.map, FinDist.prod, Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single y]
        · have hinner : (∑ x : G, ∑ z' : G,
              if (y, z') = (y, z) then P.pmf x * Q.pmf y * R.pmf z' else 0) =
              ∑ x : G, P.pmf x * Q.pmf y * R.pmf z := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single z]
            · simp
            · intro z' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ z) h
          rw [hinner, ← Finset.sum_mul, ← Finset.sum_mul, P.sum_eq_one, one_mul]
        · intro y' _ hne; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z' _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ y) h
      calc
        base.map _ = (base.map (fun t : (G × G) × G => (t.1.2, t.2))).map (fun p => p.1 + p.2) := by
          rw [FinDist.map_comp']; rfl
        _ = addDist Q R := by rw [hmarg]; rfl
    rw [h1, h2] at hsub
    exact hsub
  rw [hJ_H, hfB, hJsnd, shannonEntropy_prod] at hdp
  linarith

/-- **Unconditional Conditional-Copy Inequality (`93S` §6 lines 126, 141):**
For ANY joint law `J : FinDist (G × G)` of `(U, V)` with `W = U + V` and conditionally i.i.d.
`(U, U')` given `V` (`C := J.condCopy`),
`H(U - U' | V) ≤ H(U - U') ≤ 2 H(W) - H(V) + 2 I(V; U)`, and hence the average conditional
self-distance satisfies
`∑_{v : V(v) > 0} P(v) d(U|v, U|v) ≤ 2 H(W) - H(V) - H(U) + 3 I(V; U)`. -/
theorem cond_copy_ineq_uncond (J : FinDist (G × G)) :
    let C := J.condCopy
    let W := J.map (fun p => p.1 + p.2)
    condEntropy (C.map (fun t => (t.1.1 - t.1.2, t.2))) ≤
      shannonEntropy (C.map (fun t => t.1.1 - t.1.2)) ∧
    shannonEntropy (C.map (fun t => t.1.1 - t.1.2)) ≤
      2 * shannonEntropy W - shannonEntropy J.snd + 2 * mutualInfo J.swap ∧
    (∑ v : G, if h : 0 < J.snd.pmf v then
        J.snd.pmf v * ruzsaDist (J.condOnSnd v h) (J.condOnSnd v h) else 0) ≤
      2 * shannonEntropy W - shannonEntropy J.snd - shannonEntropy J.fst + 3 * mutualInfo J.swap := by
  intro C W
  -- Part 1: `H(U - U' | V) ≤ H(U - U')` by `condEntropy_le_fst`.
  have hpart1 : condEntropy (C.map (fun t => (t.1.1 - t.1.2, t.2))) ≤
      shannonEntropy (C.map (fun t => t.1.1 - t.1.2)) := by
    have hfst : (C.map (fun t => (t.1.1 - t.1.2, t.2))).fst = C.map (fun t => t.1.1 - t.1.2) := by
      rw [FinDist.fst_eq_map, FinDist.map_comp']; rfl
    rw [← hfst]
    exact condEntropy_le_fst _
  -- Part 2: Apply `entropy_dp_projection` to `K = ((W, W'), (U, U'))` and `f(u, u') = u - u'`!
  let K : FinDist ((G × G) × (G × G)) := C.map (fun t => ((t.1.1 + t.2, t.1.2 + t.2), (t.1.1, t.1.2)))
  let f : G × G → G := fun p => p.1 - p.2
  have hdp := entropy_dp_projection K f
  -- 2a. `K` is an injective image of `C` (`v = (u + v) - u`), and `H(C) = H(V) + 2 H(U | V)`!
  have hC_H : shannonEntropy C = shannonEntropy J.snd + 2 * condEntropy J := by
    have hC_cond := condEntropy_eq_sum C
    unfold condEntropy at hC_cond
    have hsum :
        (∑ v : G, if h : 0 < C.snd.pmf v then C.snd.pmf v * shannonEntropy (C.condOnSnd v h) else 0) =
        2 * condEntropy J := by
      rw [condEntropy_eq_sum J, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : 0 < J.snd.pmf v
      · have hvC : 0 < C.snd.pmf v := by rw [FinDist.condCopy_snd]; exact hv
        simp only [hv, hvC, ↓reduceDIte]
        have hpmf : C.snd.pmf v = J.snd.pmf v := congrArg (fun D => D.pmf v) (FinDist.condCopy_snd J)
        have hcond : C.condOnSnd v hvC = (J.condOnSnd v hv).prod (J.condOnSnd v hv) :=
          FinDist.condCopy_condOnSnd J v hv
        rw [hcond, hpmf, shannonEntropy_prod]
        ring
      · have hvC : ¬ 0 < C.snd.pmf v := by rw [FinDist.condCopy_snd]; exact hv
        simp only [hv, hvC, ↓reduceDIte, mul_zero]
    rw [hsum, FinDist.condCopy_snd] at hC_cond
    linarith
  have hK_H : shannonEntropy K = shannonEntropy J.snd + 2 * condEntropy J := by
    have hinj : Function.Injective (fun t : (G × G) × G => ((t.1.1 + t.2, t.1.2 + t.2), (t.1.1, t.1.2))) := by
      intro ⟨⟨u₁, u₁'⟩, v₁⟩ ⟨⟨u₂, u₂'⟩, v₂⟩ h
      have hu : u₁ = u₂ := congrArg (fun p => p.2.1) h
      have hu' : u₁' = u₂' := congrArg (fun p => p.2.2) h
      have hw : u₁ + v₁ = u₂ + v₂ := congrArg (fun p => p.1.1) h
      have hv : v₁ = v₂ := by subst hu; exact add_left_cancel hw
      subst hu hu' hv; rfl
    rw [shannonEntropy_map_eq_of_inj hinj, hC_H]
  -- 2b. Marginals of `C`: both `U` and `U'` have law `J.fst`, and both `W = U + V` and `W' = U' + V` have law `W`!
  have hC_U1 : C.map (fun t => t.1.1) = J.fst := by
    apply FinDist.ext; intro u
    simp only [C, FinDist.map, FinDist.condCopy, FinDist.fst, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : J.snd.pmf v = 0
      · simp [hv, J.pmf_eq_zero_of_snd_eq_zero hv]
      · simp only [hv, ↓reduceIte]
        rw [← Finset.sum_div, ← Finset.mul_sum]
        have hsum : (∑ x : G, J.pmf (x, v)) = J.snd.pmf v := rfl
        rw [hsum]; field_simp
    · intro u' _ hne; refine Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun v _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hC_U2 : C.map (fun t => t.1.2) = J.fst := by
    apply FinDist.ext; intro u
    simp only [C, FinDist.map, FinDist.condCopy, FinDist.fst, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single u]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : J.snd.pmf v = 0
      · simp [hv, J.pmf_eq_zero_of_snd_eq_zero hv]
      · simp only [hv, ↓reduceIte]
        rw [← Finset.sum_div, ← Finset.sum_mul]
        have hsum : (∑ x : G, J.pmf (x, v)) = J.snd.pmf v := rfl
        rw [hsum]; field_simp
    · intro u' _ hne; refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun v _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hC_W1 : C.map (fun t => t.1.1 + t.2) = W := by
    apply FinDist.ext; intro w
    simp only [C, W, FinDist.map, FinDist.condCopy, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : J.snd.pmf v = 0
    · simp [hv, J.pmf_eq_zero_of_snd_eq_zero hv]
    · simp only [hv, ↓reduceIte]
      split_ifs with huw
      · rw [← Finset.sum_div, ← Finset.mul_sum]
        have hsum : (∑ x : G, J.pmf (x, v)) = J.snd.pmf v := rfl
        rw [hsum]; field_simp
      · simp
  have hC_W2 : C.map (fun t => t.1.2 + t.2) = W := by
    apply FinDist.ext; intro w
    simp only [C, W, FinDist.map, FinDist.condCopy, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : J.snd.pmf v = 0
    · simp [hv, J.pmf_eq_zero_of_snd_eq_zero hv]
    · simp only [hv, ↓reduceIte]
      split_ifs with huw
      · rw [← Finset.sum_div, ← Finset.sum_mul]
        have hsum : (∑ x : G, J.pmf (x, v)) = J.snd.pmf v := rfl
        rw [hsum]; field_simp
      · simp
  -- 2c. `H(K.snd) = H(U, U') ≤ 2 H(U)`, `K.snd.map f = C.map (u - u')`, and `H(K.fst, f(K.snd)) = H(W, W') ≤ 2 H(W)`!
  have hKsnd_le : shannonEntropy K.snd ≤ 2 * shannonEntropy J.fst := by
    have hsub := shannonEntropy_le_fst_add_snd K.snd
    have h1 : K.snd.fst = J.fst := by
      rw [FinDist.fst_eq_map, FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']; exact hC_U1
    have h2 : K.snd.snd = J.fst := by
      rw [FinDist.snd_eq_map, FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']; exact hC_U2
    rw [h1, h2] at hsub; linarith
  have hfB : K.snd.map f = C.map (fun t => t.1.1 - t.1.2) := by
    rw [FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']; rfl
  have hAfB_le : shannonEntropy (K.map (fun p => (p.1, f p.2))) ≤ 2 * shannonEntropy W := by
    have hdet : K.map (fun p => (p.1, f p.2)) = K.fst.map (fun q : G × G => (q, q.1 - q.2)) := by
      rw [FinDist.fst_eq_map, FinDist.map_comp', FinDist.map_comp', FinDist.map_comp']
      congr 1; funext ⟨⟨u, u'⟩, v⟩
      simp only [Function.comp_apply, f, Prod.mk.injEq, true_and]
      abel
    rw [hdet, shannonEntropy_pair_eq_of_det]
    have hsub := shannonEntropy_le_fst_add_snd K.fst
    have h1 : K.fst.fst = W := by
      rw [FinDist.fst_eq_map, FinDist.fst_eq_map, FinDist.map_comp', FinDist.map_comp']; exact hC_W1
    have h2 : K.fst.snd = W := by
      rw [FinDist.snd_eq_map, FinDist.fst_eq_map, FinDist.map_comp', FinDist.map_comp']; exact hC_W2
    rw [h1, h2] at hsub; linarith
  have hMI_rel : condEntropy J = shannonEntropy J.fst - mutualInfo J.swap := by
    rw [mutualInfo_symm]; unfold condEntropy mutualInfo; ring
  have hpart2 : shannonEntropy (C.map (fun t => t.1.1 - t.1.2)) ≤
      2 * shannonEntropy W - shannonEntropy J.snd + 2 * mutualInfo J.swap := by
    rw [hK_H, hfB] at hdp
    linarith
  -- Part 3: Average conditional self-distance `∑_v P(v) d(U|v, U|v) = H(U - U' | V) - H(U | V)`!
  have hpart3 :
      (∑ v : G, if h : 0 < J.snd.pmf v then
        J.snd.pmf v * ruzsaDist (J.condOnSnd v h) (J.condOnSnd v h) else 0) ≤
      2 * shannonEntropy W - shannonEntropy J.snd - shannonEntropy J.fst + 3 * mutualInfo J.swap := by
    let D : FinDist (G × G) := C.map (fun t => (t.1.1 - t.1.2, t.2))
    have hD_snd : D.snd = J.snd := by
      rw [FinDist.snd_eq_map, FinDist.map_comp']
      change C.map Prod.snd = J.snd
      rw [← FinDist.snd_eq_map, FinDist.condCopy_snd]
    have hD_cond : ∀ (v : G) (hv : 0 < J.snd.pmf v),
        D.condOnSnd v (by rw [hD_snd]; exact hv) = subDist (J.condOnSnd v hv) (J.condOnSnd v hv) := by
      intro v hv
      apply FinDist.ext; intro z
      have hne : J.snd.pmf v ≠ 0 := ne_of_gt hv
      change D.pmf (z, v) / D.snd.pmf v = (subDist (J.condOnSnd v hv) (J.condOnSnd v hv)).pmf z
      rw [hD_snd]
      simp only [D, C, subDist, FinDist.map, FinDist.condCopy, FinDist.prod, FinDist.condOnSnd,
        Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_eq_single v]
      · simp only [Prod.mk.injEq, and_true, hne, ↓reduceIte]
        split_ifs with hz
        · field_simp
        · exact zero_div _
      · intro v' _ hnev; simp [hnev]
      · intro h; exact absurd (Finset.mem_univ v) h
    have havg_eq :
        (∑ v : G, if h : 0 < J.snd.pmf v then
          J.snd.pmf v * ruzsaDist (J.condOnSnd v h) (J.condOnSnd v h) else 0) =
        condEntropy D - condEntropy J := by
      rw [condEntropy_eq_sum D, condEntropy_eq_sum J, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : 0 < J.snd.pmf v
      · simp only [hv, ↓reduceDIte, hD_snd, hD_cond v hv, ruzsaDist]
        ring
      · have hvD : ¬ 0 < D.snd.pmf v := by rw [hD_snd]; exact hv
        simp only [hv, hvD, ↓reduceDIte, sub_self]
    rw [havg_eq]
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Exact `S`-Conditioned Conditional-Copy Inequality (`93S` §6 line 126):**
For ANY joint law `T : FinDist ((G × G) × Ω)` of `((U, V), S)` with `W = U + V`,
`H(U - U' | S, V) ≤ 2 H(W | S) - H(V | S) + 2 I(V; U | S)`,
where `H(U - U' | S, V) = ∑_{s : P(s) > 0} P(s) H((U - U')_s | V_s)`. -/
theorem cond_copy_ineq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (T : FinDist ((G × G) × Ω)) :
    (∑ s : Ω, if h : 0 < T.snd.pmf s then
      T.snd.pmf s * condEntropy ((T.condOnSnd s h).condCopy.map (fun t => (t.1.1 - t.1.2, t.2))) else 0) ≤
      2 * condEntropy (T.map (fun t => (t.1.1 + t.1.2, t.2))) -
      condEntropy (T.map (fun t => (t.1.2, t.2))) +
      2 * condMutualInfo (T.map (fun t => ((t.1.2, t.1.1), t.2))) := by
  let TW : FinDist (G × Ω) := T.map (fun t => (t.1.1 + t.1.2, t.2))
  let TV : FinDist (G × Ω) := T.map (fun t => (t.1.2, t.2))
  let Tsw : FinDist ((G × G) × Ω) := T.map (fun t => ((t.1.2, t.1.1), t.2))
  have hTW_snd : TW.snd = T.snd := by
    rw [FinDist.snd_eq_map, FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hTV_snd : TV.snd = T.snd := by
    rw [FinDist.snd_eq_map, FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hTsw_snd : Tsw.snd = T.snd := by
    rw [FinDist.snd_eq_map, FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hTW_cond : ∀ (s : Ω) (hs : 0 < T.snd.pmf s),
      TW.condOnSnd s (by rw [hTW_snd]; exact hs) = (T.condOnSnd s hs).map (fun p => p.1 + p.2) := by
    intro s hs
    apply FinDist.ext; intro w
    change TW.pmf (w, s) / TW.snd.pmf s = ((T.condOnSnd s hs).map (fun p => p.1 + p.2)).pmf w
    rw [hTW_snd]
    simp only [TW, FinDist.map, FinDist.condOnSnd, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single s]
    · simp only [Prod.mk.injEq, and_true]
      split_ifs with hw
      · rfl
      · exact zero_div _
    · intro s' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hTV_cond : ∀ (s : Ω) (hs : 0 < T.snd.pmf s),
      TV.condOnSnd s (by rw [hTV_snd]; exact hs) = (T.condOnSnd s hs).snd := by
    intro s hs
    apply FinDist.ext; intro v
    change TV.pmf (v, s) / TV.snd.pmf s = (T.condOnSnd s hs).snd.pmf v
    rw [hTV_snd]
    simp only [TV, FinDist.map, FinDist.snd, FinDist.condOnSnd, Finset.sum_filter,
      Fintype.sum_prod_type]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ s) h
    · intro v' _ hne; exact Finset.sum_eq_zero fun s' _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  have hTsw_cond : ∀ (s : Ω) (hs : 0 < T.snd.pmf s),
      Tsw.condOnSnd s (by rw [hTsw_snd]; exact hs) = (T.condOnSnd s hs).swap := by
    intro s hs
    apply FinDist.ext; intro ⟨v, u⟩
    simp only [FinDist.condOnSnd, hTsw_snd, Tsw, FinDist.swap]
    have hbij : Tsw.pmf ((v, u), s) = T.pmf ((u, v), s) := by
      let e : ((G × G) × Ω) ≃ ((G × G) × Ω) := Equiv.prodCongr (Equiv.prodComm G G) (Equiv.refl Ω)
      change (T.map e).pmf ((v, u), s) = T.pmf ((u, v), s)
      rw [FinDist.map_equiv_pmf e]; rfl
    rw [hbij]
  change _ ≤ 2 * condEntropy TW - condEntropy TV + 2 * condMutualInfo Tsw
  rw [condEntropy_eq_sum TW, condEntropy_eq_sum TV, condMutualInfo_eq_sum Tsw,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : 0 < T.snd.pmf s
  · have hsW : 0 < TW.snd.pmf s := by rw [hTW_snd]; exact hs
    have hsV : 0 < TV.snd.pmf s := by rw [hTV_snd]; exact hs
    have hsSw : 0 < Tsw.snd.pmf s := by rw [hTsw_snd]; exact hs
    simp only [hs, hsW, hsV, hsSw, ↓reduceDIte]
    have h1 : TW.snd.pmf s = T.snd.pmf s := congrArg (fun D => D.pmf s) hTW_snd
    have h2 : TV.snd.pmf s = T.snd.pmf s := congrArg (fun D => D.pmf s) hTV_snd
    have h3 : Tsw.snd.pmf s = T.snd.pmf s := congrArg (fun D => D.pmf s) hTsw_snd
    rw [hTW_cond s hs, hTV_cond s hs, hTsw_cond s hs, h1, h2, h3]
    have hbase := cond_copy_ineq_uncond (T.condOnSnd s hs)
    have h12 := hbase.1.trans hbase.2.1
    have hmul := mul_le_mul_of_nonneg_left h12 (le_of_lt hs)
    linarith
  · have hsW : ¬ 0 < TW.snd.pmf s := by rw [hTW_snd]; exact hs
    have hsV : ¬ 0 < TV.snd.pmf s := by rw [hTV_snd]; exact hs
    have hsSw : ¬ 0 < Tsw.snd.pmf s := by rw [hTsw_snd]; exact hs
    simp only [hs, hsW, hsV, hsSw, ↓reduceDIte]
    linarith

/-- Independent `6 × 6` cyclic array law (`93S` §6 line 119): entry `(i, j)` independently has law `X (i + j)`. -/
def arrayLaw (X : Fin 6 → FinDist G) : FinDist (Fin 6 × Fin 6 → G) :=
  FinDist.piProd (fun p : Fin 6 × Fin 6 => X (p.1 + p.2))

/-- **Exact `6 × 6` Array Identity (`93S` §6 line 122):**
For `R_i = ∑_j M_{i,j}`, `C_j = ∑_i M_{i,j}`, `line_j = (M_{i,j})_i`, and grand sum `S = ∑_{i,j} M_{i,j}`,
`6 * D_*(X) = D_*(C_j : j) + H(R | C) - (1 / 6) ∑_j H(line_j | C_j) + I(R; C | S)`. -/
theorem six_by_six_array_identity (X : Fin 6 → FinDist G) :
    let A := arrayLaw X
    let rowSums : (Fin 6 × Fin 6 → G) → (Fin 6 → G) := fun M i => ∑ j : Fin 6, M (i, j)
    let colSums : (Fin 6 × Fin 6 → G) → (Fin 6 → G) := fun M j => ∑ i : Fin 6, M (i, j)
    let colLine : Fin 6 → (Fin 6 × Fin 6 → G) → (Fin 6 → G) := fun j M i => M (i, j)
    let grandSum : (Fin 6 × Fin 6 → G) → G := fun M => ∑ i : Fin 6, ∑ j : Fin 6, M (i, j)
    let C_laws : Fin 6 → FinDist G := fun j => sumSix (fun i => X (i + j))
    6 * D_star X =
      D_star C_laws +
      condEntropy (A.map (fun M => (rowSums M, colSums M))) -
      (1 / 6 : ℝ) * (∑ j : Fin 6, condEntropy (A.map (fun M => (colLine j M, colSums M j)))) +
      condMutualInfo (A.map (fun M => ((rowSums M, colSums M), grandSum M))) := by
  intro A rowSums colSums colLine grandSum C_laws
  -- 1. `H(R) = 6 * H(sumSix X)` via currying `A` along rows (`Fin 6 → (Fin 6 → G)`).
  let eRow : (Fin 6 × Fin 6 → G) ≃ (Fin 6 → (Fin 6 → G)) := Equiv.curry (Fin 6) (Fin 6) G
  have hA_row : A.map eRow = FinDist.piProd (fun i : Fin 6 => FinDist.piProd (fun j : Fin 6 => X (i + j))) := by
    apply FinDist.ext; intro F
    rw [FinDist.map_equiv_pmf]
    simp only [A, arrayLaw, FinDist.piProd, eRow, Equiv.curry_symm_apply, Function.uncurry_apply_pair,
      Fintype.prod_prod_type]
  have hR_law : A.map rowSums = FinDist.piProd (fun i : Fin 6 => sumSix (fun j => X (i + j))) := by
    have hcomp : A.map rowSums = (A.map eRow).map (fun F i => ∑ j : Fin 6, F i j) := by
      rw [FinDist.map_comp']; rfl
    rw [hcomp, hA_row, FinDist.piProd_map_coordwise]
    rfl
  have hR_H : shannonEntropy (A.map rowSums) = 6 * shannonEntropy (sumSix X) := by
    rw [hR_law, shannonEntropy_piProd]
    have hterm : ∀ i : Fin 6, shannonEntropy (sumSix (fun j => X (i + j))) = shannonEntropy (sumSix X) := by
      intro i
      change shannonEntropy (sumSix (X ∘ Equiv.addLeft i)) = _
      rw [sumSix_perm]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- 2. `A.map colSums = piProd C_laws`, and `A.map grandSum = sumSix C_laws`!
  let eCol : (Fin 6 × Fin 6 → G) ≃ (Fin 6 → (Fin 6 → G)) :=
    { toFun := fun M j i => M (i, j)
      invFun := fun F p => F p.2 p.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hA_col : A.map eCol = FinDist.piProd (fun j : Fin 6 => FinDist.piProd (fun i : Fin 6 => X (i + j))) := by
    apply FinDist.ext; intro F
    rw [FinDist.map_equiv_pmf]
    simp only [A, arrayLaw, FinDist.piProd, eCol, Equiv.coe_fn_symm_mk, Fintype.prod_prod_type_right]
  have hC_law : A.map colSums = FinDist.piProd C_laws := by
    have hcomp : A.map colSums = (A.map eCol).map (fun F j => ∑ i : Fin 6, F j i) := by
      rw [FinDist.map_comp']; rfl
    rw [hcomp, hA_col, FinDist.piProd_map_coordwise]
    rfl
  have hS_law : A.map grandSum = sumSix C_laws := by
    have hcomp : A.map grandSum = (A.map colSums).map (fun v => ∑ j : Fin 6, v j) := by
      rw [FinDist.map_comp']
      congr 1; funext M
      simp only [Function.comp_apply, grandSum, colSums]
      exact Finset.sum_comm
    rw [hcomp, hC_law]; rfl
  -- 3. For each `j`, `A.map (colLine j) = piProd (fun i => X (i + j))` has entropy `∑ k, H(X k)`,
  --    and `A.map (fun M => colSums M j) = C_laws j`!
  have hLine_law : ∀ j : Fin 6, A.map (colLine j) = FinDist.piProd (fun i : Fin 6 => X (i + j)) := by
    intro j
    have hcomp : A.map (colLine j) = (A.map eCol).map (fun F => F j) := by
      rw [FinDist.map_comp']; rfl
    rw [hcomp, hA_col, FinDist.piProd_proj]
  have hLine_H : ∀ j : Fin 6, shannonEntropy (A.map (colLine j)) = ∑ k : Fin 6, shannonEntropy (X k) := by
    intro j
    rw [hLine_law j, shannonEntropy_piProd]
    exact Equiv.sum_comp (Equiv.addRight j) (fun k => shannonEntropy (X k))
  have hColJ_law : ∀ j : Fin 6, A.map (fun M => colSums M j) = C_laws j := by
    intro j
    have hcomp : A.map (fun M => colSums M j) = (A.map (colLine j)).map (fun v => ∑ i : Fin 6, v i) := by
      rw [FinDist.map_comp']; rfl
    rw [hcomp, hLine_law j]; rfl
  -- 4. Deterministic pair reductions for `H(line_j, C_j)`, `H(R, S)`, `H(C, S)`, `H(R, C, S)`!
  have hLineC : ∀ j : Fin 6,
      condEntropy (A.map (fun M => (colLine j M, colSums M j))) =
        (∑ k : Fin 6, shannonEntropy (X k)) - shannonEntropy (C_laws j) := by
    intro j
    unfold condEntropy
    have hdet : A.map (fun M => (colLine j M, colSums M j)) =
        (A.map (colLine j)).map (fun v => (v, ∑ i : Fin 6, v i)) := by
      rw [FinDist.map_comp']; rfl
    have hsnd : (A.map (fun M => (colLine j M, colSums M j))).snd = C_laws j := by
      rw [FinDist.snd_eq_map, FinDist.map_comp']; exact hColJ_law j
    rw [hdet, shannonEntropy_pair_eq_of_det, hLine_H j, ← hdet, hsnd]
  have hRC_snd : (A.map (fun M => (rowSums M, colSums M))).snd = A.map colSums := by
    rw [FinDist.snd_eq_map, FinDist.map_comp']; rfl
  let T := A.map (fun M => ((rowSums M, colSums M), grandSum M))
  have hT_snd : T.snd = A.map grandSum := by
    rw [FinDist.snd_eq_map, FinDist.map_comp']; rfl
  have hT1_H : shannonEntropy (T.map (fun t => (t.1.1, t.2))) = shannonEntropy (A.map rowSums) := by
    have hdet : T.map (fun t => (t.1.1, t.2)) = (A.map rowSums).map (fun r => (r, ∑ i : Fin 6, r i)) := by
      rw [FinDist.map_comp', FinDist.map_comp']; rfl
    rw [hdet, shannonEntropy_pair_eq_of_det]
  have hT1_snd : (T.map (fun t => (t.1.1, t.2))).snd = A.map grandSum := by
    rw [FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']; rfl
  have hT2_H : shannonEntropy (T.map (fun t => (t.1.2, t.2))) = shannonEntropy (A.map colSums) := by
    have hdet : T.map (fun t => (t.1.2, t.2)) = (A.map colSums).map (fun c => (c, ∑ j : Fin 6, c j)) := by
      rw [FinDist.map_comp', FinDist.map_comp']
      congr 1; funext M
      simp only [Function.comp_apply, grandSum, colSums, Prod.mk.injEq, true_and]
      exact Finset.sum_comm
    rw [hdet, shannonEntropy_pair_eq_of_det]
  have hT2_snd : (T.map (fun t => (t.1.2, t.2))).snd = A.map grandSum := by
    rw [FinDist.snd_eq_map, FinDist.map_comp', FinDist.map_comp']; rfl
  have hT_H : shannonEntropy T = shannonEntropy (A.map (fun M => (rowSums M, colSums M))) := by
    have hdet : T = (A.map (fun M => (rowSums M, colSums M))).map (fun p => (p, ∑ i : Fin 6, p.1 i)) := by
      rw [FinDist.map_comp']; rfl
    rw [hdet, shannonEntropy_pair_eq_of_det]
  -- 5. Exact algebraic cancellation!
  simp_rw [hLineC]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold D_star condMutualInfo condEntropy
  change 6 * (shannonEntropy (sumSix X) - 1 / 6 * ∑ i : Fin 6, shannonEntropy (X i)) =
    (shannonEntropy (sumSix C_laws) - 1 / 6 * ∑ j : Fin 6, shannonEntropy (C_laws j)) +
    (shannonEntropy (A.map (fun M => (rowSums M, colSums M))) -
      shannonEntropy (A.map (fun M => (rowSums M, colSums M))).snd) -
    1 / 6 * (6 * (∑ k : Fin 6, shannonEntropy (X k)) - ∑ j : Fin 6, shannonEntropy (C_laws j)) +
    ((shannonEntropy (T.map (fun t => (t.1.1, t.2))) - shannonEntropy (T.map (fun t => (t.1.1, t.2))).snd) +
     (shannonEntropy (T.map (fun t => (t.1.2, t.2))) - shannonEntropy (T.map (fun t => (t.1.2, t.2))).snd) -
     (shannonEntropy T - shannonEntropy T.snd))
  rw [hRC_snd, hT1_H, hT1_snd, hT2_H, hT2_snd, hT_H, hT_snd, hR_H, hS_law]
  ring

/-- Additive stabilizer subgroup `{ g : G | ∀ x, P.pmf (x + g) = P.pmf x }` of a distribution `P`. -/
def stabSubgroup (P : FinDist G) : AddSubgroup G where
  carrier := { g : G | ∀ x : G, P.pmf (x + g) = P.pmf x }
  zero_mem' := fun x => by simp
  add_mem' := fun {a b} ha hb x => by rw [← add_assoc, hb, ha]
  neg_mem' := fun {a} ha x => by
    have h := ha (x - a)
    rw [sub_add_cancel] at h
    simpa [sub_eq_add_neg] using h.symm

/-- Finite coset `{ x : G | x - a ∈ H }` of an additive subgroup `H`. -/
noncomputable def cosetFinset (H : AddSubgroup G) (a : G) : Finset G := by
  classical exact Finset.univ.filter (fun x => x - a ∈ H)

omit [DecidableEq G] in
theorem mem_cosetFinset_iff (H : AddSubgroup G) (a x : G) :
    x ∈ cosetFinset H a ↔ x - a ∈ H := by
  classical simp [cosetFinset]

omit [DecidableEq G] in
theorem cosetFinset_nonempty (H : AddSubgroup G) (a : G) : (cosetFinset H a).Nonempty :=
  ⟨a, (mem_cosetFinset_iff H a a).mpr (by simp)⟩

/-- Finite carrier `{ x : G | x ∈ H }` of an additive subgroup `H`. -/
noncomputable def subgroupFinset (H : AddSubgroup G) : Finset G := by
  classical exact Finset.univ.filter (fun x => x ∈ H)

omit [DecidableEq G] in
theorem mem_subgroupFinset_iff (H : AddSubgroup G) (x : G) :
    x ∈ subgroupFinset H ↔ x ∈ H := by
  classical simp [subgroupFinset]

omit [DecidableEq G] in
theorem subgroupFinset_nonempty (H : AddSubgroup G) : (subgroupFinset H).Nonempty :=
  ⟨0, (mem_subgroupFinset_iff H 0).mpr H.zero_mem⟩

/-- **Zero-Entropy-Growth Subgroup-Coset Characterization (`93S` §6 line 127):**
If independent `X ~ P` and `Y ~ Q` satisfy `H(X + Y) = H(X) = H(Y)`, then `H := stabSubgroup P`
equals `stabSubgroup Q`, and BOTH `P` and `Q` are uniform distributions on cosets of `H`! -/
theorem zero_entropy_growth_coset_uniform (P Q : FinDist G)
    (hP : shannonEntropy (addDist P Q) = shannonEntropy P)
    (hQ : shannonEntropy (addDist P Q) = shannonEntropy Q) :
    let H := stabSubgroup P
    ∃ (a b : G),
      P = FinDist.uniform (cosetFinset H a) (cosetFinset_nonempty H a) ∧
      Q = FinDist.uniform (cosetFinset H b) (cosetFinset_nonempty H b) := by
  intro H
  -- Step 1: `I(X + Y; Y) = 0` gives `P(z - y) = (P + Q)(z)` for all `y ∈ supp Q`.
  have hstabP : ∀ y₁ ∈ Q.supp, ∀ y₂ ∈ Q.supp, y₁ - y₂ ∈ H := by
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun p => (p.1 - p.2, p.2)
        left_inv := fun ⟨x, y⟩ => by ext <;> simp
        right_inv := fun ⟨z, y⟩ => by ext <;> simp }
    let J := (P.prod Q).map e
    have hJ_H : shannonEntropy J = shannonEntropy P + shannonEntropy Q := by
      rw [shannonEntropy_map_eq_of_equiv e, shannonEntropy_prod]
    have hJ_fst : J.fst = addDist P Q := by
      rw [FinDist.fst_eq_map, FinDist.map_comp']; rfl
    have hJ_snd : J.snd = Q := by
      rw [FinDist.snd_eq_map, FinDist.map_comp']
      change (P.prod Q).map Prod.snd = Q
      rw [← FinDist.snd_eq_map, FinDist.prod_snd]
    have hMI0 : mutualInfo J = 0 := by
      unfold mutualInfo; rw [hJ_H, hJ_fst, hJ_snd, hP]; ring
    have hind : J = J.fst.prod J.snd := (mutualInfo_eq_zero_iff J).mp hMI0
    have hpmf : ∀ z y : G, P.pmf (z - y) * Q.pmf y = (addDist P Q).pmf z * Q.pmf y := by
      intro z y
      have h := congrArg (fun D : FinDist (G × G) => D.pmf (z, y)) hind
      rw [hJ_fst, hJ_snd] at h
      simp only [J, FinDist.map_equiv_pmf e, FinDist.prod, e, Equiv.coe_fn_symm_mk] at h
      exact h
    intro y₁ hy₁ y₂ hy₂ x
    have hq1 : Q.pmf y₁ ≠ 0 := (Q.mem_supp_iff y₁).mp hy₁
    have hq2 : Q.pmf y₂ ≠ 0 := (Q.mem_supp_iff y₂).mp hy₂
    have h1 := mul_right_cancel₀ hq1 (hpmf (x + y₁) y₁)
    have h2 := mul_right_cancel₀ hq2 (hpmf (x + y₁) y₂)
    rw [add_sub_cancel_right] at h1
    rw [show x + (y₁ - y₂) = x + y₁ - y₂ by abel, h2, ← h1]
  -- Step 2: Symmetrically, `I(X + Y; X) = 0` gives `x₁ - x₂ ∈ stabSubgroup Q` for all `x₁, x₂ ∈ supp P`.
  let H' := stabSubgroup Q
  have hstabQ : ∀ x₁ ∈ P.supp, ∀ x₂ ∈ P.supp, x₁ - x₂ ∈ H' := by
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.1 + p.2, p.1)
        invFun := fun p => (p.2, p.1 - p.2)
        left_inv := fun ⟨x, y⟩ => by ext <;> simp
        right_inv := fun ⟨z, x⟩ => by ext <;> simp }
    let J := (P.prod Q).map e
    have hJ_H : shannonEntropy J = shannonEntropy P + shannonEntropy Q := by
      rw [shannonEntropy_map_eq_of_equiv e, shannonEntropy_prod]
    have hJ_fst : J.fst = addDist P Q := by
      rw [FinDist.fst_eq_map, FinDist.map_comp']; rfl
    have hJ_snd : J.snd = P := by
      rw [FinDist.snd_eq_map, FinDist.map_comp']
      change (P.prod Q).map Prod.fst = P
      rw [← FinDist.fst_eq_map, FinDist.prod_fst]
    have hMI0 : mutualInfo J = 0 := by
      unfold mutualInfo; rw [hJ_H, hJ_fst, hJ_snd, hQ]; ring
    have hind : J = J.fst.prod J.snd := (mutualInfo_eq_zero_iff J).mp hMI0
    have hpmf : ∀ z x : G, P.pmf x * Q.pmf (z - x) = (addDist P Q).pmf z * P.pmf x := by
      intro z x
      have h := congrArg (fun D : FinDist (G × G) => D.pmf (z, x)) hind
      rw [hJ_fst, hJ_snd] at h
      simp only [J, FinDist.map_equiv_pmf e, FinDist.prod, e, Equiv.coe_fn_symm_mk] at h
      exact h
    intro x₁ hx₁ x₂ hx₂ y
    have hp1 : P.pmf x₁ ≠ 0 := (P.mem_supp_iff x₁).mp hx₁
    have hp2 : P.pmf x₂ ≠ 0 := (P.mem_supp_iff x₂).mp hx₂
    have h1' := hpmf (y + x₁) x₁
    rw [mul_comm (P.pmf x₁)] at h1'
    have h1 := mul_right_cancel₀ hp1 h1'
    have h2' := hpmf (y + x₁) x₂
    rw [mul_comm (P.pmf x₂)] at h2'
    have h2 := mul_right_cancel₀ hp2 h2'
    rw [add_sub_cancel_right] at h1
    rw [show y + (x₁ - x₂) = y + x₁ - x₂ by abel, h2, ← h1]
  -- Step 3: Pick `a ∈ P.supp`, `b ∈ Q.supp` and close `|H| ≤ |P.supp| ≤ |H'| ≤ |Q.supp| ≤ |H|`!
  rcases P.supp_nonempty with ⟨a, ha⟩
  rcases Q.supp_nonempty with ⟨b, hb⟩
  let cosetP_H : Finset G := cosetFinset H a
  let cosetP_H' : Finset G := cosetFinset H' a
  let cosetQ_H' : Finset G := cosetFinset H' b
  let cosetQ_H : Finset G := cosetFinset H b
  have h1 : cosetP_H ⊆ P.supp := by
    intro x hx
    have hmem : x - a ∈ H := (mem_cosetFinset_iff H a x).mp hx
    have heq : P.pmf x = P.pmf a := by
      have := hmem a; rwa [add_sub_cancel] at this
    exact (P.mem_supp_iff x).mpr (heq ▸ (P.mem_supp_iff a).mp ha)
  have h2 : P.supp ⊆ cosetP_H' := by
    intro x hx
    exact (mem_cosetFinset_iff H' a x).mpr (hstabQ x hx a ha)
  have h3 : cosetQ_H' ⊆ Q.supp := by
    intro y hy
    have hmem : y - b ∈ H' := (mem_cosetFinset_iff H' b y).mp hy
    have heq : Q.pmf y = Q.pmf b := by
      have := hmem b; rwa [add_sub_cancel] at this
    exact (Q.mem_supp_iff y).mpr (heq ▸ (Q.mem_supp_iff b).mp hb)
  have h4 : Q.supp ⊆ cosetQ_H := by
    intro y hy
    exact (mem_cosetFinset_iff H b y).mpr (hstabP y hy b hb)
  have hcard_H : cosetP_H.card = cosetQ_H.card := by
    refine Finset.card_bij (fun x _ => x - a + b) ?_ ?_ ?_
    · intro x hx
      rw [mem_cosetFinset_iff, add_sub_cancel_right]
      exact (mem_cosetFinset_iff H a x).mp hx
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp (add_right_cancel h)
    · intro y hy
      refine ⟨y - b + a, ?_, by abel⟩
      rw [mem_cosetFinset_iff, add_sub_cancel_right]
      exact (mem_cosetFinset_iff H b y).mp hy
  have hcard_H' : cosetP_H'.card = cosetQ_H'.card := by
    refine Finset.card_bij (fun x _ => x - a + b) ?_ ?_ ?_
    · intro x hx
      rw [mem_cosetFinset_iff, add_sub_cancel_right]
      exact (mem_cosetFinset_iff H' a x).mp hx
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp (add_right_cancel h)
    · intro y hy
      refine ⟨y - b + a, ?_, by abel⟩
      rw [mem_cosetFinset_iff, add_sub_cancel_right]
      exact (mem_cosetFinset_iff H' b y).mp hy
  have hc1 := Finset.card_le_card h1
  have hc2 := Finset.card_le_card h2
  have hc3 := Finset.card_le_card h3
  have hc4 := Finset.card_le_card h4
  have hP_eq_coset : P.supp = cosetP_H := (Finset.eq_of_subset_of_card_le h1 (by omega)).symm
  have hQ_eq_coset : Q.supp = cosetQ_H := Finset.eq_of_subset_of_card_le h4 (by omega)
  have hQ_eq_coset' : cosetQ_H' = cosetQ_H := Finset.eq_of_subset_of_card_le (h3.trans h4) (by omega)
  refine ⟨a, b, ?_, ?_⟩
  · have hconstP : ∀ x ∈ cosetP_H, P.pmf x = P.pmf a := by
      intro x hx
      have hmem := (mem_cosetFinset_iff H a x).mp hx a
      rwa [add_sub_cancel] at hmem
    have hvalP : P.pmf a = 1 / (cosetP_H.card : ℝ) := by
      have hsum := P.sum_supp_eq_one
      rw [hP_eq_coset] at hsum
      have hconst_sum : (∑ x ∈ cosetP_H, P.pmf x) = (cosetP_H.card : ℝ) * P.pmf a := by
        rw [Finset.sum_congr rfl hconstP, Finset.sum_const, nsmul_eq_mul]
      have hne : (cosetP_H.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr (cosetFinset_nonempty H a)).ne'
      rw [hconst_sum] at hsum
      field_simp; linarith
    apply FinDist.ext; intro x
    rw [FinDist.uniform_pmf]
    by_cases hx : x ∈ cosetFinset H a
    · simp only [hx, ↓reduceIte]
      rw [hconstP x hx, hvalP]
    · simp only [hx, ↓reduceIte]
      by_contra hne
      have hxsupp : x ∈ P.supp := (P.mem_supp_iff x).mpr hne
      rw [hP_eq_coset] at hxsupp
      exact hx hxsupp
  · have hconstQ : ∀ y ∈ cosetQ_H, Q.pmf y = Q.pmf b := by
      intro y hy
      rw [← hQ_eq_coset'] at hy
      have hmem := (mem_cosetFinset_iff H' b y).mp hy b
      rwa [add_sub_cancel] at hmem
    have hvalQ : Q.pmf b = 1 / (cosetQ_H.card : ℝ) := by
      have hsum := Q.sum_supp_eq_one
      rw [hQ_eq_coset] at hsum
      have hconst_sum : (∑ y ∈ cosetQ_H, Q.pmf y) = (cosetQ_H.card : ℝ) * Q.pmf b := by
        rw [Finset.sum_congr rfl hconstQ, Finset.sum_const, nsmul_eq_mul]
      have hne : (cosetQ_H.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr (cosetFinset_nonempty H b)).ne'
      rw [hconst_sum] at hsum
      field_simp; linarith
    apply FinDist.ext; intro y
    rw [FinDist.uniform_pmf]
    by_cases hy : y ∈ cosetFinset H b
    · simp only [hy, ↓reduceIte]
      rw [hconstQ y hy, hvalQ]
    · simp only [hy, ↓reduceIte]
      by_contra hne
      have hysupp : y ∈ Q.supp := (Q.mem_supp_iff y).mpr hne
      rw [hQ_eq_coset] at hysupp
      exact hy hysupp

/-- **Six-Law Zero-`D_*` Common-Subgroup Theorem (`93S` §6 line 127):**
If `D_star X = 0`, then ALL SIX laws `X 0, ..., X 5` are uniform distributions on cosets of ONE
common subgroup `H = stabSubgroup (X 0)`! -/
theorem six_law_zero_Dstar_common_coset (X : Fin 6 → FinDist G) (h0 : D_star X = 0) :
    let H := stabSubgroup (X 0)
    ∀ i : Fin 6,
      ∃ a : G, X i = FinDist.uniform (cosetFinset H a) (cosetFinset_nonempty H a) := by
  intro H
  have hpw := D_star_pairwise_bounds X
  have hall_eq : ∀ i : Fin 6, shannonEntropy (X i) = shannonEntropy (sumSix X) := by
    intro i
    have ⟨hge, hle⟩ := hpw.1 i
    rw [h0] at hge
    linarith
  have hpair_eq : ∀ i : Fin 6, i ≠ 0 →
      shannonEntropy (addDist (X 0) (X i)) = shannonEntropy (X 0) ∧
      shannonEntropy (addDist (X 0) (X i)) = shannonEntropy (X i) := by
    intro i hi0
    have hle := hpw.2.1 0 i hi0.symm
    have hge1 := shannonEntropy_le_addDist_left (X 0) (X i)
    have hge2 := shannonEntropy_le_addDist_right (X 0) (X i)
    rw [hall_eq 0] at hge1
    rw [hall_eq i] at hge2
    rw [hall_eq 0, hall_eq i]
    exact ⟨by linarith, by linarith⟩
  intro i
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨h1, h2⟩ := hpair_eq 1 (by decide)
    obtain ⟨a, _, hP, _⟩ := zero_entropy_growth_coset_uniform (X 0) (X 1) h1 h2
    exact ⟨a, hP⟩
  · obtain ⟨h1, h2⟩ := hpair_eq i hi0
    obtain ⟨_, b, _, hQ⟩ := zero_entropy_growth_coset_uniform (X 0) (X i) h1 h2
    exact ⟨b, hQ⟩

/-- Uniform distribution on a subgroup `H : AddSubgroup G`. -/
noncomputable def uniformSubgroup (H : AddSubgroup G) : FinDist G :=
  FinDist.uniform (subgroupFinset H) (subgroupFinset_nonempty H)

/-- **Coset Entropy Formula (`93S` §6 line 141):**
For any `A : FinDist G` and `H : AddSubgroup G` with uniform law `U_H = uniformSubgroup H`,
`H(A - U_H) = H(U_H) + H(A mod H)` and hence `H(A mod H) ≤ 2 * d(A, U_H)`. -/
theorem coset_sub_entropy_eq (A : FinDist G) (H : AddSubgroup G)
    [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] :
    let U_H := uniformSubgroup H
    let q : G → G ⧸ H := QuotientAddGroup.mk' H
    shannonEntropy (subDist A U_H) = shannonEntropy U_H + shannonEntropy (A.map q) ∧
    shannonEntropy (A.map q) ≤ 2 * ruzsaDist A U_H := by
  intro U_H q
  let Hfin : Finset G := subgroupFinset H
  have hHne : Hfin.Nonempty := subgroupFinset_nonempty H
  have hHpos : (0 : ℝ) < (Hfin.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hHne
  have hU_H : shannonEntropy U_H = Real.logb 2 (Hfin.card : ℝ) := shannonEntropy_uniform Hfin hHne
  -- Compute `(subDist A U_H).pmf y = (A.map q).pmf (q y) / |H|`.
  have hpmf : ∀ y : G, (subDist A U_H).pmf y = (1 / (Hfin.card : ℝ)) * (A.map q).pmf (q y) := by
    intro y
    simp only [subDist, FinDist.map, FinDist.prod, Finset.sum_filter, Fintype.sum_prod_type]
    have hL :
        (∑ x : G, ∑ h : G, if x - h = y then A.pmf x * U_H.pmf h else 0) =
        ∑ x : G, A.pmf x * U_H.pmf (x - y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x - y)]
      · simp
      · intro h _ hne
        have : x - h ≠ y := fun heq => hne (by rw [← heq]; abel)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hU : U_H.pmf (x - y) = if x - y ∈ Hfin then 1 / (Hfin.card : ℝ) else 0 := by
      dsimp only [U_H, uniformSubgroup, Hfin]
      rw [FinDist.uniform_pmf]
    have hiff : x - y ∈ Hfin ↔ q x = q y := by
      rw [mem_subgroupFinset_iff]
      change x - y ∈ H ↔ QuotientAddGroup.mk x = QuotientAddGroup.mk y
      rw [QuotientAddGroup.eq, show -x + y = -(x - y) by abel]
      exact ⟨fun hx => H.neg_mem hx, fun hx => by simpa using H.neg_mem hx⟩
    rw [hU]
    by_cases hxy : x - y ∈ Hfin
    · have hq : q x = q y := hiff.mp hxy
      simp only [hxy, hq, ↓reduceIte]; ring
    · have hq : q x ≠ q y := fun h => hxy (hiff.mpr h)
      simp only [hxy, hq, ↓reduceIte, mul_zero]
  -- Fiber cardinality of `q : G → G ⧸ H` is `Hfin.card` for every coset `c : G ⧸ H`!
  have hfiber_card : ∀ c : G ⧸ H, (Finset.univ.filter (fun y : G => q y = c)).card = Hfin.card := by
    intro c
    obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk'_surjective H c
    refine Finset.card_bij (fun y _ => y - y₀) ?_ ?_ ?_
    · intro y hy
      have hqy : q y = q y₀ := (Finset.mem_filter.mp hy).2
      have hmem : y - y₀ ∈ H := by
        change QuotientAddGroup.mk y = QuotientAddGroup.mk y₀ at hqy
        rw [QuotientAddGroup.eq] at hqy
        have := H.neg_mem hqy
        simpa [sub_eq_add_neg, add_comm] using this
      exact (mem_subgroupFinset_iff H _).mpr hmem
    · intro y₁ _ y₂ _ h; exact sub_left_inj.mp h
    · intro h hh
      have hhH : h ∈ H := (mem_subgroupFinset_iff H h).mp hh
      refine ⟨h + y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right h y₀⟩
      change QuotientAddGroup.mk (h + y₀) = QuotientAddGroup.mk y₀
      rw [QuotientAddGroup.eq]
      have : -(h + y₀) + y₀ = -h := by abel
      rw [this]; exact H.neg_mem hhH
  -- Part 1: Compute `shannonEntropy (subDist A U_H)` using `entTerm_mul` + fiberwise sum!
  have hpart1 : shannonEntropy (subDist A U_H) = shannonEntropy U_H + shannonEntropy (A.map q) := by
    rw [hU_H]
    unfold shannonEntropy
    rw [← FinDist.sum_fiberwise_univ q]
    have hfib : ∀ c : G ⧸ H,
        (∑ y ∈ Finset.univ.filter (fun y => q y = c), entTerm ((subDist A U_H).pmf y)) =
        entTerm ((A.map q).pmf c) + (A.map q).pmf c * Real.logb 2 (Hfin.card : ℝ) := by
      intro c
      have hterm : ∀ y ∈ Finset.univ.filter (fun y => q y = c),
          entTerm ((subDist A U_H).pmf y) =
            (1 / (Hfin.card : ℝ)) * entTerm ((A.map q).pmf c) +
            (A.map q).pmf c * (Real.logb 2 (Hfin.card : ℝ) / (Hfin.card : ℝ)) := by
        intro y hy
        have hqy : q y = c := (Finset.mem_filter.mp hy).2
        rw [hpmf y, hqy, entTerm_mul (by positivity) ((A.map q).nonneg c)]
        have hent_inv : entTerm (1 / (Hfin.card : ℝ)) = Real.logb 2 (Hfin.card : ℝ) / (Hfin.card : ℝ) := by
          unfold entTerm
          have hne : (1 / (Hfin.card : ℝ)) ≠ 0 := by positivity
          simp only [hne, ↓reduceIte]
          rw [one_div, Real.logb_inv]; ring
        rw [hent_inv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfiber_card c, nsmul_eq_mul]
      have hne : (Hfin.card : ℝ) ≠ 0 := ne_of_gt hHpos
      field_simp
    simp_rw [hfib]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, (A.map q).sum_eq_one, one_mul, add_comm]
  -- Part 2: `H(A | A mod H) ≤ log₂ |H| = H(U_H)` since each fiber of `q` has size `|H|`, hence `H(A mod H) ≤ 2 d(A, U_H)`.
  have hpart2 : shannonEntropy (A.map q) ≤ 2 * ruzsaDist A U_H := by
    let J : FinDist (G × (G ⧸ H)) := A.map (fun x => (x, q x))
    have hJ_H : shannonEntropy J = shannonEntropy A := shannonEntropy_pair_eq_of_det A q
    have hJ_snd : J.snd = A.map q := by rw [FinDist.snd_eq_map, FinDist.map_comp']; rfl
    have hcond_le : condEntropy J ≤ shannonEntropy U_H := by
      rw [condEntropy_eq_sum J]
      have hterm : ∀ c : G ⧸ H,
          (if h : 0 < J.snd.pmf c then J.snd.pmf c * shannonEntropy (J.condOnSnd c h) else 0) ≤
          J.snd.pmf c * Real.logb 2 (Hfin.card : ℝ) := by
        intro c
        by_cases hc : 0 < J.snd.pmf c
        · simp only [hc, ↓reduceDIte]
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hc)
          have hsupp_sub : (J.condOnSnd c hc).supp ⊆ Finset.univ.filter (fun y : G => q y = c) := by
            intro y hy
            have hpos := (J.condOnSnd c hc).pmf_pos_of_mem_supp hy
            simp only [FinDist.condOnSnd] at hpos
            have hJpos : 0 < J.pmf (y, c) := by
              by_contra hle; push Not at hle
              have : J.pmf (y, c) / J.snd.pmf c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hc)
              linarith
            have hqy : q y = c := by
              by_contra hne
              have hJ0 : J.pmf (y, c) = 0 := by
                simp only [J, FinDist.map, Finset.sum_filter]
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hxy : x = y
                · subst hxy; simp [hne]
                · simp [hxy]
              linarith
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hqy⟩
          have hcard_le : ((J.condOnSnd c hc).supp.card : ℝ) ≤ (Hfin.card : ℝ) := by
            rw [← hfiber_card c]; exact_mod_cast Finset.card_le_card hsupp_sub
          have hspos : (0 : ℝ) < ((J.condOnSnd c hc).supp.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr (J.condOnSnd c hc).supp_nonempty
          exact (shannonEntropy_le_logb_supp _).trans (Real.logb_le_logb_of_le (by norm_num) hspos hcard_le)
        · simp only [hc, ↓reduceDIte]
          have hlog_nn : 0 ≤ Real.logb 2 (Hfin.card : ℝ) := by
            have h1 : (1 : ℝ) ≤ (Hfin.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hHne
            exact Real.logb_nonneg (by norm_num) h1
          exact mul_nonneg (J.snd.nonneg c) hlog_nn
      calc
        _ ≤ ∑ c : G ⧸ H, J.snd.pmf c * Real.logb 2 (Hfin.card : ℝ) := Finset.sum_le_sum fun c _ => hterm c
        _ = (∑ c : G ⧸ H, J.snd.pmf c) * Real.logb 2 (Hfin.card : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = shannonEntropy U_H := by rw [J.snd.sum_eq_one, one_mul, hU_H]
    unfold condEntropy at hcond_le
    rw [hJ_H, hJ_snd] at hcond_le
    unfold ruzsaDist
    linarith
  exact ⟨hpart1, hpart2⟩

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hat
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hfun : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x := by
      funext x; exact Finset.prod_insert hat
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **6-Law PFR Minimizer Objective (`93S` §6 line 112):**
`pfrObj A ε X = D_*(X) + ε * (1 / 6) ∑_i d(X_i, A)`. -/
noncomputable def pfrObj (A : FinDist G) (ε : ℝ) (X : Fin 6 → FinDist G) : ℝ :=
  D_star X + ε * (1 / 6 : ℝ) * ∑ i : Fin 6, ruzsaDist (X i) A

/-- **Compactness Existence of the 6-Law PFR Minimizer (`93S` §6 line 112):**
For EVERY finite probability law `A : FinDist G` and `ε : ℝ`, `pfrObj A ε` attains a global
minimum on `Fin 6 → FinDist G`. -/
theorem exists_pfr_minimizer (A : FinDist G) (ε : ℝ) :
    ∃ X_star : Fin 6 → FinDist G, ∀ X : Fin 6 → FinDist G, pfrObj A ε X_star ≤ pfrObj A ε X := by
  -- Represent `Fin 6 → FinDist G` as the compact product simplex `S ⊆ (Fin 6 → G → ℝ)`.
  let S : Set (Fin 6 → G → ℝ) :=
    { v | (∀ i g, 0 ≤ v i g) ∧ (∀ i, ∑ g : G, v i g = 1) }
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Fin 6 => Set.pi Set.univ (fun _ : G => Set.Icc (0 : ℝ) 1)) := by
    intro v hv i _ g _
    refine ⟨hv.1 i g, ?_⟩
    rw [← hv.2 i]
    exact Finset.single_le_sum (fun x _ => hv.1 i x) (Finset.mem_univ g)
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { v : Fin 6 → G → ℝ | ∀ i g, 0 ≤ v i g } := by
      have heq : { v : Fin 6 → G → ℝ | ∀ i g, 0 ≤ v i g } =
          ⋂ (i : Fin 6) (g : G), { v : Fin 6 → G → ℝ | 0 ≤ v i g } := by ext v; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun g =>
        isClosed_le continuous_const ((continuous_apply g).comp (continuous_apply i))
    have h2 : IsClosed { v : Fin 6 → G → ℝ | ∀ i, ∑ g : G, v i g = 1 } := by
      have heq : { v : Fin 6 → G → ℝ | ∀ i, ∑ g : G, v i g = 1 } =
          ⋂ (i : Fin 6), { v : Fin 6 → G → ℝ | ∑ g : G, v i g = 1 } := by ext v; simp
      rw [heq]
      exact isClosed_iInter fun i =>
        isClosed_eq
          (continuous_sum_finset Finset.univ (fun g (v : Fin 6 → G → ℝ) => v i g)
            fun g _ => (continuous_apply g).comp (continuous_apply i))
          continuous_const
    exact h1.inter h2
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := ⟨fun _ => A.pmf, fun _ g => A.nonneg g, fun _ => A.sum_eq_one⟩
  -- Define raw continuous objective `F : (Fin 6 → G → ℝ) → ℝ` matching `pfrObj A ε` on `S`.
  let H_raw : (G → ℝ) → ℝ := fun p => ∑ g : G, entTerm (p g)
  let sumSix_raw : (Fin 6 → G → ℝ) → G → ℝ := fun v s =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin 6 → G => ∑ i : Fin 6, w i = s), ∏ i : Fin 6, v i (w i)
  let subA_raw : (G → ℝ) → G → ℝ := fun p d =>
    ∑ q ∈ Finset.univ.filter (fun q : G × G => q.1 - q.2 = d), p q.1 * A.pmf q.2
  let F : (Fin 6 → G → ℝ) → ℝ := fun v =>
    (H_raw (sumSix_raw v) - (1 / 6 : ℝ) * ∑ i : Fin 6, H_raw (v i)) +
    ε * (1 / 6 : ℝ) * ∑ i : Fin 6, (H_raw (subA_raw (v i)) - (H_raw (v i) + shannonEntropy A) / 2)
  have hF_cont : Continuous F := by
    have hH_cont : ∀ (φ : (Fin 6 → G → ℝ) → G → ℝ),
        (∀ g, Continuous (fun v => φ v g)) → Continuous (fun v => H_raw (φ v)) := fun φ hφ =>
      continuous_sum_finset Finset.univ (fun g v => entTerm (φ v g)) fun g _ =>
        continuous_entTerm.comp (hφ g)
    have hsumSix_cont : ∀ s : G, Continuous (fun v => sumSix_raw v s) := fun s =>
      continuous_sum_finset (Finset.univ.filter (fun w : Fin 6 → G => ∑ i : Fin 6, w i = s))
        (fun (w : Fin 6 → G) (v : Fin 6 → G → ℝ) => ∏ i : Fin 6, v i (w i)) fun w _ =>
          continuous_prod_finset Finset.univ (fun i (v : Fin 6 → G → ℝ) => v i (w i)) fun i _ =>
            (continuous_apply (w i)).comp (continuous_apply i)
    have hsubA_cont : ∀ (i : Fin 6) (d : G), Continuous (fun v : Fin 6 → G → ℝ => subA_raw (v i) d) :=
      fun i d =>
        continuous_sum_finset (Finset.univ.filter (fun q : G × G => q.1 - q.2 = d))
          (fun (q : G × G) (v : Fin 6 → G → ℝ) => v i q.1 * A.pmf q.2) fun q _ => by
            have hc : Continuous (fun v : Fin 6 → G → ℝ => v i q.1) :=
              (continuous_apply q.1).comp (continuous_apply i)
            exact hc.mul continuous_const
    have h1 : Continuous (fun v => H_raw (sumSix_raw v)) := hH_cont sumSix_raw hsumSix_cont
    have h2 : Continuous (fun v : Fin 6 → G → ℝ => ∑ i : Fin 6, H_raw (v i)) :=
      continuous_sum_finset Finset.univ (fun i (v : Fin 6 → G → ℝ) => H_raw (v i)) fun i _ =>
        hH_cont (fun v => v i) fun g => (continuous_apply g).comp (continuous_apply i)
    have h3 : Continuous (fun v : Fin 6 → G → ℝ =>
        ∑ i : Fin 6, (H_raw (subA_raw (v i)) - (H_raw (v i) + shannonEntropy A) / 2)) :=
      continuous_sum_finset Finset.univ
        (fun i (v : Fin 6 → G → ℝ) => H_raw (subA_raw (v i)) - (H_raw (v i) + shannonEntropy A) / 2)
        fun i _ =>
          (hH_cont (fun v => subA_raw (v i)) (hsubA_cont i)).sub
            (((hH_cont (fun v => v i) fun g => (continuous_apply g).comp (continuous_apply i)).add
              continuous_const).div_const 2)
    exact (h1.sub (continuous_const.mul h2)).add (continuous_const.mul h3)
  have hF_eq : ∀ X : Fin 6 → FinDist G, F (fun i => (X i).pmf) = pfrObj A ε X := by
    intro X
    dsimp only [F, H_raw, sumSix_raw, subA_raw, pfrObj, D_star, ruzsaDist, sumSix, subDist,
      shannonEntropy, FinDist.piProd, FinDist.map, FinDist.prod]
  obtain ⟨v_star, hv_mem, hv_min⟩ := hS_compact.exists_isMinOn hS_ne hF_cont.continuousOn
  let X_star : Fin 6 → FinDist G := fun i =>
    { pmf := v_star i
      nonneg := hv_mem.1 i
      sum_eq_one := hv_mem.2 i }
  refine ⟨X_star, fun X => ?_⟩
  rw [← hF_eq X_star, ← hF_eq X]
  exact hv_min ⟨fun i g => (X i).nonneg g, fun i => (X i).sum_eq_one⟩

/-- **Marton/PFR Entropic Minimizer Contraction → Uniform Subgroup Law (`93S` §6 lines 111–128):**
Given a minimizer `X_star` of `pfrObj A ε` (`ε > 0`) and a conditioned test ensemble `(U, Ω)`
whose average self-distance is `≤ C₁ * ε * D_*(X_star)` and whose average distance to `A` is
`≤ (1 / 6) ∑_i d(X_star i, A) + C₂ * D_*(X_star)` (with `(10 * C₁ + C₂) * ε < 1`),
the minimizer MUST satisfy `D_*(X_star) = 0`, whence there exists an `AddSubgroup G` `H` with
`d(A, U_H) ≤ (10 / ε + 1) * d(A, A)`! -/
theorem pfr_minimizer_contraction (A : FinDist G) {ε C₁ C₂ : ℝ} (hε : 0 < ε)
    (hcontract : (10 * C₁ + C₂) * ε < 1)
    (X_star : Fin 6 → FinDist G) (hmin : ∀ X : Fin 6 → FinDist G, pfrObj A ε X_star ≤ pfrObj A ε X)
    {Ω : Type*} [Fintype Ω] (J_test : FinDist (G × Ω))
    (hself : (∑ ω : Ω, if h : 0 < J_test.snd.pmf ω then
        J_test.snd.pmf ω * ruzsaDist (J_test.condOnSnd ω h) (J_test.condOnSnd ω h) else 0) ≤
      C₁ * ε * D_star X_star)
    (hdistA : (∑ ω : Ω, if h : 0 < J_test.snd.pmf ω then
        J_test.snd.pmf ω * ruzsaDist (J_test.condOnSnd ω h) A else 0) ≤
      (1 / 6 : ℝ) * (∑ i : Fin 6, ruzsaDist (X_star i) A) + C₂ * D_star X_star) :
    D_star X_star = 0 ∧
    ∃ H : AddSubgroup G, ruzsaDist A (uniformSubgroup H) ≤ (10 / ε + 1) * ruzsaDist A A := by
  -- Step 1: Test six i.i.d. copies of `J_test | ω` in `hmin` and average over `ω`, forcing `D_star X_star = 0`!
  have havg_min :
      pfrObj A ε X_star ≤
        ∑ ω : Ω, if h : 0 < J_test.snd.pmf ω then
          J_test.snd.pmf ω * (10 * ruzsaDist (J_test.condOnSnd ω h) (J_test.condOnSnd ω h) +
            ε * ruzsaDist (J_test.condOnSnd ω h) A) else 0 := by
    have hsum1 : (∑ ω : Ω, if 0 < J_test.snd.pmf ω then J_test.snd.pmf ω else 0) = 1 := by
      rw [← J_test.snd.sum_eq_one]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rfl
      · exact (le_antisymm (not_lt.mp h) (J_test.snd.nonneg ω)).symm
    calc
      pfrObj A ε X_star
        = (∑ ω : Ω, if 0 < J_test.snd.pmf ω then J_test.snd.pmf ω else 0) * pfrObj A ε X_star := by
            rw [hsum1, one_mul]
      _ = ∑ ω : Ω, if 0 < J_test.snd.pmf ω then J_test.snd.pmf ω * pfrObj A ε X_star else 0 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      _ ≤ ∑ ω : Ω, if h : 0 < J_test.snd.pmf ω then
            J_test.snd.pmf ω * (10 * ruzsaDist (J_test.condOnSnd ω h) (J_test.condOnSnd ω h) +
              ε * ruzsaDist (J_test.condOnSnd ω h) A) else 0 := by
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hω : 0 < J_test.snd.pmf ω
            · simp only [hω, ↓reduceIte, ↓reduceDIte]
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hω)
              have htest := hmin (fun _ : Fin 6 => J_test.condOnSnd ω hω)
              have h6 := six_copy_Dstar_le_ten_ruzsaDist (J_test.condOnSnd ω hω)
              unfold pfrObj at htest ⊢
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htest
              push_cast at htest
              linarith
            · simp only [hω, ↓reduceIte, ↓reduceDIte, le_rfl]
  have hRHS_bound :
      (∑ ω : Ω, if h : 0 < J_test.snd.pmf ω then
        J_test.snd.pmf ω * (10 * ruzsaDist (J_test.condOnSnd ω h) (J_test.condOnSnd ω h) +
          ε * ruzsaDist (J_test.condOnSnd ω h) A) else 0) ≤
      10 * (C₁ * ε * D_star X_star) +
        ε * ((1 / 6 : ℝ) * (∑ i : Fin 6, ruzsaDist (X_star i) A) + C₂ * D_star X_star) := by
    have hsplit :
        (∑ ω : Ω, if h : 0 < J_test.snd.pmf ω then
          J_test.snd.pmf ω * (10 * ruzsaDist (J_test.condOnSnd ω h) (J_test.condOnSnd ω h) +
            ε * ruzsaDist (J_test.condOnSnd ω h) A) else 0) =
        10 * (∑ ω : Ω, if h : 0 < J_test.snd.pmf ω then
          J_test.snd.pmf ω * ruzsaDist (J_test.condOnSnd ω h) (J_test.condOnSnd ω h) else 0) +
        ε * (∑ ω : Ω, if h : 0 < J_test.snd.pmf ω then
          J_test.snd.pmf ω * ruzsaDist (J_test.condOnSnd ω h) A else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hself (by norm_num : (0 : ℝ) ≤ 10)
    have h2 := mul_le_mul_of_nonneg_left hdistA (le_of_lt hε)
    linarith
  have hD0 : D_star X_star = 0 := by
    have hb_nn := D_star_nonneg X_star
    have hb_le : D_star X_star ≤ (10 * C₁ + C₂) * ε * D_star X_star := by
      unfold pfrObj at havg_min; linarith
    by_contra hne
    have hb_pos : 0 < D_star X_star := lt_of_le_of_ne hb_nn (Ne.symm hne)
    have hlt := mul_lt_mul_of_pos_right hcontract hb_pos
    linarith
  -- Step 2: By `six_law_zero_Dstar_common_coset`, every `X_star i` is a translate of `uniformSubgroup H`!
  refine ⟨hD0, stabSubgroup (X_star 0), ?_⟩
  let H := stabSubgroup (X_star 0)
  have hcosets := six_law_zero_Dstar_common_coset X_star hD0
  have hdist_eq : ∀ i : Fin 6, ruzsaDist (X_star i) A = ruzsaDist A (uniformSubgroup H) := by
    intro i
    obtain ⟨a, hXi⟩ := hcosets i
    have htrans : X_star i = translateDist (uniformSubgroup H) a := by
      rw [hXi]
      apply FinDist.ext; intro x
      rw [FinDist.uniform_pmf]
      unfold translateDist
      change (if x ∈ cosetFinset H a then 1 / ((cosetFinset H a).card : ℝ) else 0) =
        ((uniformSubgroup H).map (Equiv.addRight a)).pmf x
      rw [FinDist.map_equiv_pmf (Equiv.addRight a)]
      dsimp only [uniformSubgroup]
      rw [FinDist.uniform_pmf]
      have hcard_eq : (cosetFinset H a).card = (subgroupFinset H).card := by
        refine Finset.card_bij (fun y _ => y - a) ?_ ?_ ?_
        · intro y hy; exact (mem_subgroupFinset_iff H _).mpr ((mem_cosetFinset_iff H a y).mp hy)
        · intro y₁ _ y₂ _ h; exact sub_left_inj.mp h
        · intro h hh
          refine ⟨h + a, (mem_cosetFinset_iff H a _).mpr ?_, add_sub_cancel_right h a⟩
          rw [add_sub_cancel_right]; exact (mem_subgroupFinset_iff H h).mp hh
      have hiff : x ∈ cosetFinset H a ↔ (Equiv.addRight a).symm x ∈ subgroupFinset H := by
        simp only [mem_cosetFinset_iff, mem_subgroupFinset_iff, Equiv.addRight_symm_apply, ← sub_eq_add_neg]
      rw [hcard_eq]
      by_cases hx : x ∈ cosetFinset H a
      · have hx' := hiff.mp hx; simp only [hx, hx', ↓reduceIte]
      · have hx' : (Equiv.addRight a).symm x ∉ subgroupFinset H := fun h => hx (hiff.mpr h)
        simp only [hx, hx', ↓reduceIte]
    rw [htrans, ruzsaDist_translate_left, ruzsaDist_symm]
  -- Step 3: Compare `pfrObj A ε X_star ≤ pfrObj A ε (const A) ≤ (10 + ε) * d(A, A)`!
  have hvsA := hmin (fun _ : Fin 6 => A)
  have h6A := six_copy_Dstar_le_ten_ruzsaDist A
  unfold pfrObj at hvsA
  simp_rw [hdist_eq] at hvsA
  rw [hD0, zero_add] at hvsA
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvsA
  push_cast at hvsA
  have hε_bound : ε * ruzsaDist A (uniformSubgroup H) ≤ (10 + ε) * ruzsaDist A A := by linarith
  have hdiv : ruzsaDist A (uniformSubgroup H) ≤ ((10 + ε) * ruzsaDist A A) / ε :=
    (le_div_iff₀' hε).mpr hε_bound
  have hrw : ((10 + ε) * ruzsaDist A A) / ε = (10 / ε + 1) * ruzsaDist A A := by
    have hne : ε ≠ 0 := ne_of_gt hε; field_simp
  rwa [hrw] at hdiv

end EntropicRuzsa

/-! ### 3C. Random-Swap Matroid Supermartingale & Negatively-Associated Basis Sampling (`93S` §6 line 129) -/

section RandomSwapMatroid

private lemma card_eq_finrank_of_isColBasis {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {n : ℕ}
    (col : Fin n → V) {B : Finset (Fin n)} (hB : IsColBasis K col B) :
    B.card = Module.finrank K (Submodule.span K (Set.range col)) := by
  have hrange : Set.range (fun j : B => col j.1) = col '' (B : Set (Fin n)) := by
    ext v; simp
  rw [← hB.2, ← hrange, finrank_span_eq_card hB.1, Fintype.card_coe]

/-- **Brualdi Symmetric Basis Exchange Theorem on `Seam92S.IsColBasis` (`93S` §6 line 129):**
For any two column bases `B₁, B₂` of `col : Fin n → V` and any `e ∈ B₁ \ B₂`, there exists
`f ∈ B₂ \ B₁` admitting a reciprocal swap: BOTH `insert f (B₁.erase e)` and `insert e (B₂.erase f)`
are column bases! -/
theorem exists_reciprocal_basis_swap {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {n : ℕ}
    (col : Fin n → V) {B₁ B₂ : Finset (Fin n)}
    (hB₁ : IsColBasis K col B₁) (hB₂ : IsColBasis K col B₂)
    {e : Fin n} (he₁ : e ∈ B₁) (he₂ : e ∉ B₂) :
    ∃ f ∈ B₂, f ∉ B₁ ∧
      IsColBasis K col (insert f (B₁.erase e)) ∧
      IsColBasis K col (insert e (B₂.erase f)) := by
  let S : Subspace K V := Submodule.span K (Set.range col)
  let H_e : Subspace K V := Submodule.span K (col '' ((B₁.erase e : Finset (Fin n)) : Set (Fin n)))
  have hcard₁ : B₁.card = Module.finrank K S := card_eq_finrank_of_isColBasis col hB₁
  have hcard₂ : B₂.card = Module.finrank K S := card_eq_finrank_of_isColBasis col hB₂
  -- Step 1: `col e ∉ H_e` by linear independence of `B₁`.
  have he_not_mem : col e ∉ H_e := by
    intro hmem
    have hrange : col '' ((B₁.erase e : Finset (Fin n)) : Set (Fin n)) =
        Set.range (fun j : B₁.erase e => col j.1) := by ext v; simp [and_comm]
    dsimp only [H_e] at hmem
    rw [hrange, Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨d, hd⟩
    let g : B₁ → K := fun j =>
      if hj : j.1 = e then (-1 : K)
      else d ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
    have hsum0 : ∑ j : B₁, g j • col j.1 = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : B₁ => g j • col j.1)
        (Finset.mem_univ (⟨e, he₁⟩ : B₁))
      have hterm_e : g ⟨e, he₁⟩ • col e = -col e := by simp [g]
      have hrest :
          (∑ j ∈ Finset.univ.erase (⟨e, he₁⟩ : B₁), g j • col j.1) =
            ∑ j : B₁.erase e, d j • col j.1 := by
        refine Finset.sum_bij (fun j hj => ⟨j.1, Finset.mem_erase.mpr ⟨by
            intro h; exact (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Subtype.ext (congrArg (fun x : B₁.erase e => x.1) h))
          (fun k _ => ⟨⟨k.1, (Finset.mem_erase.mp k.2).2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp k.2).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun j hj => ?_)
        have hne : j.1 ≠ e := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
        simp [g, hne]
      rw [← hsplit, hterm_e, hrest, hd, neg_add_cancel]
    have hg0 := Fintype.linearIndependent_iff.mp hB₁.1 g hsum0 ⟨e, he₁⟩
    simp [g] at hg0
  -- Step 2: Expand `col e` in `B₂` (`∑ j : B₂, c j • col j.1 = col e`) and pick `f ∈ B₂` with `c f ≠ 0` and `col f ∉ H_e`.
  have he_in_B₂ : col e ∈ Submodule.span K (Set.range (fun j : B₂ => col j.1)) := by
    have hrange : Set.range (fun j : B₂ => col j.1) = col '' (B₂ : Set (Fin n)) := by ext v; simp
    rw [hrange, hB₂.2]
    exact Submodule.subset_span (Set.mem_range_self e)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp he_in_B₂
  have hex : ∃ j₀ : B₂, c j₀ ≠ 0 ∧ col j₀.1 ∉ H_e := by
    by_contra hall
    push Not at hall
    apply he_not_mem
    rw [← hc]
    refine Submodule.sum_mem H_e fun j _ => ?_
    by_cases hcj : c j = 0
    · rw [hcj, zero_smul]; exact H_e.zero_mem
    · exact H_e.smul_mem (c j) (hall j hcj)
  rcases hex with ⟨⟨f, hf₂⟩, hcf_ne, hf_not_He⟩
  have hfe : f ≠ e := fun h => he₂ (h ▸ hf₂)
  have hf₁ : f ∉ B₁ := fun h =>
    hf_not_He (Submodule.subset_span ⟨f, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hfe, h⟩), rfl⟩)
  let B₁' : Finset (Fin n) := insert f (B₁.erase e)
  let B₂' : Finset (Fin n) := insert e (B₂.erase f)
  have hf_not_erase : f ∉ B₁.erase e := fun h => hf₁ (Finset.mem_erase.mp h).2
  have he_not_erase : e ∉ B₂.erase f := fun h => he₂ (Finset.mem_erase.mp h).2
  have hcard₁' : B₁'.card = B₁.card := by
    rw [Finset.card_insert_of_notMem hf_not_erase, Finset.card_erase_of_mem he₁]
    have hpos : 0 < B₁.card := Finset.card_pos.mpr ⟨e, he₁⟩
    omega
  have hcard₂' : B₂'.card = B₂.card := by
    rw [Finset.card_insert_of_notMem he_not_erase, Finset.card_erase_of_mem hf₂]
    have hpos : 0 < B₂.card := Finset.card_pos.mpr ⟨f, hf₂⟩
    omega
  -- Step 3: Prove `IsColBasis K col B₁'`.
  have hB₁'_li : LinearIndependent K (fun j : B₁' => col j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : B₁' => g j • col j.1)
      (Finset.mem_univ (⟨f, Finset.mem_insert_self f _⟩ : B₁'))
    have hrest_in_He : (∑ j ∈ Finset.univ.erase (⟨f, Finset.mem_insert_self f _⟩ : B₁'), g j • col j.1) ∈ H_e := by
      refine Submodule.sum_mem H_e fun j hj => Submodule.smul_mem H_e _ ?_
      have hjne : j.1 ≠ f := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
      have hmem : j.1 ∈ B₁.erase e := (Finset.mem_insert.mp j.2).resolve_left hjne
      exact Submodule.subset_span ⟨j.1, Finset.mem_coe.mpr hmem, rfl⟩
    have hgf0 : g ⟨f, Finset.mem_insert_self f _⟩ = 0 := by
      by_contra hne
      apply hf_not_He
      have heq : col f = (-(g ⟨f, Finset.mem_insert_self f _⟩)⁻¹) •
          (∑ j ∈ Finset.univ.erase (⟨f, Finset.mem_insert_self f _⟩ : B₁'), g j • col j.1) := by
        have h1 : g ⟨f, Finset.mem_insert_self f _⟩ • col f =
            -(∑ j ∈ Finset.univ.erase (⟨f, Finset.mem_insert_self f _⟩ : B₁'), g j • col j.1) := by
          rw [← hsplit] at hg; exact eq_neg_of_add_eq_zero_left hg
        calc
          col f = (g ⟨f, Finset.mem_insert_self f _⟩)⁻¹ • (g ⟨f, Finset.mem_insert_self f _⟩ • col f) := by
              rw [inv_smul_smul₀ hne]
          _ = (-(g ⟨f, Finset.mem_insert_self f _⟩)⁻¹) •
                (∑ j ∈ Finset.univ.erase (⟨f, Finset.mem_insert_self f _⟩ : B₁'), g j • col j.1) := by
              rw [h1, smul_neg, neg_smul]
      rw [heq]
      exact H_e.smul_mem _ hrest_in_He
    -- Remaining coefficients vanish by linear independence of `B₁`!
    let g₁ : B₁ → K := fun j =>
      if hj : j.1 = e then 0 else g ⟨j.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj, j.2⟩)⟩
    have hsum1 : ∑ j : B₁, g₁ j • col j.1 = 0 := by
      have hsp1 := Finset.add_sum_erase Finset.univ (fun j : B₁ => g₁ j • col j.1)
        (Finset.mem_univ (⟨e, he₁⟩ : B₁))
      have hte : g₁ ⟨e, he₁⟩ • col e = 0 := by simp [g₁]
      rw [← hsp1, hte, zero_add]
      have hbij :
          (∑ j ∈ Finset.univ.erase (⟨e, he₁⟩ : B₁), g₁ j • col j.1) =
            ∑ j ∈ Finset.univ.erase (⟨f, Finset.mem_insert_self f _⟩ : B₁'), g j • col j.1 := by
        refine Finset.sum_bij
          (fun j hj => ⟨j.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩)⟩)
          (fun j _ => Finset.mem_erase.mpr ⟨by
            intro h
            have hv : j.1 = f := congrArg (fun x : B₁' => x.1) h
            exact hf₁ (hv ▸ j.2), Finset.mem_univ _⟩)
          (fun a _ b _ h => Subtype.ext (congrArg (fun x : B₁' => x.1) h))
          (fun k hk => ?_)
          (fun j hj => ?_)
        · have hkne : k.1 ≠ f := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
          have hmem : k.1 ∈ B₁.erase e := (Finset.mem_insert.mp k.2).resolve_left hkne
          exact ⟨⟨k.1, (Finset.mem_erase.mp hmem).2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hmem).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, Subtype.ext rfl⟩
        · have hjne : j.1 ≠ e := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
          simp [g₁, hjne]
      rw [hbij]
      rw [← hsplit, hgf0, zero_smul, zero_add] at hg
      exact hg
    have hg₁_0 := Fintype.linearIndependent_iff.mp hB₁.1 g₁ hsum1
    intro j
    by_cases hjf : j.1 = f
    · exact (show j = ⟨f, Finset.mem_insert_self f _⟩ from Subtype.ext hjf) ▸ hgf0
    · have hmem : j.1 ∈ B₁.erase e := (Finset.mem_insert.mp j.2).resolve_left hjf
      have hjne : j.1 ≠ e := (Finset.mem_erase.mp hmem).1
      have h0 := hg₁_0 ⟨j.1, (Finset.mem_erase.mp hmem).2⟩
      simp only [g₁, hjne, ↓reduceDIte] at h0
      exact h0
  have hB₁'_span : Submodule.span K (col '' (B₁' : Set (Fin n))) = S := by
    have hle : Submodule.span K (col '' (B₁' : Set (Fin n))) ≤ S :=
      Submodule.span_mono (fun _ ⟨i, _, hi⟩ => ⟨i, hi⟩)
    have hrange : Set.range (fun j : B₁' => col j.1) = col '' (B₁' : Set (Fin n)) := by ext v; simp
    have hfin : Module.finrank K (Submodule.span K (col '' (B₁' : Set (Fin n)))) = Module.finrank K S := by
      rw [← hrange, finrank_span_eq_card hB₁'_li, Fintype.card_coe, hcard₁', hcard₁]
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  -- Step 4: Prove `IsColBasis K col B₂'`.
  have hB₂'_span : Submodule.span K (col '' (B₂' : Set (Fin n))) = S := by
    have hle : Submodule.span K (col '' (B₂' : Set (Fin n))) ≤ S :=
      Submodule.span_mono (fun _ ⟨i, _, hi⟩ => ⟨i, hi⟩)
    apply le_antisymm hle
    dsimp only [S]
    rw [← hB₂.2, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj₂ : j ∈ B₂ := Finset.mem_coe.mp hj
    by_cases hjf : j = f
    · subst hjf
      have hsplit := Finset.add_sum_erase Finset.univ (fun k : B₂ => c k • col k.1)
        (Finset.mem_univ (⟨j, hj₂⟩ : B₂))
      have hcol_e : col e ∈ Submodule.span K (col '' (B₂' : Set (Fin n))) :=
        Submodule.subset_span ⟨e, Finset.mem_coe.mpr (Finset.mem_insert_self e _), rfl⟩
      have hrest_in :
          (∑ k ∈ Finset.univ.erase (⟨j, hj₂⟩ : B₂), c k • col k.1) ∈
            Submodule.span K (col '' (B₂' : Set (Fin n))) := by
        refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
        have hkne : k.1 ≠ j := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
        exact Submodule.subset_span
          ⟨k.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkne, k.2⟩)), rfl⟩
      have heq : col j = (c ⟨j, hj₂⟩)⁻¹ •
          (col e - ∑ k ∈ Finset.univ.erase (⟨j, hj₂⟩ : B₂), c k • col k.1) := by
        have h1 : c ⟨j, hj₂⟩ • col j =
            col e - ∑ k ∈ Finset.univ.erase (⟨j, hj₂⟩ : B₂), c k • col k.1 := by
          rw [← hsplit] at hc; exact eq_sub_of_add_eq hc
        rw [← h1, inv_smul_smul₀ hcf_ne]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hcol_e hrest_in)
    · exact Submodule.subset_span
        ⟨j, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjf, hj₂⟩)), rfl⟩
  have hB₂'_li : LinearIndependent K (fun j : B₂' => col j.1) := by
    let φ : (B₂' → K) →ₗ[K] S :=
      { toFun := fun g => ⟨∑ j : B₂', g j • col j.1,
          Submodule.sum_mem S fun j _ => S.smul_mem _ (Submodule.subset_span (Set.mem_range_self j.1))⟩
        map_add' := fun g₁ g₂ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun r g => Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
    have hrange_top : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro ⟨v, hv⟩ _
      have hv' : v ∈ Submodule.span K (Set.range (fun j : B₂' => col j.1)) := by
        have hr : Set.range (fun j : B₂' => col j.1) = col '' (B₂' : Set (Fin n)) := by ext w; simp
        rw [hr, hB₂'_span]; exact hv
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv'
      exact ⟨g, Subtype.ext hg⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard₂', hcard₂] at hrn
    have hker0 : Module.finrank K (LinearMap.ker φ) = 0 := by omega
    have hker_bot : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp hker0
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmem : g ∈ LinearMap.ker φ := by rw [LinearMap.mem_ker]; exact Subtype.ext hg
    rw [hker_bot, Submodule.mem_bot] at hmem
    intro j; exact congrFun hmem j
  exact ⟨f, hf₂, hf₁, ⟨hB₁'_li, hB₁'_span⟩, ⟨hB₂'_li, hB₂'_span⟩⟩

/-- **Weighted Random-Swap Exact Martingale & Product Supermartingale (`93S` §6 line 129):**
Swapping `e ∈ B₁ \ B₂` with `f ∈ B₂ \ B₁` in `B₁` alone with probability `b / (a + b)` and in `B₂`
alone with probability `a / (a + b)` preserves every weighted inclusion fraction in expectation and
strictly non-increases the product of inclusion fractions on every subset `S ⊆ Fin n`! -/
theorem random_swap_martingale_and_supermartingale {n : ℕ}
    (rest : Fin n → ℝ) (hrest : ∀ x, 0 ≤ rest x)
    (B₁ B₂ : Finset (Fin n)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {e f : Fin n} (he₁ : e ∈ B₁) (he₂ : e ∉ B₂) (hf₂ : f ∈ B₂) (hf₁ : f ∉ B₁) :
    let B₁' := insert f (B₁.erase e)
    let B₂' := insert e (B₂.erase f)
    let p₁ : ℝ := b / (a + b)
    let p₂ : ℝ := a / (a + b)
    let inc₀ : Fin n → ℝ := fun x => rest x + (if x ∈ B₁ then a else 0) + (if x ∈ B₂ then b else 0)
    let inc₁ : Fin n → ℝ := fun x => rest x + (if x ∈ B₁' then a else 0) + (if x ∈ B₂ then b else 0)
    let inc₂ : Fin n → ℝ := fun x => rest x + (if x ∈ B₁ then a else 0) + (if x ∈ B₂' then b else 0)
    (∀ x : Fin n, p₁ * inc₁ x + p₂ * inc₂ x = inc₀ x) ∧
    (∀ S : Finset (Fin n),
      p₁ * (∏ x ∈ S, inc₁ x) + p₂ * (∏ x ∈ S, inc₂ x) ≤ ∏ x ∈ S, inc₀ x) := by
  intro B₁' B₂' p₁ p₂ inc₀ inc₁ inc₂
  have hne_ab : a + b ≠ 0 := by linarith
  have hef : e ≠ f := fun h => he₂ (h ▸ hf₂)
  have hinc_e : inc₁ e = inc₀ e - a ∧ inc₂ e = inc₀ e + b := by
    have he1' : e ∉ B₁' := fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hef h1
      · exact (Finset.mem_erase.mp h2).1 rfl
    have he2' : e ∈ B₂' := Finset.mem_insert_self e _
    dsimp only [inc₀, inc₁, inc₂]
    simp only [he₁, he₂, he1', he2', ↓reduceIte]
    constructor <;> ring
  have hinc_f : inc₁ f = inc₀ f + a ∧ inc₂ f = inc₀ f - b := by
    have hf1' : f ∈ B₁' := Finset.mem_insert_self f _
    have hf2' : f ∉ B₂' := fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hef.symm h1
      · exact (Finset.mem_erase.mp h2).1 rfl
    dsimp only [inc₀, inc₁, inc₂]
    simp only [hf₁, hf₂, hf1', hf2', ↓reduceIte]
    constructor <;> ring
  have hinc_other : ∀ x : Fin n, x ≠ e → x ≠ f → inc₁ x = inc₀ x ∧ inc₂ x = inc₀ x := by
    intro x hxe hxf
    have h1 : x ∈ B₁' ↔ x ∈ B₁ := by
      simp only [B₁', Finset.mem_insert, Finset.mem_erase, hxf, hxe, false_or, ne_eq, not_false_eq_true, true_and]
    have h2 : x ∈ B₂' ↔ x ∈ B₂ := by
      simp only [B₂', Finset.mem_insert, Finset.mem_erase, hxe, hxf, false_or, ne_eq, not_false_eq_true, true_and]
    dsimp only [inc₀, inc₁, inc₂]
    constructor
    · by_cases h : x ∈ B₁
      · have h' := h1.mpr h; simp only [h, h', ↓reduceIte]
      · have h' : x ∉ B₁' := fun hx => h (h1.mp hx); simp only [h, h', ↓reduceIte]
    · by_cases h : x ∈ B₂
      · have h' := h2.mpr h; simp only [h, h', ↓reduceIte]
      · have h' : x ∉ B₂' := fun hx => h (h2.mp hx); simp only [h, h', ↓reduceIte]
  have hmart : ∀ x : Fin n, p₁ * inc₁ x + p₂ * inc₂ x = inc₀ x := by
    intro x
    by_cases hxe : x = e
    · subst hxe; rw [hinc_e.1, hinc_e.2]; dsimp only [p₁, p₂]; field_simp; ring
    · by_cases hxf : x = f
      · subst hxf; rw [hinc_f.1, hinc_f.2]; dsimp only [p₁, p₂]; field_simp; ring
      · rw [(hinc_other x hxe hxf).1, (hinc_other x hxe hxf).2]; dsimp only [p₁, p₂]; field_simp; ring
  have hinc0_nn : ∀ x : Fin n, 0 ≤ inc₀ x := by
    intro x; dsimp only [inc₀]
    have h1 : 0 ≤ if x ∈ B₁ then a else 0 := by split_ifs <;> linarith
    have h2 : 0 ≤ if x ∈ B₂ then b else 0 := by split_ifs <;> linarith
    linarith [hrest x]
  refine ⟨hmart, fun S => ?_⟩
  by_cases heS : e ∈ S
  · by_cases hfS : f ∈ S
    · -- Both `e` and `f` in `S`: cross-term `-a * b ≤ 0`!
      let T := (S.erase e).erase f
      have hf_erase : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hef.symm, hfS⟩
      have hprod_eq : ∀ g : Fin n → ℝ, ∏ x ∈ S, g x = g e * g f * ∏ x ∈ T, g x := by
        intro g
        rw [← Finset.mul_prod_erase S g heS, ← Finset.mul_prod_erase (S.erase e) g hf_erase, mul_assoc]
      have hT_eq1 : ∏ x ∈ T, inc₁ x = ∏ x ∈ T, inc₀ x :=
        Finset.prod_congr rfl fun x hx =>
          (hinc_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            (Finset.mem_erase.mp hx).1).1
      have hT_eq2 : ∏ x ∈ T, inc₂ x = ∏ x ∈ T, inc₀ x :=
        Finset.prod_congr rfl fun x hx =>
          (hinc_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            (Finset.mem_erase.mp hx).1).2
      rw [hprod_eq inc₁, hprod_eq inc₂, hprod_eq inc₀, hT_eq1, hT_eq2]
      have hT_nn : 0 ≤ ∏ x ∈ T, inc₀ x := Finset.prod_nonneg fun x _ => hinc0_nn x
      have hpair : p₁ * (inc₁ e * inc₁ f) + p₂ * (inc₂ e * inc₂ f) = inc₀ e * inc₀ f - a * b := by
        rw [hinc_e.1, hinc_e.2, hinc_f.1, hinc_f.2]
        dsimp only [p₁, p₂]
        field_simp; ring
      have hfactor :
          p₁ * (inc₁ e * inc₁ f * ∏ x ∈ T, inc₀ x) + p₂ * (inc₂ e * inc₂ f * ∏ x ∈ T, inc₀ x) =
            (inc₀ e * inc₀ f - a * b) * ∏ x ∈ T, inc₀ x := by
        rw [← hpair]; ring
      rw [hfactor]
      have hab_pos : 0 ≤ a * b := by positivity
      nlinarith
    · -- Only `e ∈ S`: linear martingale gives exact equality!
      have hT_eq1 : ∏ x ∈ S.erase e, inc₁ x = ∏ x ∈ S.erase e, inc₀ x :=
        Finset.prod_congr rfl fun x hx =>
          (hinc_other x (Finset.mem_erase.mp hx).1 (fun h => hfS (h ▸ (Finset.mem_erase.mp hx).2))).1
      have hT_eq2 : ∏ x ∈ S.erase e, inc₂ x = ∏ x ∈ S.erase e, inc₀ x :=
        Finset.prod_congr rfl fun x hx =>
          (hinc_other x (Finset.mem_erase.mp hx).1 (fun h => hfS (h ▸ (Finset.mem_erase.mp hx).2))).2
      rw [← Finset.mul_prod_erase S inc₁ heS, ← Finset.mul_prod_erase S inc₂ heS,
        ← Finset.mul_prod_erase S inc₀ heS, hT_eq1, hT_eq2]
      have hlin : p₁ * (inc₁ e * ∏ x ∈ S.erase e, inc₀ x) + p₂ * (inc₂ e * ∏ x ∈ S.erase e, inc₀ x) =
          (p₁ * inc₁ e + p₂ * inc₂ e) * ∏ x ∈ S.erase e, inc₀ x := by ring
      rw [hlin, hmart e]
  · by_cases hfS : f ∈ S
    · -- Only `f ∈ S`: linear martingale gives exact equality!
      have hT_eq1 : ∏ x ∈ S.erase f, inc₁ x = ∏ x ∈ S.erase f, inc₀ x :=
        Finset.prod_congr rfl fun x hx =>
          (hinc_other x (fun h => heS (h ▸ (Finset.mem_erase.mp hx).2)) (Finset.mem_erase.mp hx).1).1
      have hT_eq2 : ∏ x ∈ S.erase f, inc₂ x = ∏ x ∈ S.erase f, inc₀ x :=
        Finset.prod_congr rfl fun x hx =>
          (hinc_other x (fun h => heS (h ▸ (Finset.mem_erase.mp hx).2)) (Finset.mem_erase.mp hx).1).2
      rw [← Finset.mul_prod_erase S inc₁ hfS, ← Finset.mul_prod_erase S inc₂ hfS,
        ← Finset.mul_prod_erase S inc₀ hfS, hT_eq1, hT_eq2]
      have hlin : p₁ * (inc₁ f * ∏ x ∈ S.erase f, inc₀ x) + p₂ * (inc₂ f * ∏ x ∈ S.erase f, inc₀ x) =
          (p₁ * inc₁ f + p₂ * inc₂ f) * ∏ x ∈ S.erase f, inc₀ x := by ring
      rw [hlin, hmart f]
    · -- Neither `e` nor `f` in `S`: unchanged!
      have h1 : ∏ x ∈ S, inc₁ x = ∏ x ∈ S, inc₀ x :=
        Finset.prod_congr rfl fun x hx =>
          (hinc_other x (fun h => heS (h ▸ hx)) (fun h => hfS (h ▸ hx))).1
      have h2 : ∏ x ∈ S, inc₂ x = ∏ x ∈ S, inc₀ x :=
        Finset.prod_congr rfl fun x hx =>
          (hinc_other x (fun h => heS (h ▸ hx)) (fun h => hfS (h ▸ hx))).2
      rw [h1, h2]
      have hsum : p₁ + p₂ = 1 := by dsimp only [p₁, p₂]; field_simp; ring
      have hfac : p₁ * ∏ x ∈ S, inc₀ x + p₂ * ∏ x ∈ S, inc₀ x = (p₁ + p₂) * ∏ x ∈ S, inc₀ x := by ring
      rw [hfac, hsum, one_mul]

/-- **Inner Induction (`merge_two_bases_law`):**
Repeatedly executing Brualdi random swaps between two weighted bases `(B₁, a)` and `(B₂, b)` merges
them into a probability distribution `μ` over single column bases with total weight `a + b` that
strictly non-increases every subset inclusion product! -/
theorem merge_two_bases_law {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {n : ℕ}
    (col : Fin n → V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ (k : ℕ) (B₁ B₂ : Finset (Fin n)),
      IsColBasis K col B₁ → IsColBasis K col B₂ → (B₁ \ B₂).card = k →
      ∃ μ : FinDist (Finset (Fin n)),
        (∀ B ∈ μ.supp, IsColBasis K col B) ∧
        ∀ (rest : Fin n → ℝ), (∀ x, 0 ≤ rest x) → ∀ S : Finset (Fin n),
          (∑ B : Finset (Fin n), μ.pmf B * ∏ x ∈ S, (rest x + if x ∈ B then a + b else 0)) ≤
            ∏ x ∈ S, (rest x + (if x ∈ B₁ then a else 0) + (if x ∈ B₂ then b else 0)) := by
  intro k
  induction k with
  | zero =>
    intro B₁ B₂ hB₁ hB₂ hk
    have hsub : B₁ ⊆ B₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    have hcard : B₁.card = B₂.card := by
      rw [card_eq_finrank_of_isColBasis col hB₁, card_eq_finrank_of_isColBasis col hB₂]
    have heq : B₁ = B₂ := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    subst heq
    let μ : FinDist (Finset (Fin n)) := FinDist.uniform {B₁} (Finset.singleton_nonempty B₁)
    refine ⟨μ, ?_, ?_⟩
    · intro B hB
      have hne := (μ.mem_supp_iff B).mp hB
      dsimp only [μ] at hne
      rw [FinDist.uniform_pmf] at hne
      have hmem : B ∈ ({B₁} : Finset (Finset (Fin n))) := by
        by_contra hnot; simp [hnot] at hne
      rwa [Finset.mem_singleton.mp hmem]
    · intro rest _ S
      rw [Finset.sum_eq_single B₁]
      · have h1 : μ.pmf B₁ = 1 := by dsimp [μ]; rw [FinDist.uniform_pmf]; simp
        rw [h1, one_mul]
        refine le_of_eq (Finset.prod_congr rfl fun x _ => ?_)
        split_ifs <;> ring
      · intro B _ hne
        have h0 : μ.pmf B = 0 := by dsimp [μ]; rw [FinDist.uniform_pmf]; simp [hne]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ B₁) h
  | succ k ih =>
    intro B₁ B₂ hB₁ hB₂ hk
    have hne_sdiff : (B₁ \ B₂).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne_sdiff with ⟨e, he⟩
    rcases Finset.mem_sdiff.mp he with ⟨he₁, he₂⟩
    obtain ⟨f, hf₂, hf₁, hB₁', hB₂'⟩ := exists_reciprocal_basis_swap col hB₁ hB₂ he₁ he₂
    let B₁' := insert f (B₁.erase e)
    let B₂' := insert e (B₂.erase f)
    have hk₁ : (B₁' \ B₂).card = k := by
      have hsdiff : B₁' \ B₂ = (B₁ \ B₂).erase e := by
        ext x
        simp only [B₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxe, hx1⟩, hx2⟩
          · exact absurd hf₂ hx2
          · exact ⟨hxe, hx1, hx2⟩
        · rintro ⟨hxe, hx1, hx2⟩
          exact ⟨Or.inr ⟨hxe, hx1⟩, hx2⟩
      rw [hsdiff, Finset.card_erase_of_mem he, hk]; omega
    have hk₂ : (B₁ \ B₂').card = k := by
      have hsdiff : B₁ \ B₂' = (B₁ \ B₂).erase e := by
        ext x
        simp only [B₂', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        constructor
        · rintro ⟨hx1, hxe, h2⟩
          refine ⟨hxe, hx1, fun hx2 => ?_⟩
          have : x = f := by by_contra hxf; exact h2 hxf hx2
          exact hf₁ (this ▸ hx1)
        · rintro ⟨hxe, hx1, hx2⟩
          exact ⟨hx1, hxe, fun _ => hx2⟩
      rw [hsdiff, Finset.card_erase_of_mem he, hk]; omega
    obtain ⟨μ₁, hsupp₁, hbound₁⟩ := ih B₁' B₂ hB₁' hB₂ hk₁
    obtain ⟨μ₂, hsupp₂, hbound₂⟩ := ih B₁ B₂' hB₁ hB₂' hk₂
    let p₁ : ℝ := b / (a + b)
    let p₂ : ℝ := a / (a + b)
    have hp₁_nn : 0 ≤ p₁ := by positivity
    have hp₂_nn : 0 ≤ p₂ := by positivity
    have hp_sum : p₁ + p₂ = 1 := by
      dsimp only [p₁, p₂]
      have hne : a + b ≠ 0 := by linarith
      rw [← add_div, add_comm b a, div_self hne]
    let μ : FinDist (Finset (Fin n)) :=
      { pmf := fun B => p₁ * μ₁.pmf B + p₂ * μ₂.pmf B
        nonneg := fun B => add_nonneg (mul_nonneg hp₁_nn (μ₁.nonneg B)) (mul_nonneg hp₂_nn (μ₂.nonneg B))
        sum_eq_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            μ₁.sum_eq_one, μ₂.sum_eq_one, mul_one, mul_one, hp_sum] }
    refine ⟨μ, ?_, ?_⟩
    · intro B hB
      have hne := (μ.mem_supp_iff B).mp hB
      dsimp only [μ] at hne
      by_cases h1 : μ₁.pmf B = 0
      · have h2 : μ₂.pmf B ≠ 0 := by
          intro h2; apply hne; rw [h1, h2]; ring
        exact hsupp₂ B ((μ₂.mem_supp_iff B).mpr h2)
      · exact hsupp₁ B ((μ₁.mem_supp_iff B).mpr h1)
    · intro rest hrest S
      have hswap := (random_swap_martingale_and_supermartingale rest hrest B₁ B₂ ha hb he₁ he₂ hf₂ hf₁).2 S
      calc
        ∑ B : Finset (Fin n), μ.pmf B * ∏ x ∈ S, (rest x + if x ∈ B then a + b else 0)
          = p₁ * (∑ B : Finset (Fin n), μ₁.pmf B * ∏ x ∈ S, (rest x + if x ∈ B then a + b else 0)) +
            p₂ * (∑ B : Finset (Fin n), μ₂.pmf B * ∏ x ∈ S, (rest x + if x ∈ B then a + b else 0)) := by
              dsimp only [μ]
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun B _ => by ring
        _ ≤ p₁ * (∏ x ∈ S, (rest x + (if x ∈ B₁' then a else 0) + (if x ∈ B₂ then b else 0))) +
            p₂ * (∏ x ∈ S, (rest x + (if x ∈ B₁ then a else 0) + (if x ∈ B₂' then b else 0))) :=
              add_le_add (mul_le_mul_of_nonneg_left (hbound₁ rest hrest S) hp₁_nn)
                (mul_le_mul_of_nonneg_left (hbound₂ rest hrest S) hp₂_nn)
        _ ≤ ∏ x ∈ S, (rest x + (if x ∈ B₁ then a else 0) + (if x ∈ B₂ then b else 0)) := hswap

/-- **Full Negatively-Associated Matroid Basis Sampling Theorem (`93S` §6 line 129):**
Any finite probability distribution `ν₀` over column bases of `col : Fin n → V` can be merged by
random Brualdi swaps into a single-basis probability law `ν` whose joint inclusion probability on
EVERY subset `S ⊆ Fin n` satisfies `ℙ_ν(S ⊆ B) ≤ ∏_{x ∈ S} f₀(x)`! -/
theorem exists_negative_assoc_basis_law {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {n : ℕ}
    (col : Fin n → V) (ν₀ : FinDist (Finset (Fin n)))
    (hsupp₀ : ∀ B ∈ ν₀.supp, IsColBasis K col B) :
    ∃ ν : FinDist (Finset (Fin n)),
      (∀ B ∈ ν.supp, IsColBasis K col B) ∧
      ∀ S : Finset (Fin n),
        (∑ B : Finset (Fin n), if S ⊆ B then ν.pmf B else 0) ≤
          ∏ x ∈ S, (∑ B : Finset (Fin n), if x ∈ B then ν₀.pmf B else 0) := by
  have hind : ∀ (m : ℕ) (ν₀ : FinDist (Finset (Fin n))),
      ν₀.supp.card ≤ m →
      (∀ B ∈ ν₀.supp, IsColBasis K col B) →
      ∃ ν : FinDist (Finset (Fin n)),
        (∀ B ∈ ν.supp, IsColBasis K col B) ∧
        ∀ S : Finset (Fin n),
          (∑ B : Finset (Fin n), if S ⊆ B then ν.pmf B else 0) ≤
            ∏ x ∈ S, (∑ B : Finset (Fin n), if x ∈ B then ν₀.pmf B else 0) := by
    intro m
    induction m with
    | zero =>
      intro ν₀ hle
      have hpos : 0 < ν₀.supp.card := Finset.card_pos.mpr ν₀.supp_nonempty
      omega
    | succ m ih =>
      intro ν₀ hle hsupp₀
      by_cases hcard1 : ν₀.supp.card ≤ 1
      · -- Base case: `ν₀` is already supported on a single basis `B₀` with mass `1`!
        rcases ν₀.supp_nonempty with ⟨B₀, hB₀⟩
        have hsupp_eq : ν₀.supp = {B₀} := by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hB₀)
          simpa using hcard1
        have hpmf1 : ν₀.pmf B₀ = 1 := by
          have h := ν₀.sum_supp_eq_one
          rw [hsupp_eq, Finset.sum_singleton] at h; exact h
        have hpmf0 : ∀ B, B ≠ B₀ → ν₀.pmf B = 0 := by
          intro B hne
          by_contra h0
          have hmem := (ν₀.mem_supp_iff B).mpr h0
          rw [hsupp_eq, Finset.mem_singleton] at hmem
          exact hne hmem
        refine ⟨ν₀, hsupp₀, fun S => le_of_eq ?_⟩
        have hLHS : (∑ B : Finset (Fin n), if S ⊆ B then ν₀.pmf B else 0) = if S ⊆ B₀ then 1 else 0 := by
          rw [Finset.sum_eq_single B₀]
          · simp [hpmf1]
          · intro B _ hne; simp [hpmf0 B hne]
          · intro h; exact absurd (Finset.mem_univ B₀) h
        have hRHS :
            (∏ x ∈ S, ∑ B : Finset (Fin n), if x ∈ B then ν₀.pmf B else 0) = if S ⊆ B₀ then 1 else 0 := by
          have hcoord : ∀ x : Fin n, (∑ B : Finset (Fin n), if x ∈ B then ν₀.pmf B else 0) =
              if x ∈ B₀ then 1 else 0 := by
            intro x
            rw [Finset.sum_eq_single B₀]
            · simp [hpmf1]
            · intro B _ hne; simp [hpmf0 B hne]
            · intro h; exact absurd (Finset.mem_univ B₀) h
          simp_rw [hcoord]
          by_cases hsub : S ⊆ B₀
          · simp only [hsub, ↓reduceIte]
            exact Finset.prod_eq_one fun x hx => by simp [hsub hx]
          · simp only [hsub, ↓reduceIte]
            have hex : ∃ x ∈ S, x ∉ B₀ := Finset.not_subset.mp hsub
            rcases hex with ⟨x₀, hx₀S, hx₀B⟩
            exact Finset.prod_eq_zero hx₀S (by simp [hx₀B])
        rw [hLHS, hRHS]
      · -- Inductive step: pick two distinct bases `B₁, B₂ ∈ ν₀.supp` and merge them via `merge_two_bases_law`!
        have hge2 : 2 ≤ ν₀.supp.card := by omega
        obtain ⟨B₁, hB₁, B₂, hB₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < ν₀.supp.card)
        let a := ν₀.pmf B₁
        let b := ν₀.pmf B₂
        have ha : 0 < a := ν₀.pmf_pos_of_mem_supp hB₁
        have hb : 0 < b := ν₀.pmf_pos_of_mem_supp hB₂
        obtain ⟨μ, hμ_supp, hμ_bound⟩ :=
          merge_two_bases_law col ha hb (B₁ \ B₂).card B₁ B₂ (hsupp₀ B₁ hB₁) (hsupp₀ B₂ hB₂) rfl
        let rem : Finset (Finset (Fin n)) := (ν₀.supp.erase B₁).erase B₂
        let rest : Fin n → ℝ := fun x => ∑ B ∈ rem, if x ∈ B then ν₀.pmf B else 0
        have hrest_nn : ∀ x, 0 ≤ rest x := fun x =>
          Finset.sum_nonneg fun B _ => by split_ifs; exact ν₀.nonneg B; exact le_rfl
        have hrem_sum : (∑ B ∈ rem, ν₀.pmf B) + a + b = 1 := by
          have hB₂_er : B₂ ∈ ν₀.supp.erase B₁ := Finset.mem_erase.mpr ⟨hne12.symm, hB₂⟩
          have h1 := Finset.add_sum_erase (ν₀.supp.erase B₁) ν₀.pmf hB₂_er
          have h2 := Finset.add_sum_erase ν₀.supp ν₀.pmf hB₁
          have h3 := ν₀.sum_supp_eq_one
          dsimp only [rem, a, b]; linarith
        have hmarg0 : ∀ x : Fin n,
            (∑ B : Finset (Fin n), if x ∈ B then ν₀.pmf B else 0) =
              rest x + (if x ∈ B₁ then a else 0) + (if x ∈ B₂ then b else 0) := by
          intro x
          have hsupp_sum :
              (∑ B : Finset (Fin n), if x ∈ B then ν₀.pmf B else 0) =
                ∑ B ∈ ν₀.supp, if x ∈ B then ν₀.pmf B else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun B _ hnot => ?_
            have h0 : ν₀.pmf B = 0 := by by_contra hne; exact hnot ((ν₀.mem_supp_iff B).mpr hne)
            simp [h0]
          rw [hsupp_sum]
          have hB₂_er : B₂ ∈ ν₀.supp.erase B₁ := Finset.mem_erase.mpr ⟨hne12.symm, hB₂⟩
          have h1 := Finset.add_sum_erase (ν₀.supp.erase B₁) (fun B => if x ∈ B then ν₀.pmf B else 0) hB₂_er
          have h2 := Finset.add_sum_erase ν₀.supp (fun B => if x ∈ B then ν₀.pmf B else 0) hB₁
          dsimp only [rest, rem, a, b]; linarith
        -- For each `B₀ ∈ μ.supp`, build merged distribution `ν'_B₀` with support size `≤ m` and invoke IH!
        let merged : Finset (Fin n) → FinDist (Finset (Fin n)) := fun B₀ =>
          { pmf := fun B => (if B ∈ rem then ν₀.pmf B else 0) + (if B = B₀ then a + b else 0)
            nonneg := fun B => add_nonneg (by split_ifs; exact ν₀.nonneg B; exact le_rfl)
              (by split_ifs <;> linarith)
            sum_eq_one := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
              have h2 : (∑ B : Finset (Fin n), if B = B₀ then a + b else 0) = a + b := by
                rw [Finset.sum_eq_single B₀]
                · simp
                · intro B _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ B₀) h
              rw [h2]; linarith [hrem_sum] }
        have hmerged_supp_le : ∀ B₀ : Finset (Fin n), (merged B₀).supp.card ≤ m := by
          intro B₀
          have hsub : (merged B₀).supp ⊆ insert B₀ rem := by
            intro B hB
            have hne := ((merged B₀).mem_supp_iff B).mp hB
            dsimp only [merged] at hne
            by_cases h1 : B = B₀
            · exact Finset.mem_insert.mpr (Or.inl h1)
            · have h2 : B ∈ rem := by by_contra hnot; simp [h1, hnot] at hne
              exact Finset.mem_insert_of_mem h2
          have hrem_card : rem.card = ν₀.supp.card - 2 := by
            have hB₂_er : B₂ ∈ ν₀.supp.erase B₁ := Finset.mem_erase.mpr ⟨hne12.symm, hB₂⟩
            dsimp only [rem]
            rw [Finset.card_erase_of_mem hB₂_er, Finset.card_erase_of_mem hB₁]
            omega
          calc
            (merged B₀).supp.card ≤ (insert B₀ rem).card := Finset.card_le_card hsub
            _ ≤ rem.card + 1 := Finset.card_insert_le B₀ rem
            _ ≤ m := by omega
        have hmerged_bases : ∀ B₀ ∈ μ.supp, ∀ B ∈ (merged B₀).supp, IsColBasis K col B := by
          intro B₀ hB₀ B hB
          have hne := ((merged B₀).mem_supp_iff B).mp hB
          dsimp only [merged] at hne
          by_cases h1 : B = B₀
          · exact h1 ▸ hμ_supp B₀ hB₀
          · have h2 : B ∈ rem := by by_contra hnot; simp [h1, hnot] at hne
            exact hsupp₀ B (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2
        have hmerged_marg : ∀ B₀ (x : Fin n),
            (∑ B : Finset (Fin n), if x ∈ B then (merged B₀).pmf B else 0) =
              rest x + if x ∈ B₀ then a + b else 0 := by
          intro B₀ x
          have hsplit :
              (∑ B : Finset (Fin n), if x ∈ B then (merged B₀).pmf B else 0) =
                (∑ B : Finset (Fin n), if x ∈ B then (if B ∈ rem then ν₀.pmf B else 0) else 0) +
                (∑ B : Finset (Fin n), if x ∈ B then (if B = B₀ then a + b else 0) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun B _ => by dsimp only [merged]; split_ifs <;> ring
          rw [hsplit]
          have h1 : (∑ B : Finset (Fin n), if x ∈ B then (if B ∈ rem then ν₀.pmf B else 0) else 0) = rest x := by
            dsimp only [rest]
            symm
            calc
              (∑ B ∈ rem, if x ∈ B then ν₀.pmf B else 0)
                = ∑ B ∈ rem, if x ∈ B then (if B ∈ rem then ν₀.pmf B else 0) else 0 := by
                    refine Finset.sum_congr rfl fun B hB => by simp [hB]
              _ = ∑ B : Finset (Fin n), if x ∈ B then (if B ∈ rem then ν₀.pmf B else 0) else 0 := by
                    refine Finset.sum_subset (Finset.subset_univ rem) fun B _ hnot => by simp [hnot]
          have h2 : (∑ B : Finset (Fin n), if x ∈ B then (if B = B₀ then a + b else 0) else 0) =
              if x ∈ B₀ then a + b else 0 := by
            rw [Finset.sum_eq_single B₀]
            · simp
            · intro B _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ B₀) h
          rw [h1, h2]
        -- Choose `ρ B₀` via IH for each `B₀ ∈ μ.supp` (and `FinDist.uniform {B₁}` outside `μ.supp`).
        have hex_ρ : ∀ B₀ : Finset (Fin n),
            ∃ ρ : FinDist (Finset (Fin n)),
              (∀ B ∈ ρ.supp, IsColBasis K col B) ∧
              (B₀ ∈ μ.supp → ∀ S : Finset (Fin n),
                (∑ B : Finset (Fin n), if S ⊆ B then ρ.pmf B else 0) ≤
                  ∏ x ∈ S, (rest x + if x ∈ B₀ then a + b else 0)) := by
          intro B₀
          by_cases hB₀ : B₀ ∈ μ.supp
          · obtain ⟨ρ, hρ_supp, hρ_bound⟩ := ih (merged B₀) (hmerged_supp_le B₀) (hmerged_bases B₀ hB₀)
            refine ⟨ρ, hρ_supp, fun _ S => ?_⟩
            have h := hρ_bound S
            simp_rw [hmerged_marg B₀] at h
            exact h
          · refine ⟨FinDist.uniform {B₁} (Finset.singleton_nonempty B₁), ?_, fun h => absurd h hB₀⟩
            intro B hB
            have hne := ((FinDist.uniform {B₁} (Finset.singleton_nonempty B₁)).mem_supp_iff B).mp hB
            rw [FinDist.uniform_pmf] at hne
            have hmem : B ∈ ({B₁} : Finset (Finset (Fin n))) := by
              by_contra hnot; simp [hnot] at hne
            exact Finset.mem_singleton.mp hmem ▸ hsupp₀ B₁ hB₁
        choose ρ hρ_supp hρ_bound using hex_ρ
        let ν : FinDist (Finset (Fin n)) :=
          { pmf := fun B => ∑ B₀ : Finset (Fin n), μ.pmf B₀ * (ρ B₀).pmf B
            nonneg := fun B => Finset.sum_nonneg fun B₀ _ => mul_nonneg (μ.nonneg B₀) ((ρ B₀).nonneg B)
            sum_eq_one := by
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, FinDist.sum_eq_one, mul_one, μ.sum_eq_one] }
        refine ⟨ν, ?_, ?_⟩
        · intro B hB
          have hne := (ν.mem_supp_iff B).mp hB
          dsimp only [ν] at hne
          have hexB₀ : ∃ B₀ : Finset (Fin n), μ.pmf B₀ * (ρ B₀).pmf B ≠ 0 := by
            by_contra hall; push Not at hall
            exact hne (Finset.sum_eq_zero fun B₀ _ => hall B₀)
          rcases hexB₀ with ⟨B₀, hB₀_ne⟩
          exact hρ_supp B₀ B (((ρ B₀).mem_supp_iff B).mpr (right_ne_zero_of_mul hB₀_ne))
        · intro S
          simp_rw [hmarg0]
          have hswap_sum :
              (∑ B : Finset (Fin n), if S ⊆ B then ν.pmf B else 0) =
                ∑ B₀ : Finset (Fin n), μ.pmf B₀ * (∑ B : Finset (Fin n), if S ⊆ B then (ρ B₀).pmf B else 0) := by
            dsimp only [ν]
            have h1 :
                (∑ B : Finset (Fin n), if S ⊆ B then ∑ B₀ : Finset (Fin n), μ.pmf B₀ * (ρ B₀).pmf B else 0) =
                ∑ B : Finset (Fin n), ∑ B₀ : Finset (Fin n), if S ⊆ B then μ.pmf B₀ * (ρ B₀).pmf B else 0 := by
              refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun B₀ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
          rw [hswap_sum]
          have hstep :
              (∑ B₀ : Finset (Fin n), μ.pmf B₀ * (∑ B : Finset (Fin n), if S ⊆ B then (ρ B₀).pmf B else 0)) ≤
              ∑ B₀ : Finset (Fin n), μ.pmf B₀ * ∏ x ∈ S, (rest x + if x ∈ B₀ then a + b else 0) := by
            refine Finset.sum_le_sum fun B₀ _ => ?_
            by_cases hB₀ : B₀ ∈ μ.supp
            · exact mul_le_mul_of_nonneg_left (hρ_bound B₀ hB₀ S) (μ.nonneg B₀)
            · have h0 : μ.pmf B₀ = 0 := by by_contra hne; exact hB₀ ((μ.mem_supp_iff B₀).mpr hne)
              simp [h0]
          exact hstep.trans (hμ_bound rest hrest_nn S)
  exact hind ν₀.supp.card ν₀ le_rfl hsupp₀

/-- **End-to-End Bridge (`93S` §6 line 129):**
Combining `Seam92S.exists_basis_averaging_law` at `T = 256` with `exists_negative_assoc_basis_law`,
every column family with `rankLoss K col S ≤ |S| / 256` admits a single-basis probability law `ν`
selecting any specified `j`-element subset `S` jointly with probability `≤ 256⁻¹ ^ j`! -/
theorem exists_basis_law_joint_inclusion_le_256_pow {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {n : ℕ}
    (col : Fin n → V)
    (hLoss : ∀ S : Finset (Fin n), (rankLoss K col S : ℝ) ≤ (S.card : ℝ) / (256 : ℝ)) :
    ∃ ν : FinDist (Finset (Fin n)),
      (∀ B ∈ ν.supp, IsColBasis K col B) ∧
      ∀ S : Finset (Fin n),
        (∑ B : Finset (Fin n), if S ⊆ B then ν.pmf B else 0) ≤ ((256 : ℝ)⁻¹) ^ S.card := by
  obtain ⟨bases, w, hbases, hw_nn, hw_sum, hmarg⟩ :=
    exists_basis_averaging_law col (by norm_num : (0 : ℝ) < 256) hLoss
  let ν₀ : FinDist (Finset (Fin n)) :=
    { pmf := fun B => if B ∈ bases then w B else 0
      nonneg := fun B => by split_ifs with hB; exact hw_nn B hB; exact le_rfl
      sum_eq_one := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hw_sum] }
  have hsupp₀ : ∀ B ∈ ν₀.supp, IsColBasis K col B := by
    intro B hB
    have hne := (ν₀.mem_supp_iff B).mp hB
    dsimp only [ν₀] at hne
    have hmem : B ∈ bases := by by_contra hnot; simp [hnot] at hne
    exact hbases B hmem
  obtain ⟨ν, hν_supp, hν_bound⟩ := exists_negative_assoc_basis_law col ν₀ hsupp₀
  refine ⟨ν, hν_supp, fun S => (hν_bound S).trans ?_⟩
  calc
    ∏ x ∈ S, (∑ B : Finset (Fin n), if x ∈ B then ν₀.pmf B else 0)
      ≤ ∏ _x ∈ S, (256 : ℝ)⁻¹ := by
          refine Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun B _ => by
            split_ifs; exact ν₀.nonneg B; exact le_rfl) fun x _ => ?_
          have heq : (∑ B : Finset (Fin n), if x ∈ B then ν₀.pmf B else 0) =
              ∑ B ∈ bases, if x ∈ B then w B else 0 := by
            symm
            calc
              (∑ B ∈ bases, if x ∈ B then w B else 0)
                = ∑ B ∈ bases, if x ∈ B then ν₀.pmf B else 0 :=
                    Finset.sum_congr rfl fun B hB => by simp [ν₀, hB]
              _ = ∑ B : Finset (Fin n), if x ∈ B then ν₀.pmf B else 0 :=
                    Finset.sum_subset (Finset.subset_univ bases) fun B _ hnot => by simp [ν₀, hnot]
          have h1 := hmarg x
          rw [heq]; linarith
    _ = ((256 : ℝ)⁻¹) ^ S.card := Finset.prod_const _

end RandomSwapMatroid

/-! ### 3D. Tie-Forest Counting, 3-Group Conditioning & Constant-`T` Master Scaling (`93S` §6) -/

section TieForestAndMasterScaling

private lemma choose_le_three_div_pow (n r : ℕ) (hr : 1 ≤ r) :
    (n.choose r : ℝ) ≤ (3 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : r ≠ 0))
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  -- 1. `n.choose r * r! = n.descFactorial r ≤ n^r`.
  have hch_mul : (n.choose r : ℝ) * (r.factorial : ℝ) ≤ (n : ℝ) ^ r := by
    have hnat : n.choose r * r.factorial ≤ n ^ r := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n r
    exact_mod_cast hnat
  -- 2. `r^r / r! ≤ exp r ≤ 3^r` (from `Real.sum_le_exp_of_nonneg` + `Real.exp 1 < 3`).
  have hr_exp : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (3 : ℝ) ^ r := by
    have hterm : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (r : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))
    have hexp_ge := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ)) (r + 1)
    have hexp_le : Real.exp (r : ℝ) ≤ (3 : ℝ) ^ r := by
      have h1 : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) r
    exact hterm.trans (hexp_ge.trans hexp_le)
  -- Combine: `(n.choose r) ≤ (n^r / r!) = (n / r)^r * (r^r / r!) ≤ (n / r)^r * 3^r = (3 n / r)^r`!
  have hdiv : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hch_mul
  have hfac_eq : (n : ℝ) ^ r / (r.factorial : ℝ) = ((n : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
    rw [div_pow]
    have hne : (r : ℝ) ^ r ≠ 0 := by positivity
    field_simp
  have hrhs : ((n : ℝ) / (r : ℝ)) ^ r * (3 : ℝ) ^ r = (3 * (n : ℝ) / (r : ℝ)) ^ r := by
    rw [← mul_pow]; congr 1; ring
  calc
    (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := hdiv
    _ = ((n : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := hfac_eq
    _ ≤ ((n : ℝ) / (r : ℝ)) ^ r * (3 : ℝ) ^ r := mul_le_mul_of_nonneg_left hr_exp (by positivity)
    _ = (3 * (n : ℝ) / (r : ℝ)) ^ r := hrhs

/-- **Tie-Forest Counting Inequality (`93S` §6 lines 134–135):**
For every `k ≥ 1` and `u ≥ 2^20 * k`,
`C(2u, k) * 3^k * C(u + 2k, 2k) * C(u + 3k, k) * (4/5)^u < 1`. -/
theorem tie_forest_counting_lt_one {k u : ℕ} (hk : 1 ≤ k) (hu : 2 ^ 20 * k ≤ u) :
    ((2 * u).choose k : ℝ) * (3 : ℝ) ^ k *
      ((u + 2 * k).choose (2 * k) : ℝ) * ((u + 3 * k).choose k : ℝ) * (4 / 5 : ℝ) ^ u < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : k ≠ 0))
  let x : ℝ := (u : ℝ) / (k : ℝ)
  have hx_ge : (2 : ℝ) ^ 20 ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ hk_pos]
    have hnat : (2 ^ 20 : ℕ) * k ≤ u := hu
    have hreal : ((2 ^ 20 : ℕ) : ℝ) * (k : ℝ) ≤ (u : ℝ) := by exact_mod_cast hnat
    have h220 : ((2 ^ 20 : ℕ) : ℝ) = (2 : ℝ) ^ 20 := by norm_num
    rwa [h220] at hreal
  have hx_pos : 0 < x := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 20 by norm_num]
  -- Step 1: Bound the four combinatorial factors by `(288 * x^4)^k`.
  have hc1 : ((2 * u).choose k : ℝ) ≤ (6 * x) ^ k := by
    have h := choose_le_three_div_pow (2 * u) k hk
    have heq : 3 * ((2 * u : ℕ) : ℝ) / (k : ℝ) = 6 * x := by
      dsimp only [x]; push_cast; ring
    rwa [heq] at h
  have hc2 : ((u + 2 * k).choose (2 * k) : ℝ) ≤ (4 * x ^ 2) ^ k := by
    have h := choose_le_three_div_pow (u + 2 * k) (2 * k) (by omega)
    have hbase : 3 * ((u + 2 * k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) ≤ 2 * x := by
      have heq : 3 * ((u + 2 * k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = (3 / 2 : ℝ) * (x + 2) := by
        dsimp only [x]; push_cast; have : (k : ℝ) ≠ 0 := ne_of_gt hk_pos; field_simp
      rw [heq]; linarith [show (2 : ℝ) ^ 20 = 1048576 by norm_num]
    have hpow := pow_le_pow_left₀ (by positivity) hbase (2 * k)
    have heq2 : (2 * x) ^ (2 * k) = (4 * x ^ 2) ^ k := by rw [pow_mul]; congr 1; ring
    exact h.trans (heq2 ▸ hpow)
  have hc3 : ((u + 3 * k).choose k : ℝ) ≤ (4 * x) ^ k := by
    have h := choose_le_three_div_pow (u + 3 * k) k hk
    have hbase : 3 * ((u + 3 * k : ℕ) : ℝ) / (k : ℝ) ≤ 4 * x := by
      have heq : 3 * ((u + 3 * k : ℕ) : ℝ) / (k : ℝ) = 3 * (x + 3) := by
        dsimp only [x]; push_cast; have : (k : ℝ) ≠ 0 := ne_of_gt hk_pos; field_simp
      rw [heq]; linarith [show (2 : ℝ) ^ 20 = 1048576 by norm_num]
    exact h.trans (pow_le_pow_left₀ (by positivity) hbase k)
  have hcomb :
      ((2 * u).choose k : ℝ) * (3 : ℝ) ^ k *
        ((u + 2 * k).choose (2 * k) : ℝ) * ((u + 3 * k).choose k : ℝ) ≤ (288 * x ^ 4) ^ k := by
    have h12 : ((2 * u).choose k : ℝ) * (3 : ℝ) ^ k ≤ (6 * x) ^ k * (3 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hc1 (by positivity)
    have h123 : ((2 * u).choose k : ℝ) * (3 : ℝ) ^ k * ((u + 2 * k).choose (2 * k) : ℝ) ≤
        ((6 * x) ^ k * (3 : ℝ) ^ k) * (4 * x ^ 2) ^ k :=
      mul_le_mul h12 hc2 (by positivity) (by positivity)
    have h1234 :
        ((2 * u).choose k : ℝ) * (3 : ℝ) ^ k *
          ((u + 2 * k).choose (2 * k) : ℝ) * ((u + 3 * k).choose k : ℝ) ≤
        (((6 * x) ^ k * (3 : ℝ) ^ k) * (4 * x ^ 2) ^ k) * (4 * x) ^ k :=
      mul_le_mul h123 hc3 (by positivity) (by positivity)
    have hrhs : (((6 * x) ^ k * (3 : ℝ) ^ k) * (4 * x ^ 2) ^ k) * (4 * x) ^ k = (288 * x ^ 4) ^ k := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
    exact hrhs ▸ h1234
  -- Step 2: Show `288 * x^4 < exp(x / 5)` (via degree-6 Taylor term) and `exp(1/5) < 5/4`.
  have hexp_base : 288 * x ^ 4 < Real.exp (x / 5) := by
    have htaylor : (x / 5) ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) ≤ Real.exp (x / 5) := by
      have hterm : (x / 5) ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.range 7, (x / 5) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => (x / 5) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num))
      exact hterm.trans (Real.sum_le_exp_of_nonneg (by positivity) 7)
    have hfac6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hfac6] at htaylor
    have hx2_gt : (3240000000 : ℝ) < x ^ 2 := by
      have h1 : ((2 : ℝ) ^ 20) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx_ge 2
      have h2 : (3240000000 : ℝ) < ((2 : ℝ) ^ 20) ^ 2 := by norm_num
      linarith
    have hstrict : 288 * x ^ 4 < (x / 5) ^ 6 / 720 := by
      have hx4_pos : 0 < x ^ 4 := by positivity
      have hmul := mul_lt_mul_of_pos_left hx2_gt hx4_pos
      have hL : x ^ 4 * 3240000000 = 288 * x ^ 4 * 11250000 := by ring
      have hR : (x / 5) ^ 6 / 720 = (x ^ 4 * x ^ 2) / 11250000 := by ring
      rw [hR]; linarith
    exact lt_of_lt_of_le hstrict htaylor
  have hexp5 : Real.exp (1 / 5 : ℝ) < 5 / 4 := by
    have hpow5 : (Real.exp (1 / 5 : ℝ)) ^ 5 < (5 / 4 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have h1 : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9, show (3 : ℝ) < (5 / 4 : ℝ) ^ 5 by norm_num]
    by_contra hge
    push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num) hge 5]
  -- Step 3: Raise to `k` and multiply by `(4/5)^u`!
  have hlt_54 : (288 * x ^ 4) ^ k < (5 / 4 : ℝ) ^ u := by
    have h1 : (288 * x ^ 4) ^ k < (Real.exp (x / 5)) ^ k :=
      pow_lt_pow_left₀ hexp_base (by positivity) (by omega)
    have h2 : (Real.exp (x / 5)) ^ k = (Real.exp (1 / 5 : ℝ)) ^ u := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      dsimp only [x]
      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      field_simp
    have h3 : (Real.exp (1 / 5 : ℝ)) ^ u ≤ (5 / 4 : ℝ) ^ u :=
      pow_le_pow_left₀ (by positivity) (le_of_lt hexp5) u
    exact lt_of_lt_of_le (h2 ▸ h1) h3
  have hprod_lt : ((288 * x ^ 4) ^ k) * (4 / 5 : ℝ) ^ u < 1 := by
    have h45_pos : (0 : ℝ) < (4 / 5 : ℝ) ^ u := by positivity
    have hmul := mul_lt_mul_of_pos_right hlt_54 h45_pos
    have hcancel : (5 / 4 : ℝ) ^ u * (4 / 5 : ℝ) ^ u = 1 := by
      rw [← mul_pow]; norm_num
    rwa [hcancel] at hmul
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcomb (by positivity)) hprod_lt

/-- **3-Group Conditioned Entropy & Self-Distance Engine (`93S` §6 lines 139–141):**
Given independent laws `X₀, Y₀, Z₀` on a finite abelian group `G` with all atoms `≤ 1 / M` (`M > 0`),
if the sum-collision event `E = { (x, y) | x + y = w }` has mass `P_E ≥ 2^{-z} / M` (`z ≥ 0`), then
under the conditioned joint law `J` of `(X, Y)` (with `W = X + Y`):
- `D((X, Y) ‖ X₀ × Y₀) ≤ z`,
- `H(X, Y) ≥ 2 log₂ M - z`,
- `log₂ M - 2 z ≤ H(X), H(Y), H(W) ≤ log₂ M + z`,
- `I(X; Y) ≤ 3 z`, and
- average conditional-copy self-distance `∑_y P(y) d(X|y, X|y) ≤ 15 z`! -/
theorem three_group_conditioning_entropy_bounds {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X₀ Y₀ Z₀ : FinDist G) {M z : ℝ} (hM : 0 < M)
    (hX₀ : ∀ g, X₀.pmf g ≤ 1 / M) (hY₀ : ∀ g, Y₀.pmf g ≤ 1 / M) (hZ₀ : ∀ g, Z₀.pmf g ≤ 1 / M)
    (hPE : (2 : ℝ) ^ (-z) / M ≤ ∑ p : G × G, X₀.pmf p.1 * Y₀.pmf p.2 * Z₀.pmf (p.1 + p.2)) :
    let P_E : ℝ := ∑ p : G × G, X₀.pmf p.1 * Y₀.pmf p.2 * Z₀.pmf (p.1 + p.2)
    have hPE_pos : 0 < P_E := lt_of_lt_of_le (by positivity) hPE
    let J : FinDist (G × G) :=
      { pmf := fun p => X₀.pmf p.1 * Y₀.pmf p.2 * Z₀.pmf (p.1 + p.2) / P_E
        nonneg := fun p => div_nonneg (mul_nonneg (mul_nonneg (X₀.nonneg p.1) (Y₀.nonneg p.2))
          (Z₀.nonneg (p.1 + p.2))) (le_of_lt hPE_pos)
        sum_eq_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hPE_pos) }
    let X := J.fst
    let Y := J.snd
    let W := J.map (fun p => p.1 + p.2)
    klDiv J (X₀.prod Y₀) ≤ z ∧
    2 * Real.logb 2 M - z ≤ shannonEntropy J ∧
    shannonEntropy X ≤ Real.logb 2 M + z ∧
    shannonEntropy Y ≤ Real.logb 2 M + z ∧
    shannonEntropy W ≤ Real.logb 2 M + z ∧
    Real.logb 2 M - 2 * z ≤ shannonEntropy X ∧
    Real.logb 2 M - 2 * z ≤ shannonEntropy Y ∧
    Real.logb 2 M - 2 * z ≤ shannonEntropy W ∧
    mutualInfo J ≤ 3 * z ∧
    (∑ y : G, if h : 0 < Y.pmf y then Y.pmf y * ruzsaDist (J.condOnSnd y h) (J.condOnSnd y h) else 0) ≤
      15 * z := by
  intro P_E hPE_pos J X Y W
  -- Helper: cross-entropy `H_cross(P, Q) = ∑_{P(g)>0} -P(g) log₂ Q(g) = H(P) + D(P ‖ Q) ≥ max(H(P), log₂ M)`.
  have hAC_J : AbsCont J (X₀.prod Y₀) := by
    intro p hp h0
    apply hp; dsimp only [J]
    simp only [FinDist.prod] at h0
    rw [h0, zero_mul, zero_div]
  have hAC_X : AbsCont X X₀ := by
    intro x hx h0
    apply hx; dsimp only [X, FinDist.fst, J]
    refine Finset.sum_eq_zero fun y _ => by rw [h0, zero_mul, zero_mul, zero_div]
  have hAC_Y : AbsCont Y Y₀ := by
    intro y hy h0
    apply hy; dsimp only [Y, FinDist.snd, J]
    refine Finset.sum_eq_zero fun x _ => by rw [h0, mul_zero, zero_mul, zero_div]
  have hAC_W : AbsCont W Z₀ := by
    intro w hw h0
    apply hw; dsimp only [W, FinDist.map, J]
    rw [Finset.sum_filter]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hp
    · rw [hp, h0, mul_zero, zero_div]
    · rfl
  -- 1. `D(J ‖ X₀ × Y₀) ≤ z` because `J(x,y) / (X₀(x)Y₀(y)) = Z₀(x+y) / P_E ≤ (1/M) / (2^{-z}/M) = 2^z`!
  have hKL_le : klDiv J (X₀.prod Y₀) ≤ z := by
    unfold klDiv
    have hterm : ∀ p : G × G,
        (if J.pmf p = 0 then (0 : ℝ) else J.pmf p * Real.logb 2 (J.pmf p / (X₀.prod Y₀).pmf p)) ≤
        J.pmf p * z := by
      intro p
      by_cases hp : J.pmf p = 0
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        have hp_pos : 0 < J.pmf p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hp)
        have hxy_ne : X₀.pmf p.1 * Y₀.pmf p.2 ≠ 0 := hAC_J p hp
        have hratio_eq : J.pmf p / (X₀.prod Y₀).pmf p = Z₀.pmf (p.1 + p.2) / P_E := by
          dsimp only [J, FinDist.prod]
          have hne : P_E ≠ 0 := ne_of_gt hPE_pos
          have h1ne : X₀.pmf p.1 ≠ 0 := left_ne_zero_of_mul hxy_ne
          have h2ne : Y₀.pmf p.2 ≠ 0 := right_ne_zero_of_mul hxy_ne
          field_simp
        have hz_pos : 0 < Z₀.pmf (p.1 + p.2) := by
          by_contra hle; push Not at hle
          have h0 : Z₀.pmf (p.1 + p.2) = 0 := le_antisymm hle (Z₀.nonneg _)
          apply hp; dsimp only [J]; rw [h0, mul_zero, zero_div]
        have hratio_le : Z₀.pmf (p.1 + p.2) / P_E ≤ (2 : ℝ) ^ z := by
          have h1 : Z₀.pmf (p.1 + p.2) / P_E ≤ (1 / M) / ((2 : ℝ) ^ (-z) / M) :=
            div_le_div₀ (by positivity) (hZ₀ (p.1 + p.2)) (by positivity) hPE
          have h2 : (1 / M) / ((2 : ℝ) ^ (-z) / M) = (2 : ℝ) ^ z := by
            have hMne : M ≠ 0 := ne_of_gt hM
            rw [Real.rpow_neg (by norm_num)]
            field_simp
          linarith
        have hlog_le : Real.logb 2 (J.pmf p / (X₀.prod Y₀).pmf p) ≤ z := by
          rw [hratio_eq]
          calc
            Real.logb 2 (Z₀.pmf (p.1 + p.2) / P_E) ≤ Real.logb 2 ((2 : ℝ) ^ z) :=
              Real.logb_le_logb_of_le (by norm_num) (div_pos hz_pos hPE_pos) hratio_le
            _ = z := Real.logb_rpow (by norm_num) (by norm_num)
        exact mul_le_mul_of_nonneg_left hlog_le (le_of_lt hp_pos)
    calc
      _ ≤ ∑ p : G × G, J.pmf p * z := Finset.sum_le_sum fun p _ => hterm p
      _ = (∑ p : G × G, J.pmf p) * z := (Finset.sum_mul _ _ _).symm
      _ = z := by rw [J.sum_eq_one, one_mul]
  -- 2. `H(J) ≥ 2 log₂ M - z` from `D(J ‖ X₀ × Y₀) = ∑ J(p) (-log₂(X₀(x) Y₀(y))) - H(J) ≤ z`!
  have hHJ_ge : 2 * Real.logb 2 M - z ≤ shannonEntropy J := by
    have hdiff : 2 * Real.logb 2 M - shannonEntropy J ≤ klDiv J (X₀.prod Y₀) := by
      have hsum_ge : 2 * Real.logb 2 M ≤
          ∑ p : G × G, if J.pmf p = 0 then (0 : ℝ) else -J.pmf p * Real.logb 2 ((X₀.prod Y₀).pmf p) := by
        have h1 : 2 * Real.logb 2 M = ∑ p : G × G, J.pmf p * (2 * Real.logb 2 M) := by
          rw [← Finset.sum_mul, J.sum_eq_one, one_mul]
        rw [h1]
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : J.pmf p = 0
        · simp [hp]
        · simp only [hp, ↓reduceIte]
          have hp_pos : 0 < J.pmf p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hp)
          have hprod_pos : 0 < (X₀.prod Y₀).pmf p :=
            lt_of_le_of_ne ((X₀.prod Y₀).nonneg p) (Ne.symm (hAC_J p hp))
          have hprod_le : (X₀.prod Y₀).pmf p ≤ (1 / M) * (1 / M) :=
            mul_le_mul (hX₀ p.1) (hY₀ p.2) (Y₀.nonneg p.2) (by positivity)
          have hlog : Real.logb 2 ((X₀.prod Y₀).pmf p) ≤ -(2 * Real.logb 2 M) := by
            calc
              Real.logb 2 ((X₀.prod Y₀).pmf p) ≤ Real.logb 2 ((1 / M) * (1 / M)) :=
                Real.logb_le_logb_of_le (by norm_num) hprod_pos hprod_le
              _ = Real.logb 2 (1 / M) + Real.logb 2 (1 / M) :=
                Real.logb_mul (by positivity) (by positivity)
              _ = -(2 * Real.logb 2 M) := by rw [one_div, Real.logb_inv]; ring
          nlinarith [mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)]
      have hkl_eq :
          klDiv J (X₀.prod Y₀) =
            (∑ p : G × G, if J.pmf p = 0 then (0 : ℝ) else -J.pmf p * Real.logb 2 ((X₀.prod Y₀).pmf p)) -
            shannonEntropy J := by
        unfold klDiv shannonEntropy
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : J.pmf p = 0
        · simp [hp, entTerm_zero]
        · have hq := hAC_J p hp
          simp only [hp, ↓reduceIte, entTerm, Real.logb_div hp hq]
          ring
      linarith
    linarith
  -- 3. Cross-entropy sum identity: `H_cross(X, X₀) + H_cross(Y, Y₀) + H_cross(W, Z₀) = H(J) - log₂ P_E ≤ H(J) + log₂ M + z`!
  let hcX : ℝ := ∑ x : G, if X.pmf x = 0 then 0 else -X.pmf x * Real.logb 2 (X₀.pmf x)
  let hcY : ℝ := ∑ y : G, if Y.pmf y = 0 then 0 else -Y.pmf y * Real.logb 2 (Y₀.pmf y)
  let hcW : ℝ := ∑ w : G, if W.pmf w = 0 then 0 else -W.pmf w * Real.logb 2 (Z₀.pmf w)
  have hhcX_ge : shannonEntropy X ≤ hcX := by
    have hkl := klDiv_nonneg hAC_X
    have heq : klDiv X X₀ = hcX - shannonEntropy X := by
      unfold klDiv shannonEntropy; dsimp only [hcX]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : X.pmf x = 0
      · simp [hx, entTerm_zero]
      · simp only [hx, ↓reduceIte, entTerm, Real.logb_div hx (hAC_X x hx)]; ring
    linarith
  have hhcY_ge : shannonEntropy Y ≤ hcY := by
    have hkl := klDiv_nonneg hAC_Y
    have heq : klDiv Y Y₀ = hcY - shannonEntropy Y := by
      unfold klDiv shannonEntropy; dsimp only [hcY]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : Y.pmf y = 0
      · simp [hy, entTerm_zero]
      · simp only [hy, ↓reduceIte, entTerm, Real.logb_div hy (hAC_Y y hy)]; ring
    linarith
  have hhcW_ge : shannonEntropy W ≤ hcW := by
    have hkl := klDiv_nonneg hAC_W
    have heq : klDiv W Z₀ = hcW - shannonEntropy W := by
      unfold klDiv shannonEntropy; dsimp only [hcW]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : W.pmf w = 0
      · simp [hw, entTerm_zero]
      · simp only [hw, ↓reduceIte, entTerm, Real.logb_div hw (hAC_W w hw)]; ring
    linarith
  have hhc_sum : hcX + hcY + hcW = shannonEntropy J - Real.logb 2 P_E := by
    have hX_j : hcX = ∑ p : G × G, if J.pmf p = 0 then 0 else -J.pmf p * Real.logb 2 (X₀.pmf p.1) := by
      dsimp only [hcX]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : X.pmf x = 0
      · simp only [hx, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun y _ => by simp [J.pmf_eq_zero_of_fst_eq_zero hx]
      · simp only [hx, ↓reduceIte]
        have hsum : (∑ y : G, if J.pmf (x, y) = 0 then (0 : ℝ) else -J.pmf (x, y) * Real.logb 2 (X₀.pmf x)) =
            -(∑ y : G, J.pmf (x, y)) * Real.logb 2 (X₀.pmf x) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => by split_ifs with h0; simp [h0]; ring
        rw [hsum]; rfl
    have hY_j : hcY = ∑ p : G × G, if J.pmf p = 0 then 0 else -J.pmf p * Real.logb 2 (Y₀.pmf p.2) := by
      dsimp only [hcY]; rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : Y.pmf y = 0
      · simp only [hy, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun x _ => by simp [J.pmf_eq_zero_of_snd_eq_zero hy]
      · simp only [hy, ↓reduceIte]
        have hsum : (∑ x : G, if J.pmf (x, y) = 0 then (0 : ℝ) else -J.pmf (x, y) * Real.logb 2 (Y₀.pmf y)) =
            -(∑ x : G, J.pmf (x, y)) * Real.logb 2 (Y₀.pmf y) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by split_ifs with h0; simp [h0]; ring
        rw [hsum]; rfl
    have hW_j : hcW = ∑ p : G × G, if J.pmf p = 0 then 0 else -J.pmf p * Real.logb 2 (Z₀.pmf (p.1 + p.2)) := by
      dsimp only [hcW]
      rw [← FinDist.sum_fiberwise_univ (fun p : G × G => p.1 + p.2)]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : W.pmf w = 0
      · simp only [hw, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun p hp => ?_
        have hle : J.pmf p ≤ W.pmf w := Finset.single_le_sum (fun q _ => J.nonneg q) hp
        have h0 : J.pmf p = 0 := by linarith [J.nonneg p]
        simp [h0]
      · simp only [hw, ↓reduceIte]
        have hsum : (∑ p ∈ Finset.univ.filter (fun p : G × G => p.1 + p.2 = w),
            if J.pmf p = 0 then (0 : ℝ) else -J.pmf p * Real.logb 2 (Z₀.pmf (p.1 + p.2))) =
            -(∑ p ∈ Finset.univ.filter (fun p : G × G => p.1 + p.2 = w), J.pmf p) * Real.logb 2 (Z₀.pmf w) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpw : p.1 + p.2 = w := (Finset.mem_filter.mp hp).2
          rw [hpw]; split_ifs with h0; simp [h0]; ring
        rw [hsum]; rfl
    rw [hX_j, hY_j, hW_j, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hRHS : shannonEntropy J - Real.logb 2 P_E =
        ∑ p : G × G, (entTerm (J.pmf p) - J.pmf p * Real.logb 2 P_E) := by
      unfold shannonEntropy
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, J.sum_eq_one, one_mul]
    rw [hRHS]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : J.pmf p = 0
    · simp [hp, entTerm_zero]
    · have hne1 : X₀.pmf p.1 ≠ 0 := left_ne_zero_of_mul (hAC_J p hp)
      have hne2 : Y₀.pmf p.2 ≠ 0 := right_ne_zero_of_mul (hAC_J p hp)
      have hne3 : Z₀.pmf (p.1 + p.2) ≠ 0 := by
        intro h0; apply hp; dsimp only [J]; rw [h0, mul_zero, zero_div]
      have hJ_val : J.pmf p = X₀.pmf p.1 * Y₀.pmf p.2 * Z₀.pmf (p.1 + p.2) / P_E := rfl
      simp only [hp, ↓reduceIte, entTerm]
      conv_rhs => rw [hJ_val]
      rw [Real.logb_div (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) (ne_of_gt hPE_pos),
        Real.logb_mul (mul_ne_zero hne1 hne2) hne3, Real.logb_mul hne1 hne2]
      rw [← hJ_val]
      ring
  have hlogPE : -Real.logb 2 P_E ≤ Real.logb 2 M + z := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-z) / M) hPE
    rw [Real.logb_div (by positivity) (ne_of_gt hM), Real.logb_rpow (by norm_num) (by norm_num)] at hle
    linarith
  -- 4. Since `(X, Y)`, `(X, W)`, and `(Y, W)` are all in bijection with `J`, subadditivity gives
  --    `H(X) + H(Y) ≥ H(J)`, `H(X) + H(W) ≥ H(J)`, `H(Y) + H(W) ≥ H(J)`!
  have hXY_ge : shannonEntropy J ≤ shannonEntropy X + shannonEntropy Y := shannonEntropy_le_fst_add_snd J
  have hXW_ge : shannonEntropy J ≤ shannonEntropy X + shannonEntropy W := by
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.1, p.1 + p.2)
        invFun := fun p => (p.1, p.2 - p.1)
        left_inv := fun ⟨x, y⟩ => by ext <;> simp
        right_inv := fun ⟨x, w⟩ => by ext <;> simp }
    have hH : shannonEntropy (J.map e) = shannonEntropy J := shannonEntropy_map_eq_of_equiv e J
    have h1 : (J.map e).fst = X := by
      rw [FinDist.fst_eq_map, FinDist.map_comp']; change J.map Prod.fst = X; rw [← FinDist.fst_eq_map]
    have h2 : (J.map e).snd = W := by rw [FinDist.snd_eq_map, FinDist.map_comp']; rfl
    have hsub := shannonEntropy_le_fst_add_snd (J.map e)
    rw [hH, h1, h2] at hsub; exact hsub
  have hYW_ge : shannonEntropy J ≤ shannonEntropy Y + shannonEntropy W := by
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.2, p.1 + p.2)
        invFun := fun p => (p.2 - p.1, p.1)
        left_inv := fun ⟨x, y⟩ => by ext <;> simp
        right_inv := fun ⟨y, w⟩ => by ext <;> simp }
    have hH : shannonEntropy (J.map e) = shannonEntropy J := shannonEntropy_map_eq_of_equiv e J
    have h1 : (J.map e).fst = Y := by
      rw [FinDist.fst_eq_map, FinDist.map_comp']; change J.map Prod.snd = Y; rw [← FinDist.snd_eq_map]
    have h2 : (J.map e).snd = W := by rw [FinDist.snd_eq_map, FinDist.map_comp']; rfl
    have hsub := shannonEntropy_le_fst_add_snd (J.map e)
    rw [hH, h1, h2] at hsub; exact hsub
  have hHX_le : shannonEntropy X ≤ Real.logb 2 M + z := by linarith
  have hHY_le : shannonEntropy Y ≤ Real.logb 2 M + z := by linarith
  have hHW_le : shannonEntropy W ≤ Real.logb 2 M + z := by linarith
  have hHX_ge : Real.logb 2 M - 2 * z ≤ shannonEntropy X := by linarith
  have hHY_ge : Real.logb 2 M - 2 * z ≤ shannonEntropy Y := by linarith
  have hHW_ge : Real.logb 2 M - 2 * z ≤ shannonEntropy W := by linarith
  have hMI_le : mutualInfo J ≤ 3 * z := by unfold mutualInfo; linarith
  have hself_le :
      (∑ y : G, if h : 0 < Y.pmf y then Y.pmf y * ruzsaDist (J.condOnSnd y h) (J.condOnSnd y h) else 0) ≤
        15 * z := by
    have hcc := (cond_copy_ineq_uncond J).2.2
    rw [mutualInfo_symm] at hcc
    linarith
  exact ⟨hKL_le, hHJ_ge, hHX_le, hHY_le, hHW_le, hHX_ge, hHY_ge, hHW_ge, hMI_le, hself_le⟩

/-- **Constant-`T` Boolean Rung-1 `2^{Ω(N^{1/8})}` Master Scaling Theorem (`93S` §6 line 143):**
With constant `T = 768 * 2^20`, constant closure factor `β = 1 + 2 b T`, constant margin `μ > 0`
(memory `m ≤ C_μ * r` where `r = 4 w^2 (w + 3) w` and `C_μ ≥ 1`), and `h = w ≥ 2`, `δ = (w + 3) w`,
`b₀ ≤ 6`, the generalized walk room bound forces `(L_cap : ℝ) < 5000 * β * C_μ^2 * w^8`,
giving `w = Ω(L_cap^{1/8})` (`2^{Ω(N^{1/8})}` Boolean Rung-1 lines)! -/
theorem const_T_boolean_rung1_master_scaling {w m β b₀ L_cap : ℕ} {C_μ : ℝ}
    (hw : 2 ≤ w) (hβ : 1 ≤ β) (hb₀ : b₀ ≤ 6) (hCμ : 1 ≤ C_μ)
    (hm : (m : ℝ) ≤ C_μ * (walkRSmall w w ((w + 3) * w) : ℝ))
    (hRoom : (L_cap : ℝ) <
      2 * (m : ℝ) * (w : ℝ) * (12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ) + 1) +
        ((2 * β * m : ℕ) : ℝ) + ((b₀ + 1 : ℕ) : ℝ) * (m : ℝ)) :
    (L_cap : ℝ) < 5000 * (β : ℝ) * C_μ ^ 2 * (w : ℝ) ^ 8 := by
  have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hβR : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  have hb₀R : (b₀ : ℝ) ≤ 6 := by exact_mod_cast hb₀
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  -- Step 1: `r = 4 * w^2 * ((w + 3) * w) ≤ 10 * w^4`, so `m ≤ 10 * C_μ * w^4`.
  have hr_le : (walkRSmall w w ((w + 3) * w) : ℝ) ≤ 10 * (w : ℝ) ^ 4 := by
    unfold walkRSmall
    push_cast
    have hw3 : (w : ℝ) + 3 ≤ (5 / 2 : ℝ) * (w : ℝ) := by linarith
    have h1 : 4 * (w : ℝ) * (w : ℝ) * (((w : ℝ) + 3) * (w : ℝ)) ≤
        4 * (w : ℝ) * (w : ℝ) * (((5 / 2 : ℝ) * (w : ℝ)) * (w : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw3 (by positivity)) (by positivity)
    linarith
  have hm_le : (m : ℝ) ≤ 10 * C_μ * (w : ℝ) ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hr_le (by positivity : (0 : ℝ) ≤ C_μ)
    linarith
  -- Step 2: `12 * w * (2 * β * m) / ((w + 3) * w) ≤ 24 * β * m / w`, so main term `≤ 48 * β * m^2 ≤ 4800 * β * C_μ^2 * w^8`.
  have hK_le : 12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ) ≤
      24 * (β : ℝ) * (m : ℝ) / (w : ℝ) := by
    push_cast
    have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
    have hw3pos : (0 : ℝ) < ((w : ℝ) + 3) * (w : ℝ) := by positivity
    rw [div_le_div_iff₀ hw3pos hwpos]
    have h1 : (w : ℝ) ≤ (w : ℝ) + 3 := by linarith
    have h2 : 0 ≤ 24 * (β : ℝ) * (m : ℝ) * (w : ℝ) := by positivity
    nlinarith
  have hmain :
      2 * (m : ℝ) * (w : ℝ) * (12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ)) ≤
        48 * (β : ℝ) * (m : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 2 * (m : ℝ) * (w : ℝ))
    have hcancel : 2 * (m : ℝ) * (w : ℝ) * (24 * (β : ℝ) * (m : ℝ) / (w : ℝ)) =
        48 * (β : ℝ) * (m : ℝ) ^ 2 := by
      have hwne : (w : ℝ) ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hm2_le : (m : ℝ) ^ 2 ≤ 100 * C_μ ^ 2 * (w : ℝ) ^ 8 := by
    have hsq := pow_le_pow_left₀ hm0 hm_le 2
    have hring : (10 * C_μ * (w : ℝ) ^ 4) ^ 2 = 100 * C_μ ^ 2 * (w : ℝ) ^ 8 := by ring
    linarith
  have hterm1 : 48 * (β : ℝ) * (m : ℝ) ^ 2 ≤ 4800 * (β : ℝ) * C_μ ^ 2 * (w : ℝ) ^ 8 := by nlinarith
  -- Step 3: Lower-order terms `2 m w + 2 β m + (b₀ + 1) m ≤ 11 β m w ≤ 110 β C_μ w^5 ≤ 200 β C_μ^2 w^8`.
  have hlower :
      2 * (m : ℝ) * (w : ℝ) + ((2 * β * m : ℕ) : ℝ) + ((b₀ + 1 : ℕ) : ℝ) * (m : ℝ) ≤
        200 * (β : ℝ) * C_μ ^ 2 * (w : ℝ) ^ 8 := by
    push_cast
    have h1 : 2 * (m : ℝ) * (w : ℝ) + 2 * (β : ℝ) * (m : ℝ) + ((b₀ : ℝ) + 1) * (m : ℝ) ≤
        11 * (β : ℝ) * (m : ℝ) * (w : ℝ) := by
      have : (m : ℝ) ≤ (β : ℝ) * (m : ℝ) := by nlinarith
      have : (β : ℝ) * (m : ℝ) ≤ (β : ℝ) * (m : ℝ) * (w : ℝ) := by nlinarith
      nlinarith
    have h2 : 11 * (β : ℝ) * (m : ℝ) * (w : ℝ) ≤ 110 * (β : ℝ) * C_μ * (w : ℝ) ^ 5 := by
      have hstep := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm_le (by positivity : (0 : ℝ) ≤ (w : ℝ)))
        (by positivity : (0 : ℝ) ≤ 11 * (β : ℝ))
      have hL : 11 * (β : ℝ) * (m : ℝ) * (w : ℝ) = 11 * (β : ℝ) * ((m : ℝ) * (w : ℝ)) := by ring
      have hR : 11 * (β : ℝ) * ((10 * C_μ * (w : ℝ) ^ 4) * (w : ℝ)) = 110 * (β : ℝ) * C_μ * (w : ℝ) ^ 5 := by ring
      linarith
    have hw58 : (w : ℝ) ^ 5 ≤ (w : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hC2 : C_μ ≤ C_μ ^ 2 := by nlinarith
    have h3 : (β : ℝ) * C_μ * (w : ℝ) ^ 5 ≤ (β : ℝ) * C_μ ^ 2 * (w : ℝ) ^ 8 := by
      have h1' : C_μ * (w : ℝ) ^ 5 ≤ C_μ ^ 2 * (w : ℝ) ^ 8 :=
        mul_le_mul hC2 hw58 (by positivity) (by positivity)
      have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ (β : ℝ))
      linarith
    nlinarith
  have hRHS_expand :
      2 * (m : ℝ) * (w : ℝ) * (12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ) + 1) +
        ((2 * β * m : ℕ) : ℝ) + ((b₀ + 1 : ℕ) : ℝ) * (m : ℝ) =
      2 * (m : ℝ) * (w : ℝ) * (12 * (w : ℝ) * ((2 * β * m : ℕ) : ℝ) / (((w + 3) * w : ℕ) : ℝ)) +
        (2 * (m : ℝ) * (w : ℝ) + ((2 * β * m : ℕ) : ℝ) + ((b₀ + 1 : ℕ) : ℝ) * (m : ℝ)) := by ring
  linarith

/-- **End-to-End Master Theorem Linking Sections 2 and 3 (`AlarmScoreGame` → `2^{Ω(N^{1/8})}`):**
Any `AlarmScoreGame` instantiated with the Section 3 constant-`T` Boolean Rung-1 parameters
(`h = w ≥ 2`, `δ = (w + 3) w`, `R = 2 β m`, `m ≤ C_μ r`, `b₀ ≤ 6`) MUST obey
`(G.L_cap : ℝ) < 5000 * β * C_μ^2 * w^8`! -/
theorem const_T_boolean_rung1_from_game {K₂ V₂ K₃ V₃ : Type*}
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    [Field K₃] [AddCommGroup V₃] [Module K₃ V₃] [Module.Finite K₃ V₃]
    (G : AlarmScoreGame K₂ V₂ K₃ V₃) {β : ℕ} {C_μ : ℝ}
    (hh_eq : G.h = G.w) (hδ_eq : G.δ = (G.w + 3) * G.w)
    (hR_eq : G.R = 2 * β * G.m) (hβ : 1 ≤ β) (hb₀ : G.b₀ ≤ 6) (hCμ : 1 ≤ C_μ)
    (hm : (G.m : ℝ) ≤ C_μ * (G.r : ℝ)) :
    (G.L_cap : ℝ) < 5000 * (β : ℝ) * C_μ ^ 2 * (G.w : ℝ) ^ 8 := by
  have hw2 : 2 ≤ G.w := by have := G.hh; omega
  have hRoom := G.alarm_room_lt
  unfold AlarmScoreGame.K_real at hRoom
  rw [hh_eq, hδ_eq, hR_eq] at hRoom
  have hm' : (G.m : ℝ) ≤ C_μ * (walkRSmall G.w G.w ((G.w + 3) * G.w) : ℝ) := by
    have hr : G.r = walkRSmall G.w G.w ((G.w + 3) * G.w) := by
      unfold AlarmScoreGame.r; rw [hh_eq, hδ_eq]
    rwa [← hr]
  exact const_T_boolean_rung1_master_scaling hw2 hβ hb₀ hCμ hm' hRoom

end TieForestAndMasterScaling

end EntropicPFRAndConstTBoolean

end CampWishlist.Seam93S
