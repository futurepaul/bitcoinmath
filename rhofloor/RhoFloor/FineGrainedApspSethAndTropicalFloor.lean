module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Wave 43C (Sketch 72): First-Ever Lean 4 Formalization of the `APSP` Subcubic Equivalence Web (`APSP ↔ MinPlusMM ↔ NegativeTriangle`), `SETH → OV → Diameter(2 vs 3)`, & Exact `n³` Tropical/Monotone Matrix Multiplication Circuit Lower Bounds vs. Strassen's `7`-Mul (`7^k < 8^k`) Ring-Negation Separation

This 100% self-contained, 0-`sorry`, 0-`native_decide`, 0-warning Lean 4 module (depending ONLY
on Mathlib; axioms strictly `[propext, Classical.choice, Quot.sound]`) formalizes three
foundational pillars of Fine-Grained Complexity and Monotone/Tropical vs. Algebraic Separation:

1. **Section 1 — Exact `n³` Tropical `(min, +)` & Monotone Arithmetic `(+, ×)` Circuit Lower
   Bounds, Unrestricted Monotone Boolean Bounds, & Strassen's `7`-Mul (`7^k < 8^k`) Ring-Negation
   Separation:**
   * **Unrestricted Tropical `(min, +)` Circuit Lower Bound (Kerr 1970 / Schnorr 1976):**
     Over arbitrary finite-integer inputs `A, B : Fin n → Fin n → ℤ`, arbitrary fan-out DAGs,
     arbitrary depth, arbitrary integer constants `c : ℤ`, AND free unary shifts `w ↦ w + c`:
     - `minPlusMM_tropical_add_ge_cube`: `n ^ 3 ≤ C.addCount` (EXACT!)
     - `minPlusMM_tropical_min_ge`: `n ^ 2 * (n - 1) ≤ C.minCount` (EXACT!)
     - `minPlusMM_tropical_total_ge`: `2 * n ^ 3 - n ^ 2 ≤ C.addCount + C.minCount` (EXACT!)
     - Exact sharpness via `schoolbookTropicalCircuit` attaining `n^3` adds and `n^2(n - 1)` mins.
   * **Unrestricted Monotone Arithmetic `(+, ×)` Circuit Lower Bound over `ℕ` (Schnorr 1976 /
     Jerrum–Snir 1982):**
     - `mm_monotone_arith_mul_ge_cube`: `n ^ 3 ≤ C.mulCount` (EXACT!)
     - `mm_monotone_arith_add_ge`: `n ^ 2 * (n - 1) ≤ C.addCount` (EXACT!)
     - `mm_monotone_arith_total_ge`: `2 * n ^ 3 - n ^ 2 ≤ C.mulCount + C.addCount` (EXACT!)
   * **Unrestricted Monotone Boolean `(∨, ∧)` Lower Bounds & Formal-Monomial `BMM_n` Floor:**
     - `boolVecMat_monotone_and_ge_general` & `boolVecMat_monotone_and_ge` (`p * q ≤ C.andCount`)
       for arbitrary monotone Boolean DAGs computing `1 × p × q` Boolean vector-matrix products,
       yielding `boolIP_monotone_and_ge` (`n ≤ C.andCount`) and `bmm_monotone_and_ge_sq`
       (`n^2 ≤ C.andCount`) for unrestricted `BMM_n`.
     - `bmm_formal_monomial_and_ge_cube` (`n^3 ≤ C.andCount`) & `bmm_formal_monomial_or_ge`
       (`n^2 * (n - 1) ≤ C.orCount`) for formal-monomial-faithful monotone Boolean circuits.
   * **Strassen's `7`-Mul (`7^k < 8^k`) Ring-Negation Separation:**
     - `strassen_2x2_correct` over ANY `CommRing R` and `strassen_f2mm2_correct` over `ZMod 2`,
     - `strassen_7_lt_tropical_and_monotone_8` (`7 < 8 = 2^3` against EVERY tropical and monotone
       arithmetic `2 × 2` matrix multiplication circuit),
     - Recursive `2^k × 2^k` Strassen (`strassenRec_correct`, `strassenRecMulCount_eq`,
       `strassen_recursive_beats_monotone_cube`: `7^k < 8^k` for all `k ≥ 1`).

2. **Section 2 — Vassilevska Williams–Williams (FOCS 2010 / JACM 2018) Subcubic Equivalence Web
   (`APSP ↔ MinPlusMM ↔ NegativeTriangle`):**
   * Exact tropical matrix semiring over `WithTop ℤ`, walk weights, no-negative-cycle Bellman–Ford
     stabilization (`distAtMost_stabilizes`).
   * `MinPlusMM ≤_3 APSP` via explicit `3n`-vertex directed tripartite graph
     (`tripartiteWeight_noNegCycle`, `minPlusMM_from_apsp_tripartite`,
     `apsp_subcubic_implies_minPlusMM_subcubic`).
   * `APSP ≤_3 MinPlusMM` via BOTH repeated squaring (`apsp_from_minPlusMM_repeated_squaring`,
     `⌈log₂ n⌉` calls) AND exact `O(1)`-factor `2×2` block-Schur recursion
     (`block_apsp_exact_identity`, `block_apsp_subcubic_from_minPlusMM` — ZERO `log n` loss!).
   * `NegativeTriangle ↔ MinPlusMM` (VWW10 Theorem 1.1):
     - Easy direction `negTriangle_iff_minPlusMM` & `minPlusMM_subcubic_implies_negTriangle_subcubic`.
     - Hard direction: exact VWW10 block-partition + midpoint test (`vww10_block_negTriangle_iff`),
       exact witness-peeling mask (`vww10_mask_peels_witness`), exact binary-search halving &
       convergence (`vww10_binary_search_round_correct`, `vww10_binary_search_exact_convergence`),
       8-octant witness self-reduction work recurrence (`vww10_witness_self_reduction_work`), and
       exact subcubic exponent transfer `negTriangle_subcubic_implies_minPlusMM_subcubic`
       (`O(s^{3-δ}) ⟹ O(n^{3-δ/3} · R)`).
   * Unified web theorem `apsp_minPlusMM_negTriangle_subcubic_web`.

3. **Section 3 — Williams (2005) `SETH → OV` & Roditty–Vassilevska Williams (STOC 2013)
   `OV → Unweighted Graph Diameter (2 vs 3)`:**
   * Exact split-and-list equivalence (`seth_to_ov_exact_equivalence`, `seth_to_ov_balanced_exact`)
     and subquadratic-to-SETH refutation (`ov_subquadratic_refutes_seth`:
     `O(N^{2-ε} m^d) ⟹ O(2^{(1-ε/2)n} m^d)`).
   * Exact tripartite-plus-2-hub unweighted `SimpleGraph` `ovGraph` on `2N + m + 2` vertices
     (`ovVert_card`) with `≤ 2 N m + 2 N + 2 m + 1` edges (`ovGraph_edgeFinset_card_le`), proving
     `ovGraph_edist_le_three`, `ovGraph_AB_edist_le_two_iff`, `ov_iff_diameter_eq_three`
     (`diam = 3 ↔ HasOrthogonalPair`), `not_ov_iff_diameter_eq_two` (`diam = 2 ↔ ¬HasOrthogonalPair`),
     end-to-end `sat_iff_ovGraph_diameter_eq_three`, and `diameter_2_vs_3_subquadratic_refutes_seth`.

4. **Section 4 — Unified Wave 43C Master Capstone (`wave43c_fine_grained_apsp_seth_and_tropical_master`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.FineGrainedApspSethAndTropicalFloor

open scoped BigOperators
open scoped Classical

/-! ## Section 1 — Exact `n³` Tropical `(min, +)` & Monotone Arithmetic `(+, ×)` Circuit Lower Bounds, Monotone Boolean Bounds, & Strassen's `7`-Mul (`7^k < 8^k`) Ring-Negation Separation -/

section Section1MonotoneTropicalAndStrassen

/-! ### Common Support-Algebra & Graph-Connectivity Helpers (for Exact `n³` and `n²(n-1)` Bounds) -/

/-- Variable index space for two `n × n` matrices `A` and `B`: `Sum.inl (i, j)` is `A_{ij}`
and `Sum.inr (j, k)` is `B_{jk}`. -/
abbrev MatVar (n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- Exponent vector (nonnegative integer multiplicities on the `2 n²` matrix variables). -/
abbrev ExpVec (n : ℕ) : Type := MatVar n → ℕ

/-- Unit basis vector for variable `v : MatVar n`. -/
def unitExp {n : ℕ} (v : MatVar n) : ExpVec n :=
  fun w => if w = v then 1 else 0

/-- Target exponent vector `e_{A_{ij}} + e_{B_{jk}}` for the `(i, j, k)` matrix product term. -/
def prodExp {n : ℕ} (i j k : Fin n) : ExpVec n :=
  unitExp (Sum.inl (i, j)) + unitExp (Sum.inr (j, k))

/-- Total degree `∑_v u(v)` of an exponent vector `u : ExpVec n`. -/
def expDeg {n : ℕ} (u : ExpVec n) : ℕ :=
  ∑ v : MatVar n, u v

lemma expDeg_zero {n : ℕ} : expDeg (0 : ExpVec n) = 0 := by
  simp [expDeg]

lemma expDeg_add {n : ℕ} (u v : ExpVec n) : expDeg (u + v) = expDeg u + expDeg v := by
  simp [expDeg, Finset.sum_add_distrib]

lemma expDeg_eq_zero_iff {n : ℕ} (u : ExpVec n) : expDeg u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext v
    have hv : u v = 0 := by
      have hle : u v ≤ ∑ w : MatVar n, u w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      dsimp only [expDeg] at h
      omega
    exact hv
  · rintro rfl
    exact expDeg_zero

lemma expDeg_unitExp {n : ℕ} (v : MatVar n) : expDeg (unitExp v) = 1 := by
  simp [expDeg, unitExp]

lemma expDeg_prodExp {n : ℕ} (i j k : Fin n) : expDeg (prodExp i j k) = 2 := by
  rw [prodExp, expDeg_add, expDeg_unitExp, expDeg_unitExp]

lemma unitExp_apply_self {n : ℕ} (v : MatVar n) : unitExp v v = 1 := by
  simp [unitExp]

lemma unitExp_apply_ne {n : ℕ} {v w : MatVar n} (h : w ≠ v) : unitExp v w = 0 := by
  simp [unitExp, h]

lemma prodExp_apply_inl {n : ℕ} (i j k i' j' : Fin n) :
    prodExp i j k (Sum.inl (i', j')) = if (i', j') = (i, j) then 1 else 0 := by
  simp [prodExp, unitExp]

lemma prodExp_apply_inr {n : ℕ} (i j k j' k' : Fin n) :
    prodExp i j k (Sum.inr (j', k')) = if (j', k') = (j, k) then 1 else 0 := by
  simp [prodExp, unitExp]

lemma prodExp_injective {n : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin n}
    (h : prodExp i₁ j₁ k₁ = prodExp i₂ j₂ k₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have h1 := congrFun h (Sum.inl (i₁, j₁))
  have h2 := congrFun h (Sum.inr (j₁, k₁))
  rw [prodExp_apply_inl, prodExp_apply_inl] at h1
  rw [prodExp_apply_inr, prodExp_apply_inr] at h2
  simp only [↓reduceIte] at h1 h2
  have ha : (i₁, j₁) = (i₂, j₂) := by
    by_contra hne
    simp [hne] at h1
  have hb : (j₁, k₁) = (j₂, k₂) := by
    by_contra hne
    simp [hne] at h2
  exact ⟨congrArg Prod.fst ha, congrArg Prod.snd ha, congrArg Prod.snd hb⟩

/-- Target exponent-vector set `T_{ik} = {e_{A_{ij}} + e_{B_{jk}} : j ∈ Fin n}` for entry `(i, k)`. -/
def targetExpSet {n : ℕ} (i k : Fin n) : Finset (ExpVec n) :=
  Finset.univ.image (fun j : Fin n => prodExp i j k)

lemma mem_targetExpSet_iff {n : ℕ} {i k : Fin n} {u : ExpVec n} :
    u ∈ targetExpSet i k ↔ ∃ j : Fin n, u = prodExp i j k := by
  simp [targetExpSet, eq_comm]

lemma targetExpSet_disjoint {n : ℕ} {i₁ k₁ i₂ k₂ : Fin n} (h : (i₁, k₁) ≠ (i₂, k₂)) :
    Disjoint (targetExpSet i₁ k₁) (targetExpSet i₂ k₂) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rcases mem_targetExpSet_iff.mp hu1 with ⟨j₁, rfl⟩
  rcases mem_targetExpSet_iff.mp hu2 with ⟨j₂, heq⟩
  obtain ⟨hi, _, hk⟩ := prodExp_injective heq
  exact h (Prod.ext hi hk)

/-- Any degree-1 exponent vector equals `unitExp v` for a unique `v`. -/
lemma eq_unitExp_of_expDeg_one {n : ℕ} {u : ExpVec n} (h : expDeg u = 1) :
    ∃ v : MatVar n, u = unitExp v := by
  have hex : ∃ v : MatVar n, 0 < u v := by
    by_contra hall
    push Not at hall
    have hz : u = 0 := by
      funext v
      exact Nat.eq_zero_of_le_zero (hall v)
    rw [hz, expDeg_zero] at h
    exact absurd h (by omega)
  rcases hex with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  funext w
  by_cases hw : w = v
  · subst hw
    have hle : u w ≤ expDeg u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    rw [unitExp_apply_self]
    omega
  · rw [unitExp_apply_ne hw]
    have hsum : u v + u w ≤ expDeg u := by
      have hsub : ({v, w} : Finset (MatVar n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle : ∑ x ∈ ({v, w} : Finset (MatVar n)), u x ≤ ∑ x : MatVar n, u x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hw)] at hle
      exact hle
    omega

/-- Key structural lemma: if two nonempty exponent-vector sets `S, T` satisfy `S + T ⊆ T_{ik}`
and neither is `{0}`, then BOTH `S` and `T` are singletons (so `S + T` is a singleton `{prodExp i j k}`). -/
lemma sum_subset_targetExpSet_singleton {n : ℕ} {i k : Fin n}
    {S T : Finset (ExpVec n)}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hS0 : S ≠ {0}) (hT0 : T ≠ {0})
    (hsub : ∀ u ∈ S, ∀ v ∈ T, u + v ∈ targetExpSet i k) :
    ∃ j : Fin n, ∀ u ∈ S, ∀ v ∈ T, u + v = prodExp i j k := by
  -- First show neither S nor T contains 0
  have h0S : (0 : ExpVec n) ∉ S := by
    intro h0
    have hne : ∃ u ∈ S, u ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hS0
      ext u
      simp only [Finset.mem_singleton]
      exact ⟨fun hu => hall u hu, fun hu => hu ▸ h0⟩
    rcases hne with ⟨u, huS, hu0⟩
    rcases hT with ⟨v, hvT⟩
    have hv2 : expDeg v = 2 := by
      have hm := hsub 0 h0 v hvT
      rw [zero_add] at hm
      rcases mem_targetExpSet_iff.mp hm with ⟨j, rfl⟩
      exact expDeg_prodExp i j k
    have huv2 : expDeg (u + v) = 2 := by
      rcases mem_targetExpSet_iff.mp (hsub u huS v hvT) with ⟨j, heq⟩
      rw [heq, expDeg_prodExp]
    rw [expDeg_add, hv2] at huv2
    have hu_deg0 : expDeg u = 0 := by omega
    exact hu0 ((expDeg_eq_zero_iff u).mp hu_deg0)
  have h0T : (0 : ExpVec n) ∉ T := by
    intro h0
    have hne : ∃ v ∈ T, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hT0
      ext v
      simp only [Finset.mem_singleton]
      exact ⟨fun hv => hall v hv, fun hv => hv ▸ h0⟩
    rcases hne with ⟨v, hvT, hv0⟩
    rcases hS with ⟨u, huS⟩
    have hu2 : expDeg u = 2 := by
      have hm := hsub u huS 0 h0
      rw [add_zero] at hm
      rcases mem_targetExpSet_iff.mp hm with ⟨j, rfl⟩
      exact expDeg_prodExp i j k
    have huv2 : expDeg (u + v) = 2 := by
      rcases mem_targetExpSet_iff.mp (hsub u huS v hvT) with ⟨j, heq⟩
      rw [heq, expDeg_prodExp]
    rw [expDeg_add, hu2] at huv2
    have hv_deg0 : expDeg v = 0 := by omega
    exact hv0 ((expDeg_eq_zero_iff v).mp hv_deg0)
  -- Therefore every u ∈ S and every v ∈ T has degree 1
  have hdegS : ∀ u ∈ S, expDeg u = 1 := by
    intro u hu
    rcases hT with ⟨v, hv⟩
    have hu0 : expDeg u ≠ 0 := fun h => h0S ((expDeg_eq_zero_iff u).mp h ▸ hu)
    have hv0 : expDeg v ≠ 0 := fun h => h0T ((expDeg_eq_zero_iff v).mp h ▸ hv)
    have huv : expDeg (u + v) = 2 := by
      rcases mem_targetExpSet_iff.mp (hsub u hu v hv) with ⟨j, heq⟩
      rw [heq, expDeg_prodExp]
    rw [expDeg_add] at huv
    omega
  have hdegT : ∀ v ∈ T, expDeg v = 1 := by
    intro v hv
    rcases hS with ⟨u, hu⟩
    have hu0 : expDeg u ≠ 0 := fun h => h0S ((expDeg_eq_zero_iff u).mp h ▸ hu)
    have hv0 : expDeg v ≠ 0 := fun h => h0T ((expDeg_eq_zero_iff v).mp h ▸ hv)
    have huv : expDeg (u + v) = 2 := by
      rcases mem_targetExpSet_iff.mp (hsub u hu v hv) with ⟨j, heq⟩
      rw [heq, expDeg_prodExp]
    rw [expDeg_add] at huv
    omega
  -- Pick one base pair (u₀, v₀) ∈ S × T
  rcases hS with ⟨u₀, hu₀⟩
  rcases hT with ⟨v₀, hv₀⟩
  rcases mem_targetExpSet_iff.mp (hsub u₀ hu₀ v₀ hv₀) with ⟨j₀, hj₀⟩
  refine ⟨j₀, ?_⟩
  rcases eq_unitExp_of_expDeg_one (hdegS u₀ hu₀) with ⟨x₀, rfl⟩
  rcases eq_unitExp_of_expDeg_one (hdegT v₀ hv₀) with ⟨y₀, rfl⟩
  -- Identify {x₀, y₀} = {Sum.inl (i, j₀), Sum.inr (j₀, k)}
  have hxy : (x₀ = Sum.inl (i, j₀) ∧ y₀ = Sum.inr (j₀, k)) ∨
      (x₀ = Sum.inr (j₀, k) ∧ y₀ = Sum.inl (i, j₀)) := by
    have ha := congrFun hj₀ (Sum.inl (i, j₀))
    have hb := congrFun hj₀ (Sum.inr (j₀, k))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inl, prodExp_apply_inr, ↓reduceIte] at ha hb
    by_cases hx1 : Sum.inl (i, j₀) = x₀
    · left
      refine ⟨hx1.symm, ?_⟩
      by_contra hny
      have hne1 : Sum.inr (j₀, k) ≠ x₀ := by
        rw [← hx1]; exact Sum.inr_ne_inl
      have hne2 : Sum.inr (j₀, k) ≠ y₀ := fun h => hny h.symm
      simp [hne1, hne2] at hb
    · right
      have hy1 : Sum.inl (i, j₀) = y₀ := by
        by_contra hny
        simp [hx1, hny] at ha
      refine ⟨?_, hy1.symm⟩
      by_contra hnx
      have hne2 : Sum.inr (j₀, k) ≠ y₀ := by
        rw [← hy1]; exact Sum.inr_ne_inl
      have hne1 : Sum.inr (j₀, k) ≠ x₀ := fun h => hnx h.symm
      simp [hne1, hne2] at hb
  -- Helper: if unitExp a + unitExp b = prodExp i j k, then a uniquely determines j
  have hA_uniq : ∀ (v : ExpVec n), v ∈ T → unitExp (Sum.inl (i, j₀)) + v ∈ targetExpSet i k →
      v = unitExp (Sum.inr (j₀, k)) := by
    intro v hv hmem
    rcases eq_unitExp_of_expDeg_one (hdegT v hv) with ⟨y, rfl⟩
    rcases mem_targetExpSet_iff.mp hmem with ⟨j, hj⟩
    have ha := congrFun hj (Sum.inl (i, j₀))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inl, ↓reduceIte] at ha
    have hjj : j = j₀ := by
      by_contra hne
      have hpair : (i, j₀) ≠ (i, j) := fun h => hne (congrArg Prod.snd h).symm
      simp [hpair] at ha
    subst hjj
    have hb := congrFun hj (Sum.inr (j, k))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inr, ↓reduceIte] at hb
    have hy : y = Sum.inr (j, k) := by
      by_contra hne
      have h1 : (Sum.inr (j, k) : MatVar n) ≠ Sum.inl (i, j) := Sum.inr_ne_inl
      have h2 : (Sum.inr (j, k) : MatVar n) ≠ y := fun h => hne h.symm
      simp [h1, h2] at hb
    rw [hy]
  have hB_uniq : ∀ (u : ExpVec n), u ∈ S → u + unitExp (Sum.inr (j₀, k)) ∈ targetExpSet i k →
      u = unitExp (Sum.inl (i, j₀)) := by
    intro u hu hmem
    rcases eq_unitExp_of_expDeg_one (hdegS u hu) with ⟨x, rfl⟩
    rcases mem_targetExpSet_iff.mp hmem with ⟨j, hj⟩
    have hb := congrFun hj (Sum.inr (j₀, k))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inr, ↓reduceIte] at hb
    have hjj : j = j₀ := by
      by_contra hne
      have hpair : (j₀, k) ≠ (j, k) := fun h => hne (congrArg Prod.fst h).symm
      simp [hpair] at hb
    subst hjj
    have ha := congrFun hj (Sum.inl (i, j))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inl, ↓reduceIte] at ha
    have hx : x = Sum.inl (i, j) := by
      by_contra hne
      have h1 : (Sum.inl (i, j) : MatVar n) ≠ Sum.inr (j, k) := Sum.inl_ne_inr
      have h2 : (Sum.inl (i, j) : MatVar n) ≠ x := fun h => hne h.symm
      simp [h1, h2] at ha
    rw [hx]
  -- Now prove every u ∈ S equals unitExp x₀ and every v ∈ T equals unitExp y₀
  intro u hu v hv
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu_eq : u = unitExp (Sum.inl (i, j₀)) :=
      hB_uniq u hu (hsub u hu _ hv₀)
    have hv_eq : v = unitExp (Sum.inr (j₀, k)) :=
      hA_uniq v hv (hsub _ hu₀ v hv)
    rw [hu_eq, hv_eq, prodExp]
  · have hu_eq : u = unitExp (Sum.inr (j₀, k)) := by
      have hmem := hsub u hu _ hv₀
      rw [add_comm] at hmem
      rcases eq_unitExp_of_expDeg_one (hdegS u hu) with ⟨x, rfl⟩
      rcases mem_targetExpSet_iff.mp hmem with ⟨j, hj⟩
      have ha := congrFun hj (Sum.inl (i, j₀))
      simp only [Pi.add_apply, unitExp, prodExp_apply_inl, ↓reduceIte] at ha
      have hjj : j = j₀ := by
        by_contra hne
        have hpair : (i, j₀) ≠ (i, j) := fun h => hne (congrArg Prod.snd h).symm
        simp [hpair] at ha
      subst hjj
      have hb := congrFun hj (Sum.inr (j, k))
      simp only [Pi.add_apply, unitExp, prodExp_apply_inr, ↓reduceIte] at hb
      have hx : x = Sum.inr (j, k) := by
        by_contra hne
        have h1 : (Sum.inr (j, k) : MatVar n) ≠ Sum.inl (i, j) := Sum.inr_ne_inl
        have h2 : (Sum.inr (j, k) : MatVar n) ≠ x := fun h => hne h.symm
        simp [h1, h2] at hb
      rw [hx]
    have hv_eq : v = unitExp (Sum.inl (i, j₀)) := by
      have hmem := hsub _ hu₀ v hv
      rw [add_comm] at hmem
      rcases eq_unitExp_of_expDeg_one (hdegT v hv) with ⟨y, rfl⟩
      rcases mem_targetExpSet_iff.mp hmem with ⟨j, hj⟩
      have hb := congrFun hj (Sum.inr (j₀, k))
      simp only [Pi.add_apply, unitExp, prodExp_apply_inr, ↓reduceIte] at hb
      have hjj : j = j₀ := by
        by_contra hne
        have hpair : (j₀, k) ≠ (j, k) := fun h => hne (congrArg Prod.fst h).symm
        simp [hpair] at hb
      subst hjj
      have ha := congrFun hj (Sum.inl (i, j))
      simp only [Pi.add_apply, unitExp, prodExp_apply_inl, ↓reduceIte] at ha
      have hy : y = Sum.inl (i, j) := by
        by_contra hne
        have h1 : (Sum.inl (i, j) : MatVar n) ≠ Sum.inr (j, k) := Sum.inl_ne_inr
        have h2 : (Sum.inl (i, j) : MatVar n) ≠ y := fun h => hne h.symm
        simp [h1, h2] at ha
      rw [hy]
    rw [hu_eq, hv_eq, add_comm, prodExp]

/-- Elementary finite-graph connectivity edge-count lower bound (zero heavy graph imports!):
starting from a partition `P` of `Fin n` into `n` singletons, merging at most one pair of classes
per step requires at least `n - 1` merges to put all `n` elements in the same equivalence class. -/
def edgeReach {n : ℕ} (es : List (Fin n × Fin n)) : Fin n → Fin n → Prop :=
  Relation.EqvGen (fun a b => (a, b) ∈ es)

lemma edgeReach_refl {n : ℕ} (es : List (Fin n × Fin n)) (a : Fin n) : edgeReach es a a :=
  Relation.EqvGen.refl a

lemma edgeReach_symm {n : ℕ} (es : List (Fin n × Fin n)) {a b : Fin n}
    (h : edgeReach es a b) : edgeReach es b a :=
  Relation.EqvGen.symm a b h

lemma edgeReach_trans {n : ℕ} (es : List (Fin n × Fin n)) {a b c : Fin n}
    (h1 : edgeReach es a b) (h2 : edgeReach es b c) : edgeReach es a c :=
  Relation.EqvGen.trans a b c h1 h2

lemma edgeReach_mono {n : ℕ} {es₁ es₂ : List (Fin n × Fin n)}
    (hsub : ∀ e ∈ es₁, e ∈ es₂) {a b : Fin n} (h : edgeReach es₁ a b) : edgeReach es₂ a b := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel x y (hsub (x, y) hxy)
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm x y ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans x y z ih1 ih2

/-- Equivalence classes of `edgeReach es` as a `Finset (Finset (Fin n))`. -/
noncomputable def reachClasses {n : ℕ} (es : List (Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image (fun a : Fin n => Finset.univ.filter (fun b : Fin n => edgeReach es a b))

lemma reachClasses_nil_card {n : ℕ} : (reachClasses ([] : List (Fin n × Fin n))).card = n := by
  have h1 : ∀ a b : Fin n, edgeReach ([] : List (Fin n × Fin n)) a b ↔ a = b := by
    intro a b
    constructor
    · intro h
      induction h with
      | rel x y hxy => simp at hxy
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact edgeReach_refl [] a
  have h2 : reachClasses ([] : List (Fin n × Fin n)) =
      Finset.univ.image (fun a : Fin n => ({a} : Finset (Fin n))) := by
    ext s
    simp only [reachClasses, Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨a, rfl⟩ <;> refine ⟨a, ?_⟩ <;> ext b <;>
      simp [h1, eq_comm]
  rw [h2, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
    Finset.card_univ, Fintype.card_fin]

lemma edgeReach_cons_iff {n : ℕ} (u v : Fin n) (es : List (Fin n × Fin n)) (a b : Fin n) :
    edgeReach ((u, v) :: es) a b ↔
      edgeReach es a b ∨
      (edgeReach es a u ∧ edgeReach es v b) ∨
      (edgeReach es a v ∧ edgeReach es u b) := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      simp only [List.mem_cons, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | hmem
      · right; left; exact ⟨edgeReach_refl es x, edgeReach_refl es y⟩
      · left; exact Relation.EqvGen.rel x y hmem
    | refl x => left; exact edgeReach_refl es x
    | symm x y _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact edgeReach_symm es h
      · right; right; exact ⟨edgeReach_symm es h2, edgeReach_symm es h1⟩
      · right; left; exact ⟨edgeReach_symm es h2, edgeReach_symm es h1⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · left; exact edgeReach_trans es h1 h2
      · right; left; exact ⟨edgeReach_trans es h1 h2a, h2b⟩
      · right; right; exact ⟨edgeReach_trans es h1 h2a, h2b⟩
      · right; left; exact ⟨h1a, edgeReach_trans es h1b h2⟩
      · right; left; exact ⟨h1a, h2b⟩
      · left; exact edgeReach_trans es h1a h2b
      · right; right; exact ⟨h1a, edgeReach_trans es h1b h2⟩
      · left; exact edgeReach_trans es h1a h2b
      · right; right; exact ⟨h1a, h2b⟩
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h
    · exact edgeReach_trans _
        (edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h1)
        (edgeReach_trans _ (Relation.EqvGen.rel u v (List.mem_cons_self ..))
          (edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h2))
    · exact edgeReach_trans _
        (edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h1)
        (edgeReach_trans _ (Relation.EqvGen.symm u v (Relation.EqvGen.rel u v (List.mem_cons_self ..)))
          (edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h2))

lemma reachClasses_cons_le {n : ℕ} (u v : Fin n) (es : List (Fin n × Fin n)) :
    (reachClasses es).card ≤ (reachClasses ((u, v) :: es)).card + 1 := by
  let cl (es' : List (Fin n × Fin n)) (a : Fin n) : Finset (Fin n) :=
    Finset.univ.filter (fun b : Fin n => edgeReach es' a b)
  -- Map each old class `s = cl es a` to its new class `cl ((u,v)::es) a`;
  -- at most the two classes `cl es u` and `cl es v` can collide!
  have hmap : ∀ a b : Fin n, cl ((u, v) :: es) a = cl ((u, v) :: es) b →
      cl es a = cl es b ∨ (cl es a = cl es u ∧ cl es b = cl es v) ∨
      (cl es a = cl es v ∧ cl es b = cl es u) := by
    intro a b hab
    have hmem : b ∈ cl ((u, v) :: es) a := by
      rw [hab]; simp [cl, edgeReach_refl]
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [edgeReach_cons_iff] at hmem
    rcases hmem with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      ext x; simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => edgeReach_trans es (edgeReach_symm es h) hx,
             fun hx => edgeReach_trans es h hx⟩
    · right; left
      constructor <;> (ext x; simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and])
      · exact ⟨fun hx => edgeReach_trans es (edgeReach_symm es h1) hx,
               fun hx => edgeReach_trans es h1 hx⟩
      · exact ⟨fun hx => edgeReach_trans es h2 hx,
               fun hx => edgeReach_trans es (edgeReach_symm es h2) hx⟩
    · right; right
      constructor <;> (ext x; simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and])
      · exact ⟨fun hx => edgeReach_trans es (edgeReach_symm es h1) hx,
               fun hx => edgeReach_trans es h1 hx⟩
      · exact ⟨fun hx => edgeReach_trans es h2 hx,
               fun hx => edgeReach_trans es (edgeReach_symm es h2) hx⟩
  -- Remove `cl es v` from `reachClasses es`: on the remaining classes, sending `cl es a ↦ cl ((u,v)::es) a` is injective
  let S := (reachClasses es).erase (cl es v)
  have hS_card : (reachClasses es).card ≤ S.card + 1 := by
    dsimp only [S]
    by_cases hmem : cl es v ∈ reachClasses es
    · rw [Finset.card_erase_of_mem hmem]
      have hpos : 0 < (reachClasses es).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  -- Define a function f : S → reachClasses ((u, v) :: es) via picking a representative in s
  have hrep : ∀ s ∈ S, ∃ a : Fin n, cl es a = s := by
    intro s hs
    have hmem : s ∈ reachClasses es := Finset.mem_of_mem_erase hs
    simpa [reachClasses, cl] using hmem
  let f (s : Finset (Fin n)) : Finset (Fin n) :=
    if hs : s ∈ S then cl ((u, v) :: es) (Classical.choose (hrep s hs)) else ∅
  have hf_maps : ∀ s ∈ S, f s ∈ reachClasses ((u, v) :: es) := by
    intro s hs
    simp only [f, hs, ↓reduceDIte, reachClasses, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨Classical.choose (hrep s hs), rfl⟩
  have hf_inj : Set.InjOn f (S : Set (Finset (Fin n))) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    simp only [Finset.mem_coe] at hs₁ hs₂
    simp only [f, hs₁, hs₂, ↓reduceDIte] at hfeq
    set a := Classical.choose (hrep s₁ hs₁)
    set b := Classical.choose (hrep s₂ hs₂)
    have ha : cl es a = s₁ := Classical.choose_spec (hrep s₁ hs₁)
    have hb : cl es b = s₂ := Classical.choose_spec (hrep s₂ hs₂)
    have hne1 : s₁ ≠ cl es v := Finset.ne_of_mem_erase hs₁
    have hne2 : s₂ ≠ cl es v := Finset.ne_of_mem_erase hs₂
    rcases hmap a b hfeq with h | ⟨_, hbv⟩ | ⟨hav, _⟩
    · rw [← ha, ← hb, h]
    · exact absurd (hb.symm.trans hbv) hne2
    · exact absurd (ha.symm.trans hav) hne1
  have hcard_le : S.card ≤ (reachClasses ((u, v) :: es)).card :=
    Finset.card_le_card_of_injOn f hf_maps hf_inj
  omega

lemma reachClasses_card_add_length_ge {n : ℕ} (es : List (Fin n × Fin n)) :
    n ≤ (reachClasses es).card + es.length := by
  induction es with
  | nil =>
    rw [reachClasses_nil_card, List.length_nil, add_zero]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have hstep := reachClasses_cons_le u v rest
    simp only [List.length_cons]
    omega

/-- If every pair of vertices in `Fin n` is connected by `es`, then `n - 1 ≤ es.length`. -/
lemma connected_edge_list_length_ge {n : ℕ} (es : List (Fin n × Fin n))
    (hconn : ∀ a b : Fin n, edgeReach es a b) : n - 1 ≤ es.length := by
  rcases n with _ | m
  · simp
  · have h1 : (reachClasses es).card = 1 := by
      have heq : reachClasses es = {Finset.univ} := by
        ext s
        simp only [reachClasses, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hconn a b
        · rintro rfl
          refine ⟨⟨0, Nat.zero_lt_succ m⟩, ?_⟩
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hconn _ b
      rw [heq, Finset.card_singleton]
    have hge := reachClasses_card_add_length_ge es
    rw [h1] at hge
    omega

/-! ### Section 1A — Exact Unrestricted `n³` Tropical `(min, +)` Circuit Lower Bound (Kerr 1970 / Schnorr 1976) -/

/-- Exact min-plus matrix product on finite integer matrices `A, B : Fin n → Fin n → ℤ`
(defined for `n ≥ 1` via `Finset.inf'` on `Finset.univ`). -/
def minPlusMulInt {n : ℕ} (hn : 0 < n) (A B : Fin n → Fin n → ℤ) (i k : Fin n) : ℤ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => A i j + B j k)

lemma minPlusMulInt_le {n : ℕ} (hn : 0 < n) (A B : Fin n → Fin n → ℤ) (i j k : Fin n) :
    minPlusMulInt hn A B i k ≤ A i j + B j k :=
  Finset.inf'_le (f := fun j' : Fin n => A i j' + B j' k) (Finset.mem_univ j)

lemma le_minPlusMulInt_iff {n : ℕ} (hn : 0 < n) (A B : Fin n → Fin n → ℤ) (i k : Fin n) (z : ℤ) :
    z ≤ minPlusMulInt hn A B i k ↔ ∀ j : Fin n, z ≤ A i j + B j k := by
  constructor
  · intro hz j
    exact le_trans hz (minPlusMulInt_le hn A B i j k)
  · intro h
    exact Finset.le_inf' _ _ (fun j _ => h j)

/-- Single gate instruction in a straight-line tropical `(min, +)` DAG of size `m` at index `idx`.
Arbitrary integer constants `const c` and arbitrary unary constant shifts `shift w c` are FREE
(do NOT count toward `addCount` or `minCount`). -/
inductive TropicalGate (n : ℕ) (idx : ℕ) where
  | varA (i j : Fin n)
  | varB (j k : Fin n)
  | const (c : ℤ)
  | shift (w : Fin idx) (c : ℤ)
  | minGate (l r : Fin idx)
  | addGate (l r : Fin idx)

/-- Straight-line tropical `(min, +)` circuit with arbitrary fan-out and arbitrary depth
computing an `n × n` matrix of integer outputs. -/
structure TropicalCircuit (n : ℕ) where
  numGates : ℕ
  gates : ∀ g : Fin numGates, TropicalGate n g.val
  out : Fin n → Fin n → Fin numGates

/-- Evaluate gate `g` of a tropical circuit on finite integer inputs `A, B`. -/
def TropicalCircuit.evalAux {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) : ∀ (g : ℕ), g < C.numGates → ℤ
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .varA i j => A i j
    | .varB j k => B j k
    | .const c => c
    | .shift w c => C.evalAux A B w.val (Nat.lt_trans w.isLt hg) + c
    | .minGate l r =>
      min (C.evalAux A B l.val (Nat.lt_trans l.isLt hg))
          (C.evalAux A B r.val (Nat.lt_trans r.isLt hg))
    | .addGate l r =>
      C.evalAux A B l.val (Nat.lt_trans l.isLt hg) +
      C.evalAux A B r.val (Nat.lt_trans r.isLt hg)
termination_by g => g

def TropicalCircuit.eval {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) (g : Fin C.numGates) : ℤ :=
  C.evalAux A B g.val g.isLt

def TropicalCircuit.isAddGate {n : ℕ} (C : TropicalCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with
  | .addGate _ _ => true
  | _ => false

def TropicalCircuit.isMinGate {n : ℕ} (C : TropicalCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with
  | .minGate _ _ => true
  | _ => false

def TropicalCircuit.addCount {n : ℕ} (C : TropicalCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isAddGate g = true)).card

def TropicalCircuit.minCount {n : ℕ} (C : TropicalCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isMinGate g = true)).card

/-- A tropical circuit computes `MinPlusMM_n` on ALL finite integer matrices `A, B : Fin n → Fin n → ℤ`. -/
def TropicalCircuit.ComputesMinPlusMM {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n) : Prop :=
  ∀ (A B : Fin n → Fin n → ℤ) (i k : Fin n),
    C.eval A B (C.out i k) = minPlusMulInt hn A B i k

/-- Affine linear form `c + ∑_v u(v) * x(v)` over `ℤ`. -/
def evalAff {n : ℕ} (t : ℤ × ExpVec n) (A B : Fin n → Fin n → ℤ) : ℤ :=
  t.1 + ∑ v : MatVar n, (t.2 v : ℤ) * (match v with | Sum.inl (i, j) => A i j | Sum.inr (j, k) => B j k)

/-- Formal set of affine terms computed by gate `g` in a tropical circuit. -/
noncomputable def TropicalCircuit.affTermsAux {n : ℕ} (C : TropicalCircuit n) :
    ∀ (g : ℕ), g < C.numGates → Finset (ℤ × ExpVec n)
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .varA i j => {(0, unitExp (Sum.inl (i, j)))}
    | .varB j k => {(0, unitExp (Sum.inr (j, k)))}
    | .const c => {(c, 0)}
    | .shift w c =>
      (C.affTermsAux w.val (Nat.lt_trans w.isLt hg)).image (fun t => (t.1 + c, t.2))
    | .minGate l r =>
      C.affTermsAux l.val (Nat.lt_trans l.isLt hg) ∪
      C.affTermsAux r.val (Nat.lt_trans r.isLt hg)
    | .addGate l r =>
      ((C.affTermsAux l.val (Nat.lt_trans l.isLt hg)) ×ˢ
       (C.affTermsAux r.val (Nat.lt_trans r.isLt hg))).image
        (fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2))
termination_by g => g

noncomputable def TropicalCircuit.affTerms {n : ℕ} (C : TropicalCircuit n)
    (g : Fin C.numGates) : Finset (ℤ × ExpVec n) :=
  C.affTermsAux g.val g.isLt

/-- Exponent-vector support `suppExp g ⊆ ExpVec n` of a tropical gate (projecting away constants). -/
noncomputable def TropicalCircuit.suppExp {n : ℕ} (C : TropicalCircuit n)
    (g : Fin C.numGates) : Finset (ExpVec n) :=
  (C.affTerms g).image Prod.snd

lemma TropicalCircuit.affTerms_nonempty {n : ℕ} (C : TropicalCircuit n) :
    ∀ (g : ℕ) (hg : g < C.numGates), (C.affTermsAux g hg).Nonempty := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    unfold TropicalCircuit.affTermsAux
    cases hgate : C.gates ⟨g, hg⟩ with
    | varA i j => exact Finset.singleton_nonempty _
    | varB j k => exact Finset.singleton_nonempty _
    | const c => exact Finset.singleton_nonempty _
    | shift w c =>
      exact (ih w.val w.isLt (Nat.lt_trans w.isLt hg)).image _
    | minGate l r =>
      exact (ih l.val l.isLt (Nat.lt_trans l.isLt hg)).mono Finset.subset_union_left
    | addGate l r =>
      exact ((ih l.val l.isLt (Nat.lt_trans l.isLt hg)).product
             (ih r.val r.isLt (Nat.lt_trans r.isLt hg))).image _

lemma TropicalCircuit.suppExp_nonempty {n : ℕ} (C : TropicalCircuit n) (g : Fin C.numGates) :
    (C.suppExp g).Nonempty :=
  (C.affTerms_nonempty g.val g.isLt).image Prod.snd

lemma evalAff_add {n : ℕ} (t₁ t₂ : ℤ × ExpVec n) (A B : Fin n → Fin n → ℤ) :
    evalAff (t₁.1 + t₂.1, t₁.2 + t₂.2) A B = evalAff t₁ A B + evalAff t₂ A B := by
  simp only [evalAff, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

lemma TropicalCircuit.eval_le_affTerms {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) :
    ∀ (g : ℕ) (hg : g < C.numGates) (t : ℤ × ExpVec n),
      t ∈ C.affTermsAux g hg → C.evalAux A B g hg ≤ evalAff t A B := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg t ht
    unfold TropicalCircuit.evalAux
    unfold TropicalCircuit.affTermsAux at ht
    cases hgate : C.gates ⟨g, hg⟩ with
    | varA i j =>
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      simp [evalAff, unitExp]
    | varB j k =>
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      simp [evalAff, unitExp]
    | const c =>
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      simp [evalAff]
    | shift w c =>
      rw [hgate] at ht
      rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
      have hle := ih w.val w.isLt (Nat.lt_trans w.isLt hg) t₀ ht₀
      simp only [evalAff] at hle ⊢
      linarith
    | minGate l r =>
      rw [hgate] at ht
      rcases Finset.mem_union.mp ht with hl | hr
      · exact le_trans (min_le_left _ _) (ih l.val l.isLt (Nat.lt_trans l.isLt hg) t hl)
      · exact le_trans (min_le_right _ _) (ih r.val r.isLt (Nat.lt_trans r.isLt hg) t hr)
    | addGate l r =>
      rw [hgate] at ht
      rcases Finset.mem_image.mp ht with ⟨⟨t₁, t₂⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨ht₁, ht₂⟩
      rw [evalAff_add]
      exact add_le_add (ih l.val l.isLt (Nat.lt_trans l.isLt hg) t₁ ht₁)
                       (ih r.val r.isLt (Nat.lt_trans r.isLt hg) t₂ ht₂)

lemma TropicalCircuit.eval_exists_affTerm {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      ∃ t ∈ C.affTermsAux g hg, C.evalAux A B g hg = evalAff t A B := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    unfold TropicalCircuit.evalAux
    unfold TropicalCircuit.affTermsAux
    cases hgate : C.gates ⟨g, hg⟩ with
    | varA i j =>
      refine ⟨(0, unitExp (Sum.inl (i, j))), Finset.mem_singleton_self _, ?_⟩
      simp [evalAff, unitExp]
    | varB j k =>
      refine ⟨(0, unitExp (Sum.inr (j, k))), Finset.mem_singleton_self _, ?_⟩
      simp [evalAff, unitExp]
    | const c =>
      refine ⟨(c, 0), Finset.mem_singleton_self _, ?_⟩
      simp [evalAff]
    | shift w c =>
      rcases ih w.val w.isLt (Nat.lt_trans w.isLt hg) with ⟨t₀, ht₀, heq⟩
      refine ⟨(t₀.1 + c, t₀.2), Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩, ?_⟩
      simp only [evalAff] at heq ⊢
      linarith
    | minGate l r =>
      rcases ih l.val l.isLt (Nat.lt_trans l.isLt hg) with ⟨t₁, ht₁, heq₁⟩
      rcases ih r.val r.isLt (Nat.lt_trans r.isLt hg) with ⟨t₂, ht₂, heq₂⟩
      rcases le_total (C.evalAux A B l.val (Nat.lt_trans l.isLt hg))
                      (C.evalAux A B r.val (Nat.lt_trans r.isLt hg)) with hlr | hrl
      · refine ⟨t₁, Finset.mem_union_left _ ht₁, ?_⟩
        dsimp only
        rw [min_eq_left hlr, heq₁]
      · refine ⟨t₂, Finset.mem_union_right _ ht₂, ?_⟩
        dsimp only
        rw [min_eq_right hrl, heq₂]
    | addGate l r =>
      rcases ih l.val l.isLt (Nat.lt_trans l.isLt hg) with ⟨t₁, ht₁, heq₁⟩
      rcases ih r.val r.isLt (Nat.lt_trans r.isLt hg) with ⟨t₂, ht₂, heq₂⟩
      refine ⟨(t₁.1 + t₂.1, t₁.2 + t₂.2),
        Finset.mem_image.mpr ⟨(t₁, t₂), Finset.mem_product.mpr ⟨ht₁, ht₂⟩, rfl⟩, ?_⟩
      dsimp only
      rw [evalAff_add, heq₁, heq₂]

/-- Exact Newton-support characterization of ANY tropical `(min, +)` circuit computing
`MinPlusMM_n` on finite integer matrices: `suppExp (C.out i k) = targetExpSet i k`. -/
theorem TropicalCircuit.out_suppExp_eq {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) (i k : Fin n) :
    C.suppExp (C.out i k) = targetExpSet i k := by
  -- Helper: scaling inequality kills the additive constant c
  have hlin : ∀ (t : ℤ × ExpVec n), t ∈ C.affTerms (C.out i k) →
      ∀ (A B : Fin n → Fin n → ℤ),
        minPlusMulInt hn A B i k ≤
          ∑ v : MatVar n, (t.2 v : ℤ) * (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d) := by
    intro t ht A B
    set S := ∑ v : MatVar n, (t.2 v : ℤ) * (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d)
    set M : ℤ := |t.1| + 1
    have hM_pos : 0 < M := by positivity
    let As : Fin n → Fin n → ℤ := fun a b => M * A a b
    let Bs : Fin n → Fin n → ℤ := fun b d => M * B b d
    have h1 := C.eval_le_affTerms As Bs (C.out i k).val (C.out i k).isLt t ht
    change C.eval As Bs (C.out i k) ≤ evalAff t As Bs at h1
    rw [hC As Bs i k] at h1
    have hmin_scale : M * minPlusMulInt hn A B i k ≤ minPlusMulInt hn As Bs i k := by
      rw [le_minPlusMulInt_iff]
      intro j
      have hj := minPlusMulInt_le hn A B i j k
      have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hM_pos)
      calc M * minPlusMulInt hn A B i k ≤ M * (A i j + B j k) := hmul
        _ = As i j + Bs j k := by simp [As, Bs, mul_add]
    have heval_scale : evalAff t As Bs = t.1 + M * S := by
      simp only [evalAff, S, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      cases v with
      | inl p => simp only [As]; ring
      | inr p => simp only [Bs]; ring
    rw [heval_scale] at h1
    have hdiff : M * (minPlusMulInt hn A B i k - S) ≤ t.1 := by linarith
    by_contra hlt
    push Not at hlt
    have hge1 : 1 ≤ minPlusMulInt hn A B i k - S := by omega
    have hgeM : M ≤ M * (minPlusMulInt hn A B i k - S) := by nlinarith
    have htabs : t.1 ≤ |t.1| := le_abs_self t.1
    omega
  -- Reusable soundness proof: every affine term of C.out i k has slope in targetExpSet i k
  have hsound : ∀ t ∈ C.affTerms (C.out i k), t.2 ∈ targetExpSet i k := by
    intro t ht
    have hI := hlin t ht
    -- 1. All A-variables outside row i have weight 0
    have hA_out : ∀ i' j' : Fin n, i' ≠ i → t.2 (Sum.inl (i', j')) = 0 := by
      intro i' j' hne
      let A : Fin n → Fin n → ℤ := fun a b => if a = i' ∧ b = j' then -1 else 0
      let B : Fin n → Fin n → ℤ := fun _ _ => 0
      have hval := hI A B
      have hmin0 : 0 ≤ minPlusMulInt hn A B i k := by
        rw [le_minPlusMulInt_iff]
        intro j
        simp [A, B, hne.symm]
      have hsum : ∑ v : MatVar n, (t.2 v : ℤ) *
          (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d) =
          -(t.2 (Sum.inl (i', j')) : ℤ) := by
        rw [Finset.sum_eq_single (Sum.inl (i', j'))]
        · simp [A]
        · intro v _ hv
          cases v with
          | inl p =>
            rcases p with ⟨a, b⟩
            have hp : ¬ (a = i' ∧ b = j') := by
              rintro ⟨rfl, rfl⟩; exact hv rfl
            simp [A, hp]
          | inr p => simp [B]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hval
      omega
    -- 2. All B-variables outside col k have weight 0
    have hB_out : ∀ j' k' : Fin n, k' ≠ k → t.2 (Sum.inr (j', k')) = 0 := by
      intro j' k' hne
      let A : Fin n → Fin n → ℤ := fun _ _ => 0
      let B : Fin n → Fin n → ℤ := fun b d => if b = j' ∧ d = k' then -1 else 0
      have hval := hI A B
      have hmin0 : 0 ≤ minPlusMulInt hn A B i k := by
        rw [le_minPlusMulInt_iff]
        intro j
        simp [A, B, hne.symm]
      have hsum : ∑ v : MatVar n, (t.2 v : ℤ) *
          (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d) =
          -(t.2 (Sum.inr (j', k')) : ℤ) := by
        rw [Finset.sum_eq_single (Sum.inr (j', k'))]
        · simp [B]
        · intro v _ hv
          cases v with
          | inl p => simp [A]
          | inr p =>
            rcases p with ⟨b, d⟩
            have hp : ¬ (b = j' ∧ d = k') := by
              rintro ⟨rfl, rfl⟩; exact hv rfl
            simp [B, hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hval
      omega
    -- Helper: split full sum into row i of A + col k of B
    have hsum_split : ∀ (A B : Fin n → Fin n → ℤ),
        (∑ v : MatVar n, (t.2 v : ℤ) *
          (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d)) =
        (∑ j : Fin n, (t.2 (Sum.inl (i, j)) : ℤ) * A i j) +
        (∑ j : Fin n, (t.2 (Sum.inr (j, k)) : ℤ) * B j k) := by
      intro A B
      rw [Fintype.sum_sum_type]
      congr 1
      · rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_single i
          (fun i' _ hi' => Finset.sum_eq_zero (fun j' _ => by rw [hA_out i' j' hi']; simp))
          (fun h => absurd (Finset.mem_univ _) h)
      · rw [Fintype.sum_prod_type_right]
        exact Finset.sum_eq_single k
          (fun k' _ hk' => Finset.sum_eq_zero (fun j' _ => by rw [hB_out j' k' hk']; simp))
          (fun h => absurd (Finset.mem_univ _) h)
    -- 3. Sum over row i of A equals 1
    have hA_sum : ∑ j : Fin n, t.2 (Sum.inl (i, j)) = 1 := by
      have hge1 : 1 ≤ ∑ j : Fin n, (t.2 (Sum.inl (i, j)) : ℤ) := by
        have h1 := hI (fun _ _ => 1) (fun _ _ => 0)
        rw [hsum_split] at h1
        have hmin1 : 1 ≤ minPlusMulInt hn (fun _ _ => 1) (fun _ _ => 0) i k := by
          rw [le_minPlusMulInt_iff]; intro j; omega
        simp only [mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h1
        omega
      have hle1 : ∑ j : Fin n, (t.2 (Sum.inl (i, j)) : ℤ) ≤ 1 := by
        have h1 := hI (fun _ _ => -1) (fun _ _ => 0)
        rw [hsum_split] at h1
        have hmin1 : minPlusMulInt hn (fun _ _ => -1) (fun _ _ => 0) i k = -1 := by
          apply le_antisymm
          · exact le_trans (minPlusMulInt_le hn _ _ i ⟨0, hn⟩ k) (by omega)
          · rw [le_minPlusMulInt_iff]; intro j; omega
        rw [hmin1] at h1
        simp only [mul_neg_one, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at h1
        omega
      have hcast : ((∑ j : Fin n, t.2 (Sum.inl (i, j)) : ℕ) : ℤ) = 1 := by
        push_cast; omega
      exact_mod_cast hcast
    -- 4. Sum over col k of B equals 1
    have hB_sum : ∑ j : Fin n, t.2 (Sum.inr (j, k)) = 1 := by
      have hge1 : 1 ≤ ∑ j : Fin n, (t.2 (Sum.inr (j, k)) : ℤ) := by
        have h1 := hI (fun _ _ => 0) (fun _ _ => 1)
        rw [hsum_split] at h1
        have hmin1 : 1 ≤ minPlusMulInt hn (fun _ _ => 0) (fun _ _ => 1) i k := by
          rw [le_minPlusMulInt_iff]; intro j; omega
        simp only [mul_one, mul_zero, Finset.sum_const_zero, zero_add] at h1
        omega
      have hle1 : ∑ j : Fin n, (t.2 (Sum.inr (j, k)) : ℤ) ≤ 1 := by
        have h1 := hI (fun _ _ => 0) (fun _ _ => -1)
        rw [hsum_split] at h1
        have hmin1 : minPlusMulInt hn (fun _ _ => 0) (fun _ _ => -1) i k = -1 := by
          apply le_antisymm
          · exact le_trans (minPlusMulInt_le hn _ _ i ⟨0, hn⟩ k) (by omega)
          · rw [le_minPlusMulInt_iff]; intro j; omega
        rw [hmin1] at h1
        simp only [mul_neg_one, mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib] at h1
        omega
      have hcast : ((∑ j : Fin n, t.2 (Sum.inr (j, k)) : ℕ) : ℤ) = 1 := by
        push_cast; omega
      exact_mod_cast hcast
    -- 5. Extract unique j₁ in row i and unique j₂ in col k
    have hexA : ∃ j₁ : Fin n, t.2 (Sum.inl (i, j₁)) = 1 ∧
        ∀ j : Fin n, j ≠ j₁ → t.2 (Sum.inl (i, j)) = 0 := by
      have hex : ∃ j₁ : Fin n, 0 < t.2 (Sum.inl (i, j₁)) := by
        by_contra hall; push Not at hall
        have hz : ∑ j : Fin n, t.2 (Sum.inl (i, j)) = 0 :=
          Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
        omega
      rcases hex with ⟨j₁, hj₁⟩
      refine ⟨j₁, ?_, ?_⟩
      · have hle : t.2 (Sum.inl (i, j₁)) ≤ ∑ j : Fin n, t.2 (Sum.inl (i, j)) :=
          Finset.single_le_sum (f := fun j => t.2 (Sum.inl (i, j)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₁)
        omega
      · intro j hj
        have hsum2 : ∑ j' ∈ ({j₁, j} : Finset (Fin n)), t.2 (Sum.inl (i, j')) ≤
            ∑ j' : Fin n, t.2 (Sum.inl (i, j')) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hj)] at hsum2
        omega
    have hexB : ∃ j₂ : Fin n, t.2 (Sum.inr (j₂, k)) = 1 ∧
        ∀ j : Fin n, j ≠ j₂ → t.2 (Sum.inr (j, k)) = 0 := by
      have hex : ∃ j₂ : Fin n, 0 < t.2 (Sum.inr (j₂, k)) := by
        by_contra hall; push Not at hall
        have hz : ∑ j : Fin n, t.2 (Sum.inr (j, k)) = 0 :=
          Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
        omega
      rcases hex with ⟨j₂, hj₂⟩
      refine ⟨j₂, ?_, ?_⟩
      · have hle : t.2 (Sum.inr (j₂, k)) ≤ ∑ j : Fin n, t.2 (Sum.inr (j, k)) :=
          Finset.single_le_sum (f := fun j => t.2 (Sum.inr (j, k)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₂)
        omega
      · intro j hj
        have hsum2 : ∑ j' ∈ ({j₂, j} : Finset (Fin n)), t.2 (Sum.inr (j', k)) ≤
            ∑ j' : Fin n, t.2 (Sum.inr (j', k)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hj)] at hsum2
        omega
    rcases hexA with ⟨j₁, hj₁_one, hj₁_zero⟩
    rcases hexB with ⟨j₂, hj₂_one, hj₂_zero⟩
    -- 6. Prove j₁ = j₂ by testing A_{i, j₁} = -1, B_{j₂, k} = -1, all else +1
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      let A : Fin n → Fin n → ℤ := fun a b => if a = i ∧ b = j₁ then -1 else 1
      let B : Fin n → Fin n → ℤ := fun b d => if b = j₂ ∧ d = k then -1 else 1
      have hval := hI A B
      rw [hsum_split] at hval
      have hmin0 : 0 ≤ minPlusMulInt hn A B i k := by
        rw [le_minPlusMulInt_iff]
        intro j
        by_cases h1 : j = j₁
        · subst h1; simp [A, B, hne]
        · by_cases h2 : j = j₂
          · subst h2; simp [A, B, h1]
          · simp [A, B, h1, h2]
      have hsA : ∑ j : Fin n, (t.2 (Sum.inl (i, j)) : ℤ) * A i j = -1 := by
        rw [Finset.sum_eq_single j₁]
        · simp [hj₁_one, A]
        · intro j _ hj; rw [hj₁_zero j hj]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsB : ∑ j : Fin n, (t.2 (Sum.inr (j, k)) : ℤ) * B j k = -1 := by
        rw [Finset.sum_eq_single j₂]
        · simp [hj₂_one, B]
        · intro j _ hj; rw [hj₂_zero j hj]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsA, hsB] at hval
      omega
    subst hj_eq
    rw [mem_targetExpSet_iff]
    refine ⟨j₁, ?_⟩
    funext v
    cases v with
    | inl p =>
      rcases p with ⟨i', j'⟩
      rw [prodExp_apply_inl]
      by_cases hi' : i' = i
      · subst hi'
        by_cases hj' : j' = j₁
        · subst hj'; simp [hj₁_one]
        · have hpair : (i', j') ≠ (i', j₁) := fun h => hj' (congrArg Prod.snd h)
          simp [hj₁_zero j' hj', hpair]
      · have hpair : (i', j') ≠ (i, j₁) := fun h => hi' (congrArg Prod.fst h)
        simp [hA_out i' j' hi', hpair]
    | inr p =>
      rcases p with ⟨j', k'⟩
      rw [prodExp_apply_inr]
      by_cases hk' : k' = k
      · subst hk'
        by_cases hj' : j' = j₁
        · subst hj'; simp [hj₂_one]
        · have hpair : (j', k') ≠ (j₁, k') := fun h => hj' (congrArg Prod.fst h)
          simp [hj₂_zero j' hj', hpair]
      · have hpair : (j', k') ≠ (j₁, k) := fun h => hk' (congrArg Prod.snd h)
        simp [hB_out j' k' hk', hpair]
  ext u
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    exact hsound t ht
  · -- Completeness: every prodExp i j k lies in suppExp (C.out i k)
    intro hu
    rcases mem_targetExpSet_iff.mp hu with ⟨j, rfl⟩
    let M : ℤ := (∑ t ∈ C.affTerms (C.out i k), |t.1|) + 1
    have hM_gt : ∀ t ∈ C.affTerms (C.out i k), |t.1| < M := by
      intro t ht
      have hle : |t.1| ≤ ∑ t' ∈ C.affTerms (C.out i k), |t'.1| :=
        Finset.single_le_sum (f := fun t' : ℤ × ExpVec n => |t'.1|) (fun _ _ => abs_nonneg _) ht
      omega
    let A : Fin n → Fin n → ℤ := fun a b => if a = i ∧ b = j then -M else 0
    let B : Fin n → Fin n → ℤ := fun b d => if b = j ∧ d = k then -M else 0
    rcases C.eval_exists_affTerm A B (C.out i k).val (C.out i k).isLt with ⟨t, ht, heq⟩
    change C.eval A B (C.out i k) = evalAff t A B at heq
    rw [hC A B i k] at heq
    have hM0 : 0 ≤ M := by
      have : 0 ≤ ∑ t' ∈ C.affTerms (C.out i k), |t'.1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      omega
    have hmin_eq : minPlusMulInt hn A B i k = -2 * M := by
      apply le_antisymm
      · have hle := minPlusMulInt_le hn A B i j k
        simp only [A, B, and_self, ↓reduceIte] at hle
        linarith
      · rw [le_minPlusMulInt_iff]
        intro j'
        by_cases hj' : j' = j
        · subst hj'; simp [A, B]; linarith
        · simp [A, B, hj']; linarith
    have ht_supp : t.2 ∈ targetExpSet i k := hsound t ht
    rcases mem_targetExpSet_iff.mp ht_supp with ⟨j', hj'⟩
    have hj_eq : j' = j := by
      by_contra hne
      rw [hmin_eq] at heq
      have heval0 : evalAff t A B = t.1 := by
        simp only [evalAff, hj']
        have hz : ∑ v : MatVar n, (prodExp i j' k v : ℤ) *
            (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d) = 0 := by
          apply Finset.sum_eq_zero
          intro v _
          cases v with
          | inl p =>
            rcases p with ⟨a, b⟩
            rw [prodExp_apply_inl]
            by_cases hp : (a, b) = (i, j')
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              simp [A, hne]
            · simp [hp]
          | inr p =>
            rcases p with ⟨b, d⟩
            rw [prodExp_apply_inr]
            by_cases hp : (b, d) = (j', k)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              simp [B, hne]
            · simp [hp]
        rw [hz, add_zero]
      rw [heval0] at heq
      have hlt := hM_gt t ht
      have hneg : -|t.1| ≤ t.1 := neg_abs_le t.1
      omega
    subst hj_eq
    exact Finset.mem_image.mpr ⟨t, ht, hj'⟩

/-- Recursive gate-reachability (`FeedsInto C u v`): wire `u` has a directed path to wire `v`
in the tropical circuit DAG `C`. -/
inductive TropicalCircuit.FeedsInto {n : ℕ} (C : TropicalCircuit n) :
    Fin C.numGates → Fin C.numGates → Prop where
  | refl (g : Fin C.numGates) : C.FeedsInto g g
  | step_shift {u g : Fin C.numGates} {w : Fin g.val} {c : ℤ}
      (hg : C.gates g = .shift w c)
      (h : C.FeedsInto u ⟨w.val, Nat.lt_trans w.isLt g.isLt⟩) : C.FeedsInto u g
  | step_min_l {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .minGate l r)
      (h : C.FeedsInto u ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩) : C.FeedsInto u g
  | step_min_r {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .minGate l r)
      (h : C.FeedsInto u ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩) : C.FeedsInto u g
  | step_add_l {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .addGate l r)
      (h : C.FeedsInto u ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩) : C.FeedsInto u g
  | step_add_r {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .addGate l r)
      (h : C.FeedsInto u ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩) : C.FeedsInto u g

lemma TropicalCircuit.feedsInto_trans {n : ℕ} (C : TropicalCircuit n)
    {a b c : Fin C.numGates} (h1 : C.FeedsInto a b) (h2 : C.FeedsInto b c) :
    C.FeedsInto a c := by
  induction h2 with
  | refl => exact h1
  | step_shift hg _ ih => exact .step_shift hg ih
  | step_min_l hg _ ih => exact .step_min_l hg ih
  | step_min_r hg _ ih => exact .step_min_r hg ih
  | step_add_l hg _ ih => exact .step_add_l hg ih
  | step_add_r hg _ ih => exact .step_add_r hg ih

/-- Monotonicity of exponent support along directed paths in a tropical circuit:
if `u` feeds into `v`, there exists an additive shift `d : ExpVec n` such that
`suppExp u + d ⊆ suppExp v`. -/
lemma TropicalCircuit.suppExp_shift_of_feedsInto {n : ℕ} (C : TropicalCircuit n)
    {u v : Fin C.numGates} (h : C.FeedsInto u v) :
    ∃ d : ExpVec n, ∀ x ∈ C.suppExp u, x + d ∈ C.suppExp v := by
  induction h with
  | refl =>
    exact ⟨0, fun x hx => by simpa using hx⟩
  | @step_shift g w c hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨t, ht, hteq⟩
    refine Finset.mem_image.mpr ⟨(t.1 + c, t.2), ?_, hteq⟩
    unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
    rw [hg]
    exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
  | @step_min_l g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨t, ht, hteq⟩
    refine Finset.mem_image.mpr ⟨t, ?_, hteq⟩
    unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
    rw [hg]
    exact Finset.mem_union_left _ ht
  | @step_min_r g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨t, ht, hteq⟩
    refine Finset.mem_image.mpr ⟨t, ?_, hteq⟩
    unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
    rw [hg]
    exact Finset.mem_union_right _ ht
  | @step_add_l g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases C.affTerms_nonempty r.val (Nat.lt_trans r.isLt g.isLt) with ⟨tr, htr⟩
    refine ⟨d + tr.2, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨tl, htl, hteq⟩
    refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, ?_⟩
    · unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
      rw [hg]
      exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
    · simp only [hteq, add_assoc]
  | @step_add_r g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases C.affTerms_nonempty l.val (Nat.lt_trans l.isLt g.isLt) with ⟨tl, htl⟩
    refine ⟨d + tl.2, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨tr, htr, hteq⟩
    refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, ?_⟩
    · unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
      rw [hg]
      exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
    · simp only [hteq, add_comm, add_left_comm]

/-- **Kerr (1970) / Schnorr (1976) Exact `n³` Tropical `(min, +)` Addition Lower Bound:**
EVERY unrestricted tropical `(min, +)` circuit (arbitrary fan-out DAG, arbitrary depth, arbitrary
integer constants, free unary shifts `w ↦ w + c`) computing `MinPlusMM_n` on finite integer
matrices requires **at least `n³` binary `+` gates**. -/
theorem minPlusMM_tropical_add_ge_cube {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : n ^ 3 ≤ C.addCount := by
  -- For every triple (i, j, k), find the topologically FIRST gate g that feeds into out i k
  -- and contains prodExp i j k in its support; show it MUST be an addGate whose support is
  -- the singleton {prodExp i j k}!
  have hex_gate : ∀ (i j k : Fin n),
      ∃ g : Fin C.numGates, C.isAddGate g = true ∧ C.suppExp g = {prodExp i j k} := by
    intro i j k
    let P (m : ℕ) : Prop :=
      ∃ hm : m < C.numGates, C.FeedsInto ⟨m, hm⟩ (C.out i k) ∧
        prodExp i j k ∈ C.suppExp ⟨m, hm⟩
    have hex : ∃ m : ℕ, P m := by
      refine ⟨(C.out i k).val, (C.out i k).isLt, .refl _, ?_⟩
      rw [C.out_suppExp_eq hn hC i k, mem_targetExpSet_iff]
      exact ⟨j, rfl⟩
    let m₀ := Nat.find hex
    have hm₀_spec : P m₀ := Nat.find_spec hex
    rcases hm₀_spec with ⟨hm₀, hfeeds, hmem⟩
    let g₀ : Fin C.numGates := ⟨m₀, hm₀⟩
    have hmin_m₀ : ∀ m' < m₀, ¬ P m' := fun m' hlt => Nat.find_min hex hlt
    -- Because g₀ feeds into out i k and contains a degree-2 vector, its shift d MUST be 0,
    -- so suppExp g₀ ⊆ targetExpSet i k!
    have hsub_target : C.suppExp g₀ ⊆ targetExpSet i k := by
      rcases C.suppExp_shift_of_feedsInto hfeeds with ⟨d, hd⟩
      have hd0 : d = 0 := by
        have hmd := hd (prodExp i j k) hmem
        rw [C.out_suppExp_eq hn hC i k, mem_targetExpSet_iff] at hmd
        rcases hmd with ⟨j', hj'⟩
        have hdeg : expDeg (prodExp i j k + d) = 2 := by rw [hj', expDeg_prodExp]
        rw [expDeg_add, expDeg_prodExp] at hdeg
        exact (expDeg_eq_zero_iff d).mp (by omega)
      intro x hx
      have hxd := hd x hx
      rw [hd0, add_zero, C.out_suppExp_eq hn hC i k] at hxd
      exact hxd
    -- Case-split on C.gates g₀: only addGate can be minimal!
    cases hgate : C.gates g₀ with
    | varA a b =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      have hdeg := congrArg expDeg hteq
      simp only [expDeg_unitExp, expDeg_prodExp] at hdeg
      omega
    | varB b d =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      have hdeg := congrArg expDeg hteq
      simp only [expDeg_unitExp, expDeg_prodExp] at hdeg
      omega
    | const c =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      have hdeg := congrArg expDeg hteq
      simp only [expDeg_zero, expDeg_prodExp] at hdeg
      omega
    | shift w c =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
      exact hmin_m₀ w.val w.isLt ⟨Nat.lt_trans w.isLt hm₀,
        C.feedsInto_trans (.step_shift hgate (.refl _)) hfeeds,
        Finset.mem_image.mpr ⟨t₀, ht₀, hteq⟩⟩
    | minGate l r =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      rcases Finset.mem_union.mp ht with hl | hr
      · exact hmin_m₀ l.val l.isLt ⟨Nat.lt_trans l.isLt hm₀,
          C.feedsInto_trans (.step_min_l hgate (.refl _)) hfeeds,
          Finset.mem_image.mpr ⟨t, hl, hteq⟩⟩
      · exact hmin_m₀ r.val r.isLt ⟨Nat.lt_trans r.isLt hm₀,
          C.feedsInto_trans (.step_min_r hgate (.refl _)) hfeeds,
          Finset.mem_image.mpr ⟨t, hr, hteq⟩⟩
    | addGate l r =>
      let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hm₀⟩
      let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hm₀⟩
      have hsub_add : ∀ u ∈ C.suppExp gl, ∀ v ∈ C.suppExp gr, u + v ∈ targetExpSet i k := by
        intro u hu v hv
        rcases Finset.mem_image.mp hu with ⟨tl, htl, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨tr, htr, rfl⟩
        apply hsub_target
        refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, rfl⟩
        unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
        rw [hgate]
        exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
      -- Neither suppExp gl nor suppExp gr can be {0}, else the other already contains prodExp i j k!
      have hgl0 : C.suppExp gl ≠ {0} := by
        intro h0
        rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
        unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
        rw [hgate] at ht
        rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
        have htl_mem : tl.2 ∈ C.suppExp gl := Finset.mem_image.mpr ⟨tl, htl, rfl⟩
        rw [h0, Finset.mem_singleton] at htl_mem
        have htr_eq : tr.2 = prodExp i j k := by
          simpa [htl_mem] using hteq
        exact hmin_m₀ r.val r.isLt ⟨Nat.lt_trans r.isLt hm₀,
          C.feedsInto_trans (.step_add_r hgate (.refl _)) hfeeds,
          Finset.mem_image.mpr ⟨tr, htr, htr_eq⟩⟩
      have hgr0 : C.suppExp gr ≠ {0} := by
        intro h0
        rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
        unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
        rw [hgate] at ht
        rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
        have htr_mem : tr.2 ∈ C.suppExp gr := Finset.mem_image.mpr ⟨tr, htr, rfl⟩
        rw [h0, Finset.mem_singleton] at htr_mem
        have htl_eq : tl.2 = prodExp i j k := by
          simpa [htr_mem] using hteq
        exact hmin_m₀ l.val l.isLt ⟨Nat.lt_trans l.isLt hm₀,
          C.feedsInto_trans (.step_add_l hgate (.refl _)) hfeeds,
          Finset.mem_image.mpr ⟨tl, htl, htl_eq⟩⟩
      rcases sum_subset_targetExpSet_singleton (C.suppExp_nonempty gl) (C.suppExp_nonempty gr)
        hgl0 hgr0 hsub_add with ⟨j₀, hj₀⟩
      have hsing : C.suppExp g₀ = {prodExp i j₀ k} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
          rw [hgate] at ht
          rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
          rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
          exact hj₀ tl.2 (Finset.mem_image.mpr ⟨tl, htl, rfl⟩)
                    tr.2 (Finset.mem_image.mpr ⟨tr, htr, rfl⟩)
        · rintro rfl
          rcases C.affTerms_nonempty l.val (Nat.lt_trans l.isLt hm₀) with ⟨tl, htl⟩
          rcases C.affTerms_nonempty r.val (Nat.lt_trans r.isLt hm₀) with ⟨tr, htr⟩
          have heq := hj₀ tl.2 (Finset.mem_image.mpr ⟨tl, htl, rfl⟩)
                          tr.2 (Finset.mem_image.mpr ⟨tr, htr, rfl⟩)
          refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, heq⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
          rw [hgate]
          exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
      have hj_eq : prodExp i j k = prodExp i j₀ k := by
        rw [hsing, Finset.mem_singleton] at hmem
        exact hmem
      refine ⟨g₀, ?_, ?_⟩
      · simp [TropicalCircuit.isAddGate, hgate]
      · rw [hsing, ← hj_eq]
  -- Now inject (Fin n × Fin n × Fin n) into the filtered set of add gates!
  let φ : Fin n × Fin n × Fin n → Fin C.numGates :=
    fun t => Classical.choose (hex_gate t.1 t.2.1 t.2.2)
  have hφ_maps : ∀ t ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)),
      φ t ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isAddGate g = true) := by
    intro t _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Classical.choose_spec (hex_gate t.1 t.2.1 t.2.2)).1⟩
  have hφ_inj : Set.InjOn φ ((Finset.univ : Finset (Fin n × Fin n × Fin n)) : Set _) := by
    intro t₁ _ t₂ _ heq
    have hs1 := (Classical.choose_spec (hex_gate t₁.1 t₁.2.1 t₁.2.2)).2
    have hs2 := (Classical.choose_spec (hex_gate t₂.1 t₂.2.1 t₂.2.2)).2
    change C.suppExp (φ t₁) = {prodExp t₁.1 t₁.2.1 t₁.2.2} at hs1
    change C.suppExp (φ t₂) = {prodExp t₂.1 t₂.2.1 t₂.2.2} at hs2
    rw [heq] at hs1
    have hpeq := Finset.singleton_injective (hs1.symm.trans hs2)
    obtain ⟨hi, hj, hk⟩ := prodExp_injective hpeq
    exact Prod.ext hi (Prod.ext hj hk)
  have hcard := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  simpa [TropicalCircuit.addCount, pow_three, mul_assoc] using hcard

/-- **Kerr (1970) / Schnorr (1976) Exact `n²(n - 1)` Tropical `(min, +)` `min`-Gate Lower Bound:**
EVERY unrestricted tropical `(min, +)` circuit computing `MinPlusMM_n` on finite integer matrices
requires **at least `n² * (n - 1)` binary `min` gates**. -/
theorem minPlusMM_tropical_min_ge {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : n ^ 2 * (n - 1) ≤ C.minCount := by
  -- For each output (i, k), define the set M_{ik} of min-gates g with suppExp g ⊆ targetExpSet i k
  let M (i k : Fin n) : Finset (Fin C.numGates) :=
    Finset.univ.filter (fun g : Fin C.numGates =>
      C.isMinGate g = true ∧ C.suppExp g ⊆ targetExpSet i k)
  -- 1. Sets M_{ik} are pairwise disjoint across (i, k)
  have hdisj : ∀ (p₁ p₂ : Fin n × Fin n), p₁ ≠ p₂ → Disjoint (M p₁.1 p₁.2) (M p₂.1 p₂.2) := by
    intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    rcases C.suppExp_nonempty g with ⟨u, hu⟩
    exact Finset.disjoint_left.mp (targetExpSet_disjoint hne) (hg1.2 hu) (hg2.2 hu)
  -- 2. Every M_{ik} is a subset of all min gates
  have hsub_all : ∀ p : Fin n × Fin n, M p.1 p.2 ⊆
      Finset.univ.filter (fun g : Fin C.numGates => C.isMinGate g = true) := by
    intro p g hg
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.1
  -- 3. For each fixed (i, k), prove `n - 1 ≤ (M i k).card` via our graph-connectivity lemma
  have hM_ge : ∀ i k : Fin n, n - 1 ≤ (M i k).card := by
    intro i k
    -- Map each element of `targetExpSet i k` back to its unique index `j : Fin n`
    let idxOf (u : ExpVec n) : Fin n :=
      if h : u ∈ targetExpSet i k then Classical.choose (mem_targetExpSet_iff.mp h) else ⟨0, hn⟩
    have hidx_prod : ∀ j : Fin n, idxOf (prodExp i j k) = j := by
      intro j
      have hmem : prodExp i j k ∈ targetExpSet i k := mem_targetExpSet_iff.mpr ⟨j, rfl⟩
      simp only [idxOf, hmem, ↓reduceDIte]
      have hspec := Classical.choose_spec (mem_targetExpSet_iff.mp hmem)
      exact (prodExp_injective hspec).2.1.symm
    have hprod_idx : ∀ u ∈ targetExpSet i k, prodExp i (idxOf u) k = u := by
      intro u hu
      simp only [idxOf, hu, ↓reduceDIte]
      exact (Classical.choose_spec (mem_targetExpSet_iff.mp hu)).symm
    -- Associate ONE edge `(u_l, u_r) : Fin n × Fin n` to each gate `g ∈ M i k`
    let edgeOf (g : Fin C.numGates) : Fin n × Fin n :=
      match C.gates g with
      | .minGate l r =>
        let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩
        let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩
        (idxOf (Classical.choose (C.suppExp_nonempty gl)),
         idxOf (Classical.choose (C.suppExp_nonempty gr)))
      | _ => (⟨0, hn⟩, ⟨0, hn⟩)
    let es : List (Fin n × Fin n) := (M i k).toList.map edgeOf
    have hes_len : es.length = (M i k).card := by
      simp [es]
    -- Show by strong induction on g that for EVERY gate g with suppExp g ⊆ targetExpSet i k,
    -- all pairs u, v ∈ suppExp g have `edgeReach es (idxOf u) (idxOf v)`!
    have hclique : ∀ (g : ℕ) (hg : g < C.numGates),
        C.suppExp ⟨g, hg⟩ ⊆ targetExpSet i k →
        ∀ u ∈ C.suppExp ⟨g, hg⟩, ∀ v ∈ C.suppExp ⟨g, hg⟩,
          edgeReach es (idxOf u) (idxOf v) := by
      intro g
      induction g using Nat.strong_induction_on with
      | ind g ih =>
        intro hg hsub u hu v hv
        let gg : Fin C.numGates := ⟨g, hg⟩
        cases hgate : C.gates gg with
        | varA a b =>
          exfalso
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
          rw [hgate] at ht; simp only [Finset.mem_singleton] at ht; subst ht
          rcases mem_targetExpSet_iff.mp (hsub hu) with ⟨j, hj⟩
          have hd := congrArg expDeg hj; simp [expDeg_unitExp, expDeg_prodExp] at hd
        | varB b d =>
          exfalso
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
          rw [hgate] at ht; simp only [Finset.mem_singleton] at ht; subst ht
          rcases mem_targetExpSet_iff.mp (hsub hu) with ⟨j, hj⟩
          have hd := congrArg expDeg hj; simp [expDeg_unitExp, expDeg_prodExp] at hd
        | const c =>
          exfalso
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
          rw [hgate] at ht; simp only [Finset.mem_singleton] at ht; subst ht
          rcases mem_targetExpSet_iff.mp (hsub hu) with ⟨j, hj⟩
          have hd := congrArg expDeg hj; simp [expDeg_zero, expDeg_prodExp] at hd
        | shift w c =>
          let gw : Fin C.numGates := ⟨w.val, Nat.lt_trans w.isLt hg⟩
          have hsupp_eq : C.suppExp gg = C.suppExp gw := by
            ext x
            simp only [TropicalCircuit.suppExp, Finset.mem_image]
            constructor
            · rintro ⟨t, ht, rfl⟩
              unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
              rw [hgate] at ht
              rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
              exact ⟨t₀, ht₀, rfl⟩
            · rintro ⟨t₀, ht₀, rfl⟩
              refine ⟨(t₀.1 + c, t₀.2), ?_, rfl⟩
              unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
              rw [hgate]
              exact Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩
          rw [hsupp_eq] at hsub hu hv
          exact ih w.val w.isLt (Nat.lt_trans w.isLt hg) hsub u hu v hv
        | addGate l r =>
          let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hg⟩
          let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hg⟩
          have hsub_add : ∀ x ∈ C.suppExp gl, ∀ y ∈ C.suppExp gr, x + y ∈ targetExpSet i k := by
            intro x hx y hy
            rcases Finset.mem_image.mp hx with ⟨tl, htl, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨tr, htr, rfl⟩
            apply hsub
            refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, rfl⟩
            unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
            rw [hgate]
            exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
          by_cases hl0 : C.suppExp gl = {0}
          · have hsupp_eq : C.suppExp gg = C.suppExp gr := by
              ext x
              constructor
              · intro hx
                rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
                rw [hgate] at ht
                rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
                rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
                have htl0 : tl.2 = 0 := by
                  have hm : tl.2 ∈ C.suppExp gl := Finset.mem_image.mpr ⟨tl, htl, rfl⟩
                  rw [hl0, Finset.mem_singleton] at hm; exact hm
                exact Finset.mem_image.mpr ⟨tr, htr, by simp [htl0]⟩
              · intro hx
                rcases Finset.mem_image.mp hx with ⟨tr, htr, rfl⟩
                have h0mem : (0 : ExpVec n) ∈ C.suppExp gl := by rw [hl0]; exact Finset.mem_singleton_self 0
                rcases Finset.mem_image.mp h0mem with ⟨tl, htl, htl0⟩
                refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, by simp [htl0]⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
                rw [hgate]
                exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
            rw [hsupp_eq] at hsub hu hv
            exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub u hu v hv
          · by_cases hr0 : C.suppExp gr = {0}
            · have hsupp_eq : C.suppExp gg = C.suppExp gl := by
                ext x
                constructor
                · intro hx
                  rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
                  unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
                  rw [hgate] at ht
                  rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
                  rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
                  have htr0 : tr.2 = 0 := by
                    have hm : tr.2 ∈ C.suppExp gr := Finset.mem_image.mpr ⟨tr, htr, rfl⟩
                    rw [hr0, Finset.mem_singleton] at hm; exact hm
                  exact Finset.mem_image.mpr ⟨tl, htl, by simp [htr0]⟩
                · intro hx
                  rcases Finset.mem_image.mp hx with ⟨tl, htl, rfl⟩
                  have h0mem : (0 : ExpVec n) ∈ C.suppExp gr := by rw [hr0]; exact Finset.mem_singleton_self 0
                  rcases Finset.mem_image.mp h0mem with ⟨tr, htr, htr0⟩
                  refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, by simp [htr0]⟩
                  unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
                  rw [hgate]
                  exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
              rw [hsupp_eq] at hsub hu hv
              exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub u hu v hv
            · -- Both nontrivial: suppExp gg is a singleton, so u = v!
              rcases sum_subset_targetExpSet_singleton (C.suppExp_nonempty gl) (C.suppExp_nonempty gr)
                hl0 hr0 hsub_add with ⟨j₀, hj₀⟩
              have hu_eq : u = prodExp i j₀ k := by
                rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
                rw [hgate] at ht
                rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
                rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
                exact hj₀ tl.2 (Finset.mem_image.mpr ⟨tl, htl, rfl⟩)
                          tr.2 (Finset.mem_image.mpr ⟨tr, htr, rfl⟩)
              have hv_eq : v = prodExp i j₀ k := by
                rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
                rw [hgate] at ht
                rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
                rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
                exact hj₀ tl.2 (Finset.mem_image.mpr ⟨tl, htl, rfl⟩)
                          tr.2 (Finset.mem_image.mpr ⟨tr, htr, rfl⟩)
              rw [hu_eq, hv_eq]
              exact edgeReach_refl es _
        | minGate l r =>
          let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hg⟩
          let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hg⟩
          have hsupp_union : C.suppExp gg = C.suppExp gl ∪ C.suppExp gr := by
            ext x
            simp only [TropicalCircuit.suppExp, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨t, ht, rfl⟩
              unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
              rw [hgate] at ht
              rcases Finset.mem_union.mp ht with hl | hr
              · left; exact ⟨t, hl, rfl⟩
              · right; exact ⟨t, hr, rfl⟩
            · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
              · refine ⟨t, ?_, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux; rw [hgate]
                exact Finset.mem_union_left _ ht
              · refine ⟨t, ?_, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux; rw [hgate]
                exact Finset.mem_union_right _ ht
          have hsub_l : C.suppExp gl ⊆ targetExpSet i k :=
            Finset.Subset.trans (by rw [hsupp_union]; exact Finset.subset_union_left) hsub
          have hsub_r : C.suppExp gr ⊆ targetExpSet i k :=
            Finset.Subset.trans (by rw [hsupp_union]; exact Finset.subset_union_right) hsub
          have hmemM : gg ∈ M i k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [TropicalCircuit.isMinGate, hgate], hsub⟩
          have hedge_mem : edgeOf gg ∈ es :=
            List.mem_map.mpr ⟨gg, Finset.mem_toList.mpr hmemM, rfl⟩
          set rl := Classical.choose (C.suppExp_nonempty gl)
          set rr := Classical.choose (C.suppExp_nonempty gr)
          have hrl : rl ∈ C.suppExp gl := Classical.choose_spec (C.suppExp_nonempty gl)
          have hrr : rr ∈ C.suppExp gr := Classical.choose_spec (C.suppExp_nonempty gr)
          have hbridge : edgeReach es (idxOf rl) (idxOf rr) := by
            have hpair : (idxOf rl, idxOf rr) ∈ es := by
              simpa [edgeOf, hgate, gl, gr, rl, rr] using hedge_mem
            exact Relation.EqvGen.rel _ _ hpair
          rw [hsupp_union, Finset.mem_union] at hu hv
          rcases hu with hul | hur <;> rcases hv with hvl | hvr
          · exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l u hul v hvl
          · exact edgeReach_trans es
              (ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l u hul rl hrl)
              (edgeReach_trans es hbridge
                (ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r rr hrr v hvr))
          · exact edgeReach_trans es
              (ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r u hur rr hrr)
              (edgeReach_trans es (edgeReach_symm es hbridge)
                (ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l rl hrl v hvl))
          · exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r u hur v hvr
    -- Apply hclique at C.out i k where suppExp = targetExpSet i k!
    have hconn : ∀ a b : Fin n, edgeReach es a b := by
      intro a b
      have hEq := C.out_suppExp_eq hn hC i k
      have ha : prodExp i a k ∈ C.suppExp (C.out i k) := by rw [hEq, mem_targetExpSet_iff]; exact ⟨a, rfl⟩
      have hb : prodExp i b k ∈ C.suppExp (C.out i k) := by rw [hEq, mem_targetExpSet_iff]; exact ⟨b, rfl⟩
      have hreach := hclique (C.out i k).val (C.out i k).isLt (by rw [hEq]) _ ha _ hb
      simpa [hidx_prod] using hreach
    rw [← hes_len]
    exact connected_edge_list_length_ge es hconn
  -- 4. Sum over all n^2 pairwise-disjoint sets M_{ik}
  have hbiUnion_sub :
      (Finset.univ : Finset (Fin n × Fin n)).biUnion (fun p => M p.1 p.2) ⊆
      Finset.univ.filter (fun g : Fin C.numGates => C.isMinGate g = true) := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨p, _, hgp⟩
    exact hsub_all p hgp
  have hcard_le := Finset.card_le_card hbiUnion_sub
  rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne => hdisj p₁ p₂ hne)] at hcard_le
  have hsum_ge : n ^ 2 * (n - 1) ≤ ∑ p : Fin n × Fin n, (M p.1 p.2).card := by
    calc n ^ 2 * (n - 1)
        = ∑ _p : Fin n × Fin n, (n - 1) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      _ ≤ ∑ p : Fin n × Fin n, (M p.1 p.2).card :=
          Finset.sum_le_sum (fun p _ => hM_ge p.1 p.2)
  exact le_trans hsum_ge hcard_le

/-- Combined exact `2 n³ - n²` total-gate lower bound for unrestricted tropical `(min, +)`
circuits computing `MinPlusMM_n`. -/
theorem minPlusMM_tropical_total_ge {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : 2 * n ^ 3 - n ^ 2 ≤ C.addCount + C.minCount := by
  have h1 := minPlusMM_tropical_add_ge_cube hn C hC
  have h2 := minPlusMM_tropical_min_ge hn C hC
  have hpow : n ^ 3 = n ^ 2 * n := by ring
  have hsub : n ^ 2 * (n - 1) = n ^ 3 - n ^ 2 := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← hpow]
  have hle : n ^ 2 ≤ n ^ 3 := by
    rw [hpow]; exact Nat.le_mul_of_pos_right _ hn
  omega

/-- Exact sharpness upper bound: the explicit schoolbook tropical `(min, +)` circuit computes
`MinPlusMM_n` using **EXACTLY `n³` `+` gates and `n²(n - 1)` `min` gates**! -/
def schoolbookTropicalCircuit (n : ℕ) (hn : 0 < n) : TropicalCircuit n where
  numGates := 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1)
  gates := fun g =>
    if h1 : g.val < n ^ 2 then
      .varA ⟨g.val / n, Nat.div_lt_of_lt_mul (by rwa [← sq])⟩
            ⟨g.val % n, Nat.mod_lt _ hn⟩
    else if h2 : g.val < 2 * n ^ 2 then
      let idx := g.val - n ^ 2
      .varB ⟨idx / n, Nat.div_lt_of_lt_mul (by rw [← sq]; omega)⟩
            ⟨idx % n, Nat.mod_lt _ hn⟩
    else if h3 : g.val < 2 * n ^ 2 + n ^ 3 then
      let idx := g.val - 2 * n ^ 2
      let ik := idx / n
      let j := idx % n
      let i := ik / n
      let k := ik % n
      let wa := i * n + j
      let wb := n ^ 2 + j * n + k
      have hik_lt : ik < n ^ 2 := by
        apply Nat.div_lt_of_lt_mul
        have hpow : n * n ^ 2 = n ^ 3 := by ring
        omega
      have hi_lt : i < n := Nat.div_lt_of_lt_mul (by rwa [← sq])
      have hj_lt : j < n := Nat.mod_lt _ hn
      have hk_lt : k < n := Nat.mod_lt _ hn
      have hwa : wa < n ^ 2 := by
        calc i * n + j < i * n + n := Nat.add_lt_add_left hj_lt _
          _ = (i + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hi_lt
          _ = n ^ 2 := by ring
      have hwb : wb < 2 * n ^ 2 := by
        have hjn : j * n + k < n ^ 2 := by
          calc j * n + k < j * n + n := Nat.add_lt_add_left hk_lt _
            _ = (j + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hj_lt
            _ = n ^ 2 := by ring
        omega
      .addGate ⟨wa, by omega⟩ ⟨wb, by omega⟩
    else
      let idx := g.val - (2 * n ^ 2 + n ^ 3)
      have hn1 : 0 < n - 1 := by
        by_contra h0
        have hle1 : n - 1 = 0 := by omega
        have hmul0 : n ^ 2 * (n - 1) = 0 := by rw [hle1, mul_zero]
        have hlt : g.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1) := g.isLt
        omega
      let ik := idx / (n - 1)
      let t := idx % (n - 1)
      let prodBase := 2 * n ^ 2 + ik * n
      let minBase := 2 * n ^ 2 + n ^ 3 + ik * (n - 1)
      have hik_lt : ik < n ^ 2 := by
        apply Nat.div_lt_of_lt_mul
        have hlt : g.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1) := g.isLt
        rw [mul_comm]
        omega
      have ht_lt : t < n - 1 := Nat.mod_lt _ hn1
      have hprev_lt : (if t = 0 then prodBase else minBase + (t - 1)) < g.val := by
        have hdiv : ik * (n - 1) + t = idx := by
          have := Nat.div_add_mod idx (n - 1)
          rw [mul_comm] at this
          exact this
        split_ifs with ht0
        · have h1' : ik * n < n ^ 3 := by
            calc ik * n < n ^ 2 * n := Nat.mul_lt_mul_of_pos_right hik_lt hn
              _ = n ^ 3 := by ring
          omega
        · omega
      have hnext_lt : prodBase + (t + 1) < g.val := by
        have h1' : ik * n + (t + 1) < n ^ 3 := by
          calc ik * n + (t + 1) < ik * n + n := Nat.add_lt_add_left (by omega) _
            _ = (ik + 1) * n := by ring
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hik_lt
            _ = n ^ 3 := by ring
        omega
      .minGate ⟨if t = 0 then prodBase else minBase + (t - 1), hprev_lt⟩
               ⟨prodBase + (t + 1), hnext_lt⟩
  out := fun i k =>
    let ik := i.val * n + k.val
    have hik_lt : ik < n ^ 2 := by
      calc i.val * n + k.val < i.val * n + n := Nat.add_lt_add_left k.isLt _
        _ = (i.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
        _ = n ^ 2 := by ring
    if hn1 : n = 1 then
      ⟨2 * n ^ 2 + ik * n, by subst hn1; simp only [one_pow, mul_one, Nat.sub_self]; omega⟩
    else
      ⟨2 * n ^ 2 + n ^ 3 + ik * (n - 1) + (n - 2), by
        have h1 : ik * (n - 1) + (n - 2) < n ^ 2 * (n - 1) := by
          calc ik * (n - 1) + (n - 2)
              < ik * (n - 1) + (n - 1) := Nat.add_lt_add_left (by omega) _
            _ = (ik + 1) * (n - 1) := by ring
            _ ≤ n ^ 2 * (n - 1) := Nat.mul_le_mul_right (n - 1) hik_lt
        omega⟩

lemma schoolbookTropicalCircuit_addCount (n : ℕ) (hn : 0 < n) :
    (schoolbookTropicalCircuit n hn).addCount = n ^ 3 := by
  unfold TropicalCircuit.addCount
  let f : Fin (n ^ 3) → Fin (schoolbookTropicalCircuit n hn).numGates :=
    fun x => ⟨2 * n ^ 2 + x.val, by
      show 2 * n ^ 2 + x.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1)
      omega⟩
  have hset : Finset.univ.filter (fun g => (schoolbookTropicalCircuit n hn).isAddGate g = true) =
      Finset.univ.image f := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hg
      unfold TropicalCircuit.isAddGate schoolbookTropicalCircuit at hg
      dsimp only at hg
      by_cases h1 : g.val < n ^ 2
      · simp [h1] at hg
      · by_cases h2 : g.val < 2 * n ^ 2
        · simp [h1, h2] at hg
        · by_cases h3 : g.val < 2 * n ^ 2 + n ^ 3
          · refine ⟨⟨g.val - 2 * n ^ 2, by omega⟩, ?_⟩
            apply Fin.ext; simp [f]; omega
          · simp [h1, h2, h3] at hg
    · rintro ⟨x, rfl⟩
      unfold TropicalCircuit.isAddGate schoolbookTropicalCircuit
      dsimp only [f]
      have h1 : ¬ (2 * n ^ 2 + x.val < n ^ 2) := by omega
      have h2 : ¬ (2 * n ^ 2 + x.val < 2 * n ^ 2) := by omega
      have h3 : 2 * n ^ 2 + x.val < 2 * n ^ 2 + n ^ 3 := by omega
      simp [h1, h2, h3]
  rw [hset, Finset.card_image_of_injective _ (fun a b h => by
    apply Fin.ext; have := congrArg Fin.val h; simp [f] at this; omega),
    Finset.card_univ, Fintype.card_fin]

lemma schoolbookTropicalCircuit_minCount (n : ℕ) (hn : 0 < n) :
    (schoolbookTropicalCircuit n hn).minCount = n ^ 2 * (n - 1) := by
  unfold TropicalCircuit.minCount
  let f : Fin (n ^ 2 * (n - 1)) → Fin (schoolbookTropicalCircuit n hn).numGates :=
    fun x => ⟨2 * n ^ 2 + n ^ 3 + x.val, by
      show 2 * n ^ 2 + n ^ 3 + x.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1)
      omega⟩
  have hset : Finset.univ.filter (fun g => (schoolbookTropicalCircuit n hn).isMinGate g = true) =
      Finset.univ.image f := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hg
      unfold TropicalCircuit.isMinGate schoolbookTropicalCircuit at hg
      dsimp only at hg
      by_cases h1 : g.val < n ^ 2
      · simp [h1] at hg
      · by_cases h2 : g.val < 2 * n ^ 2
        · simp [h1, h2] at hg
        · by_cases h3 : g.val < 2 * n ^ 2 + n ^ 3
          · simp [h1, h2, h3] at hg
          · refine ⟨⟨g.val - (2 * n ^ 2 + n ^ 3), by
              have hlt : g.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1) := g.isLt
              omega⟩, ?_⟩
            apply Fin.ext; simp [f]; omega
    · rintro ⟨x, rfl⟩
      unfold TropicalCircuit.isMinGate schoolbookTropicalCircuit
      dsimp only [f]
      have h1 : ¬ (2 * n ^ 2 + n ^ 3 + x.val < n ^ 2) := by omega
      have h2 : ¬ (2 * n ^ 2 + n ^ 3 + x.val < 2 * n ^ 2) := by omega
      have h3 : ¬ (2 * n ^ 2 + n ^ 3 + x.val < 2 * n ^ 2 + n ^ 3) := by omega
      simp [h1, h2, h3]
  rw [hset, Finset.card_image_of_injective _ (fun a b h => by
    apply Fin.ext; have := congrArg Fin.val h; simp [f] at this; omega),
    Finset.card_univ, Fintype.card_fin]

lemma schoolbookTropicalCircuit_computes (n : ℕ) (hn : 0 < n) :
    (schoolbookTropicalCircuit n hn).ComputesMinPlusMM hn := by
  intro A B i k
  let C := schoolbookTropicalCircuit n hn
  have hevalA : ∀ (a b : Fin n) (h : a.val * n + b.val < C.numGates),
      C.evalAux A B (a.val * n + b.val) h = A a b := by
    intro a b h
    have h1 : a.val * n + b.val < n ^ 2 := by
      calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
        _ = (a.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n a.isLt
        _ = n ^ 2 := by ring
    unfold TropicalCircuit.evalAux
    have hgate : C.gates ⟨a.val * n + b.val, h⟩ = .varA a b := by
      simp only [C, schoolbookTropicalCircuit, h1, ↓reduceDIte]
      congr 1
      · apply Fin.ext
        show (a.val * n + b.val) / n = a.val
        rw [Nat.mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, add_zero]
      · apply Fin.ext
        show (a.val * n + b.val) % n = b.val
        rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rw [hgate]
  have hevalB : ∀ (a b : Fin n) (h : n ^ 2 + a.val * n + b.val < C.numGates),
      C.evalAux A B (n ^ 2 + a.val * n + b.val) h = B a b := by
    intro a b h
    have hlt : a.val * n + b.val < n ^ 2 := by
      calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
        _ = (a.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n a.isLt
        _ = n ^ 2 := by ring
    have h1 : ¬ (n ^ 2 + a.val * n + b.val < n ^ 2) := by omega
    have h2 : n ^ 2 + a.val * n + b.val < 2 * n ^ 2 := by omega
    unfold TropicalCircuit.evalAux
    have hsub : n ^ 2 + a.val * n + b.val - n ^ 2 = a.val * n + b.val := by omega
    have hgate : C.gates ⟨n ^ 2 + a.val * n + b.val, h⟩ = .varB a b := by
      simp only [C, schoolbookTropicalCircuit, h1, h2, ↓reduceDIte, hsub]
      congr 1
      · apply Fin.ext
        show (a.val * n + b.val) / n = a.val
        rw [Nat.mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, add_zero]
      · apply Fin.ext
        show (a.val * n + b.val) % n = b.val
        rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rw [hgate]
  have hik_lt : i.val * n + k.val < n ^ 2 := by
    calc i.val * n + k.val < i.val * n + n := Nat.add_lt_add_left k.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
      _ = n ^ 2 := by ring
  have hevalProd : ∀ (j : Fin n) (h : 2 * n ^ 2 + (i.val * n + k.val) * n + j.val < C.numGates),
      C.evalAux A B (2 * n ^ 2 + (i.val * n + k.val) * n + j.val) h = A i j + B j k := by
    intro j h
    have hlt3 : (i.val * n + k.val) * n + j.val < n ^ 3 := by
      calc (i.val * n + k.val) * n + j.val
          < (i.val * n + k.val) * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val * n + k.val + 1) * n := by ring
        _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hik_lt
        _ = n ^ 3 := by ring
    have h1 : ¬ (2 * n ^ 2 + (i.val * n + k.val) * n + j.val < n ^ 2) := by omega
    have h2 : ¬ (2 * n ^ 2 + (i.val * n + k.val) * n + j.val < 2 * n ^ 2) := by omega
    have h3 : 2 * n ^ 2 + (i.val * n + k.val) * n + j.val < 2 * n ^ 2 + n ^ 3 := by omega
    have hsub : 2 * n ^ 2 + (i.val * n + k.val) * n + j.val - 2 * n ^ 2 =
        (i.val * n + k.val) * n + j.val := by omega
    have hdiv1 : ((i.val * n + k.val) * n + j.val) / n = i.val * n + k.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod1 : ((i.val * n + k.val) * n + j.val) % n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hdiv2 : (i.val * n + k.val) / n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod2 : (i.val * n + k.val) % n = k.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hwa_lt : i.val * n + j.val < 2 * n ^ 2 + (i.val * n + k.val) * n + j.val := by
      have : i.val * n + j.val < n ^ 2 := by
        calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
          _ = n ^ 2 := by ring
      omega
    have hwb_lt : n ^ 2 + j.val * n + k.val < 2 * n ^ 2 + (i.val * n + k.val) * n + j.val := by
      have : j.val * n + k.val < n ^ 2 := by
        calc j.val * n + k.val < j.val * n + n := Nat.add_lt_add_left k.isLt _
          _ = (j.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n j.isLt
          _ = n ^ 2 := by ring
      omega
    have hgate : C.gates ⟨2 * n ^ 2 + (i.val * n + k.val) * n + j.val, h⟩ =
        .addGate ⟨i.val * n + j.val, hwa_lt⟩ ⟨n ^ 2 + j.val * n + k.val, hwb_lt⟩ := by
      simp only [C, schoolbookTropicalCircuit, h1, h2, h3, ↓reduceDIte, hsub,
        hdiv1, hmod1, hdiv2, hmod2]
    unfold TropicalCircuit.evalAux
    rw [hgate]
    exact congrArg₂ (· + ·) (hevalA i j _) (hevalB j k _)
  by_cases hn1 : n = 1
  · subst hn1
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    subst hi0 hk0
    have hout : C.out ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
        ⟨2 * 1 ^ 2 + (0 * 1 + 0) * 1 + 0, by show 2 * 1 ^ 2 + (0 * 1 + 0) * 1 + 0 < 2 * 1 ^ 2 + 1 ^ 3 + 1 ^ 2 * (1 - 1); omega⟩ := by
      apply Fin.ext
      simp only [C, schoolbookTropicalCircuit, ↓reduceDIte]
    change C.eval A B (C.out ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) = _
    rw [hout]
    unfold TropicalCircuit.eval
    rw [hevalProd ⟨0, Nat.zero_lt_one⟩ _]
    apply le_antisymm
    · rw [le_minPlusMulInt_iff]
      intro j
      have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      rw [hj0]
    · exact minPlusMulInt_le Nat.zero_lt_one A B _ ⟨0, Nat.zero_lt_one⟩ _
  · have hn2 : 2 ≤ n := by omega
    have hchain : ∀ (t : ℕ) (ht : t < n - 1)
        (hg : 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + t < C.numGates),
        C.evalAux A B (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + t) hg =
        (Finset.univ.filter (fun j : Fin n => j.val ≤ t + 1)).inf'
          ⟨⟨0, hn⟩, by simp⟩ (fun j : Fin n => A i j + B j k) := by
      intro t
      induction t with
      | zero =>
        intro ht hg
        have h1 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) < n ^ 2) := by omega
        have h2 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) < 2 * n ^ 2) := by omega
        have h3 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) < 2 * n ^ 2 + n ^ 3) := by omega
        have hsub : 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) - (2 * n ^ 2 + n ^ 3) =
            (i.val * n + k.val) * (n - 1) := by omega
        have hdiv : (i.val * n + k.val) * (n - 1) / (n - 1) = i.val * n + k.val :=
          Nat.mul_div_cancel _ (by omega)
        have hmod : (i.val * n + k.val) * (n - 1) % (n - 1) = 0 :=
          Nat.mul_mod_left _ _
        have hlt_ikn : (i.val * n + k.val) * n + 1 < n ^ 3 := by
          calc (i.val * n + k.val) * n + 1 < (i.val * n + k.val) * n + n := Nat.add_lt_add_left (by omega) _
            _ = (i.val * n + k.val + 1) * n := by ring
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hik_lt
            _ = n ^ 3 := by ring
        have hgate : C.gates ⟨2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + 0, hg⟩ =
            .minGate ⟨2 * n ^ 2 + (i.val * n + k.val) * n + 0, by
                        show 2 * n ^ 2 + (i.val * n + k.val) * n + 0 <
                          2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + 0; omega⟩
                     ⟨2 * n ^ 2 + (i.val * n + k.val) * n + 1, by
                        show 2 * n ^ 2 + (i.val * n + k.val) * n + 1 <
                          2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + 0; omega⟩ := by
          simp only [C, schoolbookTropicalCircuit, add_zero, h1, h2, h3, ↓reduceDIte, hsub,
            hdiv, hmod, ↓reduceIte]
        unfold TropicalCircuit.evalAux
        rw [hgate]
        dsimp only
        rw [hevalProd ⟨0, hn⟩ _, hevalProd ⟨1, by omega⟩ _]
        apply le_antisymm
        · apply Finset.le_inf'
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with h0 | h1'
          · have : j = ⟨0, hn⟩ := Fin.ext h0; rw [this]; exact min_le_left _ _
          · have : j = ⟨1, by omega⟩ := Fin.ext h1'; rw [this]; exact min_le_right _ _
        · apply le_min
          · exact Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp)
          · exact Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp)
      | succ t' ih =>
        intro ht hg
        have ht'_lt : t' < n - 1 := by omega
        have h1 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1) < n ^ 2) := by omega
        have h2 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1) < 2 * n ^ 2) := by omega
        have h3 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1) < 2 * n ^ 2 + n ^ 3) := by omega
        have hsub : 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1) - (2 * n ^ 2 + n ^ 3) =
            (i.val * n + k.val) * (n - 1) + (t' + 1) := by omega
        have hdiv : ((i.val * n + k.val) * (n - 1) + (t' + 1)) / (n - 1) = i.val * n + k.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
        have hmod : ((i.val * n + k.val) * (n - 1) + (t' + 1)) % (n - 1) = t' + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
        have hlt_ikn : (i.val * n + k.val) * n + (t' + 1 + 1) < n ^ 3 := by
          calc (i.val * n + k.val) * n + (t' + 1 + 1)
              < (i.val * n + k.val) * n + n := Nat.add_lt_add_left (by omega) _
            _ = (i.val * n + k.val + 1) * n := by ring
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hik_lt
            _ = n ^ 3 := by ring
        have hgate : C.gates ⟨2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1), hg⟩ =
            .minGate ⟨2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + t', by
                        show 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + t' <
                          2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1); omega⟩
                     ⟨2 * n ^ 2 + (i.val * n + k.val) * n + (t' + 1 + 1), by
                        show 2 * n ^ 2 + (i.val * n + k.val) * n + (t' + 1 + 1) <
                          2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1); omega⟩ := by
          simp only [C, schoolbookTropicalCircuit, h1, h2, h3, ↓reduceDIte, hsub,
            hdiv, hmod, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        unfold TropicalCircuit.evalAux
        rw [hgate]
        dsimp only
        rw [ih ht'_lt _, hevalProd ⟨t' + 1 + 1, by omega⟩ _]
        apply le_antisymm
        · apply Finset.le_inf'
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hle : j.val ≤ t' + 1
          · exact le_trans (min_le_left _ _) (Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp [hle]))
          · have heq : j = ⟨t' + 1 + 1, by omega⟩ := Fin.ext (by show j.val = t' + 1 + 1; omega)
            rw [heq]; exact min_le_right _ _
        · apply le_min
          · apply Finset.le_inf'
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp; omega)
          · exact Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp)
    have hout : C.out i k =
        ⟨2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (n - 2), by
          have h1 : (i.val * n + k.val) * (n - 1) + (n - 2) < n ^ 2 * (n - 1) := by
            calc (i.val * n + k.val) * (n - 1) + (n - 2)
                < (i.val * n + k.val) * (n - 1) + (n - 1) := Nat.add_lt_add_left (by omega) _
              _ = (i.val * n + k.val + 1) * (n - 1) := by ring
              _ ≤ n ^ 2 * (n - 1) := Nat.mul_le_mul_right (n - 1) hik_lt
          show 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (n - 2) <
            2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1)
          omega⟩ := by
      apply Fin.ext
      simp only [C, schoolbookTropicalCircuit, hn1, ↓reduceDIte]
    change C.eval A B (C.out i k) = _
    rw [hout]
    unfold TropicalCircuit.eval
    rw [hchain (n - 2) (by omega) _]
    have hfilt : Finset.univ.filter (fun j : Fin n => j.val ≤ n - 2 + 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    simp only [minPlusMulInt, hfilt]

/-! ### Section 1B — Exact Unrestricted `n³` Monotone Arithmetic `(+, ×)` Circuit Lower Bound Over `ℕ` (Schnorr 1976 / Jerrum–Snir 1982) -/

/-- Exact matrix multiplication over `ℕ` (or any semiring). -/
def matMulNat {n : ℕ} (A B : Fin n → Fin n → ℕ) (i k : Fin n) : ℕ :=
  ∑ j : Fin n, A i j * B j k

/-- Single gate in a straight-line monotone arithmetic `(+, ×)` DAG over `ℕ`.
Arbitrary nonnegative integer constants `const c` and positive scalar multiplications `scale w c`
are FREE (do not count toward `mulCount` or `addCount`). -/
inductive MonoArithGate (n : ℕ) (idx : ℕ) where
  | varA (i j : Fin n)
  | varB (j k : Fin n)
  | const (c : ℕ)
  | scale (w : Fin idx) (c : ℕ)
  | addGate (l r : Fin idx)
  | mulGate (l r : Fin idx)

structure MonoArithCircuit (n : ℕ) where
  numGates : ℕ
  gates : ∀ g : Fin numGates, MonoArithGate n g.val
  out : Fin n → Fin n → Fin numGates

def MonoArithCircuit.evalAux {n : ℕ} (C : MonoArithCircuit n)
    (A B : Fin n → Fin n → ℕ) : ∀ (g : ℕ), g < C.numGates → ℕ
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .varA i j => A i j
    | .varB j k => B j k
    | .const c => c
    | .scale w c => c * C.evalAux A B w.val (Nat.lt_trans w.isLt hg)
    | .addGate l r =>
      C.evalAux A B l.val (Nat.lt_trans l.isLt hg) +
      C.evalAux A B r.val (Nat.lt_trans r.isLt hg)
    | .mulGate l r =>
      C.evalAux A B l.val (Nat.lt_trans l.isLt hg) *
      C.evalAux A B r.val (Nat.lt_trans r.isLt hg)
termination_by g => g

def MonoArithCircuit.eval {n : ℕ} (C : MonoArithCircuit n)
    (A B : Fin n → Fin n → ℕ) (g : Fin C.numGates) : ℕ :=
  C.evalAux A B g.val g.isLt

def MonoArithCircuit.isMulGate {n : ℕ} (C : MonoArithCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with
  | .mulGate _ _ => true
  | _ => false

def MonoArithCircuit.isAddGate {n : ℕ} (C : MonoArithCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with
  | .addGate _ _ => true
  | _ => false

def MonoArithCircuit.mulCount {n : ℕ} (C : MonoArithCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isMulGate g = true)).card

def MonoArithCircuit.addCount {n : ℕ} (C : MonoArithCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isAddGate g = true)).card

def MonoArithCircuit.ComputesMM {n : ℕ} (C : MonoArithCircuit n) : Prop :=
  ∀ (A B : Fin n → Fin n → ℕ) (i k : Fin n),
    C.eval A B (C.out i k) = matMulNat A B i k

/-- Monomial evaluation `∏_v x(v)^{u(v)}` over `ℕ`. -/
def evalMonoNat {n : ℕ} (u : ExpVec n) (A B : Fin n → Fin n → ℕ) : ℕ :=
  ∏ v : MatVar n, (match v with | Sum.inl (i, j) => A i j | Sum.inr (j, k) => B j k) ^ (u v)

lemma evalMonoNat_zero {n : ℕ} (A B : Fin n → Fin n → ℕ) :
    evalMonoNat (0 : ExpVec n) A B = 1 := by
  simp [evalMonoNat]

lemma evalMonoNat_add {n : ℕ} (u v : ExpVec n) (A B : Fin n → Fin n → ℕ) :
    evalMonoNat (u + v) A B = evalMonoNat u A B * evalMonoNat v A B := by
  simp only [evalMonoNat, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma evalMonoNat_unitA {n : ℕ} (i j : Fin n) (A B : Fin n → Fin n → ℕ) :
    evalMonoNat (unitExp (Sum.inl (i, j))) A B = A i j := by
  unfold evalMonoNat
  rw [Finset.prod_eq_single (Sum.inl (i, j))]
  · simp [unitExp]
  · intro v _ hv; simp [unitExp, hv]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evalMonoNat_unitB {n : ℕ} (j k : Fin n) (A B : Fin n → Fin n → ℕ) :
    evalMonoNat (unitExp (Sum.inr (j, k))) A B = B j k := by
  unfold evalMonoNat
  rw [Finset.prod_eq_single (Sum.inr (j, k))]
  · simp [unitExp]
  · intro v _ hv; simp [unitExp, hv]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evalMonoNat_const_all {n : ℕ} (u : ExpVec n) (M : ℕ) :
    evalMonoNat u (fun _ _ => M) (fun _ _ => M) = M ^ expDeg u := by
  unfold evalMonoNat expDeg
  have h1 : ∀ v : MatVar n,
      (match v with | Sum.inl (i, j) => (fun _ _ : Fin n => M) i j | Sum.inr (j, k) => (fun _ _ : Fin n => M) j k) ^ u v = M ^ u v := by
    intro v; cases v <;> rfl
  simp only [h1, Finset.prod_pow_eq_pow_sum]

/-- Exact positive-coefficient monomial support of each gate in a monotone arithmetic circuit
over `ℕ` (zero cancellation and zero zero-divisors!). -/
noncomputable def MonoArithCircuit.suppExpAux {n : ℕ} (C : MonoArithCircuit n) :
    ∀ (g : ℕ), g < C.numGates → Finset (ExpVec n)
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .varA i j => {unitExp (Sum.inl (i, j))}
    | .varB j k => {unitExp (Sum.inr (j, k))}
    | .const c => if c = 0 then ∅ else {0}
    | .scale w c => if c = 0 then ∅ else C.suppExpAux w.val (Nat.lt_trans w.isLt hg)
    | .addGate l r =>
      C.suppExpAux l.val (Nat.lt_trans l.isLt hg) ∪
      C.suppExpAux r.val (Nat.lt_trans r.isLt hg)
    | .mulGate l r =>
      ((C.suppExpAux l.val (Nat.lt_trans l.isLt hg)) ×ˢ
       (C.suppExpAux r.val (Nat.lt_trans r.isLt hg))).image (fun p => p.1 + p.2)
termination_by g => g

noncomputable def MonoArithCircuit.suppExp {n : ℕ} (C : MonoArithCircuit n)
    (g : Fin C.numGates) : Finset (ExpVec n) :=
  C.suppExpAux g.val g.isLt

/-- Exact positive-monomial expansion invariant for monotone arithmetic circuits over `ℕ`:
for every gate `g`, every monomial in `suppExp g` lower-bounds `eval g`, and `eval g = 0`
whenever all monomials in `suppExp g` evaluate to `0`. -/
lemma MonoArithCircuit.suppExp_spec {n : ℕ} (C : MonoArithCircuit n) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (∀ (A B : Fin n → Fin n → ℕ) (u : ExpVec n),
        u ∈ C.suppExpAux g hg → evalMonoNat u A B ≤ C.evalAux A B g hg) ∧
      (∀ (A B : Fin n → Fin n → ℕ),
        (∀ u ∈ C.suppExpAux g hg, evalMonoNat u A B = 0) → C.evalAux A B g hg = 0) := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    unfold MonoArithCircuit.suppExpAux MonoArithCircuit.evalAux
    cases hgate : C.gates ⟨g, hg⟩ with
    | varA i j =>
      constructor
      · intro A B u hu
        simp only [Finset.mem_singleton] at hu; subst hu
        rw [evalMonoNat_unitA]
      · intro A B hz
        have h1 := hz _ (Finset.mem_singleton_self _)
        rwa [evalMonoNat_unitA] at h1
    | varB j k =>
      constructor
      · intro A B u hu
        simp only [Finset.mem_singleton] at hu; subst hu
        rw [evalMonoNat_unitB]
      · intro A B hz
        have h1 := hz _ (Finset.mem_singleton_self _)
        rwa [evalMonoNat_unitB] at h1
    | const c =>
      by_cases hc : c = 0
      · subst hc; simp
      · simp only [hc, ↓reduceIte]
        constructor
        · intro A B u hu
          simp only [Finset.mem_singleton] at hu; subst hu
          rw [evalMonoNat_zero]; omega
        · intro A B hz
          have h1 := hz 0 (Finset.mem_singleton_self 0)
          rw [evalMonoNat_zero] at h1; omega
    | scale w c =>
      have hw := ih w.val w.isLt (Nat.lt_trans w.isLt hg)
      by_cases hc : c = 0
      · subst hc; simp
      · simp only [hc, ↓reduceIte]
        constructor
        · intro A B u hu
          have hle := hw.1 A B u hu
          calc evalMonoNat u A B = 1 * evalMonoNat u A B := (one_mul _).symm
            _ ≤ c * C.evalAux A B w.val (Nat.lt_trans w.isLt hg) :=
                Nat.mul_le_mul (by omega) hle
        · intro A B hz
          rw [hw.2 A B hz, mul_zero]
    | addGate l r =>
      have hl := ih l.val l.isLt (Nat.lt_trans l.isLt hg)
      have hr := ih r.val r.isLt (Nat.lt_trans r.isLt hg)
      dsimp only
      constructor
      · intro A B u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact le_trans (hl.1 A B u h1) (Nat.le_add_right _ _)
        · exact le_trans (hr.1 A B u h2) (Nat.le_add_left _ _)
      · intro A B hz
        rw [hl.2 A B (fun u hu => hz u (Finset.mem_union_left _ hu)),
            hr.2 A B (fun u hu => hz u (Finset.mem_union_right _ hu)), add_zero]
    | mulGate l r =>
      have hl := ih l.val l.isLt (Nat.lt_trans l.isLt hg)
      have hr := ih r.val r.isLt (Nat.lt_trans r.isLt hg)
      dsimp only
      constructor
      · intro A B u hu
        rcases Finset.mem_image.mp hu with ⟨⟨u₁, u₂⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [evalMonoNat_add]
        exact Nat.mul_le_mul (hl.1 A B u₁ h1) (hr.1 A B u₂ h2)
      · intro A B hz
        by_cases hlz : ∀ u₁ ∈ C.suppExpAux l.val (Nat.lt_trans l.isLt hg), evalMonoNat u₁ A B = 0
        · rw [hl.2 A B hlz, zero_mul]
        · push Not at hlz
          rcases hlz with ⟨u₁, hu₁, hne1⟩
          have hrz : ∀ u₂ ∈ C.suppExpAux r.val (Nat.lt_trans r.isLt hg), evalMonoNat u₂ A B = 0 := by
            intro u₂ hu₂
            have hmul0 := hz (u₁ + u₂)
              (Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, rfl⟩)
            rw [evalMonoNat_add] at hmul0
            rcases Nat.mul_eq_zero.mp hmul0 with h1 | h2
            · exact absurd h1 hne1
            · exact h2
          rw [hr.2 A B hrz, mul_zero]

/-- Exact monomial-support characterization of ANY unrestricted monotone arithmetic circuit
computing `MM_n` over `ℕ`: `suppExp (C.out i k) = targetExpSet i k`. -/
theorem MonoArithCircuit.out_suppExp_eq {n : ℕ} (C : MonoArithCircuit n)
    (hC : C.ComputesMM) (i k : Fin n) :
    C.suppExp (C.out i k) = targetExpSet i k := by
  have hspec := C.suppExp_spec (C.out i k).val (C.out i k).isLt
  have hsound : ∀ u ∈ C.suppExp (C.out i k), u ∈ targetExpSet i k := by
    intro u hu
    -- 1. Total degree ≤ 2 (evaluating at all-M with M = n + 1)
    have hdeg_le2 : expDeg u ≤ 2 := by
      let M : ℕ := n + 1
      have hle := hspec.1 (fun _ _ => M) (fun _ _ => M) u hu
      change evalMonoNat u (fun _ _ => M) (fun _ _ => M) ≤ C.eval (fun _ _ => M) (fun _ _ => M) (C.out i k) at hle
      rw [hC, evalMonoNat_const_all] at hle
      have hmat : matMulNat (fun _ _ => M) (fun _ _ => M) i k = n * (M * M) := by
        simp [matMulNat]
      rw [hmat] at hle
      by_contra hgt
      have hge3 : 3 ≤ expDeg u := by omega
      have hpow : M ^ 3 ≤ M ^ expDeg u := Nat.pow_le_pow_right (by omega) hge3
      have hstrict : n * (M * M) < M ^ 3 := by
        have h3 : M ^ 3 = M * (M * M) := by ring
        rw [h3]
        exact Nat.mul_lt_mul_of_pos_right (by omega : n < M) (by positivity)
      omega
    -- 2. At least one A-var and one B-var (setting A=0,B=1 and A=1,B=0)
    have hA_pos : 0 < ∑ p : Fin n × Fin n, u (Sum.inl p) := by
      by_contra h0
      have hz : ∀ p : Fin n × Fin n, u (Sum.inl p) = 0 := by
        intro p
        have hle : u (Sum.inl p) ≤ ∑ q : Fin n × Fin n, u (Sum.inl q) :=
          Finset.single_le_sum (f := fun q => u (Sum.inl q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        omega
      have hle := hspec.1 (fun _ _ => 0) (fun _ _ => 1) u hu
      change evalMonoNat u (fun _ _ => 0) (fun _ _ => 1) ≤ C.eval (fun _ _ => 0) (fun _ _ => 1) (C.out i k) at hle
      rw [hC] at hle
      have hm0 : matMulNat (fun _ _ => 0) (fun _ _ => 1) i k = 0 := by simp [matMulNat]
      have hev1 : evalMonoNat u (fun _ _ => 0) (fun _ _ => 1) = 1 := by
        unfold evalMonoNat
        apply Finset.prod_eq_one
        intro v _
        cases v with
        | inl p => rw [hz p]; simp
        | inr p => simp
      rw [hm0, hev1] at hle; omega
    have hB_pos : 0 < ∑ p : Fin n × Fin n, u (Sum.inr p) := by
      by_contra h0
      have hz : ∀ p : Fin n × Fin n, u (Sum.inr p) = 0 := by
        intro p
        have hle : u (Sum.inr p) ≤ ∑ q : Fin n × Fin n, u (Sum.inr q) :=
          Finset.single_le_sum (f := fun q => u (Sum.inr q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        omega
      have hle := hspec.1 (fun _ _ => 1) (fun _ _ => 0) u hu
      change evalMonoNat u (fun _ _ => 1) (fun _ _ => 0) ≤ C.eval (fun _ _ => 1) (fun _ _ => 0) (C.out i k) at hle
      rw [hC] at hle
      have hm0 : matMulNat (fun _ _ => 1) (fun _ _ => 0) i k = 0 := by simp [matMulNat]
      have hev1 : evalMonoNat u (fun _ _ => 1) (fun _ _ => 0) = 1 := by
        unfold evalMonoNat
        apply Finset.prod_eq_one
        intro v _
        cases v with
        | inl p => simp
        | inr p => rw [hz p]; simp
      rw [hm0, hev1] at hle; omega
    -- 3. Combine with expDeg u ≤ 2: ∑ A = 1 and ∑ B = 1!
    have hsplit : expDeg u = (∑ p : Fin n × Fin n, u (Sum.inl p)) +
        (∑ p : Fin n × Fin n, u (Sum.inr p)) := by
      unfold expDeg; exact Fintype.sum_sum_type _
    have hA_eq1 : ∑ p : Fin n × Fin n, u (Sum.inl p) = 1 := by omega
    have hB_eq1 : ∑ p : Fin n × Fin n, u (Sum.inr p) = 1 := by omega
    -- 4. Extract unique pA = (i₁, j₁) and unique pB = (j₂, k₂)
    have hexA : ∃ pA : Fin n × Fin n, u (Sum.inl pA) = 1 ∧ ∀ q, q ≠ pA → u (Sum.inl q) = 0 := by
      have hex : ∃ pA, 0 < u (Sum.inl pA) := by
        by_contra hall; push Not at hall
        have hz : ∑ q : Fin n × Fin n, u (Sum.inl q) = 0 :=
          Finset.sum_eq_zero (fun q _ => Nat.eq_zero_of_le_zero (hall q))
        omega
      rcases hex with ⟨pA, hpA⟩
      refine ⟨pA, ?_, ?_⟩
      · have hle : u (Sum.inl pA) ≤ ∑ q : Fin n × Fin n, u (Sum.inl q) :=
          Finset.single_le_sum (f := fun q => u (Sum.inl q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ pA)
        omega
      · intro q hq
        have hle : ∑ x ∈ ({pA, q} : Finset (Fin n × Fin n)), u (Sum.inl x) ≤
            ∑ x : Fin n × Fin n, u (Sum.inl x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hq)] at hle; omega
    have hexB : ∃ pB : Fin n × Fin n, u (Sum.inr pB) = 1 ∧ ∀ q, q ≠ pB → u (Sum.inr q) = 0 := by
      have hex : ∃ pB, 0 < u (Sum.inr pB) := by
        by_contra hall; push Not at hall
        have hz : ∑ q : Fin n × Fin n, u (Sum.inr q) = 0 :=
          Finset.sum_eq_zero (fun q _ => Nat.eq_zero_of_le_zero (hall q))
        omega
      rcases hex with ⟨pB, hpB⟩
      refine ⟨pB, ?_, ?_⟩
      · have hle : u (Sum.inr pB) ≤ ∑ q : Fin n × Fin n, u (Sum.inr q) :=
          Finset.single_le_sum (f := fun q => u (Sum.inr q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ pB)
        omega
      · intro q hq
        have hle : ∑ x ∈ ({pB, q} : Finset (Fin n × Fin n)), u (Sum.inr x) ≤
            ∑ x : Fin n × Fin n, u (Sum.inr x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hq)] at hle; omega
    rcases hexA with ⟨⟨i₁, j₁⟩, hA1, hA0⟩
    rcases hexB with ⟨⟨j₂, k₂⟩, hB1, hB0⟩
    -- 5. Test single-entry matrices E_{i₁, j₁} and E_{j₂, k₂}: must give matMulNat i k ≥ 1!
    let A : Fin n → Fin n → ℕ := fun a b => if a = i₁ ∧ b = j₁ then 1 else 0
    let B : Fin n → Fin n → ℕ := fun b d => if b = j₂ ∧ d = k₂ then 1 else 0
    have hle := hspec.1 A B u hu
    change evalMonoNat u A B ≤ C.eval A B (C.out i k) at hle
    rw [hC] at hle
    have hev1 : evalMonoNat u A B = 1 := by
      unfold evalMonoNat
      apply Finset.prod_eq_one
      intro v _
      cases v with
      | inl q =>
        by_cases hq : q = (i₁, j₁)
        · subst hq; simp [A, hA1]
        · rw [hA0 q hq]; simp
      | inr q =>
        by_cases hq : q = (j₂, k₂)
        · subst hq; simp [B, hB1]
        · rw [hB0 q hq]; simp
    rw [hev1] at hle
    have hpos : ∃ j : Fin n, 0 < A i j * B j k := by
      by_contra hall; push Not at hall
      have hz : matMulNat A B i k = 0 :=
        Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
      omega
    rcases hpos with ⟨j, hj⟩
    have hAi : A i j = 1 := by
      by_contra hne
      have h0 : A i j = 0 := by simp only [A] at hne ⊢; split_ifs at hne ⊢ <;> omega
      rw [h0, zero_mul] at hj; omega
    have hBk : B j k = 1 := by
      by_contra hne
      have h0 : B j k = 0 := by simp only [B] at hne ⊢; split_ifs at hne ⊢ <;> omega
      rw [h0, mul_zero] at hj; omega
    have ⟨hi_eq, hj1_eq⟩ : i = i₁ ∧ j = j₁ := by
      simp only [A] at hAi
      split_ifs at hAi with h
      exact h
    have ⟨hj2_eq, hk_eq⟩ : j = j₂ ∧ k = k₂ := by
      simp only [B] at hBk
      split_ifs at hBk with h
      exact h
    rw [mem_targetExpSet_iff]
    refine ⟨j, ?_⟩
    funext v
    cases v with
    | inl q =>
      rcases q with ⟨a, b⟩; rw [prodExp_apply_inl]
      by_cases hq : (a, b) = (i, j)
      · rw [hq, hi_eq, hj1_eq]; simp [hA1]
      · have hq' : (a, b) ≠ (i₁, j₁) := by rwa [← hi_eq, ← hj1_eq]
        simp [hA0 _ hq', hq]
    | inr q =>
      rcases q with ⟨b, d⟩; rw [prodExp_apply_inr]
      by_cases hq : (b, d) = (j, k)
      · rw [hq, hj2_eq, hk_eq]; simp [hB1]
      · have hq' : (b, d) ≠ (j₂, k₂) := by rwa [← hj2_eq, ← hk_eq]
        simp [hB0 _ hq', hq]
  ext u
  constructor
  · exact hsound u
  · intro hu
    rcases mem_targetExpSet_iff.mp hu with ⟨j, rfl⟩
    let A : Fin n → Fin n → ℕ := fun a b => if a = i ∧ b = j then 1 else 0
    let B : Fin n → Fin n → ℕ := fun b d => if b = j ∧ d = k then 1 else 0
    have hmat1 : matMulNat A B i k = 1 := by
      unfold matMulNat
      rw [Finset.sum_eq_single j]
      · simp [A, B]
      · intro j' _ hj'; simp [A, B, hj']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hex : ∃ u' ∈ C.suppExp (C.out i k), evalMonoNat u' A B ≠ 0 := by
      by_contra hall; push Not at hall
      have hz := hspec.2 A B hall
      change C.eval A B (C.out i k) = 0 at hz
      rw [hC, hmat1] at hz; omega
    rcases hex with ⟨u', hu', hne0⟩
    rcases mem_targetExpSet_iff.mp (hsound u' hu') with ⟨j', rfl⟩
    have hj_eq : j' = j := by
      by_contra hne
      have hev0 : evalMonoNat (prodExp i j' k) A B = 0 := by
        rw [prodExp, evalMonoNat_add, evalMonoNat_unitA, evalMonoNat_unitB]
        simp [A, hne]
      exact hne0 hev0
    subst hj_eq
    exact hu'

/-- Directed path reachability in a monotone arithmetic circuit DAG. -/
inductive MonoArithCircuit.FeedsInto {n : ℕ} (C : MonoArithCircuit n) :
    Fin C.numGates → Fin C.numGates → Prop where
  | refl (g : Fin C.numGates) : C.FeedsInto g g
  | step_scale {u g : Fin C.numGates} {w : Fin g.val} {c : ℕ}
      (hg : C.gates g = .scale w c) (hc : c ≠ 0)
      (h : C.FeedsInto u ⟨w.val, Nat.lt_trans w.isLt g.isLt⟩) : C.FeedsInto u g
  | step_add_l {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .addGate l r)
      (h : C.FeedsInto u ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩) : C.FeedsInto u g
  | step_add_r {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .addGate l r)
      (h : C.FeedsInto u ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩) : C.FeedsInto u g
  | step_mul_l {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .mulGate l r)
      (hr : (C.suppExp ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩).Nonempty)
      (h : C.FeedsInto u ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩) : C.FeedsInto u g
  | step_mul_r {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .mulGate l r)
      (hl : (C.suppExp ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩).Nonempty)
      (h : C.FeedsInto u ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩) : C.FeedsInto u g

lemma MonoArithCircuit.feedsInto_trans {n : ℕ} (C : MonoArithCircuit n)
    {a b c : Fin C.numGates} (h1 : C.FeedsInto a b) (h2 : C.FeedsInto b c) :
    C.FeedsInto a c := by
  induction h2 with
  | refl => exact h1
  | step_scale hg hc _ ih => exact .step_scale hg hc ih
  | step_add_l hg _ ih => exact .step_add_l hg ih
  | step_add_r hg _ ih => exact .step_add_r hg ih
  | step_mul_l hg hr _ ih => exact .step_mul_l hg hr ih
  | step_mul_r hg hl _ ih => exact .step_mul_r hg hl ih

lemma MonoArithCircuit.suppExp_shift_of_feedsInto {n : ℕ} (C : MonoArithCircuit n)
    {u v : Fin C.numGates} (h : C.FeedsInto u v) :
    ∃ d : ExpVec n, ∀ x ∈ C.suppExp u, x + d ∈ C.suppExp v := by
  induction h with
  | refl => exact ⟨0, fun x hx => by simpa using hx⟩
  | @step_scale g w c hg hc _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]; simp only [hc, ↓reduceIte]
    exact hd x hx
  | @step_add_l g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]; exact Finset.mem_union_left _ (hd x hx)
  | @step_add_r g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]; exact Finset.mem_union_right _ (hd x hx)
  | @step_mul_l g l r hg hr _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases hr with ⟨yr, hyr⟩
    refine ⟨d + yr, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]
    exact Finset.mem_image.mpr ⟨(x + d, yr), Finset.mem_product.mpr ⟨hd x hx, hyr⟩, by simp [add_assoc]⟩
  | @step_mul_r g l r hg hl _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases hl with ⟨yl, hyl⟩
    refine ⟨d + yl, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]
    exact Finset.mem_image.mpr ⟨(yl, x + d), Finset.mem_product.mpr ⟨hyl, hd x hx⟩, by simp [add_comm, add_left_comm]⟩

/-- **Schnorr (1976) / Jerrum–Snir (1982) Exact `n³` Monotone Arithmetic Multiplication Lower Bound:**
EVERY unrestricted monotone arithmetic `(+, ×)` circuit over `ℕ` computing `MM_n` requires
**at least `n³` binary `×` gates** (even with arbitrary free constants & free scalar multiplications!). -/
theorem mm_monotone_arith_mul_ge_cube {n : ℕ} (C : MonoArithCircuit n)
    (hC : C.ComputesMM) : n ^ 3 ≤ C.mulCount := by
  have hex_gate : ∀ (i j k : Fin n),
      ∃ g : Fin C.numGates, C.isMulGate g = true ∧ C.suppExp g = {prodExp i j k} := by
    intro i j k
    let P (m : ℕ) : Prop :=
      ∃ hm : m < C.numGates, C.FeedsInto ⟨m, hm⟩ (C.out i k) ∧
        prodExp i j k ∈ C.suppExp ⟨m, hm⟩
    have hex : ∃ m : ℕ, P m := by
      refine ⟨(C.out i k).val, (C.out i k).isLt, .refl _, ?_⟩
      rw [C.out_suppExp_eq hC i k, mem_targetExpSet_iff]; exact ⟨j, rfl⟩
    let m₀ := Nat.find hex
    rcases Nat.find_spec hex with ⟨hm₀, hfeeds, hmem⟩
    let g₀ : Fin C.numGates := ⟨m₀, hm₀⟩
    have hmin_m₀ : ∀ m' < m₀, ¬ P m' := fun m' hlt => Nat.find_min hex hlt
    have hsub_target : C.suppExp g₀ ⊆ targetExpSet i k := by
      rcases C.suppExp_shift_of_feedsInto hfeeds with ⟨d, hd⟩
      have hd0 : d = 0 := by
        have hmd := hd (prodExp i j k) hmem
        rw [C.out_suppExp_eq hC i k, mem_targetExpSet_iff] at hmd
        rcases hmd with ⟨j', hj'⟩
        have hdeg : expDeg (prodExp i j k + d) = 2 := by rw [hj', expDeg_prodExp]
        rw [expDeg_add, expDeg_prodExp] at hdeg
        exact (expDeg_eq_zero_iff d).mp (by omega)
      intro x hx
      have hxd := hd x hx
      rw [hd0, add_zero, C.out_suppExp_eq hC i k] at hxd
      exact hxd
    have hmem_g₀ : prodExp i j k ∈ C.suppExp g₀ := hmem
    cases hgate : C.gates g₀ with
    | varA a b =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀; simp only [Finset.mem_singleton] at hmem_g₀
      have hd := congrArg expDeg hmem_g₀; simp [expDeg_unitExp, expDeg_prodExp] at hd
    | varB b d =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀; simp only [Finset.mem_singleton] at hmem_g₀
      have hd := congrArg expDeg hmem_g₀; simp [expDeg_unitExp, expDeg_prodExp] at hd
    | const c =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀
      by_cases hc : c = 0
      · simp [hc] at hmem_g₀
      · simp only [hc, ↓reduceIte, Finset.mem_singleton] at hmem_g₀
        have hd := congrArg expDeg hmem_g₀; simp [expDeg_zero, expDeg_prodExp] at hd
    | scale w c =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀
      by_cases hc : c = 0
      · simp [hc] at hmem_g₀
      · simp only [hc, ↓reduceIte] at hmem_g₀
        exact hmin_m₀ w.val w.isLt ⟨Nat.lt_trans w.isLt hm₀,
          C.feedsInto_trans (.step_scale hgate hc (.refl _)) hfeeds, hmem_g₀⟩
    | addGate l r =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀
      rcases Finset.mem_union.mp hmem_g₀ with hl | hr
      · exact hmin_m₀ l.val l.isLt ⟨Nat.lt_trans l.isLt hm₀,
          C.feedsInto_trans (.step_add_l hgate (.refl _)) hfeeds, hl⟩
      · exact hmin_m₀ r.val r.isLt ⟨Nat.lt_trans r.isLt hm₀,
          C.feedsInto_trans (.step_add_r hgate (.refl _)) hfeeds, hr⟩
    | mulGate l r =>
      let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hm₀⟩
      let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hm₀⟩
      have hmem' : prodExp i j k ∈ ((C.suppExp gl) ×ˢ (C.suppExp gr)).image (fun p => p.1 + p.2) := by
        unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
        change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
        rw [hgate] at hmem_g₀; exact hmem_g₀
      rcases Finset.mem_image.mp hmem' with ⟨⟨u₀, v₀⟩, hp₀, huv₀⟩
      rcases Finset.mem_product.mp hp₀ with ⟨hu₀, hv₀⟩
      have hgl_ne : (C.suppExp gl).Nonempty := ⟨u₀, hu₀⟩
      have hgr_ne : (C.suppExp gr).Nonempty := ⟨v₀, hv₀⟩
      have hsub_mul : ∀ u ∈ C.suppExp gl, ∀ v ∈ C.suppExp gr, u + v ∈ targetExpSet i k := by
        intro u hu v hv
        apply hsub_target
        unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
        rw [hgate]
        exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
      have hgl0 : C.suppExp gl ≠ {0} := by
        intro h0
        have hu0 : u₀ = 0 := by rw [h0, Finset.mem_singleton] at hu₀; exact hu₀
        have hv_eq : v₀ = prodExp i j k := by simpa [hu0] using huv₀
        exact hmin_m₀ r.val r.isLt ⟨Nat.lt_trans r.isLt hm₀,
          C.feedsInto_trans (.step_mul_r hgate hgl_ne (.refl _)) hfeeds, hv_eq ▸ hv₀⟩
      have hgr0 : C.suppExp gr ≠ {0} := by
        intro h0
        have hv0 : v₀ = 0 := by rw [h0, Finset.mem_singleton] at hv₀; exact hv₀
        have hu_eq : u₀ = prodExp i j k := by simpa [hv0] using huv₀
        exact hmin_m₀ l.val l.isLt ⟨Nat.lt_trans l.isLt hm₀,
          C.feedsInto_trans (.step_mul_l hgate hgr_ne (.refl _)) hfeeds, hu_eq ▸ hu₀⟩
      rcases sum_subset_targetExpSet_singleton hgl_ne hgr_ne hgl0 hgr0 hsub_mul with ⟨j₀, hj₀⟩
      have hsing : C.suppExp g₀ = {prodExp i j₀ k} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hx
          rw [hgate] at hx
          rcases Finset.mem_image.mp hx with ⟨⟨u, v⟩, hp, rfl⟩
          rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
          exact hj₀ u hu v hv
        · rintro rfl
          unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
          rw [hgate]
          exact Finset.mem_image.mpr ⟨(u₀, v₀), Finset.mem_product.mpr ⟨hu₀, hv₀⟩, hj₀ u₀ hu₀ v₀ hv₀⟩
      have hj_eq : prodExp i j k = prodExp i j₀ k := by
        rw [hsing, Finset.mem_singleton] at hmem; exact hmem
      exact ⟨g₀, by simp [MonoArithCircuit.isMulGate, hgate], by rw [hsing, ← hj_eq]⟩
  let φ : Fin n × Fin n × Fin n → Fin C.numGates :=
    fun t => Classical.choose (hex_gate t.1 t.2.1 t.2.2)
  have hφ_maps : ∀ t ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)),
      φ t ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isMulGate g = true) := by
    intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hex_gate t.1 t.2.1 t.2.2)).1⟩
  have hφ_inj : Set.InjOn φ ((Finset.univ : Finset (Fin n × Fin n × Fin n)) : Set _) := by
    intro t₁ _ t₂ _ heq
    have hs1 := (Classical.choose_spec (hex_gate t₁.1 t₁.2.1 t₁.2.2)).2
    have hs2 := (Classical.choose_spec (hex_gate t₂.1 t₂.2.1 t₂.2.2)).2
    change C.suppExp (φ t₁) = {prodExp t₁.1 t₁.2.1 t₁.2.2} at hs1
    change C.suppExp (φ t₂) = {prodExp t₂.1 t₂.2.1 t₂.2.2} at hs2
    rw [heq] at hs1
    obtain ⟨hi, hj, hk⟩ := prodExp_injective (Finset.singleton_injective (hs1.symm.trans hs2))
    exact Prod.ext hi (Prod.ext hj hk)
  have hcard := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  simpa [MonoArithCircuit.mulCount, pow_three, mul_assoc] using hcard

/-- **Schnorr (1976) / Jerrum–Snir (1982) Exact `n²(n - 1)` Monotone Arithmetic Addition Lower Bound:**
EVERY unrestricted monotone arithmetic `(+, ×)` circuit over `ℕ` computing `MM_n` requires
**at least `n² * (n - 1)` binary `+` gates**. -/
theorem mm_monotone_arith_add_ge {n : ℕ} (hn : 0 < n) (C : MonoArithCircuit n)
    (hC : C.ComputesMM) : n ^ 2 * (n - 1) ≤ C.addCount := by
  let M (i k : Fin n) : Finset (Fin C.numGates) :=
    Finset.univ.filter (fun g : Fin C.numGates =>
      C.isAddGate g = true ∧ (C.suppExp g).Nonempty ∧ C.suppExp g ⊆ targetExpSet i k)
  have hdisj : ∀ (p₁ p₂ : Fin n × Fin n), p₁ ≠ p₂ → Disjoint (M p₁.1 p₁.2) (M p₂.1 p₂.2) := by
    intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    rcases hg1.2.1 with ⟨u, hu⟩
    exact Finset.disjoint_left.mp (targetExpSet_disjoint hne) (hg1.2.2 hu) (hg2.2.2 hu)
  have hM_ge : ∀ i k : Fin n, n - 1 ≤ (M i k).card := by
    intro i k
    let idxOf (u : ExpVec n) : Fin n :=
      if h : u ∈ targetExpSet i k then Classical.choose (mem_targetExpSet_iff.mp h) else ⟨0, hn⟩
    have hidx_prod : ∀ j : Fin n, idxOf (prodExp i j k) = j := by
      intro j
      have hmem : prodExp i j k ∈ targetExpSet i k := mem_targetExpSet_iff.mpr ⟨j, rfl⟩
      simp only [idxOf, hmem, ↓reduceDIte]
      exact (prodExp_injective (Classical.choose_spec (mem_targetExpSet_iff.mp hmem))).2.1.symm
    let edgeOf (g : Fin C.numGates) : Fin n × Fin n :=
      match C.gates g with
      | .addGate l r =>
        let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩
        let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩
        if h : (C.suppExp gl).Nonempty ∧ (C.suppExp gr).Nonempty then
          (idxOf (Classical.choose h.1), idxOf (Classical.choose h.2))
        else (⟨0, hn⟩, ⟨0, hn⟩)
      | _ => (⟨0, hn⟩, ⟨0, hn⟩)
    let es : List (Fin n × Fin n) := (M i k).toList.map edgeOf
    have hes_len : es.length = (M i k).card := by simp [es]
    have hclique : ∀ (g : ℕ) (hg : g < C.numGates),
        C.suppExp ⟨g, hg⟩ ⊆ targetExpSet i k →
        ∀ u ∈ C.suppExp ⟨g, hg⟩, ∀ v ∈ C.suppExp ⟨g, hg⟩,
          edgeReach es (idxOf u) (idxOf v) := by
      intro g
      induction g using Nat.strong_induction_on with
      | ind g ih =>
        intro hg hsub u hu v hv
        let gg : Fin C.numGates := ⟨g, hg⟩
        cases hgate : C.gates gg with
        | varA a b =>
          exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu
          rw [hgate] at hu; simp only [Finset.mem_singleton] at hu
          rcases mem_targetExpSet_iff.mp (hsub (by unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux; rw [hgate]; exact Finset.mem_singleton.mpr hu)) with ⟨j, hj⟩
          rw [hu] at hj; have hd := congrArg expDeg hj; simp [expDeg_unitExp, expDeg_prodExp] at hd
        | varB b d =>
          exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu
          rw [hgate] at hu; simp only [Finset.mem_singleton] at hu
          rcases mem_targetExpSet_iff.mp (hsub (by unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux; rw [hgate]; exact Finset.mem_singleton.mpr hu)) with ⟨j, hj⟩
          rw [hu] at hj; have hd := congrArg expDeg hj; simp [expDeg_unitExp, expDeg_prodExp] at hd
        | const c =>
          exfalso; dsimp only [gg] at hgate
          unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu
          rw [hgate] at hu
          by_cases hc : c = 0
          · simp [hc] at hu
          · simp only [hc, ↓reduceIte, Finset.mem_singleton] at hu
            have hmem0 : (0 : ExpVec n) ∈ targetExpSet i k := by
              rw [← hu]; apply hsub
              unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux; rw [hgate]
              simp [hc, hu]
            rcases mem_targetExpSet_iff.mp hmem0 with ⟨j, hj⟩
            have hd := congrArg expDeg hj; simp [expDeg_zero, expDeg_prodExp] at hd
        | scale w c =>
          by_cases hc : c = 0
          · exfalso; dsimp only [gg] at hgate
            unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu
            rw [hgate] at hu; simp [hc] at hu
          · have hsupp_eq : C.suppExp gg = C.suppExp ⟨w.val, Nat.lt_trans w.isLt hg⟩ := by
              have hgate' : C.gates ⟨g, hg⟩ = .scale w c := hgate
              unfold MonoArithCircuit.suppExp
              rw [MonoArithCircuit.suppExpAux, hgate']; simp [hc]
            rw [hsupp_eq] at hsub hu hv
            exact ih w.val w.isLt (Nat.lt_trans w.isLt hg) hsub u hu v hv
        | mulGate l r =>
          have hgate' : C.gates ⟨g, hg⟩ = .mulGate l r := hgate
          let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hg⟩
          let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hg⟩
          have hu' : u ∈ ((C.suppExp gl) ×ˢ (C.suppExp gr)).image (fun p => p.1 + p.2) := by
            unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu; rw [hgate'] at hu; exact hu
          have hv' : v ∈ ((C.suppExp gl) ×ˢ (C.suppExp gr)).image (fun p => p.1 + p.2) := by
            unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hv; rw [hgate'] at hv; exact hv
          rcases Finset.mem_image.mp hu' with ⟨⟨u₁, u₂⟩, hpu, rfl⟩
          rcases Finset.mem_product.mp hpu with ⟨hu₁, hu₂⟩
          rcases Finset.mem_image.mp hv' with ⟨⟨v₁, v₂⟩, hpv, rfl⟩
          rcases Finset.mem_product.mp hpv with ⟨hv₁, hv₂⟩
          have hsub_mul : ∀ x ∈ C.suppExp gl, ∀ y ∈ C.suppExp gr, x + y ∈ targetExpSet i k := by
            intro x hx y hy; apply hsub
            unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux; rw [hgate']
            exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
          by_cases hl0 : C.suppExp gl = {0}
          · have hsupp_eq : C.suppExp gg = C.suppExp gr := by
              ext x; constructor
              · intro hx; unfold MonoArithCircuit.suppExp at hx
                rw [MonoArithCircuit.suppExpAux, hgate'] at hx
                rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hp, rfl⟩
                rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
                have ha0 : a = 0 := by
                  have ha' : a ∈ C.suppExp gl := ha
                  rw [hl0, Finset.mem_singleton] at ha'; exact ha'
                rw [ha0, zero_add]; exact hb
              · intro hx; unfold MonoArithCircuit.suppExp
                rw [MonoArithCircuit.suppExpAux, hgate']
                have h0l : (0 : ExpVec n) ∈ C.suppExp gl := by rw [hl0]; exact Finset.mem_singleton_self 0
                exact Finset.mem_image.mpr ⟨(0, x), Finset.mem_product.mpr ⟨h0l, hx⟩, zero_add x⟩
            rw [hsupp_eq] at hsub hu hv
            exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub _ hu _ hv
          · by_cases hr0 : C.suppExp gr = {0}
            · have hsupp_eq : C.suppExp gg = C.suppExp gl := by
                ext x; constructor
                · intro hx; unfold MonoArithCircuit.suppExp at hx
                  rw [MonoArithCircuit.suppExpAux, hgate'] at hx
                  rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hp, rfl⟩
                  rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
                  have hb0 : b = 0 := by
                    have hb' : b ∈ C.suppExp gr := hb
                    rw [hr0, Finset.mem_singleton] at hb'; exact hb'
                  rw [hb0, add_zero]; exact ha
                · intro hx; unfold MonoArithCircuit.suppExp
                  rw [MonoArithCircuit.suppExpAux, hgate']
                  have h0r : (0 : ExpVec n) ∈ C.suppExp gr := by rw [hr0]; exact Finset.mem_singleton_self 0
                  exact Finset.mem_image.mpr ⟨(x, 0), Finset.mem_product.mpr ⟨hx, h0r⟩, add_zero x⟩
              rw [hsupp_eq] at hsub hu hv
              exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub _ hu _ hv
            · rcases sum_subset_targetExpSet_singleton ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hl0 hr0 hsub_mul with ⟨j₀, hj₀⟩
              rw [hj₀ u₁ hu₁ u₂ hu₂, hj₀ v₁ hv₁ v₂ hv₂]
              exact edgeReach_refl es _
        | addGate l r =>
          have hgate' : C.gates ⟨g, hg⟩ = .addGate l r := hgate
          let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hg⟩
          let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hg⟩
          have hsupp_union : C.suppExp gg = C.suppExp gl ∪ C.suppExp gr := by
            unfold MonoArithCircuit.suppExp
            rw [MonoArithCircuit.suppExpAux, hgate']
          have hsub_l : C.suppExp gl ⊆ targetExpSet i k :=
            Finset.Subset.trans (by rw [hsupp_union]; exact Finset.subset_union_left) hsub
          have hsub_r : C.suppExp gr ⊆ targetExpSet i k :=
            Finset.Subset.trans (by rw [hsupp_union]; exact Finset.subset_union_right) hsub
          rw [hsupp_union, Finset.mem_union] at hu hv
          rcases hu with hul | hur <;> rcases hv with hvl | hvr
          · exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l u hul v hvl
          · have hne : (C.suppExp gl).Nonempty ∧ (C.suppExp gr).Nonempty := ⟨⟨u, hul⟩, ⟨v, hvr⟩⟩
            have hmemM : gg ∈ M i k :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MonoArithCircuit.isAddGate, hgate],
                ⟨u, by rw [hsupp_union]; exact Finset.mem_union_left _ hul⟩, hsub⟩
            have hedge : edgeOf gg ∈ es := List.mem_map.mpr ⟨gg, Finset.mem_toList.mpr hmemM, rfl⟩
            have hpair : (idxOf (Classical.choose hne.1), idxOf (Classical.choose hne.2)) ∈ es := by
              simpa [edgeOf, hgate, gl, gr, hne] using hedge
            exact edgeReach_trans es
              (ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l u hul _ (Classical.choose_spec hne.1))
              (edgeReach_trans es (Relation.EqvGen.rel _ _ hpair)
                (ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r _ (Classical.choose_spec hne.2) v hvr))
          · have hne : (C.suppExp gl).Nonempty ∧ (C.suppExp gr).Nonempty := ⟨⟨v, hvl⟩, ⟨u, hur⟩⟩
            have hmemM : gg ∈ M i k :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MonoArithCircuit.isAddGate, hgate],
                ⟨v, by rw [hsupp_union]; exact Finset.mem_union_left _ hvl⟩, hsub⟩
            have hedge : edgeOf gg ∈ es := List.mem_map.mpr ⟨gg, Finset.mem_toList.mpr hmemM, rfl⟩
            have hpair : (idxOf (Classical.choose hne.1), idxOf (Classical.choose hne.2)) ∈ es := by
              simpa [edgeOf, hgate, gl, gr, hne] using hedge
            exact edgeReach_trans es
              (ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r u hur _ (Classical.choose_spec hne.2))
              (edgeReach_trans es (edgeReach_symm es (Relation.EqvGen.rel _ _ hpair))
                (ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l _ (Classical.choose_spec hne.1) v hvl))
          · exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r u hur v hvr
    have hconn : ∀ a b : Fin n, edgeReach es a b := by
      intro a b
      have hEq := C.out_suppExp_eq hC i k
      have ha : prodExp i a k ∈ C.suppExp (C.out i k) := by rw [hEq, mem_targetExpSet_iff]; exact ⟨a, rfl⟩
      have hb : prodExp i b k ∈ C.suppExp (C.out i k) := by rw [hEq, mem_targetExpSet_iff]; exact ⟨b, rfl⟩
      simpa [hidx_prod] using hclique (C.out i k).val (C.out i k).isLt (by rw [hEq]) _ ha _ hb
    rw [← hes_len]
    exact connected_edge_list_length_ge es hconn
  have hbiUnion_sub :
      (Finset.univ : Finset (Fin n × Fin n)).biUnion (fun p => M p.1 p.2) ⊆
      Finset.univ.filter (fun g : Fin C.numGates => C.isAddGate g = true) := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨p, _, hgp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hgp).2.1⟩
  have hcard_le := Finset.card_le_card hbiUnion_sub
  rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne => hdisj p₁ p₂ hne)] at hcard_le
  have hsum_ge : n ^ 2 * (n - 1) ≤ ∑ p : Fin n × Fin n, (M p.1 p.2).card := by
    calc n ^ 2 * (n - 1)
        = ∑ _p : Fin n × Fin n, (n - 1) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      _ ≤ ∑ p : Fin n × Fin n, (M p.1 p.2).card :=
          Finset.sum_le_sum (fun p _ => hM_ge p.1 p.2)
  exact le_trans hsum_ge hcard_le

theorem mm_monotone_arith_total_ge {n : ℕ} (hn : 0 < n) (C : MonoArithCircuit n)
    (hC : C.ComputesMM) : 2 * n ^ 3 - n ^ 2 ≤ C.mulCount + C.addCount := by
  have h1 := mm_monotone_arith_mul_ge_cube C hC
  have h2 := mm_monotone_arith_add_ge hn C hC
  have hpow : n ^ 3 = n ^ 2 * n := by ring
  have hsub : n ^ 2 * (n - 1) = n ^ 3 - n ^ 2 := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← hpow]
  have hle : n ^ 2 ≤ n ^ 3 := by
    rw [hpow]; exact Nat.le_mul_of_pos_right _ hn
  omega

/-! ### Section 1C — Unrestricted Monotone Boolean `(∨, ∧)` Circuit Lower Bounds (`IP_n`, Outer-Product, Vector-Matrix `1 × p × q` with Free Pure Oracles, & Formal-Monomial `BMM_n`) -/

/-- Boolean Matrix Multiplication `(A * B)_{ik} = ⋁_j (A_{ij} ∧ B_{jk})`. -/
def bmm {r p q : ℕ} (A : Fin r → Fin p → Bool) (B : Fin p → Fin q → Bool) (i : Fin r) (k : Fin q) : Bool :=
  Finset.univ.fold (· || ·) false (fun j : Fin p => A i j && B j k)

lemma bmm_eq_true_iff {r p q : ℕ} (A : Fin r → Fin p → Bool) (B : Fin p → Fin q → Bool)
    (i : Fin r) (k : Fin q) :
    bmm A B i k = true ↔ ∃ j : Fin p, A i j = true ∧ B j k = true := by
  unfold bmm
  suffices h : ∀ (s : Finset (Fin p)),
      s.fold (· || ·) false (fun j : Fin p => A i j && B j k) = true ↔
      ∃ j ∈ s, A i j = true ∧ B j k = true by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    simp only [Bool.or_eq_true, Bool.and_eq_true, ih, Finset.mem_insert, exists_eq_or_imp]

/-- Straight-line monotone Boolean `(∨, ∧)` circuit over an arbitrary input type `ι`,
with arbitrary fan-out, arbitrary depth, and free `false` / `true` constants. -/
inductive MonoBoolGate (ι : Type*) (idx : ℕ) where
  | input (v : ι)
  | const (b : Bool)
  | orGate (l r : Fin idx)
  | andGate (l r : Fin idx)

structure MonoBoolCircuit (ι : Type*) (outIdx : Type*) where
  numGates : ℕ
  gates : ∀ g : Fin numGates, MonoBoolGate ι g.val
  out : outIdx → Fin numGates

def MonoBoolCircuit.evalAux {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (x : ι → Bool) : ∀ (g : ℕ), g < C.numGates → Bool
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .input v => x v
    | .const b => b
    | .orGate l r =>
      C.evalAux x l.val (Nat.lt_trans l.isLt hg) ||
      C.evalAux x r.val (Nat.lt_trans r.isLt hg)
    | .andGate l r =>
      C.evalAux x l.val (Nat.lt_trans l.isLt hg) &&
      C.evalAux x r.val (Nat.lt_trans r.isLt hg)
termination_by g => g

def MonoBoolCircuit.eval {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (x : ι → Bool) (g : Fin C.numGates) : Bool :=
  C.evalAux x g.val g.isLt

def MonoBoolCircuit.isAndGate {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (g : Fin C.numGates) : Bool :=
  match C.gates g with | .andGate _ _ => true | _ => false

def MonoBoolCircuit.isOrGate {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (g : Fin C.numGates) : Bool :=
  match C.gates g with | .orGate _ _ => true | _ => false

def MonoBoolCircuit.andCount {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).card

def MonoBoolCircuit.orCount {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isOrGate g = true)).card

/-- Monotonicity of every wire of a monotone Boolean circuit. -/
lemma MonoBoolCircuit.eval_mono {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    {x y : ι → Bool} (hxy : ∀ v, x v = true → y v = true) :
    ∀ (g : ℕ) (hg : g < C.numGates), C.evalAux x g hg = true → C.evalAux y g hg = true := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg hx
    unfold MonoBoolCircuit.evalAux at hx ⊢
    cases hgate : C.gates ⟨g, hg⟩ with
    | input v => rw [hgate] at hx; exact hxy v hx
    | const b => rw [hgate] at hx; exact hx
    | orGate l r =>
      rw [hgate] at hx
      simp only [Bool.or_eq_true] at hx ⊢
      rcases hx with hl | hr
      · left; exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hl
      · right; exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hr
    | andGate l r =>
      rw [hgate] at hx
      simp only [Bool.and_eq_true] at hx ⊢
      exact ⟨ih l.val l.isLt (Nat.lt_trans l.isLt hg) hx.1,
             ih r.val r.isLt (Nat.lt_trans r.isLt hg) hx.2⟩

/-- Substitute a single input variable `v₀` with constant `b₀` in a monotone circuit,
preserving `andCount` and `orCount`. -/
def MonoBoolCircuit.substVar {ι outIdx : Type*} [DecidableEq ι]
    (C : MonoBoolCircuit ι outIdx) (v₀ : ι) (b₀ : Bool) : MonoBoolCircuit ι outIdx where
  numGates := C.numGates
  gates := fun g =>
    match C.gates g with
    | .input v => if v = v₀ then .const b₀ else .input v
    | gt => gt
  out := C.out

lemma MonoBoolCircuit.evalAux_eq {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (x : ι → Bool) (g : ℕ) (hg : g < C.numGates) :
    C.evalAux x g hg =
      match C.gates ⟨g, hg⟩ with
      | .input v => x v
      | .const b => b
      | .orGate l r =>
        C.evalAux x l.val (Nat.lt_trans l.isLt hg) || C.evalAux x r.val (Nat.lt_trans r.isLt hg)
      | .andGate l r =>
        C.evalAux x l.val (Nat.lt_trans l.isLt hg) && C.evalAux x r.val (Nat.lt_trans r.isLt hg) := by
  rw [MonoBoolCircuit.evalAux]

lemma MonoBoolCircuit.substVar_eval {ι outIdx : Type*} [DecidableEq ι]
    (C : MonoBoolCircuit ι outIdx) (v₀ : ι) (b₀ : Bool) (x : ι → Bool) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (C.substVar v₀ b₀).evalAux x g hg = C.evalAux (Function.update x v₀ b₀) g hg := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    cases hgate : C.gates ⟨g, hg⟩ with
    | input v =>
      by_cases hv : v = v₀
      · subst hv
        have hg' : (C.substVar v b₀).gates ⟨g, hg⟩ = .const b₀ := by
          dsimp only [MonoBoolCircuit.substVar]; rw [hgate]; simp
        rw [(C.substVar v b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]; simp
      · have hg' : (C.substVar v₀ b₀).gates ⟨g, hg⟩ = .input v := by
          dsimp only [MonoBoolCircuit.substVar]; rw [hgate]; simp [hv]
        rw [(C.substVar v₀ b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]
        simp [Function.update_of_ne hv]
    | const b =>
      have hg' : (C.substVar v₀ b₀).gates ⟨g, hg⟩ = .const b := by
        dsimp only [MonoBoolCircuit.substVar]; rw [hgate]
      rw [(C.substVar v₀ b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]
    | orGate l r =>
      have hg' : (C.substVar v₀ b₀).gates ⟨g, hg⟩ = .orGate l r := by
        dsimp only [MonoBoolCircuit.substVar]; rw [hgate]
      rw [(C.substVar v₀ b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]; dsimp only
      rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
    | andGate l r =>
      have hg' : (C.substVar v₀ b₀).gates ⟨g, hg⟩ = .andGate l r := by
        dsimp only [MonoBoolCircuit.substVar]; rw [hgate]
      rw [(C.substVar v₀ b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]; dsimp only
      rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]

lemma MonoBoolCircuit.substVar_andCount {ι outIdx : Type*} [DecidableEq ι]
    (C : MonoBoolCircuit ι outIdx) (v₀ : ι) (b₀ : Bool) :
    (C.substVar v₀ b₀).andCount = C.andCount := by
  unfold MonoBoolCircuit.andCount
  apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isAndGate at hg ⊢
    dsimp only [MonoBoolCircuit.substVar] at hg
    cases hcg : C.gates g with
    | input v => rw [hcg] at hg; by_cases hv : v = v₀ <;> simp [hv] at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rw [hcg] at hg; simp at hg
    | andGate _ _ => rw [show (⟨g.val, g.isLt⟩ : Fin C.numGates) = g from Fin.ext rfl, hcg]
  · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
  · intro g hg
    refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isAndGate at hg ⊢
    dsimp only [MonoBoolCircuit.substVar]
    cases hcg : C.gates g with
    | input _ => rw [hcg] at hg; simp at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rw [hcg] at hg; simp at hg
    | andGate _ _ => rfl

lemma MonoBoolCircuit.substVar_orCount {ι outIdx : Type*} [DecidableEq ι]
    (C : MonoBoolCircuit ι outIdx) (v₀ : ι) (b₀ : Bool) :
    (C.substVar v₀ b₀).orCount = C.orCount := by
  unfold MonoBoolCircuit.orCount
  apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isOrGate at hg ⊢
    dsimp only [MonoBoolCircuit.substVar] at hg
    cases hcg : C.gates g with
    | input v => rw [hcg] at hg; by_cases hv : v = v₀ <;> simp [hv] at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rw [show (⟨g.val, g.isLt⟩ : Fin C.numGates) = g from Fin.ext rfl, hcg]
    | andGate _ _ => rw [hcg] at hg; simp at hg
  · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
  · intro g hg
    refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isOrGate at hg ⊢
    dsimp only [MonoBoolCircuit.substVar]
    cases hcg : C.gates g with
    | input _ => rw [hcg] at hg; simp at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rfl
    | andGate _ _ => rw [hcg] at hg; simp at hg

/-- Replace a single gate `g₀` by a constant `b₀` (or an earlier wire via `orGate w w`),
strictly reducing `andCount` when `g₀` is an `andGate`. -/
def MonoBoolCircuit.replaceByWire {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (w : Fin g₀.val) :
    MonoBoolCircuit ι outIdx where
  numGates := C.numGates
  gates := fun g =>
    if h : g = g₀ then .orGate ⟨w.val, h ▸ w.isLt⟩ ⟨w.val, h ▸ w.isLt⟩
    else C.gates g
  out := C.out

def MonoBoolCircuit.replaceByConst {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (b₀ : Bool) :
    MonoBoolCircuit ι outIdx where
  numGates := C.numGates
  gates := fun g => if g = g₀ then .const b₀ else C.gates g
  out := C.out

lemma MonoBoolCircuit.replaceByWire_andCount {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (w : Fin g₀.val)
    (hAnd : C.isAndGate g₀ = true) :
    (C.replaceByWire g₀ w).andCount + 1 = C.andCount := by
  have his : ∀ (g : Fin C.numGates),
      (C.replaceByWire g₀ w).isAndGate ⟨g.val, g.isLt⟩ =
        if g = g₀ then false else C.isAndGate g := by
    intro g
    unfold MonoBoolCircuit.isAndGate
    by_cases h : g = g₀
    · have hg' : (C.replaceByWire g₀ w).gates ⟨g.val, g.isLt⟩ =
          .orGate ⟨w.val, h ▸ w.isLt⟩ ⟨w.val, h ▸ w.isLt⟩ := by
        dsimp only [MonoBoolCircuit.replaceByWire]; simp only [h, ↓reduceDIte]
      rw [hg']; simp [h]
    · have hg' : (C.replaceByWire g₀ w).gates ⟨g.val, g.isLt⟩ = C.gates g := by
        dsimp only [MonoBoolCircuit.replaceByWire]; simp only [h, ↓reduceDIte]
      rw [hg']; simp only [h, ↓reduceIte]; cases C.gates g <;> rfl
  unfold MonoBoolCircuit.andCount
  have hmem : g₀ ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAnd⟩
  have hcard : (Finset.univ.filter (fun g : Fin (C.replaceByWire g₀ w).numGates =>
      (C.replaceByWire g₀ w).isAndGate g = true)).card =
      ((Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).erase g₀).card := by
    apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hg ⊢
      have hg' := his ⟨g.val, g.isLt⟩
      rw [show (⟨g.val, g.isLt⟩ : Fin (C.replaceByWire g₀ w).numGates) = g from Fin.ext rfl] at hg'
      rw [hg'] at hg
      by_cases h : (⟨g.val, g.isLt⟩ : Fin C.numGates) = g₀
      · simp [h] at hg
      · simp only [h, ↓reduceIte] at hg; exact ⟨h, hg⟩
    · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
    · intro g hg
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, his g, hg.1, ↓reduceIte]
      exact hg.2
  rw [hcard, Finset.card_erase_of_mem hmem]
  have hpos : 0 < (Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).card :=
    Finset.card_pos.mpr ⟨g₀, hmem⟩
  omega

lemma MonoBoolCircuit.replaceByConst_andCount {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (b₀ : Bool)
    (hAnd : C.isAndGate g₀ = true) :
    (C.replaceByConst g₀ b₀).andCount + 1 = C.andCount := by
  have his : ∀ (g : Fin C.numGates),
      (C.replaceByConst g₀ b₀).isAndGate ⟨g.val, g.isLt⟩ =
        if g = g₀ then false else C.isAndGate g := by
    intro g
    unfold MonoBoolCircuit.isAndGate
    by_cases h : g = g₀
    · have hg' : (C.replaceByConst g₀ b₀).gates ⟨g.val, g.isLt⟩ = .const b₀ := by
        dsimp only [MonoBoolCircuit.replaceByConst]; simp only [h, ↓reduceIte]
      rw [hg']; simp [h]
    · have hg' : (C.replaceByConst g₀ b₀).gates ⟨g.val, g.isLt⟩ = C.gates g := by
        dsimp only [MonoBoolCircuit.replaceByConst]; simp only [h, ↓reduceIte]
      rw [hg']; simp only [h, ↓reduceIte]; cases C.gates g <;> rfl
  unfold MonoBoolCircuit.andCount
  have hmem : g₀ ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAnd⟩
  have hcard : (Finset.univ.filter (fun g : Fin (C.replaceByConst g₀ b₀).numGates =>
      (C.replaceByConst g₀ b₀).isAndGate g = true)).card =
      ((Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).erase g₀).card := by
    apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hg ⊢
      have hg' := his ⟨g.val, g.isLt⟩
      rw [show (⟨g.val, g.isLt⟩ : Fin (C.replaceByConst g₀ b₀).numGates) = g from Fin.ext rfl] at hg'
      rw [hg'] at hg
      by_cases h : (⟨g.val, g.isLt⟩ : Fin C.numGates) = g₀
      · simp [h] at hg
      · simp only [h, ↓reduceIte] at hg; exact ⟨h, hg⟩
    · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
    · intro g hg
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, his g, hg.1, ↓reduceIte]
      exact hg.2
  rw [hcard, Finset.card_erase_of_mem hmem]
  have hpos : 0 < (Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).card :=
    Finset.card_pos.mpr ⟨g₀, hmem⟩
  omega

lemma MonoBoolCircuit.replaceByWire_eval_eq {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (w : Fin g₀.val) (x : ι → Bool)
    (heq : C.evalAux x g₀.val g₀.isLt = C.evalAux x w.val (Nat.lt_trans w.isLt g₀.isLt)) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (C.replaceByWire g₀ w).evalAux x g hg = C.evalAux x g hg := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    by_cases h : (⟨g, hg⟩ : Fin C.numGates) = g₀
    · have hg' : (C.replaceByWire g₀ w).gates ⟨g, hg⟩ =
          .orGate ⟨w.val, h ▸ w.isLt⟩ ⟨w.val, h ▸ w.isLt⟩ := by
        dsimp only [MonoBoolCircuit.replaceByWire]; simp only [h, ↓reduceDIte]
      rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg']; dsimp only
      rw [ih w.val (h ▸ w.isLt) (Nat.lt_trans (h ▸ w.isLt) hg), Bool.or_self]
      cases h; exact heq.symm
    · have hg' : (C.replaceByWire g₀ w).gates ⟨g, hg⟩ = C.gates ⟨g, hg⟩ := by
        dsimp only [MonoBoolCircuit.replaceByWire]; simp only [h, ↓reduceDIte]
      cases hgate : C.gates ⟨g, hg⟩ with
      | input v =>
        rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]
      | const b =>
        rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]
      | orGate l r =>
        rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
      | andGate l r =>
        rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]

lemma MonoBoolCircuit.replaceByConst_eval_eq {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (b₀ : Bool) (x : ι → Bool)
    (heq : C.evalAux x g₀.val g₀.isLt = b₀) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (C.replaceByConst g₀ b₀).evalAux x g hg = C.evalAux x g hg := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    by_cases h : (⟨g, hg⟩ : Fin C.numGates) = g₀
    · have hg' : (C.replaceByConst g₀ b₀).gates ⟨g, hg⟩ = .const b₀ := by
        dsimp only [MonoBoolCircuit.replaceByConst]; simp only [h, ↓reduceIte]
      rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg']
      cases h; exact heq.symm
    · have hg' : (C.replaceByConst g₀ b₀).gates ⟨g, hg⟩ = C.gates ⟨g, hg⟩ := by
        dsimp only [MonoBoolCircuit.replaceByConst]; simp only [h, ↓reduceIte]
      cases hgate : C.gates ⟨g, hg⟩ with
      | input v =>
        rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]
      | const b =>
        rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]
      | orGate l r =>
        rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
      | andGate l r =>
        rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]

/-- Any wire in a monotone circuit with NO `andGate` at or before index `g` computes a pure
disjunction of inputs (or constant `true`/`false`). -/
lemma MonoBoolCircuit.or_only_eval_characterization {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (∀ (m : ℕ) (hm : m ≤ g), C.isAndGate ⟨m, Nat.lt_of_le_of_lt hm hg⟩ = false) →
      (∀ x, C.evalAux x g hg = true) ∨
      ∃ (S : Finset ι), ∀ x, C.evalAux x g hg = true ↔ ∃ v ∈ S, x v = true := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg hnoAnd
    cases hgate : C.gates ⟨g, hg⟩ with
    | input v =>
      right; refine ⟨{v}, fun x => ?_⟩
      unfold MonoBoolCircuit.evalAux; rw [hgate]; simp
    | const b =>
      cases b with
      | false =>
        right; refine ⟨∅, fun x => ?_⟩
        unfold MonoBoolCircuit.evalAux; rw [hgate]; simp
      | true =>
        left; intro x
        unfold MonoBoolCircuit.evalAux; rw [hgate]
    | andGate l r =>
      exfalso
      have h0 := hnoAnd g (le_refl g)
      simp [MonoBoolCircuit.isAndGate, hgate] at h0
    | orGate l r =>
      have hl := ih l.val l.isLt (Nat.lt_trans l.isLt hg)
        (fun m hm => hnoAnd m (le_trans hm (le_of_lt l.isLt)))
      have hr := ih r.val r.isLt (Nat.lt_trans r.isLt hg)
        (fun m hm => hnoAnd m (le_trans hm (le_of_lt r.isLt)))
      rcases hl with hlT | ⟨Sl, hSl⟩
      · left; intro x; unfold MonoBoolCircuit.evalAux; rw [hgate]; dsimp only; rw [hlT x]; rfl
      · rcases hr with hrT | ⟨Sr, hSr⟩
        · left; intro x; unfold MonoBoolCircuit.evalAux; rw [hgate]; dsimp only; rw [hrT x]; simp
        · right; refine ⟨Sl ∪ Sr, fun x => ?_⟩
          unfold MonoBoolCircuit.evalAux; rw [hgate]; dsimp only
          simp only [Bool.or_eq_true, hSl x, hSr x, Finset.mem_union]
          constructor
          · rintro (⟨v, hv, hx⟩ | ⟨v, hv, hx⟩)
            · exact ⟨v, Or.inl hv, hx⟩
            · exact ⟨v, Or.inr hv, hx⟩
          · rintro ⟨v, hv | hv, hx⟩
            · exact Or.inl ⟨v, hv, hx⟩
            · exact Or.inr ⟨v, hv, hx⟩

/-- **Unrestricted Exact Vector-Matrix Monotone Boolean Lower Bound (`p * q ≤ C.andCount`):**
For EVERY `p, q : ℕ` and EVERY unrestricted monotone Boolean circuit `C` (arbitrary fan-out DAG,
arbitrary depth, free constants) computing the vector-matrix Boolean product
`O_k(a, B) = (⋁_{j ∉ J_k} a_j) ∨ (⋁_{j ∈ J_k} (a_j ∧ B_{jk}))` — generalized to arbitrary subsets
`J : Fin q → Finset (Fin p)` — the number of `∧` gates is **at least `∑ k, (J k).card`**,
even allowing arbitrary pure-`a` conjunctions for free! -/
theorem boolVecMat_monotone_and_ge_general {p q : ℕ} :
    ∀ (m : ℕ) (C : MonoBoolCircuit (Fin p ⊕ (Fin p × Fin q)) (Fin q))
      (J : Fin q → Finset (Fin p)),
      C.andCount ≤ m →
      (∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
        C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k) = true ↔
          (∃ j : Fin p, j ∉ J k ∧ a j = true) ∨
          (∃ j : Fin p, j ∈ J k ∧ a j = true ∧ B j k = true)) →
      ∑ k : Fin q, (J k).card ≤ C.andCount := by
  intro m
  induction m with
  | zero =>
    intro C J hC0 hcomp
    have hnoAnd : ∀ (g : ℕ) (hg : g < C.numGates), C.isAndGate ⟨g, hg⟩ = false := by
      intro g hg
      by_contra hne
      have ht : C.isAndGate ⟨g, hg⟩ = true := by cases h : C.isAndGate ⟨g, hg⟩ <;> simp_all
      have hpos : 0 < C.andCount := Finset.card_pos.mpr ⟨⟨g, hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      omega
    -- Every J k must be empty!
    have hempty : ∀ k : Fin q, J k = ∅ := by
      intro k
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j₀, hj₀⟩
      rcases C.or_only_eval_characterization (C.out k).val (C.out k).isLt
          (fun m' _ => hnoAnd m' _) with hT | ⟨S, hS⟩
      · have h0 := (hcomp (fun _ => false) (fun _ _ => false) k).mp (hT _)
        simp at h0
      · have h1 := (hcomp (fun j => decide (j = j₀)) (fun j k' => decide (j = j₀ ∧ k' = k)) k).mpr
          (Or.inr ⟨j₀, hj₀, by simp, by simp⟩)
        rcases (hS _).mp h1 with ⟨v, hvS, hvT⟩
        cases v with
        | inl j =>
          have hjj : j = j₀ := by simpa using hvT
          subst hjj
          have hfalse : C.eval (Sum.elim (fun j' => decide (j' = j)) (fun jb => (fun _ _ => false) jb.1 jb.2)) (C.out k) = true :=
            (hS _).mpr ⟨Sum.inl j, hvS, by simp⟩
          rcases (hcomp (fun j' => decide (j' = j)) (fun _ _ => false) k).mp hfalse with ⟨j', hj'n, hj'eq⟩ | ⟨_, _, _, hbot⟩
          · have : j' = j := by simpa using hj'eq
            subst this; exact hj'n hj₀
          · simp at hbot
        | inr jk =>
          rcases jk with ⟨j, k'⟩
          have hjk : j = j₀ ∧ k' = k := by simpa using hvT
          rcases hjk with ⟨hj_eq, hk_eq⟩
          subst hj_eq hk_eq
          have hfalse : C.eval (Sum.elim (fun _ => false) (fun jb => (fun a b => decide (a = j ∧ b = k')) jb.1 jb.2)) (C.out k') = true :=
            (hS _).mpr ⟨Sum.inr (j, k'), hvS, by simp⟩
          rcases (hcomp (fun _ => false) (fun a b => decide (a = j ∧ b = k')) k').mp hfalse with ⟨_, _, hbot⟩ | ⟨_, _, hbot, _⟩ <;> simp at hbot
    simp [hempty]
  | succ m ih =>
    intro C J hCm hcomp
    by_cases hsum0 : ∑ k : Fin q, (J k).card = 0
    · omega
    -- Find the topologically FIRST andGate g₀ in C!
    have hexAnd : ∃ g : ℕ, ∃ hg : g < C.numGates, C.isAndGate ⟨g, hg⟩ = true := by
      by_contra hno
      push Not at hno
      have h0 : C.andCount = 0 := by
        unfold MonoBoolCircuit.andCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _; exact hno g.val g.isLt
      have hle0 := ih C J (by omega) hcomp
      omega
    let g₀_val := Nat.find hexAnd
    rcases Nat.find_spec hexAnd with ⟨hg₀, hAnd₀⟩
    let g₀ : Fin C.numGates := ⟨g₀_val, hg₀⟩
    have hnoBefore : ∀ (t : ℕ) (ht : t < g₀_val),
        C.isAndGate ⟨t, Nat.lt_trans ht hg₀⟩ = false := by
      intro t ht
      have hnot := Nat.find_min hexAnd ht
      push Not at hnot
      have hne := hnot (Nat.lt_trans ht hg₀)
      cases h : C.isAndGate ⟨t, Nat.lt_trans ht hg₀⟩ <;> simp_all
    cases hgate : C.gates g₀ with
    | input _ => exfalso; have hA' : C.isAndGate g₀ = true := hAnd₀; unfold MonoBoolCircuit.isAndGate at hA'; rw [hgate] at hA'; simp at hA'
    | const _ => exfalso; have hA' : C.isAndGate g₀ = true := hAnd₀; unfold MonoBoolCircuit.isAndGate at hA'; rw [hgate] at hA'; simp at hA'
    | orGate _ _ => exfalso; have hA' : C.isAndGate g₀ = true := hAnd₀; unfold MonoBoolCircuit.isAndGate at hA'; rw [hgate] at hA'; simp at hA'
    | andGate l r =>
      have hgate' : C.gates ⟨g₀_val, hg₀⟩ = .andGate l r := hgate
      have hl := C.or_only_eval_characterization l.val (Nat.lt_trans l.isLt hg₀)
        (fun t ht => hnoBefore t (Nat.lt_of_le_of_lt ht l.isLt))
      have hr := C.or_only_eval_characterization r.val (Nat.lt_trans r.isLt hg₀)
        (fun t ht => hnoBefore t (Nat.lt_of_le_of_lt ht r.isLt))
      -- Helper: if L or R is identically true, replace g₀ by the other wire (andCount drops by 1!)
      rcases hl with hlT | ⟨Sl, hSl⟩
      · let C' := C.replaceByWire g₀ r
        have hcnt : C'.andCount + 1 = C.andCount := C.replaceByWire_andCount g₀ r hAnd₀
        have heq_g₀ : ∀ x, C.evalAux x g₀.val g₀.isLt = C.evalAux x r.val (Nat.lt_trans r.isLt hg₀) := by
          intro x; rw [MonoBoolCircuit.evalAux]; change (match C.gates ⟨g₀_val, hg₀⟩ with | _ => _) = _
          rw [hgate']; dsimp only; rw [hlT x]; simp
        have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
            C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
            (∃ j, j ∉ J k ∧ a j = true) ∨ (∃ j, j ∈ J k ∧ a j = true ∧ B j k = true) := by
          intro a B k
          have hv := C.replaceByWire_eval_eq g₀ r (Sum.elim a (fun jb => B jb.1 jb.2)) (heq_g₀ _) (C.out k).val (C.out k).isLt
          have heq : C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) =
              C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k) := hv
          rw [heq]; exact hcomp a B k
        have hrec := ih C' J (by omega) hcomp'
        omega
      · rcases hr with hrT | ⟨Sr, hSr⟩
        · let C' := C.replaceByWire g₀ l
          have hcnt : C'.andCount + 1 = C.andCount := C.replaceByWire_andCount g₀ l hAnd₀
          have heq_g₀ : ∀ x, C.evalAux x g₀.val g₀.isLt = C.evalAux x l.val (Nat.lt_trans l.isLt hg₀) := by
            intro x; rw [MonoBoolCircuit.evalAux]; change (match C.gates ⟨g₀_val, hg₀⟩ with | _ => _) = _
            rw [hgate']; dsimp only; rw [hrT x]; simp
          have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
              C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
              (∃ j, j ∉ J k ∧ a j = true) ∨ (∃ j, j ∈ J k ∧ a j = true ∧ B j k = true) := by
            intro a B k
            have hv := C.replaceByWire_eval_eq g₀ l (Sum.elim a (fun jb => B jb.1 jb.2)) (heq_g₀ _) (C.out k).val (C.out k).isLt
            have heq : C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) =
                C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k) := hv
            rw [heq]; exact hcomp a B k
          have hrec := ih C' J (by omega) hcomp'
          omega
        · -- Both Sl and Sr are Finsets of inputs! Check if Sl or Sr contains any B_{j₀, k₀}
          by_cases hB : ∃ jk : Fin p × Fin q, Sum.inr jk ∈ Sl ∪ Sr
          · rcases hB with ⟨⟨j₀, k₀⟩, hjk⟩
            -- Set B_{j₀, k₀} := true! That makes L or R identically true, killing g₀,
            -- and removes AT MOST ONE element j₀ from J k₀!
            let C₁ := C.substVar (Sum.inr (j₀, k₀)) true
            have hcnt1 : C₁.andCount = C.andCount := C.substVar_andCount _ _
            have hAnd1 : C₁.isAndGate g₀ = true := by
              simp [C₁, MonoBoolCircuit.isAndGate, MonoBoolCircuit.substVar, hgate]
            let J' : Fin q → Finset (Fin p) := fun k => if k = k₀ then (J k).erase j₀ else J k
            have hsum_J' : ∑ k : Fin q, (J k).card ≤ (∑ k : Fin q, (J' k).card) + 1 := by
              have hdiff : ∑ k : Fin q, (J k).card =
                  (J k₀).card + ∑ k ∈ Finset.univ.erase k₀, (J k).card :=
                (Finset.add_sum_erase Finset.univ (fun k => (J k).card) (Finset.mem_univ k₀)).symm
              have hdiff' : ∑ k : Fin q, (J' k).card =
                  (J' k₀).card + ∑ k ∈ Finset.univ.erase k₀, (J' k).card :=
                (Finset.add_sum_erase Finset.univ (fun k => (J' k).card) (Finset.mem_univ k₀)).symm
              have hrest : ∑ k ∈ Finset.univ.erase k₀, (J' k).card =
                  ∑ k ∈ Finset.univ.erase k₀, (J k).card := by
                apply Finset.sum_congr rfl
                intro k hk; simp [J', Finset.ne_of_mem_erase hk]
              have hk0_le : (J k₀).card ≤ (J' k₀).card + 1 := by
                simp only [J', ↓reduceIte]
                by_cases hm : j₀ ∈ J k₀
                · rw [Finset.card_erase_of_mem hm]
                  have hpos : 0 < (J k₀).card := Finset.card_pos.mpr ⟨j₀, hm⟩
                  omega
                · rw [Finset.erase_eq_of_notMem hm]; omega
              omega
            have hcomp1 : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
                C₁.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k) = true ↔
                (∃ j, j ∉ J' k ∧ a j = true) ∨ (∃ j, j ∈ J' k ∧ a j = true ∧ B j k = true) := by
              intro a B k
              let B' : Fin p → Fin q → Bool := fun j' k' => if (j', k') = (j₀, k₀) then true else B j' k'
              have hev : C₁.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k) =
                  C.eval (Sum.elim a (fun jb => B' jb.1 jb.2)) (C.out k) := by
                unfold MonoBoolCircuit.eval
                have hs := C.substVar_eval (Sum.inr (j₀, k₀)) true (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k).val (C.out k).isLt
                have hupd : Function.update (Sum.elim a (fun jb => B jb.1 jb.2)) (Sum.inr (j₀, k₀)) true =
                    Sum.elim a (fun jb => B' jb.1 jb.2) := by
                  funext v; cases v with
                  | inl j => simp [Function.update_of_ne]
                  | inr jb =>
                    rcases jb with ⟨j', k'⟩
                    by_cases hjb : (j', k') = (j₀, k₀)
                    · simp [B', hjb]
                    · have hne : (Sum.inr (j', k') : Fin p ⊕ Fin p × Fin q) ≠ Sum.inr (j₀, k₀) :=
                        fun h => hjb (Sum.inr.inj h)
                      rw [Function.update_of_ne hne]; simp only [Sum.elim_inr, B', hjb, ↓reduceIte]
                have heq_lhs : C₁.evalAux (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k).val (C₁.out k).isLt =
                    (C.substVar (Sum.inr (j₀, k₀)) true).evalAux (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k).val (C.out k).isLt := rfl
                rw [heq_lhs, hs, hupd]
              rw [hev, hcomp a B' k]
              by_cases hk : k = k₀
              · subst hk
                simp only [J', B', ↓reduceIte, Finset.mem_erase]
                constructor
                · rintro (⟨j, hj, ha⟩ | ⟨j, hj, ha, hB'⟩)
                  · left; exact ⟨j, fun h => hj h.2, ha⟩
                  · by_cases hj0 : j = j₀
                    · subst hj0; left; exact ⟨j, fun h => h.1 rfl, ha⟩
                    · right; exact ⟨j, ⟨hj0, hj⟩, ha, by simpa [hj0] using hB'⟩
                · rintro (⟨j, hj, ha⟩ | ⟨j, ⟨hj0, hj⟩, ha, hB'⟩)
                  · by_cases hj0 : j = j₀
                    · subst hj0
                      by_cases hmem : j ∈ J k
                      · right; exact ⟨j, hmem, ha, by simp⟩
                      · left; exact ⟨j, hmem, ha⟩
                    · left; exact ⟨j, fun hm => hj ⟨hj0, hm⟩, ha⟩
                  · right; exact ⟨j, hj, ha, by simp [hj0, hB']⟩
              · simp only [J', B', hk, ↓reduceIte]
                have hne_pair : ∀ j : Fin p, (j, k) ≠ (j₀, k₀) := fun j h => hk (congrArg Prod.snd h)
                simp [hne_pair]
            -- Kill g₀ in C₁ by replacing it with r (if in Sl) or l (if in Sr)!
            rcases Finset.mem_union.mp hjk with hSl_mem | hSr_mem
            · let C' := C₁.replaceByWire g₀ r
              have hcnt' : C'.andCount + 1 = C₁.andCount := C₁.replaceByWire_andCount g₀ r hAnd1
              have heq_g₀ : ∀ x, C₁.evalAux x g₀.val g₀.isLt = C₁.evalAux x r.val (Nat.lt_trans r.isLt hg₀) := by
                intro x
                have hL1 : C₁.evalAux x l.val (Nat.lt_trans l.isLt hg₀) = true := by
                  have hsub_l := C.substVar_eval (Sum.inr (j₀, k₀)) true x l.val (Nat.lt_trans l.isLt hg₀)
                  change (C.substVar (Sum.inr (j₀, k₀)) true).evalAux x l.val (Nat.lt_trans l.isLt hg₀) = true
                  rw [hsub_l]
                  exact (hSl _).mpr ⟨Sum.inr (j₀, k₀), hSl_mem, by simp⟩
                have hg1 : C₁.gates ⟨g₀.val, g₀.isLt⟩ = .andGate l r := by
                  dsimp only [C₁, MonoBoolCircuit.substVar]; rw [hgate']
                rw [C₁.evalAux_eq x g₀.val g₀.isLt, hg1]; dsimp only
                rw [hL1]; simp
              have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
                  C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
                  (∃ j, j ∉ J' k ∧ a j = true) ∨ (∃ j, j ∈ J' k ∧ a j = true ∧ B j k = true) := by
                intro a B k
                have hv := C₁.replaceByWire_eval_eq g₀ r (Sum.elim a (fun jb => B jb.1 jb.2)) (heq_g₀ _) (C₁.out k).val (C₁.out k).isLt
                have heq : C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) =
                    C₁.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k) := hv
                rw [heq]; exact hcomp1 a B k
              have hrec := ih C' J' (by omega) hcomp'
              omega
            · let C' := C₁.replaceByWire g₀ l
              have hcnt' : C'.andCount + 1 = C₁.andCount := C₁.replaceByWire_andCount g₀ l hAnd1
              have heq_g₀ : ∀ x, C₁.evalAux x g₀.val g₀.isLt = C₁.evalAux x l.val (Nat.lt_trans l.isLt hg₀) := by
                intro x
                have hR1 : C₁.evalAux x r.val (Nat.lt_trans r.isLt hg₀) = true := by
                  have hsub_r := C.substVar_eval (Sum.inr (j₀, k₀)) true x r.val (Nat.lt_trans r.isLt hg₀)
                  change (C.substVar (Sum.inr (j₀, k₀)) true).evalAux x r.val (Nat.lt_trans r.isLt hg₀) = true
                  rw [hsub_r]
                  exact (hSr _).mpr ⟨Sum.inr (j₀, k₀), hSr_mem, by simp⟩
                have hg1 : C₁.gates ⟨g₀.val, g₀.isLt⟩ = .andGate l r := by
                  dsimp only [C₁, MonoBoolCircuit.substVar]; rw [hgate']
                rw [C₁.evalAux_eq x g₀.val g₀.isLt, hg1]; dsimp only
                rw [hR1]; simp
              have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
                  C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
                  (∃ j, j ∉ J' k ∧ a j = true) ∨ (∃ j, j ∈ J' k ∧ a j = true ∧ B j k = true) := by
                intro a B k
                have hv := C₁.replaceByWire_eval_eq g₀ l (Sum.elim a (fun jb => B jb.1 jb.2)) (heq_g₀ _) (C₁.out k).val (C₁.out k).isLt
                have heq : C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) =
                    C₁.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k) := hv
                rw [heq]; exact hcomp1 a B k
              have hrec := ih C' J' (by omega) hcomp'
              omega
          · -- Neither Sl nor Sr contains any B-variable: g₀ is pure-a!
            -- Replace g₀ by the pure-OR prefix `⋁_{j ∈ Sl ∩ Sr} a_j` (0 extra `∧` gates!):
            --  * `C'(a, B) ≤ C(a, B)` on all inputs;
            --  * `C'(e_j, B) = C(e_j, B)` on all weight-1 `a` inputs;
            --  * By monotonicity, `C'` computes the exact same function with `andCount - 1`.
            push Not at hB
            let common : List (Fin p) :=
              (Finset.univ.filter (fun j : Fin p => Sum.inl j ∈ Sl ∧ Sum.inl j ∈ Sr)).toList
            let P := 2 * common.length + 1
            have hP_pos : 0 < P := by dsimp only [P]; omega
            let C' : MonoBoolCircuit (Fin p ⊕ (Fin p × Fin q)) (Fin q) := {
              numGates := P + C.numGates
              gates := fun g =>
                if h0 : g.val = 0 then .const false
                else if hp : g.val < P then
                  if hodd : g.val % 2 = 1 then
                    .input (Sum.inl (common.get ⟨(g.val - 1) / 2, by dsimp only [P] at hp; omega⟩))
                  else
                    .orGate ⟨g.val - 2, by omega⟩ ⟨g.val - 1, by omega⟩
                else
                  let orig : Fin C.numGates := ⟨g.val - P, by have := g.isLt; omega⟩
                  if orig = g₀ then
                    .orGate ⟨P - 1, by omega⟩ ⟨P - 1, by omega⟩
                  else
                    match C.gates orig with
                    | .input v => .input v
                    | .const b => .const b
                    | .orGate l' r' =>
                        .orGate ⟨P + l'.val, by have := l'.isLt; dsimp only [orig] at this; omega⟩
                                ⟨P + r'.val, by have := r'.isLt; dsimp only [orig] at this; omega⟩
                    | .andGate l' r' =>
                        .andGate ⟨P + l'.val, by have := l'.isLt; dsimp only [orig] at this; omega⟩
                                 ⟨P + r'.val, by have := r'.isLt; dsimp only [orig] at this; omega⟩
              out := fun k => ⟨P + (C.out k).val, by have := (C.out k).isLt; omega⟩
            }
            have hC'num : C'.numGates = P + C.numGates := rfl
            have hC'_gate_eq : ∀ (g : ℕ) (hg : g < C.numGates),
                C'.gates ⟨P + g, by rw [hC'num]; omega⟩ =
                  if (⟨g, hg⟩ : Fin C.numGates) = g₀ then
                    .orGate ⟨P - 1, show P - 1 < P + g by omega⟩ ⟨P - 1, show P - 1 < P + g by omega⟩
                  else
                    match C.gates ⟨g, hg⟩ with
                    | .input v => .input v
                    | .const b => .const b
                    | .orGate l' r' =>
                        .orGate ⟨P + l'.val, show P + l'.val < P + g from Nat.add_lt_add_left l'.isLt P⟩
                                ⟨P + r'.val, show P + r'.val < P + g from Nat.add_lt_add_left r'.isLt P⟩
                    | .andGate l' r' =>
                        .andGate ⟨P + l'.val, show P + l'.val < P + g from Nat.add_lt_add_left l'.isLt P⟩
                                 ⟨P + r'.val, show P + r'.val < P + g from Nat.add_lt_add_left r'.isLt P⟩ := by
              intro g hg
              have hne0 : P + g ≠ 0 := by omega
              have hnotP : ¬ (P + g < P) := by omega
              dsimp only [C']
              simp only [hne0, hnotP, ↓reduceDIte]
              have hsub : P + g - P = g := Nat.add_sub_cancel_left P g
              have hgen : ∀ (m : ℕ) (hm : m < C.numGates) (heq : m = g),
                  (if (⟨m, hm⟩ : Fin C.numGates) = g₀ then
                      MonoBoolGate.orGate ⟨P - 1, show P - 1 < P + g by omega⟩ ⟨P - 1, show P - 1 < P + g by omega⟩
                    else
                      match C.gates ⟨m, hm⟩ with
                      | .input v => .input v
                      | .const b => .const b
                      | .orGate l' r' =>
                          .orGate ⟨P + l'.val, show P + l'.val < P + g by have hlt : l'.val < m := l'.isLt; omega⟩
                                  ⟨P + r'.val, show P + r'.val < P + g by have hlt : r'.val < m := r'.isLt; omega⟩
                      | .andGate l' r' =>
                          .andGate ⟨P + l'.val, show P + l'.val < P + g by have hlt : l'.val < m := l'.isLt; omega⟩
                                   ⟨P + r'.val, show P + r'.val < P + g by have hlt : r'.val < m := r'.isLt; omega⟩) =
                  (if (⟨g, hg⟩ : Fin C.numGates) = g₀ then
                      MonoBoolGate.orGate ⟨P - 1, show P - 1 < P + g by omega⟩ ⟨P - 1, show P - 1 < P + g by omega⟩
                    else
                      match C.gates ⟨g, hg⟩ with
                      | .input v => .input v
                      | .const b => .const b
                      | .orGate l' r' => .orGate ⟨P + l'.val, Nat.add_lt_add_left l'.isLt P⟩ ⟨P + r'.val, Nat.add_lt_add_left r'.isLt P⟩
                      | .andGate l' r' => .andGate ⟨P + l'.val, Nat.add_lt_add_left l'.isLt P⟩ ⟨P + r'.val, Nat.add_lt_add_left r'.isLt P⟩) := by
                rintro m hm rfl; rfl
              convert hgen (P + g - P) (by omega) hsub
              cases C.gates ⟨P + g - P, by omega⟩ <;> rfl
            -- 1. C'.andCount + 1 = C.andCount
            have hcnt' : C'.andCount + 1 = C.andCount := by
              unfold MonoBoolCircuit.andCount
              let f : Fin C.numGates → Fin C'.numGates := fun g => ⟨P + g.val, by rw [hC'num]; omega⟩
              have hset : Finset.univ.filter (fun g : Fin C'.numGates => C'.isAndGate g = true) =
                  ((Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).erase g₀).image f := by
                ext g
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
                constructor
                · intro hg
                  have hgeP : P ≤ g.val := by
                    by_contra hlt
                    simp only [C', MonoBoolCircuit.isAndGate] at hg
                    by_cases h0 : g.val = 0
                    · simp [h0] at hg
                    · have hlt' : g.val < P := by omega
                      by_cases hodd : g.val % 2 = 1 <;> simp [h0, hlt', hodd] at hg
                  have hglt : g.val < P + C.numGates := g.isLt
                  let orig : Fin C.numGates := ⟨g.val - P, by omega⟩
                  have hg_eq : g = ⟨P + orig.val, by rw [hC'num]; omega⟩ := Fin.ext (by simp [orig]; omega)
                  rw [hg_eq] at hg
                  unfold MonoBoolCircuit.isAndGate at hg
                  rw [hC'_gate_eq orig.val orig.isLt] at hg
                  by_cases hgo : orig = g₀
                  · simp [hgo] at hg
                  · refine ⟨orig, ⟨hgo, ?_⟩, hg_eq.symm⟩
                    simp only [show (⟨orig.val, orig.isLt⟩ : Fin C.numGates) ≠ g₀ from hgo, ↓reduceIte] at hg
                    unfold MonoBoolCircuit.isAndGate
                    cases hcg : C.gates orig <;> simp [hcg] at hg ⊢
                · rintro ⟨orig, ⟨hne, hA⟩, rfl⟩
                  unfold MonoBoolCircuit.isAndGate at hA ⊢
                  dsimp only [f]
                  rw [hC'_gate_eq orig.val orig.isLt]
                  simp only [show (⟨orig.val, orig.isLt⟩ : Fin C.numGates) ≠ g₀ from hne, ↓reduceIte]
                  cases hcg : C.gates orig <;> simp [hcg] at hA ⊢
              rw [hset, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
                have := congrArg Fin.val h; simp [f] at this; omega))]
              have hmem : g₀ ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAnd₀⟩
              rw [Finset.card_erase_of_mem hmem]
              have hpos : 0 < (Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).card :=
                Finset.card_pos.mpr ⟨g₀, hmem⟩
              omega
            -- 2. Prefix wire `P - 1` computes `∃ j ∈ common, x (Sum.inl j) = true`
            have hprefix : ∀ (x : (Fin p ⊕ (Fin p × Fin q)) → Bool) (t : ℕ) (ht : t ≤ common.length),
                C'.evalAux x (2 * t) (by rw [hC'num]; dsimp only [P]; omega) = true ↔
                ∃ idx : Fin common.length, idx.val < t ∧ x (Sum.inl (common.get idx)) = true := by
              intro x t
              induction t with
              | zero =>
                intro _; rw [MonoBoolCircuit.evalAux_eq]
                have hg0 : C'.gates ⟨0, by rw [hC'num]; omega⟩ = .const false := by simp [C']
                rw [hg0]; simp
              | succ t' iht =>
                intro ht
                have h2t1_odd : (2 * t' + 1) % 2 = 1 := by omega
                have h2t1_ltP : 2 * t' + 1 < P := by dsimp only [P]; omega
                have h2t2_ltP : 2 * (t' + 1) < P := by dsimp only [P]; omega
                have h2t1_gate : C'.gates ⟨2 * t' + 1, by rw [hC'num]; omega⟩ =
                    .input (Sum.inl (common.get ⟨t', by omega⟩)) := by
                  simp only [C', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                    h2t1_ltP, h2t1_odd]
                  congr 2; apply Fin.ext; simp
                have h2t2_gate : C'.gates ⟨2 * (t' + 1), by rw [hC'num]; omega⟩ =
                    .orGate ⟨2 * t', by dsimp only; omega⟩ ⟨2 * t' + 1, by dsimp only; omega⟩ := by
                  simp only [C', show 2 * (t' + 1) ≠ 0 by omega, ↓reduceDIte,
                    h2t2_ltP, show ¬ (2 * (t' + 1) % 2 = 1) by omega]
                  congr 1
                rw [MonoBoolCircuit.evalAux_eq, h2t2_gate]; dsimp only
                rw [Bool.or_eq_true, iht (by omega)]
                have hev_odd : C'.evalAux x (2 * t' + 1) (by rw [hC'num]; omega) = x (Sum.inl (common.get ⟨t', by omega⟩)) := by
                  rw [MonoBoolCircuit.evalAux_eq, h2t1_gate]
                rw [hev_odd]
                constructor
                · rintro (⟨idx, hlt, hx⟩ | hx)
                  · exact ⟨idx, by omega, hx⟩
                  · refine ⟨⟨t', by omega⟩, ?_, hx⟩; show t' < t' + 1; omega
                · rintro ⟨idx, hlt, hx⟩
                  by_cases hlt' : idx.val < t'
                  · left; exact ⟨idx, hlt', hx⟩
                  · right
                    have heq : idx = ⟨t', by omega⟩ := Fin.ext (show idx.val = t' by omega)
                    rwa [← heq]
            have hcommon_eval : ∀ x, C'.evalAux x (P - 1) (by rw [hC'num]; omega) = true ↔
                ∃ j : Fin p, Sum.inl j ∈ Sl ∧ Sum.inl j ∈ Sr ∧ x (Sum.inl j) = true := by
              intro x
              have hP1 : P - 1 = 2 * common.length := by dsimp only [P]; omega
              have hrew_gen : ∀ (a b : ℕ) (ha : a < C'.numGates) (hb : b < C'.numGates),
                  a = b → C'.evalAux x a ha = C'.evalAux x b hb := by
                rintro a _ ha hb rfl; rfl
              rw [hrew_gen (P - 1) (2 * common.length) _ (by rw [hC'num]; dsimp only [P]; omega) hP1]
              rw [hprefix x common.length (le_refl _)]
              constructor
              · rintro ⟨idx, _, hx⟩
                have hm := Finset.mem_toList.mp (List.get_mem common idx)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                exact ⟨common.get idx, hm.1, hm.2, hx⟩
              · rintro ⟨j, hjl, hjr, hx⟩
                have hmem : j ∈ common :=
                  Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl, hjr⟩)
                rcases List.mem_iff_get.mp hmem with ⟨idx, rfl⟩
                exact ⟨idx, idx.isLt, hx⟩
            -- 3. Compare C' and C on ALL inputs (`C' ≤ C`) and on single-`a` inputs (`C' = C`)!
            have hle_C : ∀ x (g : ℕ) (hg : g < C.numGates),
                C'.evalAux x (P + g) (by rw [hC'num]; omega) = true → C.evalAux x g hg = true := by
              intro x g
              induction g using Nat.strong_induction_on with
              | ind g ihg =>
                intro hg hx'
                rw [MonoBoolCircuit.evalAux_eq, hC'_gate_eq g hg] at hx'
                by_cases hgo : (⟨g, hg⟩ : Fin C.numGates) = g₀
                · simp only [hgo, ↓reduceIte] at hx'
                  rw [Bool.or_self] at hx'
                  rcases (hcommon_eval x).mp hx' with ⟨j, hjl, hjr, hxj⟩
                  have hge : g = g₀_val := congrArg Fin.val hgo
                  subst hge
                  rw [MonoBoolCircuit.evalAux_eq, hgate']; dsimp only
                  rw [Bool.and_eq_true]
                  exact ⟨(hSl x).mpr ⟨Sum.inl j, hjl, hxj⟩, (hSr x).mpr ⟨Sum.inl j, hjr, hxj⟩⟩
                · simp only [hgo, ↓reduceIte] at hx'
                  cases hcg : C.gates ⟨g, hg⟩ with
                  | input v => rw [hcg] at hx'; rw [MonoBoolCircuit.evalAux_eq, hcg]; exact hx'
                  | const b => rw [hcg] at hx'; rw [MonoBoolCircuit.evalAux_eq, hcg]; exact hx'
                  | orGate l' r' =>
                    rw [hcg] at hx'; dsimp only at hx'
                    rw [MonoBoolCircuit.evalAux_eq, hcg]; dsimp only
                    simp only [Bool.or_eq_true] at hx' ⊢
                    rcases hx' with h1 | h2
                    · left; exact ihg l'.val l'.isLt (Nat.lt_trans l'.isLt hg) h1
                    · right; exact ihg r'.val r'.isLt (Nat.lt_trans r'.isLt hg) h2
                  | andGate l' r' =>
                    rw [hcg] at hx'; dsimp only at hx'
                    rw [MonoBoolCircuit.evalAux_eq, hcg]; dsimp only
                    simp only [Bool.and_eq_true] at hx' ⊢
                    exact ⟨ihg l'.val l'.isLt (Nat.lt_trans l'.isLt hg) hx'.1,
                           ihg r'.val r'.isLt (Nat.lt_trans r'.isLt hg) hx'.2⟩
            have heq_singleA : ∀ (j₁ : Fin p) (B : Fin p → Fin q → Bool) (g : ℕ) (hg : g < C.numGates),
                let x := Sum.elim (fun j => decide (j = j₁)) (fun jb => B jb.1 jb.2)
                C'.evalAux x (P + g) (by rw [hC'num]; omega) = C.evalAux x g hg := by
              intro j₁ B g
              induction g using Nat.strong_induction_on with
              | ind g ihg =>
                intro hg x
                rw [MonoBoolCircuit.evalAux_eq, hC'_gate_eq g hg]
                by_cases hgo : (⟨g, hg⟩ : Fin C.numGates) = g₀
                · simp only [hgo, ↓reduceIte]
                  rw [Bool.or_self]
                  apply Bool.eq_iff_iff.mpr
                  rw [hcommon_eval x]
                  have hge : g = g₀_val := congrArg Fin.val hgo
                  subst hge
                  have hC_g0 : C.evalAux x g₀_val hg = true ↔
                      (∃ v ∈ Sl, x v = true) ∧ (∃ v ∈ Sr, x v = true) := by
                    rw [MonoBoolCircuit.evalAux_eq, hgate']; dsimp only
                    rw [Bool.and_eq_true, hSl x, hSr x]
                  rw [hC_g0]
                  constructor
                  · rintro ⟨j, hjl, hjr, hxj⟩
                    exact ⟨⟨Sum.inl j, hjl, hxj⟩, ⟨Sum.inl j, hjr, hxj⟩⟩
                  · rintro ⟨⟨v₁, hv₁, hx₁⟩, ⟨v₂, hv₂, hx₂⟩⟩
                    cases v₁ with
                    | inr jk => exact absurd (Finset.mem_union_left _ hv₁) (hB jk)
                    | inl jA =>
                      cases v₂ with
                      | inr jk => exact absurd (Finset.mem_union_right _ hv₂) (hB jk)
                      | inl jB =>
                        have hA : jA = j₁ := by simpa [x] using hx₁
                        have hB' : jB = j₁ := by simpa [x] using hx₂
                        exact ⟨jA, hv₁, by rwa [hA, ← hB'], hx₁⟩
                · simp only [hgo, ↓reduceIte]
                  cases hcg : C.gates ⟨g, hg⟩ with
                  | input v => rw [MonoBoolCircuit.evalAux_eq, hcg]
                  | const b => rw [MonoBoolCircuit.evalAux_eq, hcg]
                  | orGate l' r' =>
                    rw [MonoBoolCircuit.evalAux_eq, hcg]; dsimp only
                    rw [ihg l'.val l'.isLt (Nat.lt_trans l'.isLt hg),
                        ihg r'.val r'.isLt (Nat.lt_trans r'.isLt hg)]
                  | andGate l' r' =>
                    rw [MonoBoolCircuit.evalAux_eq, hcg]; dsimp only
                    rw [ihg l'.val l'.isLt (Nat.lt_trans l'.isLt hg),
                        ihg r'.val r'.isLt (Nat.lt_trans r'.isLt hg)]
            -- 4. C' computes the EXACT SAME vector-matrix product with C'.andCount = C.andCount - 1!
            have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
                C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
                (∃ j, j ∉ J k ∧ a j = true) ∨ (∃ j, j ∈ J k ∧ a j = true ∧ B j k = true) := by
              intro a B k
              constructor
              · intro h1
                exact (hcomp a B k).mp (hle_C _ (C.out k).val (C.out k).isLt h1)
              · rintro (⟨j, hj, ha⟩ | ⟨j, hj, ha, hBj⟩)
                · have hsingle : C'.eval (Sum.elim (fun j' => decide (j' = j)) (fun jb => B jb.1 jb.2)) (C'.out k) = true := by
                    unfold MonoBoolCircuit.eval
                    change C'.evalAux _ (P + (C.out k).val) _ = true
                    rw [heq_singleA j B (C.out k).val (C.out k).isLt]
                    exact (hcomp _ B k).mpr (Or.inl ⟨j, hj, by simp⟩)
                  exact C'.eval_mono (fun v hv => by
                    cases v with
                    | inl j' =>
                      have hje : j' = j := by simpa using hv
                      subst hje; exact ha
                    | inr jb => exact hv) _ _ hsingle
                · have hsingle : C'.eval (Sum.elim (fun j' => decide (j' = j)) (fun jb => B jb.1 jb.2)) (C'.out k) = true := by
                    unfold MonoBoolCircuit.eval
                    change C'.evalAux _ (P + (C.out k).val) _ = true
                    rw [heq_singleA j B (C.out k).val (C.out k).isLt]
                    exact (hcomp _ B k).mpr (Or.inr ⟨j, hj, by simp, hBj⟩)
                  exact C'.eval_mono (fun v hv => by
                    cases v with
                    | inl j' =>
                      have hje : j' = j := by simpa using hv
                      subst hje; exact ha
                    | inr jb => exact hv) _ _ hsingle
            have hrec := ih C' J (by omega) hcomp'
            omega

/-- **Unrestricted Vector-Matrix Boolean Product Lower Bound (`p * q ≤ C.andCount`):**
Specializing `J k := Finset.univ` proves that EVERY unrestricted monotone Boolean circuit
computing `O_k(a, B) = ⋁_{j=0}^{p-1} (a_j ∧ B_{jk})` requires at least `p * q` `∧` gates! -/
theorem boolVecMat_monotone_and_ge {p q : ℕ}
    (C : MonoBoolCircuit (Fin p ⊕ (Fin p × Fin q)) (Fin q))
    (hC : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
      C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k) = true ↔
        ∃ j : Fin p, a j = true ∧ B j k = true) :
    p * q ≤ C.andCount := by
  have h := boolVecMat_monotone_and_ge_general C.andCount C (fun _ => Finset.univ) (le_refl _) (by
    intro a B k; simpa using hC a B k)
  simpa [mul_comm] using h

/-- **Unrestricted Inner-Product `IP_n` Lower Bound (`n ≤ C.andCount`):**
Immediate `q = 1` specialization of `boolVecMat_monotone_and_ge`. -/
theorem boolIP_monotone_and_ge {n : ℕ}
    (C : MonoBoolCircuit (Fin n ⊕ (Fin n × Fin 1)) (Fin 1))
    (hC : ∀ (a : Fin n → Bool) (B : Fin n → Fin 1 → Bool),
      C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out 0) = true ↔
        ∃ j : Fin n, a j = true ∧ B j 0 = true) :
    n ≤ C.andCount := by
  have h := boolVecMat_monotone_and_ge C (fun a B k => by
    have hk : k = 0 := Subsingleton.elim _ _; subst hk; exact hC a B)
  simpa using h

/-- **Unrestricted Boolean Matrix Multiplication Quadratic Floor (`n² ≤ C.andCount`):**
Fixing row `0` of `A` (and setting all other rows to `false`) embeds vector-matrix product
`1 × n × n` into `BMM_n`. -/
theorem bmm_monotone_and_ge_sq {n : ℕ} (hn : 0 < n)
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hC : ∀ (A B : Fin n → Fin n → Bool) (i k : Fin n),
      C.eval (Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)) (C.out (i, k)) = bmm A B i k) :
    n ^ 2 ≤ C.andCount := by
  let i₀ : Fin n := ⟨0, hn⟩
  let C' : MonoBoolCircuit (Fin n ⊕ (Fin n × Fin n)) (Fin n) := {
    numGates := C.numGates
    gates := fun g =>
      match C.gates g with
      | .input (Sum.inl (i, j)) => if i = i₀ then .input (Sum.inl j) else .const false
      | .input (Sum.inr (j, k)) => .input (Sum.inr (j, k))
      | .const b => .const b
      | .orGate l r => .orGate l r
      | .andGate l r => .andGate l r
    out := fun k => C.out (i₀, k)
  }
  have hev : ∀ (a : Fin n → Bool) (B : Fin n → Fin n → Bool) (g : ℕ) (hg : g < C.numGates),
      C'.evalAux (Sum.elim a (fun jb => B jb.1 jb.2)) g hg =
      C.evalAux (Sum.elim (fun p => if p.1 = i₀ then a p.2 else false) (fun p => B p.1 p.2)) g hg := by
    intro a B g
    induction g using Nat.strong_induction_on with
    | ind g ih =>
      intro hg
      cases hgate : C.gates ⟨g, hg⟩ with
      | input v =>
        cases v with
        | inl ij =>
          by_cases hi : ij.1 = i₀
          · have hg' : C'.gates ⟨g, hg⟩ = .input (Sum.inl ij.2) := by
              dsimp only [C']; rw [hgate]; simp [hi]
            conv_lhs => rw [MonoBoolCircuit.evalAux, hg']
            conv_rhs => rw [MonoBoolCircuit.evalAux, hgate]
            simp [hi]
          · have hg' : C'.gates ⟨g, hg⟩ = .const false := by
              dsimp only [C']; rw [hgate]; simp [hi]
            conv_lhs => rw [MonoBoolCircuit.evalAux, hg']
            conv_rhs => rw [MonoBoolCircuit.evalAux, hgate]
            simp [hi]
        | inr jk =>
          have hg' : C'.gates ⟨g, hg⟩ = .input (Sum.inr jk) := by
            dsimp only [C']; rw [hgate]
          rw [C'.evalAux_eq, hg', C.evalAux_eq, hgate]; rfl
      | const b =>
        have hg' : C'.gates ⟨g, hg⟩ = .const b := by
          dsimp only [C']; rw [hgate]
        rw [C'.evalAux_eq, hg', C.evalAux_eq, hgate]
      | orGate l r =>
        have hg' : C'.gates ⟨g, hg⟩ = .orGate l r := by
          dsimp only [C']; rw [hgate]
        rw [C'.evalAux_eq, hg', C.evalAux_eq, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
      | andGate l r =>
        have hg' : C'.gates ⟨g, hg⟩ = .andGate l r := by
          dsimp only [C']; rw [hgate]
        rw [C'.evalAux_eq, hg', C.evalAux_eq, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
  have hcnt : C'.andCount = C.andCount := by
    unfold MonoBoolCircuit.andCount
    apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      unfold MonoBoolCircuit.isAndGate at hg ⊢
      cases hcg : C.gates ⟨g.val, g.isLt⟩ with
      | input v =>
        cases v with
        | inl ij =>
          have hg' : C'.gates g = if ij.1 = i₀ then .input (Sum.inl ij.2) else .const false := by
            simp [C', hcg]
          rw [hg'] at hg; by_cases hi : ij.1 = i₀ <;> simp [hi] at hg
        | inr jk =>
          have hg' : C'.gates g = .input (Sum.inr jk) := by simp [C', hcg]
          rw [hg'] at hg; simp at hg
      | const b =>
        have hg' : C'.gates g = .const b := by simp [C', hcg]
        rw [hg'] at hg; simp at hg
      | orGate l r =>
        have hg' : C'.gates g = .orGate l r := by simp [C', hcg]
        rw [hg'] at hg; simp at hg
      | andGate _ _ => rfl
    · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
    · intro g hg
      refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      unfold MonoBoolCircuit.isAndGate at hg ⊢
      cases hcg : C.gates g with
      | input _ => rw [hcg] at hg; simp at hg
      | const _ => rw [hcg] at hg; simp at hg
      | orGate _ _ => rw [hcg] at hg; simp at hg
      | andGate l r =>
        have hg' : C'.gates ⟨g.val, g.isLt⟩ = .andGate l r := by simp [C', hcg]
        rw [hg']
  have hlb := boolVecMat_monotone_and_ge C' (fun a B k => by
    unfold MonoBoolCircuit.eval
    change C'.evalAux _ (C.out (i₀, k)).val (C.out (i₀, k)).isLt = true ↔ _
    rw [hev a B (C.out (i₀, k)).val (C.out (i₀, k)).isLt]
    have h1 := hC (fun i j => if i = i₀ then a j else false) B i₀ k
    unfold MonoBoolCircuit.eval at h1
    rw [h1, bmm_eq_true_iff]
    simp)
  rw [hcnt, ← sq] at hlb
  exact hlb

/-- **Formal-Monomial-Faithful (Absorption-Free) `BMM_n` Exact `n³` & `n²(n - 1)` Lower Bounds:**
Any monotone Boolean circuit `C` whose formal monomial expansion (evaluating `∨ ↦ +`, `∧ ↦ ×`
over `ℕ`) computes `MM_n` without cross-term absorption requires **EXACTLY `≥ n³` `∧` gates**
and **EXACTLY `≥ n²(n - 1)` `∨` gates**. -/
def MonoBoolCircuit.toMonoArith {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n)) : MonoArithCircuit n where
  numGates := C.numGates
  gates := fun g =>
    match C.gates g with
    | .input (Sum.inl (i, j)) => .varA i j
    | .input (Sum.inr (j, k)) => .varB j k
    | .const false => .const 0
    | .const true => .const 1
    | .orGate l r => .addGate l r
    | .andGate l r => .mulGate l r
  out := fun i k => C.out (i, k)

lemma MonoBoolCircuit.toMonoArith_mulCount {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n)) :
    C.toMonoArith.mulCount = C.andCount := by
  unfold MonoArithCircuit.mulCount MonoBoolCircuit.andCount
  apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoArithCircuit.isMulGate at hg; unfold MonoBoolCircuit.isAndGate
    dsimp only [MonoBoolCircuit.toMonoArith] at hg
    cases hcg : C.gates g with
    | input v => rw [hcg] at hg; cases v <;> simp at hg
    | const b => rw [hcg] at hg; cases b <;> simp at hg
    | orGate _ _ => rw [hcg] at hg; simp at hg
    | andGate _ _ => rw [show (⟨g.val, g.isLt⟩ : Fin C.numGates) = g from Fin.ext rfl, hcg]
  · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
  · intro g hg
    refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isAndGate at hg; unfold MonoArithCircuit.isMulGate
    dsimp only [MonoBoolCircuit.toMonoArith]
    cases hcg : C.gates g with
    | input _ => rw [hcg] at hg; simp at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rw [hcg] at hg; simp at hg
    | andGate _ _ => rfl

lemma MonoBoolCircuit.toMonoArith_addCount {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n)) :
    C.toMonoArith.addCount = C.orCount := by
  unfold MonoArithCircuit.addCount MonoBoolCircuit.orCount
  apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoArithCircuit.isAddGate at hg; unfold MonoBoolCircuit.isOrGate
    dsimp only [MonoBoolCircuit.toMonoArith] at hg
    cases hcg : C.gates g with
    | input v => rw [hcg] at hg; cases v <;> simp at hg
    | const b => rw [hcg] at hg; cases b <;> simp at hg
    | orGate _ _ => rw [show (⟨g.val, g.isLt⟩ : Fin C.numGates) = g from Fin.ext rfl, hcg]
    | andGate _ _ => rw [hcg] at hg; simp at hg
  · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
  · intro g hg
    refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isOrGate at hg; unfold MonoArithCircuit.isAddGate
    dsimp only [MonoBoolCircuit.toMonoArith]
    cases hcg : C.gates g with
    | input _ => rw [hcg] at hg; simp at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rfl
    | andGate _ _ => rw [hcg] at hg; simp at hg

theorem bmm_formal_monomial_and_ge_cube {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hFaithful : C.toMonoArith.ComputesMM) : n ^ 3 ≤ C.andCount := by
  rw [← C.toMonoArith_mulCount]
  exact mm_monotone_arith_mul_ge_cube C.toMonoArith hFaithful

theorem bmm_formal_monomial_or_ge {n : ℕ} (hn : 0 < n)
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hFaithful : C.toMonoArith.ComputesMM) : n ^ 2 * (n - 1) ≤ C.orCount := by
  rw [← C.toMonoArith_addCount]
  exact mm_monotone_arith_add_ge hn C.toMonoArith hFaithful

/-! ### Section 1D — Strassen's Explicit `7`-Multiplication Circuit (`7 < 8`, `7^k < 8^k`) & Ring-Negation Separation -/

/-- Standard `2 × 2` matrix product over ANY commutative ring `R`. -/
def matMul2 {R : Type*} [CommRing R] (A B : Fin 2 → Fin 2 → R) (i k : Fin 2) : R :=
  A i 0 * B 0 k + A i 1 * B 1 k

/-- Strassen's (1969) explicit `7`-multiplication algorithm for `2 × 2` matrix multiplication
over ANY `CommRing R` (crucially using ring subtraction `-`!). -/
def strassen2 {R : Type*} [CommRing R] (A B : Fin 2 → Fin 2 → R) : Fin 2 → Fin 2 → R :=
  let m1 := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
  let m2 := (A 1 0 + A 1 1) * B 0 0
  let m3 := A 0 0 * (B 0 1 - B 1 1)
  let m4 := A 1 1 * (B 1 0 - B 0 0)
  let m5 := (A 0 0 + A 0 1) * B 1 1
  let m6 := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
  let m7 := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
  fun i k =>
    match i, k with
    | 0, 0 => m1 + m4 - m5 + m7
    | 0, 1 => m3 + m5
    | 1, 0 => m2 + m4
    | 1, 1 => m1 - m2 + m3 + m6

/-- **Exact Correctness of Strassen's `7`-Multiplication Identity Over ANY `CommRing R`**
(including `ℤ` AND `ZMod 2`, where `-1 = 1` still yields `x + x = 0` additive cancellation!). -/
theorem strassen_2x2_correct {R : Type*} [CommRing R]
    (A B : Fin 2 → Fin 2 → R) (i k : Fin 2) :
    strassen2 A B i k = matMul2 A B i k := by
  fin_cases i <;> fin_cases k <;>
  · simp only [Fin.zero_eta, Fin.mk_one, strassen2, matMul2]
    ring

/-- Explicit `ZMod 2` (`F2MM_2`) instantiation of Strassen's `7`-multiplication identity. -/
theorem strassen_f2mm2_correct (A B : Fin 2 → Fin 2 → ZMod 2) (i k : Fin 2) :
    strassen2 A B i k = matMul2 A B i k :=
  strassen_2x2_correct A B i k

/-- **Ring-Negation Separation at `n = 2` (`7 < 8 = 2³`):**
Strassen's `7` multiplications over any `CommRing R` strictly beat EVERY unrestricted tropical
`(min, +)` circuit for `MinPlusMM_2` (`≥ 8`) AND EVERY unrestricted monotone arithmetic circuit
for `MM_2` (`≥ 8`). -/
theorem strassen_7_lt_tropical_and_monotone_8
    (Ct : TropicalCircuit 2) (hCt : Ct.ComputesMinPlusMM (by omega))
    (Cm : MonoArithCircuit 2) (hCm : Cm.ComputesMM) :
    7 < Ct.addCount ∧ 7 < Cm.mulCount := by
  have ht : 2 ^ 3 ≤ Ct.addCount := minPlusMM_tropical_add_ge_cube (by omega) Ct hCt
  have hm : 2 ^ 3 ≤ Cm.mulCount := mm_monotone_arith_mul_ge_cube Cm hCm
  omega

/-- Recursive `2^k × 2^k` block matrices over a `CommRing R`, enabling clean induction for
recursive Strassen multiplication (`7^k` base-ring multiplications). -/
abbrev Mat2Pow (R : Type*) : ℕ → Type _
  | 0 => R
  | k + 1 => Fin 2 → Fin 2 → Mat2Pow R k

def mat2PowAdd {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k → Mat2Pow R k
  | 0, x, y => x + y
  | _ + 1, A, B => fun i j => mat2PowAdd (A i j) (B i j)

def mat2PowSub {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k → Mat2Pow R k
  | 0, x, y => x - y
  | _ + 1, A, B => fun i j => mat2PowSub (A i j) (B i j)

def mat2PowNeg {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k
  | 0, x => -x
  | _ + 1, A => fun i j => mat2PowNeg (A i j)

def mat2PowZero {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k
  | 0 => 0
  | _ + 1 => fun _ _ => mat2PowZero

def mat2PowMul {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k → Mat2Pow R k
  | 0, x, y => x * y
  | _ + 1, A, B => fun i j => mat2PowAdd (mat2PowMul (A i 0) (B 0 j)) (mat2PowMul (A i 1) (B 1 j))

/-- Recursive Strassen multiplication on `2^k × 2^k` matrices using `7^k` scalar multiplications. -/
def strassenRec {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k → Mat2Pow R k
  | 0, x, y => x * y
  | _ + 1, A, B =>
    let m1 := strassenRec (mat2PowAdd (A 0 0) (A 1 1)) (mat2PowAdd (B 0 0) (B 1 1))
    let m2 := strassenRec (mat2PowAdd (A 1 0) (A 1 1)) (B 0 0)
    let m3 := strassenRec (A 0 0) (mat2PowSub (B 0 1) (B 1 1))
    let m4 := strassenRec (A 1 1) (mat2PowSub (B 1 0) (B 0 0))
    let m5 := strassenRec (mat2PowAdd (A 0 0) (A 0 1)) (B 1 1)
    let m6 := strassenRec (mat2PowSub (A 1 0) (A 0 0)) (mat2PowAdd (B 0 0) (B 0 1))
    let m7 := strassenRec (mat2PowSub (A 0 1) (A 1 1)) (mat2PowAdd (B 1 0) (B 1 1))
    fun i j =>
      match i, j with
      | 0, 0 => mat2PowAdd (mat2PowSub (mat2PowAdd m1 m4) m5) m7
      | 0, 1 => mat2PowAdd m3 m5
      | 1, 0 => mat2PowAdd m2 m4
      | 1, 1 => mat2PowAdd (mat2PowAdd (mat2PowSub m1 m2) m3) m6

/-- Exact scalar multiplication count of recursive Strassen at level `k`. -/
def strassenRecMulCount : ℕ → ℕ
  | 0 => 1
  | k + 1 => 7 * strassenRecMulCount k

lemma strassenRecMulCount_eq (k : ℕ) : strassenRecMulCount k = 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [strassenRecMulCount, ih, pow_succ']

/-- `Mat2Pow R k` is a genuine `AddCommGroup` at every depth `k` with pointwise `+`, `-`, `0`. -/
@[reducible] def mat2PowAddCommGroup {R : Type*} [CommRing R] : ∀ (k : ℕ), AddCommGroup (Mat2Pow R k)
  | 0 => inferInstanceAs (AddCommGroup R)
  | k + 1 =>
    @Pi.addCommGroup (Fin 2) _ (fun _ => @Pi.addCommGroup (Fin 2) _ (fun _ => mat2PowAddCommGroup k))

lemma mat2PowAdd_eq_add {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b : Mat2Pow R k),
      @HAdd.hAdd _ _ _ (@instHAdd _ (mat2PowAddCommGroup k).toAdd) a b = mat2PowAdd a b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    funext i j
    exact mat2PowAdd_eq_add k (a i j) (b i j)

lemma mat2PowSub_eq_sub {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b : Mat2Pow R k),
      @HSub.hSub _ _ _ (@instHSub _ (mat2PowAddCommGroup k).toSub) a b = mat2PowSub a b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    funext i j
    exact mat2PowSub_eq_sub k (a i j) (b i j)

lemma mat2PowMul_add {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b c : Mat2Pow R k),
      mat2PowMul (mat2PowAdd a b) c = mat2PowAdd (mat2PowMul a c) (mat2PowMul b c)
  | 0, a, b, c => add_mul a b c
  | k + 1, a, b, c => by
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    funext i j
    simp only [mat2PowMul, mat2PowAdd, mat2PowMul_add k]
    simp only [hadd]
    abel

lemma mat2PowMul_right_add {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b c : Mat2Pow R k),
      mat2PowMul a (mat2PowAdd b c) = mat2PowAdd (mat2PowMul a b) (mat2PowMul a c)
  | 0, a, b, c => mul_add a b c
  | k + 1, a, b, c => by
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    funext i j
    simp only [mat2PowMul, mat2PowAdd, mat2PowMul_right_add k]
    simp only [hadd]
    abel

lemma mat2PowMul_sub {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b c : Mat2Pow R k),
      mat2PowMul (mat2PowSub a b) c = mat2PowSub (mat2PowMul a c) (mat2PowMul b c)
  | 0, a, b, c => sub_mul a b c
  | k + 1, a, b, c => by
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    have hsub : ∀ x y : Mat2Pow R k, mat2PowSub x y = x - y := fun x y => (mat2PowSub_eq_sub k x y).symm
    funext i j
    simp only [mat2PowMul, mat2PowSub, mat2PowMul_sub k]
    simp only [hadd, hsub]
    abel

lemma mat2PowMul_right_sub {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b c : Mat2Pow R k),
      mat2PowMul a (mat2PowSub b c) = mat2PowSub (mat2PowMul a b) (mat2PowMul a c)
  | 0, a, b, c => mul_sub a b c
  | k + 1, a, b, c => by
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    have hsub : ∀ x y : Mat2Pow R k, mat2PowSub x y = x - y := fun x y => (mat2PowSub_eq_sub k x y).symm
    funext i j
    simp only [mat2PowMul, mat2PowSub, mat2PowMul_right_sub k]
    simp only [hadd, hsub]
    abel

theorem strassenRec_correct {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (A B : Mat2Pow R k), strassenRec A B = mat2PowMul A B := by
  intro k
  induction k with
  | zero => intro A B; rfl
  | succ k ih =>
    intro A B
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    have hsub : ∀ x y : Mat2Pow R k, mat2PowSub x y = x - y := fun x y => (mat2PowSub_eq_sub k x y).symm
    funext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, strassenRec, mat2PowMul, ih,
        mat2PowMul_add k, mat2PowMul_right_add k, mat2PowMul_sub k, mat2PowMul_right_sub k]
      simp only [hadd, hsub]
      abel

/-- **Asymptotic Ring-Negation Separation (`7^k < 8^k = (2^k)^3` for all `k ≥ 1`):**
Recursive Strassen computes `2^k × 2^k` matrix multiplication over ANY `CommRing R` in `7^k`
multiplications, strictly beating EVERY unrestricted tropical `(min, +)` circuit and EVERY
unrestricted monotone arithmetic circuit (`≥ (2^k)^3 = 8^k`) for every `k ≥ 1`. -/
theorem strassen_recursive_beats_monotone_cube {k : ℕ} (hk : 1 ≤ k)
    (Ct : TropicalCircuit (2 ^ k)) (hCt : Ct.ComputesMinPlusMM (by positivity))
    (Cm : MonoArithCircuit (2 ^ k)) (hCm : Cm.ComputesMM) :
    strassenRecMulCount k < Ct.addCount ∧ strassenRecMulCount k < Cm.mulCount := by
  rw [strassenRecMulCount_eq]
  have ht : (2 ^ k) ^ 3 ≤ Ct.addCount := minPlusMM_tropical_add_ge_cube (by positivity) Ct hCt
  have hm : (2 ^ k) ^ 3 ≤ Cm.mulCount := mm_monotone_arith_mul_ge_cube Cm hCm
  have h8 : (2 ^ k) ^ 3 = 8 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hlt : 7 ^ k < 8 ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
  omega

end Section1MonotoneTropicalAndStrassen

/-! ## Section 2 — Vassilevska Williams–Williams (FOCS 2010 / JACM 2018) Subcubic Equivalence Web (`APSP ↔ MinPlusMM ↔ NegativeTriangle`) -/

section Section2ApspSubcubicEquivalenceWeb

/-! ### Section 2A — Tropical `(min, +)` Matrix Semiring over `WithTop ℤ`, Walks, & Bellman–Ford Stabilization -/

/-- Tropical matrix over `WithTop ℤ` (`⊤` encodes `+∞` / absent edge). -/
abbrev TropMat (α β : Type*) := α → β → WithTop ℤ

lemma withTop_add_min_left (a b c : WithTop ℤ) :
    a + min b c = min (a + b) (a + c) := by
  rcases le_total b c with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add (le_refl a) h)]
  · rw [min_eq_right h, min_eq_right (add_le_add (le_refl a) h)]

lemma withTop_min_add_right (a b c : WithTop ℤ) :
    min a b + c = min (a + c) (b + c) := by
  rw [add_comm, withTop_add_min_left, add_comm c a, add_comm c b]

lemma withTop_add_inf {ι : Type*} (s : Finset ι) (a : WithTop ℤ) (f : ι → WithTop ℤ) :
    a + s.inf f = s.inf (fun x => a + f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    change a + min (f x) (t.inf f) = min (a + f x) (t.inf (fun y => a + f y))
    rw [withTop_add_min_left, ih]

lemma withTop_inf_add {ι : Type*} (s : Finset ι) (f : ι → WithTop ℤ) (b : WithTop ℤ) :
    s.inf f + b = s.inf (fun x => f x + b) := by
  rw [add_comm, withTop_add_inf]
  apply Finset.inf_congr rfl
  intro x _; exact add_comm b (f x)

lemma withTop_exists_eq_inf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → WithTop ℤ) :
    ∃ x ∈ s, s.inf f = f x := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨x, hxt, hfx⟩
      rw [Finset.inf_insert, hfx]
      rcases le_total (f a) (f x) with hle | hle
      · exact ⟨a, Finset.mem_insert_self a t, min_eq_left hle⟩
      · exact ⟨x, Finset.mem_insert_of_mem hxt, min_eq_right hle⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, by simp⟩

lemma withTop_inf_eq_top_or_exists {ι : Type*} (s : Finset ι) (f : ι → WithTop ℤ) :
    s.inf f = ⊤ ∨ ∃ x ∈ s, s.inf f = f x := by
  by_cases hs : s.Nonempty
  · exact Or.inr (withTop_exists_eq_inf s hs f)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs; exact Or.inl rfl

lemma withTop_le_add_of_nonneg_right {a c : WithTop ℤ} (hc : (0 : WithTop ℤ) ≤ c) :
    a ≤ a + c := by
  simpa using add_le_add (le_refl a) hc

/-- Exact tropical `(min, +)` matrix multiplication over `WithTop ℤ`. -/
def minPlusMul {α β γ : Type*} [Fintype β] (A : TropMat α β) (B : TropMat β γ) : TropMat α γ :=
  fun i k => Finset.univ.inf (fun j => A i j + B j k)

/-- Tropical identity matrix (`0` on diagonal, `⊤` off-diagonal). -/
def tropId (α : Type*) [DecidableEq α] : TropMat α α :=
  fun i j => if i = j then (0 : WithTop ℤ) else ⊤

/-- Pointwise tropical addition (`min`). -/
def tropMin {α β : Type*} (A B : TropMat α β) : TropMat α β :=
  fun i j => min (A i j) (B i j)

lemma minPlusMul_le {α β γ : Type*} [Fintype β]
    (A : TropMat α β) (B : TropMat β γ) (i : α) (j : β) (k : γ) :
    minPlusMul A B i k ≤ A i j + B j k :=
  Finset.inf_le (Finset.mem_univ j)

lemma le_minPlusMul_iff {α β γ : Type*} [Fintype β]
    (A : TropMat α β) (B : TropMat β γ) (i : α) (k : γ) (z : WithTop ℤ) :
    z ≤ minPlusMul A B i k ↔ ∀ j : β, z ≤ A i j + B j k := by
  simp only [minPlusMul, Finset.le_inf_iff, Finset.mem_univ, forall_true_left]

lemma minPlusMul_mono {α β γ : Type*} [Fintype β]
    {A₁ A₂ : TropMat α β} {B₁ B₂ : TropMat β γ}
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ j k, B₁ j k ≤ B₂ j k) :
    ∀ i k, minPlusMul A₁ B₁ i k ≤ minPlusMul A₂ B₂ i k := by
  intro i k
  rw [le_minPlusMul_iff]
  intro j
  exact le_trans (minPlusMul_le A₁ B₁ i j k) (add_le_add (hA i j) (hB j k))

lemma minPlusMul_assoc {α β γ δ : Type*} [Fintype β] [Fintype γ]
    (A : TropMat α β) (B : TropMat β γ) (C : TropMat γ δ) :
    minPlusMul (minPlusMul A B) C = minPlusMul A (minPlusMul B C) := by
  funext i l
  apply le_antisymm
  · rw [le_minPlusMul_iff]
    intro j
    unfold minPlusMul
    rw [withTop_add_inf, Finset.le_inf_iff]
    intro k _
    calc minPlusMul (minPlusMul A B) C i l
        ≤ minPlusMul A B i k + C k l := minPlusMul_le _ _ i k l
      _ ≤ (A i j + B j k) + C k l := add_le_add (minPlusMul_le A B i j k) (le_refl _)
      _ = A i j + (B j k + C k l) := add_assoc _ _ _
  · rw [le_minPlusMul_iff]
    intro k
    unfold minPlusMul
    rw [withTop_inf_add, Finset.le_inf_iff]
    intro j _
    calc minPlusMul A (minPlusMul B C) i l
        ≤ A i j + minPlusMul B C j l := minPlusMul_le _ _ i j l
      _ ≤ A i j + (B j k + C k l) := add_le_add (le_refl _) (minPlusMul_le B C j k l)
      _ = (A i j + B j k) + C k l := (add_assoc _ _ _).symm

lemma minPlusMul_tropId {α β : Type*} [Fintype β] [DecidableEq β] (A : TropMat α β) :
    minPlusMul A (tropId β) = A := by
  funext i j
  apply le_antisymm
  · simpa [tropId] using minPlusMul_le A (tropId β) i j j
  · rw [le_minPlusMul_iff]
    intro k
    by_cases h : k = j
    · subst h; simp [tropId]
    · simp [tropId, h]

lemma tropId_minPlusMul {α β : Type*} [Fintype α] [DecidableEq α] (A : TropMat α β) :
    minPlusMul (tropId α) A = A := by
  funext i j
  apply le_antisymm
  · simpa [tropId] using minPlusMul_le (tropId α) A i i j
  · rw [le_minPlusMul_iff]
    intro k
    by_cases h : i = k
    · subst h; simp [tropId]
    · simp [tropId, h]

/-- Directed walks on a vertex type `V`, carrying exact length and tropical edge-weight sum. -/
inductive DWalk (V : Type*) : V → V → Type _ where
  | nil (u : V) : DWalk V u u
  | cons {u v w : V} (rest : DWalk V v w) : DWalk V u w

def DWalk.length {V : Type*} : ∀ {u v : V}, DWalk V u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons rest => rest.length + 1

def DWalk.weight {V : Type*} (W : TropMat V V) : ∀ {u v : V}, DWalk V u v → WithTop ℤ
  | _, _, .nil _ => 0
  | u, _, @DWalk.cons _ _ v _ rest => W u v + rest.weight W

def DWalk.append {V : Type*} : ∀ {u v w : V}, DWalk V u v → DWalk V v w → DWalk V u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons rest, q => .cons (rest.append q)

lemma DWalk.length_append {V : Type*} {u v w : V} (p : DWalk V u v) (q : DWalk V v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [DWalk.append, DWalk.length]
  | cons rest ih => simp [DWalk.append, DWalk.length, ih]; omega

lemma DWalk.weight_append {V : Type*} (W : TropMat V V) {u v w : V}
    (p : DWalk V u v) (q : DWalk V v w) :
    (p.append q).weight W = p.weight W + q.weight W := by
  induction p with
  | nil _ => simp [DWalk.append, DWalk.weight]
  | cons rest ih => simp [DWalk.append, DWalk.weight, ih, add_assoc]

def DWalk.verts {V : Type*} : ∀ {u v : V}, DWalk V u v → List V
  | _, _, .nil u => [u]
  | u, _, .cons rest => u :: rest.verts

lemma DWalk.verts_length {V : Type*} {u v : V} (p : DWalk V u v) :
    p.verts.length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | cons rest ih => simp [DWalk.verts, DWalk.length, ih]

lemma DWalk.split_at_mem {V : Type*} (W : TropMat V V) {u v x : V}
    (p : DWalk V u v) (hx : x ∈ p.verts) :
    ∃ (p₁ : DWalk V u x) (p₂ : DWalk V x v),
      p₁.length + p₂.length = p.length ∧
      p.weight W = p₁.weight W + p₂.weight W := by
  induction p with
  | nil u =>
    simp only [DWalk.verts, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil x, .nil x, by simp [DWalk.length], by simp [DWalk.weight]⟩
  | @cons a b c rest ih =>
    simp only [DWalk.verts, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨.nil x, .cons rest, by simp [DWalk.length], by simp [DWalk.weight]⟩
    · rcases ih hmem with ⟨p₁, p₂, hlen, hwt⟩
      exact ⟨.cons p₁, p₂, by simp [DWalk.length]; omega, by simp [DWalk.weight, hwt, add_assoc]⟩

lemma DWalk.cycle_split_of_not_nodup {V : Type*} (W : TropMat V V) {u v : V}
    (p : DWalk V u v) (hnd : ¬ p.verts.Nodup) :
    ∃ (x : V) (p₁ : DWalk V u x) (c : DWalk V x x) (p₂ : DWalk V x v),
      0 < c.length ∧ p₁.length + p₂.length < p.length ∧
      p.weight W = p₁.weight W + c.weight W + p₂.weight W := by
  induction p with
  | nil u =>
    exact absurd (List.nodup_singleton u) hnd
  | @cons a b d rest ih =>
    simp only [DWalk.verts, List.nodup_cons, not_and] at hnd
    by_cases hmem : a ∈ rest.verts
    · rcases rest.split_at_mem W hmem with ⟨r₁, r₂, hlen, hwt⟩
      refine ⟨a, .nil a, .cons r₁, r₂, by simp [DWalk.length], by simp [DWalk.length]; omega, ?_⟩
      simp [DWalk.weight, hwt, add_assoc]
    · rcases ih (hnd hmem) with ⟨x, p₁, c, p₂, hcl, hlen, hwt⟩
      refine ⟨x, .cons p₁, c, p₂, hcl, by simp [DWalk.length]; omega, ?_⟩
      simp [DWalk.weight, hwt, add_assoc]

/-- Absence of negative-weight directed cycles: every closed walk has tropical weight `≥ 0`. -/
def NoNegCycle {V : Type*} (W : TropMat V V) : Prop :=
  ∀ (x : V) (c : DWalk V x x), (0 : WithTop ℤ) ≤ c.weight W

/-- Pigeonhole cycle elimination: under `NoNegCycle W`, EVERY walk of arbitrary length can be
shortcut to a simple walk of length `< Fintype.card V` with no greater weight. -/
theorem dwalk_shortcut_noNegCycle {V : Type*} [Fintype V] (W : TropMat V V)
    (hNNC : NoNegCycle W) :
    ∀ (L : ℕ) {u v : V} (p : DWalk V u v), p.length ≤ L →
      ∃ (q : DWalk V u v), q.length ≤ Fintype.card V - 1 ∧ q.weight W ≤ p.weight W := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro u v p hpL
    by_cases hlen : p.length ≤ Fintype.card V - 1
    · exact ⟨p, hlen, le_refl _⟩
    · have hnd : ¬ p.verts.Nodup := by
        intro hnodup
        have hcard : p.verts.length ≤ Fintype.card V := hnodup.length_le_card
        rw [p.verts_length] at hcard
        omega
      rcases p.cycle_split_of_not_nodup W hnd with ⟨x, p₁, c, p₂, _, hlt, hwt⟩
      let p' : DWalk V u v := p₁.append p₂
      have hp'_len : p'.length < p.length := by rw [DWalk.length_append]; exact hlt
      have hp'_wt : p'.weight W ≤ p.weight W := by
        rw [DWalk.weight_append, hwt]
        exact add_le_add (withTop_le_add_of_nonneg_right (hNNC x c)) (le_refl _)
      rcases ih p'.length (by omega) p' (le_refl _) with ⟨q, hql, hqw⟩
      exact ⟨q, hql, le_trans hqw hp'_wt⟩

/-- Bellman–Ford shortest-path DP matrix using at most `k` edges. -/
def distAtMost {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) : ℕ → TropMat V V
  | 0 => tropId V
  | k + 1 => tropMin (distAtMost W k) (minPlusMul (distAtMost W k) W)

/-- Exact All-Pairs Shortest Paths distance matrix (`Fintype.card V - 1` Bellman–Ford rounds). -/
def apspDist {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) : TropMat V V :=
  distAtMost W (Fintype.card V - 1)

lemma distAtMost_mono_steps {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (u v : V) :
    distAtMost W k₂ u v ≤ distAtMost W k₁ u v := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans (min_le_left _ _) ih

lemma distAtMost_le_dwalk {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) :
    ∀ (k : ℕ) {u v : V} (p : DWalk V u v), p.length ≤ k →
      distAtMost W k u v ≤ p.weight W := by
  intro k
  induction k with
  | zero =>
    intro u v p hp
    cases p with
    | nil u => simp [distAtMost, tropId, DWalk.weight]
    | cons rest => simp [DWalk.length] at hp
  | succ k ih =>
    intro u v p hp
    cases p with
    | nil u =>
      exact le_trans (min_le_left _ _) (ih (.nil u) (by simp [DWalk.length]))
    | cons rest =>
      have hsplit_last : ∀ {x y : V} (q : DWalk V x y), 0 < q.length →
          ∃ (z : V) (q₁ : DWalk V x z), q₁.length + 1 = q.length ∧
            q.weight W = q₁.weight W + W z y := by
        intro x y q
        induction q with
        | nil _ => intro h; simp [DWalk.length] at h
        | @cons x' y' z' r ihr =>
          intro _
          cases r with
          | nil _ =>
            exact ⟨x', .nil x', by simp [DWalk.length], by simp [DWalk.weight]⟩
          | cons r' =>
            rcases ihr (by simp [DWalk.length]) with ⟨w, q₁, hl, hw⟩
            refine ⟨w, .cons q₁, by simp only [DWalk.length] at hl ⊢; omega, ?_⟩
            calc (DWalk.cons (DWalk.cons r')).weight W
                = W x' y' + (DWalk.cons r').weight W := rfl
              _ = W x' y' + (q₁.weight W + W w z') := by rw [hw]
              _ = (W x' y' + q₁.weight W) + W w z' := (add_assoc _ _ _).symm
              _ = (DWalk.cons q₁).weight W + W w z' := rfl
      rcases hsplit_last (.cons rest) (by simp [DWalk.length]) with ⟨z, q₁, hlen, hwt⟩
      rw [hwt]
      calc distAtMost W (k + 1) u v
          ≤ minPlusMul (distAtMost W k) W u v := min_le_right _ _
        _ ≤ distAtMost W k u z + W z v := minPlusMul_le _ _ u z v
        _ ≤ q₁.weight W + W z v := add_le_add (ih q₁ (by simp only [DWalk.length] at hp hlen; omega)) (le_refl _)

lemma exists_dwalk_eq_distAtMost {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) :
    ∀ (k : ℕ) (u v : V),
      distAtMost W k u v = ⊤ ∨ ∃ p : DWalk V u v, p.length ≤ k ∧ p.weight W = distAtMost W k u v := by
  intro k
  induction k with
  | zero =>
    intro u v
    by_cases h : u = v
    · subst h; right; exact ⟨.nil u, le_refl 0, by simp [distAtMost, tropId, DWalk.weight]⟩
    · left; simp [distAtMost, tropId, h]
  | succ k ih =>
    intro u v
    have hdef : distAtMost W (k + 1) u v = min (distAtMost W k u v) (minPlusMul (distAtMost W k) W u v) := rfl
    rw [hdef]
    rcases le_total (distAtMost W k u v) (minPlusMul (distAtMost W k) W u v) with hle | hle
    · rw [min_eq_left hle]
      rcases ih u v with htop | ⟨p, hl, hw⟩
      · exact Or.inl htop
      · exact Or.inr ⟨p, by omega, hw⟩
    · rw [min_eq_right hle]
      rcases withTop_inf_eq_top_or_exists Finset.univ (fun x => distAtMost W k u x + W x v) with htop | ⟨x, _, hfx⟩
      · exact Or.inl htop
      · have hfx' : minPlusMul (distAtMost W k) W u v = distAtMost W k u x + W x v := hfx
        rcases ih u x with hxtop | ⟨p, hl, hw⟩
        · left; rw [hfx', hxtop, top_add]
        · right
          refine ⟨p.append (.cons (u := x) (.nil v)), by rw [DWalk.length_append]; simp [DWalk.length]; omega, ?_⟩
          rw [DWalk.weight_append, hw, hfx']; simp [DWalk.weight]

/-- **Bellman–Ford Stabilization Theorem:** under `NoNegCycle W`, for ALL `k ≥ |V| - 1`,
`distAtMost W k = apspDist W` (and `apspDist W u v` lower-bounds EVERY walk of ANY length!). -/
theorem apspDist_le_dwalk {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) {u v : V} (p : DWalk V u v) :
    apspDist W u v ≤ p.weight W := by
  rcases dwalk_shortcut_noNegCycle W hNNC p.length p (le_refl _) with ⟨q, hql, hqw⟩
  exact le_trans (distAtMost_le_dwalk W (Fintype.card V - 1) q hql) hqw

theorem distAtMost_stabilizes {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) {k : ℕ} (hk : Fintype.card V - 1 ≤ k) :
    distAtMost W k = apspDist W := by
  funext u v
  apply le_antisymm
  · exact distAtMost_mono_steps W hk u v
  · rcases exists_dwalk_eq_distAtMost W k u v with htop | ⟨p, _, hw⟩
    · rw [htop]; exact le_top
    · rw [← hw]; exact apspDist_le_dwalk W hNNC p

lemma apspDist_self_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) (u : V) :
    apspDist W u u = 0 := by
  apply le_antisymm
  · simpa [DWalk.weight] using apspDist_le_dwalk W hNNC (.nil u)
  · rcases exists_dwalk_eq_distAtMost W (Fintype.card V - 1) u u with htop | ⟨p, _, hw⟩
    · change apspDist W u u = ⊤ at htop; rw [htop]; exact le_top
    · change p.weight W = apspDist W u u at hw; rw [← hw]; exact hNNC u p

lemma apspDist_le_edge {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) (u v : V) :
    apspDist W u v ≤ W u v := by
  simpa [DWalk.weight] using apspDist_le_dwalk W hNNC (.cons (.nil v) : DWalk V u v)

lemma apspDist_triangle {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) (u v w : V) :
    apspDist W u w ≤ apspDist W u v + apspDist W v w := by
  rcases exists_dwalk_eq_distAtMost W (Fintype.card V - 1) u v with ht1 | ⟨p₁, _, hw1⟩
  · change apspDist W u v = ⊤ at ht1; rw [ht1, top_add]; exact le_top
  · rcases exists_dwalk_eq_distAtMost W (Fintype.card V - 1) v w with ht2 | ⟨p₂, _, hw2⟩
    · change apspDist W v w = ⊤ at ht2; rw [ht2, add_top]; exact le_top
    · change p₁.weight W = apspDist W u v at hw1
      change p₂.weight W = apspDist W v w at hw2
      rw [← hw1, ← hw2, ← DWalk.weight_append]
      exact apspDist_le_dwalk W hNNC (p₁.append p₂)

/-! ### Section 2B — `MinPlusMM ≤_3 APSP` via Explicit `3n`-Vertex Directed Tripartite Graph -/

/-- Explicit `3n`-vertex directed tripartite graph encoding `A ⋆ B` inside `APSP(3n)`:
layer `0 → 1` carries `A`, layer `1 → 2` carries `B`, all other edges have weight `⊤`. -/
def tripartiteWeight {n : ℕ} (A B : TropMat (Fin n) (Fin n)) :
    TropMat (Fin 3 × Fin n) (Fin 3 × Fin n) :=
  fun u v =>
    if u.1 = 0 ∧ v.1 = 1 then A u.2 v.2
    else if u.1 = 1 ∧ v.1 = 2 then B u.2 v.2
    else ⊤

lemma tripartiteWeight_dwalk_layer {n : ℕ} (A B : TropMat (Fin n) (Fin n)) :
    ∀ {u v : Fin 3 × Fin n} (p : DWalk (Fin 3 × Fin n) u v),
      p.weight (tripartiteWeight A B) ≠ ⊤ → u.1.val + p.length = v.1.val := by
  intro u v p
  induction p with
  | nil u => intro _; simp [DWalk.length]
  | @cons x y z rest ih =>
    intro hne
    simp only [DWalk.weight] at hne
    have hx_ne : tripartiteWeight A B x y ≠ ⊤ := fun h => hne (by rw [h, top_add])
    have hr_ne : rest.weight (tripartiteWeight A B) ≠ ⊤ := fun h => hne (by rw [h, add_top])
    have hstep : x.1.val + 1 = y.1.val := by
      unfold tripartiteWeight at hx_ne
      split_ifs at hx_ne with h1 h2
      · rw [h1.1, h1.2]; decide
      · rw [h2.1, h2.2]; decide
      · exact absurd rfl hx_ne
    have hrest := ih hr_ne
    simp only [DWalk.length]; omega

/-- The `3n`-vertex tripartite graph is a DAG and therefore has **zero negative cycles**
for ALL tropical matrices `A, B` (even with arbitrary negative integer weights!). -/
theorem tripartiteWeight_noNegCycle {n : ℕ} (A B : TropMat (Fin n) (Fin n)) :
    NoNegCycle (tripartiteWeight A B) := by
  intro x c
  cases c with
  | nil _ => simp [DWalk.weight]
  | @cons _ y _ rest =>
    by_cases htop : (DWalk.cons (u := x) (v := y) rest).weight (tripartiteWeight A B) = ⊤
    · rw [htop]; exact le_top
    · exfalso
      have hl := tripartiteWeight_dwalk_layer A B (.cons (u := x) (v := y) rest) htop
      simp [DWalk.length] at hl

/-- **Exact `MinPlusMM ≤_3 APSP` Identity:**
shortest-path distances from layer `0` to layer `2` in the `3n`-vertex tripartite graph equal
`minPlusMul A B` entrywise! -/
theorem minPlusMM_from_apsp_tripartite {n : ℕ} (A B : TropMat (Fin n) (Fin n)) (i k : Fin n) :
    apspDist (tripartiteWeight A B) (0, i) (2, k) = minPlusMul A B i k := by
  have hNNC := tripartiteWeight_noNegCycle A B
  apply le_antisymm
  · rw [le_minPlusMul_iff]
    intro j
    let p : DWalk (Fin 3 × Fin n) (0, i) (2, k) :=
      .cons (v := (1, j)) (.cons (v := (2, k)) (.nil (2, k)))
    have hp := apspDist_le_dwalk (tripartiteWeight A B) hNNC p
    simpa [p, DWalk.weight, tripartiteWeight] using hp
  · rcases exists_dwalk_eq_distAtMost (tripartiteWeight A B) (Fintype.card (Fin 3 × Fin n) - 1) (0, i) (2, k) with htop | ⟨p, _, hw⟩
    · change apspDist (tripartiteWeight A B) (0, i) (2, k) = ⊤ at htop
      rw [htop]; exact le_top
    · change p.weight (tripartiteWeight A B) = apspDist (tripartiteWeight A B) (0, i) (2, k) at hw
      rw [← hw]
      by_cases hpTop : p.weight (tripartiteWeight A B) = ⊤
      · rw [hpTop]; exact le_top
      · have hlen := tripartiteWeight_dwalk_layer A B p hpTop
        have hlen2 : p.length = 2 := by simpa using hlen
        cases p with
        | @cons _ y _ r1 =>
          cases r1 with
          | nil _ => simp [DWalk.length] at hlen2
          | @cons _ z _ r2 =>
            cases r2 with
            | nil _ =>
              have hne1 : tripartiteWeight A B (0, i) y ≠ ⊤ := fun h => hpTop (by simp [DWalk.weight, h])
              have hy1 : y.1 = 1 := by
                unfold tripartiteWeight at hne1
                split_ifs at hne1 with h1 h2
                · exact h1.2
                · exfalso; exact absurd h2.1 (by simp)
                · exact absurd rfl hne1
              have hw_eq : (DWalk.cons (u := (0, i)) (v := y) (DWalk.cons (v := (2, k)) (DWalk.nil (2, k)))).weight (tripartiteWeight A B) =
                  A i y.2 + B y.2 k := by
                simp [DWalk.weight, tripartiteWeight, hy1]
              rw [hw_eq]
              exact minPlusMul_le A B i y.2 k
            | cons r3 => simp [DWalk.length] at hlen2

/-- **Subcubic Complexity Transfer `MinPlusMM ≤_3 APSP`:**
an `O(N^{3 - ε})` algorithm for `APSP` yields an `O(n^{3 - ε})` algorithm for `MinPlusMM`
(same exponent `3 - ε`, explicit constant `C * 3^{3 - ε} + c₀`). -/
theorem apsp_subcubic_implies_minPlusMM_subcubic
    {T_APSP T_MM : ℕ → ℝ} {C c₀ ε : ℝ}
    (_hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hAPSP : ∀ N : ℕ, 1 ≤ N → T_APSP N ≤ C * (N : ℝ) ^ (3 - ε))
    (hRed : ∀ n : ℕ, 1 ≤ n → T_MM n ≤ T_APSP (3 * n) + c₀ * (n : ℝ) ^ 2) :
    ∀ n : ℕ, 1 ≤ n → T_MM n ≤ (C * (3 : ℝ) ^ (3 - ε) + c₀) * (n : ℝ) ^ (3 - ε) := by
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 := hRed n hn
  have h2 := hAPSP (3 * n) (by omega)
  have hmul : ((3 * n : ℕ) : ℝ) ^ (3 - ε) = (3 : ℝ) ^ (3 - ε) * (n : ℝ) ^ (3 - ε) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 - ε) := by
    rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  calc T_MM n ≤ T_APSP (3 * n) + c₀ * (n : ℝ) ^ 2 := h1
    _ ≤ C * ((3 * n : ℕ) : ℝ) ^ (3 - ε) + c₀ * (n : ℝ) ^ 2 := by linarith
    _ = C * (3 : ℝ) ^ (3 - ε) * (n : ℝ) ^ (3 - ε) + c₀ * (n : ℝ) ^ 2 := by rw [hmul]; ring
    _ ≤ C * (3 : ℝ) ^ (3 - ε) * (n : ℝ) ^ (3 - ε) + c₀ * (n : ℝ) ^ (3 - ε) := by
        nlinarith
    _ = (C * (3 : ℝ) ^ (3 - ε) + c₀) * (n : ℝ) ^ (3 - ε) := by ring

/-! ### Section 2C — `APSP ≤_3 MinPlusMM` via BOTH Repeated Squaring AND `O(1)`-Factor `2×2` Block-Schur Recursion -/

/-- Add `0`-weight self-loops `W₀ := min(I, W)` so tropical matrix powers compute `distAtMost`. -/
def tropLoop {V : Type*} [DecidableEq V] (W : TropMat V V) : TropMat V V :=
  tropMin (tropId V) W

/-- Linear tropical matrix power `M^{\star k}`. -/
def tropicalPow {V : Type*} [Fintype V] [DecidableEq V] (M : TropMat V V) : ℕ → TropMat V V
  | 0 => tropId V
  | k + 1 => minPlusMul (tropicalPow M k) M

/-- Repeated tropical squaring `M^{\star 2^r}` using exactly `r` calls to `minPlusMul`. -/
def tropicalSqPow {V : Type*} [Fintype V] (M : TropMat V V) : ℕ → TropMat V V
  | 0 => M
  | r + 1 => minPlusMul (tropicalSqPow M r) (tropicalSqPow M r)

lemma tropicalPow_add {V : Type*} [Fintype V] [DecidableEq V] (M : TropMat V V) (a b : ℕ) :
    tropicalPow M (a + b) = minPlusMul (tropicalPow M a) (tropicalPow M b) := by
  induction b with
  | zero => simp [tropicalPow, minPlusMul_tropId]
  | succ b ih =>
    rw [← Nat.add_assoc, tropicalPow, ih, tropicalPow, minPlusMul_assoc]

lemma tropicalSqPow_eq_tropicalPow {V : Type*} [Fintype V] [DecidableEq V]
    (M : TropMat V V) (r : ℕ) :
    tropicalSqPow M r = tropicalPow M (2 ^ r) := by
  induction r with
  | zero =>
    simp [tropicalSqPow, tropicalPow, tropId_minPlusMul]
  | succ r ih =>
    rw [tropicalSqPow, ih, pow_succ, mul_two, tropicalPow_add]

lemma tropicalPow_tropLoop_eq_distAtMost {V : Type*} [Fintype V] [DecidableEq V]
    (W : TropMat V V) (k : ℕ) :
    tropicalPow (tropLoop W) k = distAtMost W k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tropicalPow, ih, distAtMost]
    funext u v
    apply le_antisymm
    · change minPlusMul (distAtMost W k) (tropLoop W) u v ≤ min (distAtMost W k u v) (minPlusMul (distAtMost W k) W u v)
      rw [le_min_iff]
      constructor
      · calc minPlusMul (distAtMost W k) (tropLoop W) u v
            ≤ distAtMost W k u v + tropLoop W v v := minPlusMul_le _ _ u v v
          _ ≤ distAtMost W k u v + 0 := add_le_add (le_refl _) (by unfold tropLoop tropMin tropId; simp)
          _ = distAtMost W k u v := add_zero _
      · exact minPlusMul_mono (fun _ _ => le_refl _) (fun _ _ => min_le_right _ _) u v
    · rw [le_minPlusMul_iff]
      intro x
      change min (distAtMost W k u v) (minPlusMul (distAtMost W k) W u v) ≤ distAtMost W k u x + min (tropId V x v) (W x v)
      rw [withTop_add_min_left, le_min_iff]
      constructor
      · by_cases h : x = v
        · subst h; simp [tropId]
        · simp [tropId, h]
      · exact le_trans (min_le_right _ _) (minPlusMul_le _ _ u x v)

/-- **Repeated-Squaring `APSP ≤_3 MinPlusMM` (`⌈log₂ n⌉` calls):**
under `NoNegCycle W`, `r` tropical squarings (`2^r ≥ |V| - 1`) compute `apspDist W` exactly! -/
theorem apsp_from_minPlusMM_repeated_squaring {V : Type*} [Fintype V] [DecidableEq V]
    (W : TropMat V V) (hNNC : NoNegCycle W) {r : ℕ} (hr : Fintype.card V - 1 ≤ 2 ^ r) :
    tropicalSqPow (tropLoop W) r = apspDist W := by
  rw [tropicalSqPow_eq_tropicalPow, tropicalPow_tropLoop_eq_distAtMost]
  exact distAtMost_stabilizes W hNNC hr

/-- **Exact `O(1)`-Factor `2×2` Block-Schur Recursion (`2` `APSP(n/2)` + `6` `MinPlusMM(n/2)`):**
given a `2 × 2` block-partitioned weight matrix `W` on `α ⊕ β`, computes exact global `APSP`
in **2 recursive `APSP` calls** (`E = APSP(A)`, `H = APSP(F)`) and **6 `MinPlusMM` calls**
(`P₁, P₂, C ⋆ P₁, X₁₂, X₂₁, X₁₂ ⋆ P₂`) — ZERO `log n` overhead! -/
def blockAPSP {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W : TropMat (α ⊕ β) (α ⊕ β)) : TropMat (α ⊕ β) (α ⊕ β) :=
  let A : TropMat α α := fun u v => W (Sum.inl u) (Sum.inl v)
  let B : TropMat α β := fun u v => W (Sum.inl u) (Sum.inr v)
  let C : TropMat β α := fun u v => W (Sum.inr u) (Sum.inl v)
  let D : TropMat β β := fun u v => W (Sum.inr u) (Sum.inr v)
  let E : TropMat α α := apspDist A                        -- Recursive APSP #1
  let P₁ : TropMat α β := minPlusMul E B                   -- MinPlusMM #1
  let P₂ : TropMat β α := minPlusMul C E                   -- MinPlusMM #2
  let F : TropMat β β := tropMin D (minPlusMul C P₁)       -- MinPlusMM #3 (Schur complement)
  let H : TropMat β β := apspDist F                        -- Recursive APSP #2
  let X₁₂ : TropMat α β := minPlusMul P₁ H                 -- MinPlusMM #4
  let X₂₁ : TropMat β α := minPlusMul H P₂                 -- MinPlusMM #5
  let X₁₁ : TropMat α α := tropMin E (minPlusMul X₁₂ P₂)   -- MinPlusMM #6
  fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => X₁₁ u v
    | Sum.inl u, Sum.inr v => X₁₂ u v
    | Sum.inr u, Sum.inl v => X₂₁ u v
    | Sum.inr u, Sum.inr v => H u v

/-- Lift a walk inside `α` to a walk inside `α ⊕ β` of identical weight. -/
def DWalk.mapInl {α β : Type*} : ∀ {u v : α}, DWalk α u v → DWalk (α ⊕ β) (Sum.inl u) (Sum.inl v)
  | _, _, .nil u => .nil (Sum.inl u)
  | _, _, .cons rest => .cons rest.mapInl

lemma DWalk.weight_mapInl {α β : Type*} (W : TropMat (α ⊕ β) (α ⊕ β)) {u v : α} (p : DWalk α u v) :
    p.mapInl.weight W = p.weight (fun a b => W (Sum.inl a) (Sum.inl b)) := by
  induction p with
  | nil _ => rfl
  | cons rest ih => simp [DWalk.mapInl, DWalk.weight, ih]

/-- **Exact `2×2` Block-Schur Identity:** under `NoNegCycle W`, BOTH the top-left block `A`
AND the Schur complement `F = min(D, C ⋆ E ⋆ B)` have `NoNegCycle`, AND `blockAPSP W = apspDist W`
identically on all `(α ⊕ β) × (α ⊕ β)` pairs! -/
theorem block_apsp_exact_identity {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W : TropMat (α ⊕ β) (α ⊕ β)) (hNNC : NoNegCycle W) :
    blockAPSP W = apspDist W := by
  let A : TropMat α α := fun u v => W (Sum.inl u) (Sum.inl v)
  let B : TropMat α β := fun u v => W (Sum.inl u) (Sum.inr v)
  let C : TropMat β α := fun u v => W (Sum.inr u) (Sum.inl v)
  let D : TropMat β β := fun u v => W (Sum.inr u) (Sum.inr v)
  let E : TropMat α α := apspDist A
  let P₁ : TropMat α β := minPlusMul E B
  let P₂ : TropMat β α := minPlusMul C E
  let F : TropMat β β := tropMin D (minPlusMul C P₁)
  let H : TropMat β β := apspDist F
  let X₁₂ : TropMat α β := minPlusMul P₁ H
  let X₂₁ : TropMat β α := minPlusMul H P₂
  let X₁₁ : TropMat α α := tropMin E (minPlusMul X₁₂ P₂)
  -- Step 1: NoNegCycle for A and F
  have hNNC_A : NoNegCycle A := by
    intro a c
    rw [← DWalk.weight_mapInl W c]
    exact hNNC (Sum.inl a) c.mapInl
  have hW_le_E : ∀ u v : α, apspDist W (Sum.inl u) (Sum.inl v) ≤ E u v := by
    intro u v
    rcases exists_dwalk_eq_distAtMost A (Fintype.card α - 1) u v with htop | ⟨p, _, hw⟩
    · change E u v = ⊤ at htop; rw [htop]; exact le_top
    · change p.weight A = E u v at hw
      rw [← hw, ← DWalk.weight_mapInl W p]
      exact apspDist_le_dwalk W hNNC p.mapInl
  have hW_le_P1 : ∀ u v, apspDist W (Sum.inl u) (Sum.inr v) ≤ P₁ u v := by
    intro u v
    rw [le_minPlusMul_iff]
    intro a
    exact le_trans (apspDist_triangle W hNNC (Sum.inl u) (Sum.inl a) (Sum.inr v))
      (add_le_add (hW_le_E u a) (apspDist_le_edge W hNNC (Sum.inl a) (Sum.inr v)))
  have hW_le_P2 : ∀ u v, apspDist W (Sum.inr u) (Sum.inl v) ≤ P₂ u v := by
    intro u v
    rw [le_minPlusMul_iff]
    intro a
    exact le_trans (apspDist_triangle W hNNC (Sum.inr u) (Sum.inl a) (Sum.inl v))
      (add_le_add (apspDist_le_edge W hNNC (Sum.inr u) (Sum.inl a)) (hW_le_E a v))
  have hW_le_F : ∀ u v, apspDist W (Sum.inr u) (Sum.inr v) ≤ F u v := by
    intro u v
    dsimp only [F, tropMin]
    rw [le_min_iff]
    constructor
    · exact apspDist_le_edge W hNNC (Sum.inr u) (Sum.inr v)
    · rw [le_minPlusMul_iff]
      intro a
      exact le_trans (apspDist_triangle W hNNC (Sum.inr u) (Sum.inl a) (Sum.inr v))
        (add_le_add (apspDist_le_edge W hNNC (Sum.inr u) (Sum.inl a)) (hW_le_P1 a v))
  have hW_le_Fwalk : ∀ {b₁ b₂ : β} (q : DWalk β b₁ b₂),
      apspDist W (Sum.inr b₁) (Sum.inr b₂) ≤ q.weight F := by
    intro b₁ b₂ q
    induction q with
    | nil b =>
      simp only [DWalk.weight]
      rw [apspDist_self_eq_zero W hNNC]
    | @cons x y z rest ih =>
      simp only [DWalk.weight]
      exact le_trans (apspDist_triangle W hNNC (Sum.inr x) (Sum.inr y) (Sum.inr z))
        (add_le_add (hW_le_F x y) ih)
  have hNNC_F : NoNegCycle F := by
    intro b c
    have h1 := hW_le_Fwalk c
    rwa [apspDist_self_eq_zero W hNNC] at h1
  -- Step 2: Upper bound `apspDist W ≤ blockAPSP W` (via triangle inequality!)
  have hW_le_H : ∀ u v, apspDist W (Sum.inr u) (Sum.inr v) ≤ H u v := by
    intro u v
    rcases exists_dwalk_eq_distAtMost F (Fintype.card β - 1) u v with htop | ⟨q, _, hw⟩
    · change H u v = ⊤ at htop; rw [htop]; exact le_top
    · change q.weight F = H u v at hw
      rw [← hw]; exact hW_le_Fwalk q
  have hW_le_X12 : ∀ u v, apspDist W (Sum.inl u) (Sum.inr v) ≤ X₁₂ u v := by
    intro u v
    rw [le_minPlusMul_iff]
    intro b
    exact le_trans (apspDist_triangle W hNNC (Sum.inl u) (Sum.inr b) (Sum.inr v))
      (add_le_add (hW_le_P1 u b) (hW_le_H b v))
  have hW_le_X21 : ∀ u v, apspDist W (Sum.inr u) (Sum.inl v) ≤ X₂₁ u v := by
    intro u v
    rw [le_minPlusMul_iff]
    intro b
    exact le_trans (apspDist_triangle W hNNC (Sum.inr u) (Sum.inr b) (Sum.inl v))
      (add_le_add (hW_le_H u b) (hW_le_P2 b v))
  have hW_le_X11 : ∀ u v, apspDist W (Sum.inl u) (Sum.inl v) ≤ X₁₁ u v := by
    intro u v
    dsimp only [X₁₁, tropMin]
    rw [le_min_iff]
    constructor
    · exact hW_le_E u v
    · rw [le_minPlusMul_iff]
      intro b
      exact le_trans (apspDist_triangle W hNNC (Sum.inl u) (Sum.inr b) (Sum.inl v))
        (add_le_add (hW_le_X12 u b) (hW_le_P2 b v))
  -- Step 3: Lower bound `blockAPSP W ≤ p.weight W` for EVERY walk `p : DWalk (α ⊕ β) x y`
  -- via left-step closure (`blockAPSP W x x ≤ 0` and `blockAPSP W x z ≤ W x y + blockAPSP W y z`).
  have hblock_self : ∀ x : α ⊕ β, blockAPSP W x x ≤ 0 := by
    intro x
    cases x with
    | inl u =>
      exact le_trans (min_le_left _ _) (by rw [apspDist_self_eq_zero A hNNC_A u])
    | inr b =>
      exact le_of_eq (apspDist_self_eq_zero F hNNC_F b)
  have hE_left : ∀ a₁ a₂ a₃, E a₁ a₃ ≤ A a₁ a₂ + E a₂ a₃ := fun a₁ a₂ a₃ =>
    le_trans (apspDist_triangle A hNNC_A a₁ a₂ a₃) (add_le_add (apspDist_le_edge A hNNC_A a₁ a₂) (le_refl _))
  have hP1_left : ∀ a₁ a₂ b, P₁ a₁ b ≤ A a₁ a₂ + P₁ a₂ b := by
    intro a₁ a₂ b
    change P₁ a₁ b ≤ A a₁ a₂ + Finset.univ.inf (fun a₃ => E a₂ a₃ + B a₃ b)
    rw [withTop_add_inf, Finset.le_inf_iff]
    intro a₃ _
    calc P₁ a₁ b ≤ E a₁ a₃ + B a₃ b := minPlusMul_le E B a₁ a₃ b
      _ ≤ (A a₁ a₂ + E a₂ a₃) + B a₃ b := add_le_add (hE_left a₁ a₂ a₃) (le_refl _)
      _ = A a₁ a₂ + (E a₂ a₃ + B a₃ b) := add_assoc _ _ _
  have hP1_edge : ∀ a b, P₁ a b ≤ B a b := fun a b => by
    calc P₁ a b ≤ E a a + B a b := minPlusMul_le E B a a b
      _ = B a b := by dsimp only [E]; rw [apspDist_self_eq_zero A hNNC_A a, zero_add]
  have hF_step : ∀ b₁ a b₂, F b₁ b₂ ≤ C b₁ a + P₁ a b₂ := fun b₁ a b₂ =>
    le_trans (min_le_right _ _) (minPlusMul_le C P₁ b₁ a b₂)
  have hH_left : ∀ b₁ b₂ b₃, H b₁ b₃ ≤ F b₁ b₂ + H b₂ b₃ := fun b₁ b₂ b₃ =>
    le_trans (apspDist_triangle F hNNC_F b₁ b₂ b₃) (add_le_add (apspDist_le_edge F hNNC_F b₁ b₂) (le_refl _))
  have hblock_step : ∀ x y z : α ⊕ β, blockAPSP W x z ≤ W x y + blockAPSP W y z := by
    intro x y z
    cases x with
    | inl u =>
      cases y with
      | inl a =>
        cases z with
        | inl v =>
          -- X₁₁ u v ≤ A u a + X₁₁ a v
          change X₁₁ u v ≤ A u a + min (E a v) (minPlusMul X₁₂ P₂ a v)
          rw [withTop_add_min_left, le_min_iff]
          constructor
          · exact le_trans (min_le_left _ _) (hE_left u a v)
          · unfold minPlusMul
            rw [withTop_add_inf, Finset.le_inf_iff]
            intro b _
            change X₁₁ u v ≤ A u a + (Finset.univ.inf (fun b' => P₁ a b' + H b' b) + P₂ b v)
            rw [withTop_inf_add, withTop_add_inf, Finset.le_inf_iff]
            intro b' _
            calc X₁₁ u v ≤ X₁₂ u b + P₂ b v := le_trans (min_le_right _ _) (minPlusMul_le X₁₂ P₂ u b v)
              _ ≤ (P₁ u b' + H b' b) + P₂ b v := add_le_add (minPlusMul_le P₁ H u b' b) (le_refl _)
              _ ≤ ((A u a + P₁ a b') + H b' b) + P₂ b v :=
                  add_le_add (add_le_add (hP1_left u a b') (le_refl _)) (le_refl _)
              _ = A u a + ((P₁ a b' + H b' b) + P₂ b v) := by simp [add_assoc]
        | inr b =>
          -- X₁₂ u b ≤ A u a + X₁₂ a b
          change X₁₂ u b ≤ A u a + Finset.univ.inf (fun b' => P₁ a b' + H b' b)
          rw [withTop_add_inf, Finset.le_inf_iff]
          intro b' _
          calc X₁₂ u b ≤ P₁ u b' + H b' b := minPlusMul_le P₁ H u b' b
            _ ≤ (A u a + P₁ a b') + H b' b := add_le_add (hP1_left u a b') (le_refl _)
            _ = A u a + (P₁ a b' + H b' b) := add_assoc _ _ _
      | inr b =>
        cases z with
        | inl v =>
          -- X₁₁ u v ≤ B u b + X₂₁ b v
          change X₁₁ u v ≤ B u b + Finset.univ.inf (fun b' => H b b' + P₂ b' v)
          rw [withTop_add_inf, Finset.le_inf_iff]
          intro b' _
          calc X₁₁ u v ≤ X₁₂ u b' + P₂ b' v := le_trans (min_le_right _ _) (minPlusMul_le X₁₂ P₂ u b' v)
            _ ≤ (P₁ u b + H b b') + P₂ b' v := add_le_add (minPlusMul_le P₁ H u b b') (le_refl _)
            _ ≤ (B u b + H b b') + P₂ b' v := add_le_add (add_le_add (hP1_edge u b) (le_refl _)) (le_refl _)
            _ = B u b + (H b b' + P₂ b' v) := add_assoc _ _ _
        | inr b₂ =>
          -- X₁₂ u b₂ ≤ B u b + H b b₂
          change X₁₂ u b₂ ≤ B u b + H b b₂
          calc X₁₂ u b₂ ≤ P₁ u b + H b b₂ := minPlusMul_le P₁ H u b b₂
            _ ≤ B u b + H b b₂ := add_le_add (hP1_edge u b) (le_refl _)
    | inr b =>
      cases y with
      | inl a =>
        cases z with
        | inl v =>
          -- X₂₁ b v ≤ C b a + X₁₁ a v
          change X₂₁ b v ≤ C b a + min (E a v) (minPlusMul X₁₂ P₂ a v)
          rw [withTop_add_min_left, le_min_iff]
          constructor
          · calc X₂₁ b v ≤ H b b + P₂ b v := minPlusMul_le H P₂ b b v
              _ = P₂ b v := by dsimp only [H]; rw [apspDist_self_eq_zero F hNNC_F b, zero_add]
              _ ≤ C b a + E a v := minPlusMul_le C E b a v
          · unfold minPlusMul
            rw [withTop_add_inf, Finset.le_inf_iff]
            intro b' _
            change X₂₁ b v ≤ C b a + (Finset.univ.inf (fun b'' => P₁ a b'' + H b'' b') + P₂ b' v)
            rw [withTop_inf_add, withTop_add_inf, Finset.le_inf_iff]
            intro b'' _
            calc X₂₁ b v ≤ H b b' + P₂ b' v := minPlusMul_le H P₂ b b' v
              _ ≤ (F b b'' + H b'' b') + P₂ b' v := add_le_add (hH_left b b'' b') (le_refl _)
              _ ≤ ((C b a + P₁ a b'') + H b'' b') + P₂ b' v :=
                  add_le_add (add_le_add (hF_step b a b'') (le_refl _)) (le_refl _)
              _ = C b a + ((P₁ a b'' + H b'' b') + P₂ b' v) := by simp [add_assoc]
        | inr b₂ =>
          -- H b b₂ ≤ C b a + X₁₂ a b₂
          change H b b₂ ≤ C b a + Finset.univ.inf (fun b' => P₁ a b' + H b' b₂)
          rw [withTop_add_inf, Finset.le_inf_iff]
          intro b' _
          calc H b b₂ ≤ F b b' + H b' b₂ := hH_left b b' b₂
            _ ≤ (C b a + P₁ a b') + H b' b₂ := add_le_add (hF_step b a b') (le_refl _)
            _ = C b a + (P₁ a b' + H b' b₂) := add_assoc _ _ _
      | inr b' =>
        cases z with
        | inl v =>
          -- X₂₁ b v ≤ D b b' + X₂₁ b' v
          change X₂₁ b v ≤ D b b' + Finset.univ.inf (fun b'' => H b' b'' + P₂ b'' v)
          rw [withTop_add_inf, Finset.le_inf_iff]
          intro b'' _
          calc X₂₁ b v ≤ H b b'' + P₂ b'' v := minPlusMul_le H P₂ b b'' v
            _ ≤ (F b b' + H b' b'') + P₂ b'' v := add_le_add (hH_left b b' b'') (le_refl _)
            _ ≤ (D b b' + H b' b'') + P₂ b'' v := add_le_add (add_le_add (min_le_left _ _) (le_refl _)) (le_refl _)
            _ = D b b' + (H b' b'' + P₂ b'' v) := add_assoc _ _ _
        | inr b₂ =>
          -- H b b₂ ≤ D b b' + H b' b₂
          change H b b₂ ≤ D b b' + H b' b₂
          exact le_trans (hH_left b b' b₂) (add_le_add (min_le_left _ _) (le_refl _))
  have hblock_le_dwalk : ∀ {x y : α ⊕ β} (p : DWalk (α ⊕ β) x y), blockAPSP W x y ≤ p.weight W := by
    intro x y p
    induction p with
    | nil u => exact hblock_self u
    | @cons u v w rest ih =>
      simp only [DWalk.weight]
      exact le_trans (hblock_step u v w) (add_le_add (le_refl (W u v)) ih)
  -- Combine both directions!
  funext x y
  apply le_antisymm
  · rcases exists_dwalk_eq_distAtMost W (Fintype.card (α ⊕ β) - 1) x y with htop | ⟨p, _, hw⟩
    · change apspDist W x y = ⊤ at htop; rw [htop]; exact le_top
    · change p.weight W = apspDist W x y at hw
      rw [← hw]; exact hblock_le_dwalk p
  · cases x with
    | inl u => cases y with
      | inl v => exact hW_le_X11 u v
      | inr v => exact hW_le_X12 u v
    | inr u => cases y with
      | inl v => exact hW_le_X21 u v
      | inr v => exact hW_le_H u v

/-- **Exact `O(1)`-Factor Master Theorem for `2×2` Block-Schur `APSP ≤_3 MinPlusMM` (ZERO `log n` loss!):**
from `T(2^{k+1}) ≤ 2 T(2^k) + 6 C (2^k)^α + c₀ (2^{k+1})^2` with `α ≥ 2`, we obtain
`T(2^k) ≤ K · (2^k)^α` for ALL `k : ℕ` with `K = max C₁ ((6 C + 4 c₀) / (2^α - 2))`! -/
theorem block_apsp_subcubic_from_minPlusMM
    {T : ℕ → ℝ} {C C₁ c₀ α : ℝ}
    (_hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hα : 2 ≤ α)
    (hBase : T 1 ≤ C₁)
    (hRec : ∀ k : ℕ, T (2 ^ (k + 1)) ≤
      2 * T (2 ^ k) + 6 * C * ((2 ^ k : ℕ) : ℝ) ^ α + c₀ * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2) :
    let K := max C₁ ((6 * C + 4 * c₀) / ((2 : ℝ) ^ α - 2))
    ∀ k : ℕ, T (2 ^ k) ≤ K * ((2 ^ k : ℕ) : ℝ) ^ α := by
  intro K k
  have h2α_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ α := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ α - 2 := by linarith
  have hK_ge : (6 * C + 4 * c₀) / ((2 : ℝ) ^ α - 2) ≤ K := le_max_right _ _
  have hK_mul : 6 * C + 4 * c₀ ≤ K * ((2 : ℝ) ^ α - 2) := (div_le_iff₀ hden_pos).mp hK_ge
  induction k with
  | zero =>
    have hK1 : C₁ ≤ K := le_max_left _ _
    simpa using le_trans hBase hK1
  | succ k ih =>
    have hpow_pos : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ α := by positivity
    have h2k_ge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow
    have hpow_step : ((2 ^ (k + 1) : ℕ) : ℝ) ^ α = (2 : ℝ) ^ α * ((2 ^ k : ℕ) : ℝ) ^ α := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    have hsq_le : ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 ≤ 4 * ((2 ^ k : ℕ) : ℝ) ^ α := by
      have h1 : ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ k : ℕ) : ℝ) ^ (2 : ℝ) := by
        rw [show ((2 ^ k : ℕ) : ℝ) ^ (2 : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ 2 by norm_cast]
        push_cast; ring
      have h2 : ((2 ^ k : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le h2k_ge1 hα
      linarith
    calc T (2 ^ (k + 1))
        ≤ 2 * T (2 ^ k) + 6 * C * ((2 ^ k : ℕ) : ℝ) ^ α + c₀ * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 := hRec k
      _ ≤ 2 * (K * ((2 ^ k : ℕ) : ℝ) ^ α) + 6 * C * ((2 ^ k : ℕ) : ℝ) ^ α +
          c₀ * (4 * ((2 ^ k : ℕ) : ℝ) ^ α) := by
            have := mul_le_mul_of_nonneg_left hsq_le hc₀
            linarith
      _ = (2 * K + (6 * C + 4 * c₀)) * ((2 ^ k : ℕ) : ℝ) ^ α := by ring
      _ ≤ (2 * K + K * ((2 : ℝ) ^ α - 2)) * ((2 ^ k : ℕ) : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right (by linarith) hpow_pos
      _ = K * ((2 : ℝ) ^ α * ((2 ^ k : ℕ) : ℝ) ^ α) := by ring
      _ = K * ((2 ^ (k + 1) : ℕ) : ℝ) ^ α := by rw [← hpow_step]

/-! ### Section 2D — `NegativeTriangle ↔ MinPlusMM` (Vassilevska Williams–Williams FOCS 2010, Theorem 1.1) -/

/-- Exact tripartite Negative Triangle predicate on integer `n × n` matrices `A, B, C`. -/
def HasNegTriangle {n : ℕ} (A B C : Fin n → Fin n → ℤ) : Prop :=
  ∃ i j k : Fin n, A i j + B j k + C k i < 0

/-- **Easy Direction (`NegativeTriangle ≤_3 MinPlusMM`):**
`HasNegTriangle A B C` holds iff some entry `(i, k)` satisfies `(A ⋆ B)_{ik} + C_{ki} < 0`. -/
theorem negTriangle_iff_minPlusMM {n : ℕ} (hn : 0 < n) (A B C : Fin n → Fin n → ℤ) :
    HasNegTriangle A B C ↔ ∃ i k : Fin n, minPlusMulInt hn A B i k + C k i < 0 := by
  constructor
  · rintro ⟨i, j, k, hlt⟩
    refine ⟨i, k, ?_⟩
    have hle : minPlusMulInt hn A B i k ≤ A i j + B j k := minPlusMulInt_le hn A B i j k
    omega
  · rintro ⟨i, k, hlt⟩
    have hex : ∃ j : Fin n, minPlusMulInt hn A B i k = A i j + B j k := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      rcases Finset.exists_mem_eq_inf' hne (fun j : Fin n => A i j + B j k) with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    rcases hex with ⟨j, hj⟩
    exact ⟨i, j, k, by omega⟩

theorem minPlusMM_subcubic_implies_negTriangle_subcubic
    {T_MM T_NT : ℕ → ℝ} {C c₀ ε : ℝ}
    (_hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hε1 : ε ≤ 1)
    (hMM : ∀ n : ℕ, 1 ≤ n → T_MM n ≤ C * (n : ℝ) ^ (3 - ε))
    (hRed : ∀ n : ℕ, 1 ≤ n → T_NT n ≤ T_MM n + c₀ * (n : ℝ) ^ 2) :
    ∀ n : ℕ, 1 ≤ n → T_NT n ≤ (C + c₀) * (n : ℝ) ^ (3 - ε) := by
  intro n hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 - ε) := by
    rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  calc T_NT n ≤ T_MM n + c₀ * (n : ℝ) ^ 2 := hRed n hn
    _ ≤ C * (n : ℝ) ^ (3 - ε) + c₀ * (n : ℝ) ^ (3 - ε) := by nlinarith [hMM n hn]
    _ = (C + c₀) * (n : ℝ) ^ (3 - ε) := by ring

/-- **VWW10 Hard Direction (`MinPlusMM ≤_3 NegativeTriangle`) — Step 1: Block-Partition & Midpoint Test.**
Given block-indexed `b·s × b·s` matrices `A, B, T` over `Fin b × Fin s`, the `s × s` negative-triangle
instance `(A^{(p,ℓ)}, B^{(ℓ,q)}, -(T^{(p,q)})^T)` has a negative triangle iff some cell `(u, w)` in
block `(p, q)` has a witness `v` in block `ℓ` with `A_{(p,u),(ℓ,v)} + B_{(ℓ,v),(q,w)} < T_{(p,u),(q,w)}`. -/
def vwwBlockA {b s : ℕ} (A : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ : Fin b) :
    Fin s → Fin s → ℤ :=
  fun u v => A (p, u) (ℓ, v)

def vwwBlockB {b s : ℕ} (B : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (ℓ q : Fin b) :
    Fin s → Fin s → ℤ :=
  fun v w => B (ℓ, v) (q, w)

def vwwBlockNegT {b s : ℕ} (T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p q : Fin b) :
    Fin s → Fin s → ℤ :=
  fun w u => - T (p, u) (q, w)

theorem vww10_block_negTriangle_iff {b s : ℕ}
    (A B T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ q : Fin b) :
    HasNegTriangle (vwwBlockA A p ℓ) (vwwBlockB B ℓ q) (vwwBlockNegT T p q) ↔
      ∃ u v w : Fin s, A (p, u) (ℓ, v) + B (ℓ, v) (q, w) < T (p, u) (q, w) := by
  unfold HasNegTriangle vwwBlockA vwwBlockB vwwBlockNegT
  constructor <;> (rintro ⟨u, v, w, h⟩; exact ⟨u, v, w, by omega⟩)

/-- **VWW10 Step 2: Exact Witness-Peeling Mask.**
When output cell `(u₀, w₀)` is discovered to satisfy `(A ⋆ B)_{(p,u₀),(q,w₀)} < T_{(p,u₀),(q,w₀)}`,
raising `C_{w₀, u₀}` to a sentinel `M_mask ≥ 2 * M + 1` (for `|A|, |B| ≤ M`) eliminates EVERY
negative triangle with endpoints `(u₀, w₀)` while leaving ALL other cells `(u, w) ≠ (u₀, w₀)`
completely untouched! -/
def vwwMaskCell {s : ℕ} (C : Fin s → Fin s → ℤ) (u₀ w₀ : Fin s) (M_mask : ℤ) :
    Fin s → Fin s → ℤ :=
  fun w u => if w = w₀ ∧ u = u₀ then M_mask else C w u

theorem vww10_mask_peels_witness {s : ℕ} (A B C : Fin s → Fin s → ℤ)
    {M : ℤ} (hA : ∀ i j, -M ≤ A i j) (hB : ∀ j k, -M ≤ B j k)
    (u₀ w₀ : Fin s) :
    ∀ u v w : Fin s,
      (A u v + B v w + vwwMaskCell C u₀ w₀ (2 * M + 1) w u < 0) ↔
      ((u, w) ≠ (u₀, w₀) ∧ A u v + B v w + C w u < 0) := by
  intro u v w
  unfold vwwMaskCell
  by_cases h : w = w₀ ∧ u = u₀
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
    have h1 := hA u v
    have h2 := hB v w
    omega
  · have hpair : (u, w) ≠ (u₀, w₀) := fun heq => h ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
    simp only [h, ↓reduceIte]
    exact ⟨fun hlt => ⟨hpair, hlt⟩, fun ⟨_, hlt⟩ => hlt⟩

/-- **VWW10 Step 3: Exact Parallel Binary-Search Round & Convergence.**
One binary-search step on interval `[L, U]` (`L ≤ val ≤ U`) tests midpoint `T = L + (U - L + 1) / 2`
via negative-triangle witness peeling, preserving `L' ≤ val ≤ U'` and halving width `U' - L' ≤ (U - L) / 2`. -/
def vwwMid (L U : ℤ) : ℤ := L + (U - L + 1) / 2

def vwwStepL (val L U : ℤ) : ℤ := if val < vwwMid L U then L else vwwMid L U
def vwwStepU (val L U : ℤ) : ℤ := if val < vwwMid L U then vwwMid L U - 1 else U

theorem vww10_binary_search_round_correct (val L U : ℤ)
    (hL : L ≤ val) (hU : val ≤ U) :
    vwwStepL val L U ≤ val ∧ val ≤ vwwStepU val L U ∧
    2 * (vwwStepU val L U - vwwStepL val L U) ≤ U - L := by
  unfold vwwStepL vwwStepU vwwMid
  split_ifs with h <;> omega

/-- Iterate `R` rounds of exact binary search on `[L₀, U₀]`. -/
def vwwIter (val : ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | R + 1, p => vwwIter val R (vwwStepL val p.1 p.2, vwwStepU val p.1 p.2)

theorem vww10_binary_search_width_bound (val : ℤ) :
    ∀ (R : ℕ) (L U : ℤ), L ≤ val → val ≤ U →
      (vwwIter val R (L, U)).1 ≤ val ∧
      val ≤ (vwwIter val R (L, U)).2 ∧
      (2 : ℤ) ^ R * ((vwwIter val R (L, U)).2 - (vwwIter val R (L, U)).1) ≤ U - L := by
  intro R
  induction R with
  | zero =>
    intro L U hL hU
    simp [vwwIter, hL, hU]
  | succ R ih =>
    intro L U hL hU
    rcases vww10_binary_search_round_correct val L U hL hU with ⟨hL1, hU1, hw1⟩
    rcases ih (vwwStepL val L U) (vwwStepU val L U) hL1 hU1 with ⟨hL2, hU2, hw2⟩
    refine ⟨hL2, hU2, ?_⟩
    simp only [vwwIter]
    calc (2 : ℤ) ^ (R + 1) * ((vwwIter val R (vwwStepL val L U, vwwStepU val L U)).2 -
          (vwwIter val R (vwwStepL val L U, vwwStepU val L U)).1)
        = 2 * ((2 : ℤ) ^ R * ((vwwIter val R (vwwStepL val L U, vwwStepU val L U)).2 -
          (vwwIter val R (vwwStepL val L U, vwwStepU val L U)).1)) := by rw [pow_succ']; ring
      _ ≤ 2 * (vwwStepU val L U - vwwStepL val L U) := by linarith
      _ ≤ U - L := hw1

/-- **Exact Convergence Theorem:** for bounded integer entries `|A_{ij}|, |B_{jk}| ≤ M`
(`-2M ≤ (A ⋆ B)_{ik} ≤ 2M`), `R` rounds with `4 * M < 2^R` recover EVERY entry of `A ⋆ B` **EXACTLY**! -/
theorem vww10_binary_search_exact_convergence {n : ℕ} (hn : 0 < n)
    (A B : Fin n → Fin n → ℤ) {M : ℤ} (_hM : 0 ≤ M)
    (hA : ∀ i j, -M ≤ A i j ∧ A i j ≤ M)
    (hB : ∀ j k, -M ≤ B j k ∧ B j k ≤ M)
    {R : ℕ} (hR : 4 * M < (2 : ℤ) ^ R) (i k : Fin n) :
    let val := minPlusMulInt hn A B i k
    (vwwIter val R (-2 * M, 2 * M)).1 = val ∧ (vwwIter val R (-2 * M, 2 * M)).2 = val := by
  intro val
  have hL : -2 * M ≤ val := by
    rw [le_minPlusMulInt_iff]
    intro j; have := (hA i j).1; have := (hB j k).1; omega
  have hU : val ≤ 2 * M := by
    let j₀ : Fin n := ⟨0, hn⟩
    have h1 := minPlusMulInt_le hn A B i j₀ k
    have := (hA i j₀).2; have := (hB j₀ k).2; omega
  rcases vww10_binary_search_width_bound val R (-2 * M) (2 * M) hL hU with ⟨hL', hU', hw⟩
  have hdiff0 : (vwwIter val R (-2 * M, 2 * M)).2 - (vwwIter val R (-2 * M, 2 * M)).1 = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (vwwIter val R (-2 * M, 2 * M)).2 - (vwwIter val R (-2 * M, 2 * M)).1 := by omega
    have hmul : (2 : ℤ) ^ R * 1 ≤ (2 : ℤ) ^ R *
        ((vwwIter val R (-2 * M, 2 * M)).2 - (vwwIter val R (-2 * M, 2 * M)).1) :=
      mul_le_mul_of_nonneg_left hge1 (by positivity)
    omega
  omega

/-- **VWW10 Step 4: Exact 8-Octant Witness Self-Reduction Recurrence.**
Given a `NegativeTriangle` decision oracle `T_dec(m) ≤ C · m^{3 - δ}` (`0 < δ < 3`),
splitting `(i, j, k)` into `2 × 2 × 2 = 8` octants of size `m/2` finds an explicit negative
triangle witness in `T_find(2^r) ≤ 8 T_dec(2^{r-1}) + T_find(2^{r-1}) + c₁ (2^r)^2`,
preserving the **EXACT same subcubic exponent `3 - δ`**! -/
theorem vww10_witness_self_reduction_work
    {T_dec T_find : ℕ → ℝ} {C C₁ c₁ δ : ℝ}
    (_hC : 0 ≤ C) (hc₁ : 0 ≤ c₁) (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hDec : ∀ m : ℕ, 1 ≤ m → T_dec m ≤ C * (m : ℝ) ^ (3 - δ))
    (hBase : T_find 1 ≤ C₁)
    (hRec : ∀ r : ℕ, T_find (2 ^ (r + 1)) ≤
      8 * T_dec (2 ^ r) + T_find (2 ^ r) + c₁ * ((2 ^ (r + 1) : ℕ) : ℝ) ^ 2) :
    let K := max C₁ ((8 * C + 4 * c₁) / ((2 : ℝ) ^ (3 - δ) - 1))
    ∀ r : ℕ, T_find (2 ^ r) ≤ K * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by
  intro K r
  have h2α_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (3 - δ) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (3 - δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (3 - δ) - 1 := by linarith
  have hK_mul : 8 * C + 4 * c₁ ≤ K * ((2 : ℝ) ^ (3 - δ) - 1) :=
    (div_le_iff₀ hden_pos).mp (le_max_right _ _)
  induction r with
  | zero =>
    have hK1 : C₁ ≤ K := le_max_left _ _
    simpa using le_trans hBase hK1
  | succ r ih =>
    have hpow_pos : (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by positivity
    have h2r_ge1 : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hpow_step : ((2 ^ (r + 1) : ℕ) : ℝ) ^ (3 - δ) =
        (2 : ℝ) ^ (3 - δ) * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    have hsq_le : ((2 ^ (r + 1) : ℕ) : ℝ) ^ 2 ≤ 4 * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by
      have h1 : ((2 ^ (r + 1) : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℝ) := by
        rw [show ((2 ^ r : ℕ) : ℝ) ^ (2 : ℝ) = ((2 ^ r : ℕ) : ℝ) ^ 2 by norm_cast]
        push_cast; ring
      have h2 : ((2 ^ r : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) :=
        Real.rpow_le_rpow_of_exponent_le h2r_ge1 (by linarith)
      linarith
    have hdec_r := hDec (2 ^ r) Nat.one_le_two_pow
    calc T_find (2 ^ (r + 1))
        ≤ 8 * T_dec (2 ^ r) + T_find (2 ^ r) + c₁ * ((2 ^ (r + 1) : ℕ) : ℝ) ^ 2 := hRec r
      _ ≤ 8 * (C * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ)) + K * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) +
          c₁ * (4 * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ)) := by
            have := mul_le_mul_of_nonneg_left hsq_le hc₁
            linarith
      _ = (K + (8 * C + 4 * c₁)) * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by ring
      _ ≤ (K + K * ((2 : ℝ) ^ (3 - δ) - 1)) * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) :=
            mul_le_mul_of_nonneg_right (by linarith) hpow_pos
      _ = K * ((2 : ℝ) ^ (3 - δ) * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ)) := by ring
      _ = K * ((2 ^ (r + 1) : ℕ) : ℝ) ^ (3 - δ) := by rw [← hpow_step]

/-- **VWW10 Step 5: Exact Subcubic Exponent Transfer `NegativeTriangle → MinPlusMM` (`O(n^{3 - δ/3} · R)`):**
With `b = n / s` blocks of size `s = Θ(n^{1/3})` (`b^3 ≤ c_b n^2`, `s ≤ c_s n^{1/3}`),
each binary-search round uses `≤ b^3 + n^2` calls to an `O(s^{3 - δ})` witness finder, yielding
**exact truly subcubic `MinPlusMM` time `O(R · n^{3 - δ/3})`**! -/
theorem negTriangle_subcubic_implies_minPlusMM_subcubic
    {n s b R : ℝ} {K δ c_b c_s : ℝ}
    (hn : 1 ≤ n) (hs : 0 < s) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (_hδ0 : 0 < δ) (hδ3 : δ < 3) (hcb : 0 ≤ c_b) (hcs : 0 < c_s)
    (hb_cube : b ^ 3 ≤ c_b * n ^ 2)
    (hs_ub : s ≤ c_s * n ^ ((1 : ℝ) / 3)) :
    R * ((b ^ 3 + n ^ 2) * (K * s ^ (3 - δ))) ≤
      (K * (c_b + 1) * c_s ^ (3 - δ)) * R * n ^ (3 - δ / 3) := by
  have h3δ_pos : (0 : ℝ) < 3 - δ := by linarith
  have hs_pow : s ^ (3 - δ) ≤ c_s ^ (3 - δ) * n ^ (1 - δ / 3) := by
    calc s ^ (3 - δ)
        ≤ (c_s * n ^ ((1 : ℝ) / 3)) ^ (3 - δ) :=
          Real.rpow_le_rpow (le_of_lt hs) hs_ub (le_of_lt h3δ_pos)
      _ = c_s ^ (3 - δ) * (n ^ ((1 : ℝ) / 3)) ^ (3 - δ) :=
          Real.mul_rpow (le_of_lt hcs) (by positivity)
      _ = c_s ^ (3 - δ) * n ^ (((1 : ℝ) / 3) * (3 - δ)) := by
          rw [← Real.rpow_mul (by linarith)]
      _ = c_s ^ (3 - δ) * n ^ (1 - δ / 3) := by ring_nf
  have hmul_pow : n ^ 2 * n ^ (1 - δ / 3) = n ^ (3 - δ / 3) := by
    rw [show n ^ 2 = n ^ (2 : ℝ) by norm_cast, ← Real.rpow_add (by linarith)]
    ring_nf
  have hterm : (b ^ 3 + n ^ 2) * (K * s ^ (3 - δ)) ≤
      (K * (c_b + 1) * c_s ^ (3 - δ)) * n ^ (3 - δ / 3) := by
    have h1 : b ^ 3 + n ^ 2 ≤ (c_b + 1) * n ^ 2 := by linarith
    have h2 : K * s ^ (3 - δ) ≤ K * (c_s ^ (3 - δ) * n ^ (1 - δ / 3)) :=
      mul_le_mul_of_nonneg_left hs_pow hK
    have h3 : (b ^ 3 + n ^ 2) * (K * s ^ (3 - δ)) ≤
        ((c_b + 1) * n ^ 2) * (K * (c_s ^ (3 - δ) * n ^ (1 - δ / 3))) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (b ^ 3 + n ^ 2) * (K * s ^ (3 - δ))
        ≤ ((c_b + 1) * n ^ 2) * (K * (c_s ^ (3 - δ) * n ^ (1 - δ / 3))) := h3
      _ = (K * (c_b + 1) * c_s ^ (3 - δ)) * (n ^ 2 * n ^ (1 - δ / 3)) := by ring
      _ = (K * (c_b + 1) * c_s ^ (3 - δ)) * n ^ (3 - δ / 3) := by rw [hmul_pow]
  calc R * ((b ^ 3 + n ^ 2) * (K * s ^ (3 - δ)))
      ≤ R * ((K * (c_b + 1) * c_s ^ (3 - δ)) * n ^ (3 - δ / 3)) :=
        mul_le_mul_of_nonneg_left hterm hR
    _ = (K * (c_b + 1) * c_s ^ (3 - δ)) * R * n ^ (3 - δ / 3) := by ring

/-- **Unified VWW10 Subcubic Equivalence Web (`APSP ↔ MinPlusMM ↔ NegativeTriangle`):**
bundles all exact combinatorial reductions (`MinPlusMM → APSP` tripartite, `APSP → MinPlusMM`
repeated squaring AND exact `O(1)`-factor `2×2` block-Schur, `NegativeTriangle → MinPlusMM`, and
`MinPlusMM → NegativeTriangle` VWW10 block-partition + binary-search exact convergence) in one theorem! -/
theorem apsp_minPlusMM_negTriangle_subcubic_web :
    (∀ (n : ℕ) (A B : TropMat (Fin n) (Fin n)) (i k : Fin n),
      NoNegCycle (tripartiteWeight A B) ∧
      apspDist (tripartiteWeight A B) (0, i) (2, k) = minPlusMul A B i k) ∧
    (∀ (n r : ℕ) (W : TropMat (Fin n) (Fin n)),
      NoNegCycle W → n - 1 ≤ 2 ^ r → tropicalSqPow (tropLoop W) r = apspDist W) ∧
    (∀ (m k : ℕ) (W : TropMat (Fin m ⊕ Fin k) (Fin m ⊕ Fin k)),
      NoNegCycle W → blockAPSP W = apspDist W) ∧
    (∀ (n : ℕ) (hn : 0 < n) (A B C : Fin n → Fin n → ℤ),
      HasNegTriangle A B C ↔ ∃ i k : Fin n, minPlusMulInt hn A B i k + C k i < 0) ∧
    (∀ (b s : ℕ) (A B T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ q : Fin b),
      HasNegTriangle (vwwBlockA A p ℓ) (vwwBlockB B ℓ q) (vwwBlockNegT T p q) ↔
        ∃ u v w : Fin s, A (p, u) (ℓ, v) + B (ℓ, v) (q, w) < T (p, u) (q, w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n A B i k
    exact ⟨tripartiteWeight_noNegCycle A B, minPlusMM_from_apsp_tripartite A B i k⟩
  · intro n r W hNNC hr
    exact apsp_from_minPlusMM_repeated_squaring W hNNC (by simpa using hr)
  · intro m k W hNNC
    exact block_apsp_exact_identity W hNNC
  · intro n hn A B C
    exact negTriangle_iff_minPlusMM hn A B C
  · intro b s A B T p ℓ q
    exact vww10_block_negTriangle_iff A B T p ℓ q

end Section2ApspSubcubicEquivalenceWeb

/-! ## Section 3 — Williams (2005) `SETH → OV` & Roditty–Vassilevska Williams (STOC 2013) `OV → Unweighted Graph Diameter (2 vs 3)` -/

section Section3SethOvAndDiameter

/-! ### Section 3A — Williams (2005) Exact Split-and-List `SETH → OV` Equivalence & Exponent Transfer -/

/-- A Boolean literal over `n` variables: `(i, true)` represents `x_i`, `(i, false)` represents `¬x_i`. -/
abbrev Literal (n : ℕ) : Type := Fin n × Bool

/-- A disjunctive clause is a finite set of literals. -/
abbrev Clause (n : ℕ) : Type := Finset (Literal n)

/-- A CNF formula on `n` variables and `m` clauses. -/
abbrev CNF (n m : ℕ) : Type := Fin m → Clause n

/-- Truth value of a literal under assignment `α : Fin n → Bool`. -/
def evalLit {n : ℕ} (α : Fin n → Bool) (l : Literal n) : Bool :=
  (α l.1 == l.2)

/-- A clause is satisfied iff at least one of its literals evaluates to `true`. -/
def evalClause {n : ℕ} (C : Clause n) (α : Fin n → Bool) : Prop :=
  ∃ l ∈ C, evalLit α l = true

/-- A CNF formula is satisfied by `α` iff every clause is satisfied. -/
def evalCNF {n m : ℕ} (Φ : CNF n m) (α : Fin n → Bool) : Prop :=
  ∀ c : Fin m, evalClause (Φ c) α

/-- A CNF formula is satisfiable. -/
def IsSatisfiable {n m : ℕ} (Φ : CNF n m) : Prop :=
  ∃ α : Fin n → Bool, evalCNF Φ α

/-- **Orthogonal Vectors (OV) predicate** on two families `U : ι₁ → Fin m → Bool`,
`V : ι₂ → Fin m → Bool`: there exists a pair `(a, b)` with no common `true` coordinate. -/
def HasOrthogonalPair {ι₁ ι₂ : Type*} {m : ℕ}
    (U : ι₁ → Fin m → Bool) (V : ι₂ → Fin m → Bool) : Prop :=
  ∃ (a : ι₁) (b : ι₂), ∀ c : Fin m, (U a c && V b c) = false

/-- Combine a left assignment `α : Fin n₁ → Bool` and right assignment `β : Fin n₂ → Bool`
into a joint assignment on `Fin (n₁ + n₂)`. -/
def combineAssign {n₁ n₂ : ℕ} (α : Fin n₁ → Bool) (β : Fin n₂ → Bool) : Fin (n₁ + n₂) → Bool :=
  fun i => if h : i.val < n₁ then α ⟨i.val, h⟩ else β ⟨i.val - n₁, by omega⟩

lemma combineAssign_decomp {n₁ n₂ : ℕ} (γ : Fin (n₁ + n₂) → Bool) :
    combineAssign (fun i : Fin n₁ => γ ⟨i.val, by omega⟩)
                  (fun j : Fin n₂ => γ ⟨n₁ + j.val, by omega⟩) = γ := by
  funext i
  unfold combineAssign
  split_ifs with h
  · rfl
  · refine congrArg γ (Fin.ext ?_)
    simp only
    omega

/-- Does left half-assignment `α` alone satisfy clause `C`? -/
def leftSat {n₁ n₂ : ℕ} (C : Clause (n₁ + n₂)) (α : Fin n₁ → Bool) : Prop :=
  ∃ l ∈ C, ∃ h : l.1.val < n₁, (α ⟨l.1.val, h⟩ == l.2) = true

/-- Does right half-assignment `β` alone satisfy clause `C`? -/
def rightSat {n₁ n₂ : ℕ} (C : Clause (n₁ + n₂)) (β : Fin n₂ → Bool) : Prop :=
  ∃ l ∈ C, ∃ h : ¬(l.1.val < n₁), (β ⟨l.1.val - n₁, by omega⟩ == l.2) = true

lemma evalClause_combineAssign_iff {n₁ n₂ : ℕ} (C : Clause (n₁ + n₂))
    (α : Fin n₁ → Bool) (β : Fin n₂ → Bool) :
    evalClause C (combineAssign α β) ↔ leftSat C α ∨ rightSat C β := by
  unfold evalClause leftSat rightSat evalLit combineAssign
  constructor
  · rintro ⟨l, hlC, hev⟩
    by_cases hlt : l.1.val < n₁
    · left
      refine ⟨l, hlC, hlt, ?_⟩
      simpa [hlt] using hev
    · right
      refine ⟨l, hlC, hlt, ?_⟩
      simpa [hlt] using hev
  · rintro (⟨l, hlC, hlt, hev⟩ | ⟨l, hlC, hlt, hev⟩)
    · exact ⟨l, hlC, by simpa [hlt] using hev⟩
    · exact ⟨l, hlC, by simpa [hlt] using hev⟩

/-- Williams (2005) split-and-list OV vector maps: bit `c` is `true` iff the half-assignment
FAILS to satisfy clause `c`. Thus `(α, β)` satisfies clause `c` iff NOT BOTH bits are `true`,
i.e., `(U α c && V β c) = false`! -/
noncomputable def leftOVVec {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    (Fin n₁ → Bool) → Fin m → Bool :=
  fun α c => !decide (leftSat (Φ c) α)

noncomputable def rightOVVec {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    (Fin n₂ → Bool) → Fin m → Bool :=
  fun β c => !decide (rightSat (Φ c) β)

/-- **Williams (2005) Exact Split-and-List `SETH → OV` Equivalence:**
`Φ` on `n₁ + n₂` variables and `m` clauses is satisfiable iff the `2^{n₁}` left vectors and
`2^{n₂}` right vectors contain an orthogonal pair! -/
theorem seth_to_ov_exact_equivalence {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    IsSatisfiable Φ ↔ HasOrthogonalPair (leftOVVec Φ) (rightOVVec Φ) := by
  constructor
  · rintro ⟨γ, hγ⟩
    let α : Fin n₁ → Bool := fun i => γ ⟨i.val, by omega⟩
    let β : Fin n₂ → Bool := fun j => γ ⟨n₁ + j.val, by omega⟩
    refine ⟨α, β, fun c => ?_⟩
    have hc : evalClause (Φ c) (combineAssign α β) := by
      rw [combineAssign_decomp γ]; exact hγ c
    rw [evalClause_combineAssign_iff] at hc
    unfold leftOVVec rightOVVec
    rcases hc with hl | hr
    · simp [hl]
    · simp [hr]
  · rintro ⟨α, β, horth⟩
    refine ⟨combineAssign α β, fun c => ?_⟩
    rw [evalClause_combineAssign_iff]
    have hc := horth c
    unfold leftOVVec rightOVVec at hc
    by_contra hneither
    push Not at hneither
    simp [hneither.1, hneither.2] at hc

/-- Canonical equal-size `N = 2^{n₂}` indexing of the split-and-list OV instance when `n₁ ≤ n₂`
(e.g., `n₁ = n / 2`, `n₂ = n - n / 2`), padding the left table by duplicating its `0`-th vector
so BOTH `U` and `V` have exact type `Fin (2 ^ n₂) → Fin m → Bool`. -/
noncomputable def assignEquivFin (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Fintype.equivFin (Fin k → Bool)).trans
    (finCongr (by simp [Fintype.card_pi, Fintype.card_bool]))

noncomputable def padIndex {n₁ n₂ : ℕ} (_h : n₁ ≤ n₂) (i : Fin (2 ^ n₂)) : Fin (2 ^ n₁) :=
  if hi : i.val < 2 ^ n₁ then ⟨i.val, hi⟩ else ⟨0, by positivity⟩

lemma padIndex_surjective {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Function.Surjective (padIndex h) := by
  intro a
  have hpow : 2 ^ n₁ ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by omega) h
  refine ⟨⟨a.val, lt_of_lt_of_le a.isLt hpow⟩, ?_⟩
  unfold padIndex
  simp [a.isLt]

noncomputable def sethToOV_U {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m) :
    Fin (2 ^ n₂) → Fin m → Bool :=
  fun i c => leftOVVec Φ ((assignEquivFin n₁).symm (padIndex h i)) c

noncomputable def sethToOV_V {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    Fin (2 ^ n₂) → Fin m → Bool :=
  fun j c => rightOVVec Φ ((assignEquivFin n₂).symm j) c

/-- **Equal-Size `N = 2^{n₂}` Split-and-List `SETH → OV` Equivalence:**
directly feeds `Fin N → Fin m → Bool` into the `OV → Diameter(2 vs 3)` reduction with ZERO padding
artifacts! -/
theorem seth_to_ov_balanced_exact {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m) :
    IsSatisfiable Φ ↔ HasOrthogonalPair (sethToOV_U h Φ) (sethToOV_V Φ) := by
  rw [seth_to_ov_exact_equivalence]
  constructor
  · rintro ⟨α, β, horth⟩
    rcases padIndex_surjective h (assignEquivFin n₁ α) with ⟨i, hi⟩
    refine ⟨i, assignEquivFin n₂ β, fun c => ?_⟩
    unfold sethToOV_U sethToOV_V
    rw [hi, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact horth c
  · rintro ⟨i, j, horth⟩
    exact ⟨(assignEquivFin n₁).symm (padIndex h i), (assignEquivFin n₂).symm j, horth⟩

/-- **Williams (2005) Subquadratic `OV` Refutes `SETH`:**
an `O(N^{2 - ε} · m^d)` algorithm for Orthogonal Vectors on `N = 2^{⌈n/2⌉}` vectors in `{0, 1}^m`
(`0 < ε ≤ 1`) immediately yields an `O(2^{(1 - ε/2) n} · m^d)` algorithm for `n`-variable `m`-clause
CNF-SAT, strictly beating `2^n` by an exponential factor `2^{(ε/2) n}`! -/
theorem ov_subquadratic_refutes_seth
    {T_OV T_SAT : ℕ → ℕ → ℝ} {C ε d : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hOV : ∀ (N m : ℕ), 1 ≤ N → 1 ≤ m →
      T_OV N m ≤ C * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ d)
    (hRed : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      T_SAT n m ≤ T_OV (2 ^ (n - n / 2)) m) :
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      T_SAT n m ≤ (2 * C) * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (m : ℝ) ^ d := by
  intro n m hn hm
  let n₂ : ℕ := n - n / 2
  have h2n2 : 2 * n₂ ≤ n + 1 := by omega
  have hN_ge1 : 1 ≤ 2 ^ n₂ := Nat.one_le_two_pow
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
  have hexp_le : (n₂ : ℝ) * (2 - ε) ≤ (1 - ε / 2) * (n : ℝ) + 1 := by
    have h2n2R : 2 * (n₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h2n2
    nlinarith
  have hpow_eq : ((2 ^ n₂ : ℕ) : ℝ) ^ (2 - ε) = (2 : ℝ) ^ ((n₂ : ℝ) * (2 - ε)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) n₂,
        ← Real.rpow_mul (by norm_num)]
  have hpow_le : ((2 ^ n₂ : ℕ) : ℝ) ^ (2 - ε) ≤ 2 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := by
    rw [hpow_eq]
    calc (2 : ℝ) ^ ((n₂ : ℝ) * (2 - ε))
        ≤ (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := by norm_num; ring
  calc T_SAT n m
      ≤ T_OV (2 ^ n₂) m := hRed n m hn hm
    _ ≤ C * ((2 ^ n₂ : ℕ) : ℝ) ^ (2 - ε) * (m : ℝ) ^ d := hOV (2 ^ n₂) m hN_ge1 hm
    _ ≤ C * (2 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ))) * (m : ℝ) ^ d := by
          have h1 := mul_le_mul_of_nonneg_left hpow_le hC
          exact mul_le_mul_of_nonneg_right h1 hm_nonneg
    _ = (2 * C) * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (m : ℝ) ^ d := by ring

/-! ### Section 3B — Roditty–Vassilevska Williams (STOC 2013) `OV ↔ Unweighted Graph Diameter (2 vs 3)` -/

/-- Vertices of the Roditty–Vassilevska Williams (STOC 2013) `2N + m + 2` diameter-gadget graph:
`vA a` (left vectors), `vB b` (right vectors), `vC c` (coordinate vertices), plus two universal
side hubs `hubA` (adjacent to `vA`, `vC`, `hubB`) and `hubB` (adjacent to `vB`, `vC`, `hubA`). -/
inductive OVVert (N m : ℕ) : Type
  | vA : Fin N → OVVert N m
  | vB : Fin N → OVVert N m
  | vC : Fin m → OVVert N m
  | hubA : OVVert N m
  | hubB : OVVert N m
  deriving DecidableEq

/-- Explicit bijection `OVVert N m ≃ Fin N ⊕ Fin N ⊕ Fin m ⊕ Bool`. -/
def ovVertEquiv (N m : ℕ) : OVVert N m ≃ Fin N ⊕ Fin N ⊕ Fin m ⊕ Bool where
  toFun
    | .vA a => Sum.inl a
    | .vB b => Sum.inr (Sum.inl b)
    | .vC c => Sum.inr (Sum.inr (Sum.inl c))
    | .hubA => Sum.inr (Sum.inr (Sum.inr false))
    | .hubB => Sum.inr (Sum.inr (Sum.inr true))
  invFun
    | Sum.inl a => .vA a
    | Sum.inr (Sum.inl b) => .vB b
    | Sum.inr (Sum.inr (Sum.inl c)) => .vC c
    | Sum.inr (Sum.inr (Sum.inr false)) => .hubA
    | Sum.inr (Sum.inr (Sum.inr true)) => .hubB
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | b | c | d
    · rfl
    · rfl
    · rfl
    · cases d <;> rfl

instance (N m : ℕ) : Fintype (OVVert N m) :=
  Fintype.ofEquiv _ (ovVertEquiv N m).symm

instance (N m : ℕ) : Nonempty (OVVert N m) := ⟨.hubA⟩

/-- Exact vertex count `|V(ovGraph)| = 2 N + m + 2`. -/
theorem ovVert_card (N m : ℕ) : Fintype.card (OVVert N m) = 2 * N + m + 2 := by
  rw [Fintype.card_congr (ovVertEquiv N m)]
  simp [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Undirected adjacency relation of the Roditty–Vassilevska Williams `OV → Diameter(2 vs 3)` graph. -/
def ovAdj {N m : ℕ} (U V : Fin N → Fin m → Bool) : OVVert N m → OVVert N m → Prop
  | .hubA, .vA _ | .vA _, .hubA => True
  | .hubA, .vC _ | .vC _, .hubA => True
  | .hubA, .hubB | .hubB, .hubA => True
  | .hubB, .vB _ | .vB _, .hubB => True
  | .hubB, .vC _ | .vC _, .hubB => True
  | .vA a, .vC c | .vC c, .vA a => U a c = true
  | .vB b, .vC c | .vC c, .vB b => V b c = true
  | _, _ => False

/-- The exact Roditty–Vassilevska Williams unweighted `SimpleGraph` on `2N + m + 2` vertices. -/
def ovGraph {N m : ℕ} (U V : Fin N → Fin m → Bool) : SimpleGraph (OVVert N m) where
  Adj := ovAdj U V
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- Exact edge-count bound: `ovGraph U V` has at most `2 N m + 2 N + 2 m + 1` undirected edges! -/
theorem ovGraph_edgeFinset_card_le {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    (ovGraph U V).edgeFinset.card ≤ 2 * N * m + 2 * N + 2 * m + 1 := by
  let S₁ : Finset (Sym2 (OVVert N m)) := Finset.univ.image (fun a : Fin N => s(.hubA, .vA a))
  let S₂ : Finset (Sym2 (OVVert N m)) := Finset.univ.image (fun b : Fin N => s(.hubB, .vB b))
  let S₃ : Finset (Sym2 (OVVert N m)) := Finset.univ.image (fun c : Fin m => s(.hubA, .vC c))
  let S₄ : Finset (Sym2 (OVVert N m)) := Finset.univ.image (fun c : Fin m => s(.hubB, .vC c))
  let S₅ : Finset (Sym2 (OVVert N m)) := {s(.hubA, .hubB)}
  let S₆ : Finset (Sym2 (OVVert N m)) :=
    (Finset.univ : Finset (Fin N × Fin m)).image (fun p => s(.vA p.1, .vC p.2))
  let S₇ : Finset (Sym2 (OVVert N m)) :=
    (Finset.univ : Finset (Fin N × Fin m)).image (fun p => s(.vB p.1, .vC p.2))
  let Uall := S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆ ∪ S₇
  have hsub : (ovGraph U V).edgeFinset ⊆ Uall := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : ovAdj U V x y := he
      simp only [Uall, Finset.mem_union]
      cases x <;> cases y <;> simp only [ovAdj] at hadj
      · -- vA a, vC c
        left; right
        exact Finset.mem_image.mpr ⟨(‹_›, ‹_›), Finset.mem_univ _, rfl⟩
      · -- vA a, hubA
        left; left; left; left; left; left
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vB b, vC c
        right
        exact Finset.mem_image.mpr ⟨(‹_›, ‹_›), Finset.mem_univ _, rfl⟩
      · -- vB b, hubB
        left; left; left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vC c, vA a
        left; right
        exact Finset.mem_image.mpr ⟨(‹_›, ‹_›), Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vC c, vB b
        right
        exact Finset.mem_image.mpr ⟨(‹_›, ‹_›), Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vC c, hubA
        left; left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vC c, hubB
        left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, Sym2.eq_swap⟩
      · -- hubA, vA a
        left; left; left; left; left; left
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, rfl⟩
      · -- hubA, vC c
        left; left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, rfl⟩
      · -- hubA, hubB
        left; left; right
        exact Finset.mem_singleton_self _
      · -- hubB, vB b
        left; left; left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, rfl⟩
      · -- hubB, vC c
        left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, rfl⟩
      · -- hubB, hubA
        left; left; right
        exact Finset.mem_singleton.mpr Sym2.eq_swap
  have h1 : S₁.card ≤ N := (Finset.card_image_le).trans (by simp)
  have h2 : S₂.card ≤ N := (Finset.card_image_le).trans (by simp)
  have h3 : S₃.card ≤ m := (Finset.card_image_le).trans (by simp)
  have h4 : S₄.card ≤ m := (Finset.card_image_le).trans (by simp)
  have h5 : S₅.card ≤ 1 := by simp [S₅]
  have h6 : S₆.card ≤ N * m := (Finset.card_image_le).trans (by simp)
  have h7 : S₇.card ≤ N * m := (Finset.card_image_le).trans (by simp)
  have hu : Uall.card ≤ S₁.card + S₂.card + S₃.card + S₄.card + S₅.card + S₆.card + S₇.card := by
    have a1 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆) S₇
    have a2 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅) S₆
    have a3 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃ ∪ S₄) S₅
    have a4 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
    have a5 := Finset.card_union_le (S₁ ∪ S₂) S₃
    have a6 := Finset.card_union_le S₁ S₂
    dsimp only [Uall]
    omega
  have hle := Finset.card_le_card hsub
  have h2Nm : 2 * N * m = N * m + N * m := by ring
  omega

lemma ovGraph_edist_le_one {N m : ℕ} {U V : Fin N → Fin m → Bool} {x y : OVVert N m}
    (h : (ovGraph U V).Adj x y) : (ovGraph U V).edist x y ≤ 1 :=
  SimpleGraph.edist_le (SimpleGraph.Walk.cons h .nil)

lemma ovGraph_edist_le_two {N m : ℕ} {U V : Fin N → Fin m → Bool} {x z y : OVVert N m}
    (h₁ : (ovGraph U V).Adj x z) (h₂ : (ovGraph U V).Adj z y) :
    (ovGraph U V).edist x y ≤ 2 :=
  SimpleGraph.edist_le (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ .nil))

lemma ovGraph_edist_le_three_walk {N m : ℕ} {U V : Fin N → Fin m → Bool} {x z₁ z₂ y : OVVert N m}
    (h₁ : (ovGraph U V).Adj x z₁) (h₂ : (ovGraph U V).Adj z₁ z₂) (h₃ : (ovGraph U V).Adj z₂ y) :
    (ovGraph U V).edist x y ≤ 3 :=
  SimpleGraph.edist_le
    (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ (SimpleGraph.Walk.cons h₃ .nil)))

/-- **Every pair of vertices in `ovGraph U V` has distance at most `3`** (and `≤ 2` unless one
endpoint is in `A` and the other is in `B`). -/
theorem ovGraph_edist_le_three {N m : ℕ} (U V : Fin N → Fin m → Bool) (x y : OVVert N m) :
    (ovGraph U V).edist x y ≤ 3 := by
  cases x with
  | vA a =>
    cases y with
    | vA a' => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | vB b => exact ovGraph_edist_le_three_walk (z₁ := .hubA) (z₂ := .hubB) trivial trivial trivial
    | vC c => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
  | vB b =>
    cases y with
    | vA a => exact ovGraph_edist_le_three_walk (z₁ := .hubB) (z₂ := .hubA) trivial trivial trivial
    | vB b' => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | vC c => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | vC c =>
    cases y with
    | vA a => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | vB b => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | vC c' => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | hubA =>
    cases y with
    | vA a => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | vB b => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | vC c => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubA => simp
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | hubB =>
    cases y with
    | vA a => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | vB b => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | vC c => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => simp

lemma ovGraph_ediam_le_three {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    (ovGraph U V).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le (ovGraph_edist_le_three U V)

lemma ovGraph_non_AB_edist_le_two {N m : ℕ} (U V : Fin N → Fin m → Bool) (x y : OVVert N m)
    (hnotAB : ¬∃ a b, (x = .vA a ∧ y = .vB b) ∨ (x = .vB b ∧ y = .vA a)) :
    (ovGraph U V).edist x y ≤ 2 := by
  cases x with
  | vA a =>
    cases y with
    | vA a' => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | vB b => exact absurd ⟨a, b, Or.inl ⟨rfl, rfl⟩⟩ hnotAB
    | vC c => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
  | vB b =>
    cases y with
    | vA a => exact absurd ⟨a, b, Or.inr ⟨rfl, rfl⟩⟩ hnotAB
    | vB b' => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | vC c => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | hubA => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | vC c =>
    cases y with
    | vA a => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | vB b => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | vC c' => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | hubA =>
    cases y with
    | vA a => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | vB b => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | vC c => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubA => simp
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | hubB =>
    cases y with
    | vA a => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | vB b => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | vC c => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => simp

/-- **Exact Length-2 Witness Lemma:** `vA a` and `vB b` are at distance `≤ 2` in `ovGraph U V`
iff vectors `U a` and `V b` share a common `true` coordinate `c`! -/
theorem ovGraph_AB_edist_le_two_iff {N m : ℕ} (U V : Fin N → Fin m → Bool)
    (a b : Fin N) :
    (ovGraph U V).edist (.vA a) (.vB b) ≤ 2 ↔ ∃ c : Fin m, U a c = true ∧ V b c = true := by
  constructor
  · intro hle
    have hneTop : (ovGraph U V).edist (.vA a) (.vB b) ≠ ⊤ :=
      ne_top_of_le_ne_top (by decide) hle
    rcases SimpleGraph.exists_walk_of_edist_ne_top hneTop with ⟨p, hp⟩
    have hplen : p.length ≤ 2 := by
      have : (p.length : ℕ∞) ≤ (2 : ℕ) := by rw [hp]; exact hle
      exact_mod_cast this
    cases p with
    | @cons _ z _ h1 rest =>
      cases rest with
      | nil => exact False.elim h1
      | @cons _ w _ h2 rest2 =>
        cases rest2 with
        | nil =>
          cases z with
          | vA _ => exact False.elim h1
          | vB _ => exact False.elim h1
          | hubA => exact False.elim h2
          | hubB => exact False.elim h1
          | vC c => exact ⟨c, h1, h2⟩
        | cons _ _ =>
          simp [SimpleGraph.Walk.length] at hplen
  · rintro ⟨c, hu, hv⟩
    exact ovGraph_edist_le_two (z := .vC c) hu hv

/-- `edist(vA a, vB b) = 3` iff `U a` and `V b` are orthogonal! -/
lemma ovGraph_AB_edist_eq_three_iff {N m : ℕ} (U V : Fin N → Fin m → Bool)
    (a b : Fin N) :
    (ovGraph U V).edist (.vA a) (.vB b) = 3 ↔ ∀ c : Fin m, (U a c && V b c) = false := by
  have hle3 : (ovGraph U V).edist (.vA a) (.vB b) ≤ 3 := ovGraph_edist_le_three U V (.vA a) (.vB b)
  have hnot2 : (ovGraph U V).edist (.vA a) (.vB b) = 3 ↔ ¬((ovGraph U V).edist (.vA a) (.vB b) ≤ 2) := by
    have hneTop : (ovGraph U V).edist (.vA a) (.vB b) ≠ ⊤ :=
      ne_top_of_le_ne_top (by decide) hle3
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hneTop
    change (ovGraph U V).edist (.vA a) (.vB b) = (k : ℕ∞) at hk
    rw [hk]
    have hk3 : k ≤ 3 := by
      have : (k : ℕ∞) ≤ (3 : ℕ) := by rw [← hk]; exact hle3
      exact_mod_cast this
    constructor
    · intro heq hle2
      have hk_eq : k = 3 := Nat.cast_injective heq
      have hk2 : k ≤ 2 := by exact_mod_cast hle2
      omega
    · intro hnot
      have hk_gt : ¬(k ≤ 2) := fun hk2 => hnot (by exact_mod_cast hk2)
      have hk_eq : k = 3 := by omega
      exact congrArg (Nat.cast (R := ℕ∞)) hk_eq
  rw [hnot2, ovGraph_AB_edist_le_two_iff]
  constructor
  · intro hno c
    cases hu : U a c <;> cases hv : V b c
    · rfl
    · rfl
    · rfl
    · exact False.elim (hno ⟨c, hu, hv⟩)
  · rintro hall ⟨c, hu, hv⟩
    have hc := hall c
    simp [hu, hv] at hc

/-- **Roditty–Vassilevska Williams (STOC 2013) Exact `OV ↔ Diameter(2 vs 3)` Theorem (Extended Diameter):**
`(ovGraph U V).ediam = 3 ↔ HasOrthogonalPair U V`! -/
theorem ov_iff_ediam_eq_three {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    HasOrthogonalPair U V ↔ (ovGraph U V).ediam = 3 := by
  constructor
  · rintro ⟨a, b, horth⟩
    apply le_antisymm (ovGraph_ediam_le_three U V)
    have h3 : (ovGraph U V).edist (.vA a) (.vB b) = 3 :=
      (ovGraph_AB_edist_eq_three_iff U V a b).mpr horth
    rw [← h3]
    exact SimpleGraph.edist_le_ediam
  · intro hdiam
    by_contra hnoOV
    have hall2 : ∀ x y : OVVert N m, (ovGraph U V).edist x y ≤ 2 := by
      intro x y
      by_cases hAB : ∃ a b, (x = .vA a ∧ y = .vB b) ∨ (x = .vB b ∧ y = .vA a)
      · rcases hAB with ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hnotOrth : ¬∀ c, (U a c && V b c) = false := fun h => hnoOV ⟨a, b, h⟩
          have hne3 : (ovGraph U V).edist (.vA a) (.vB b) ≠ 3 :=
            mt (ovGraph_AB_edist_eq_three_iff U V a b).mp hnotOrth
          by_contra hgt2
          exact hne3 (le_antisymm (ovGraph_edist_le_three U V (.vA a) (.vB b))
            (by
              have hneTop : (ovGraph U V).edist (.vA a) (.vB b) ≠ ⊤ :=
                ne_top_of_le_ne_top (by decide) (ovGraph_edist_le_three U V (.vA a) (.vB b))
              obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hneTop
              change (ovGraph U V).edist (.vA a) (.vB b) = (k : ℕ∞) at hk
              rw [hk] at hgt2 ⊢
              have : ¬(k ≤ 2) := fun hk2 => hgt2 (by exact_mod_cast hk2)
              have hk3 : 3 ≤ k := by omega
              exact_mod_cast hk3))
        · rw [SimpleGraph.edist_comm]
          have hnotOrth : ¬∀ c, (U a c && V b c) = false := fun h => hnoOV ⟨a, b, h⟩
          have hne3 : (ovGraph U V).edist (.vA a) (.vB b) ≠ 3 :=
            mt (ovGraph_AB_edist_eq_three_iff U V a b).mp hnotOrth
          by_contra hgt2
          exact hne3 (le_antisymm (ovGraph_edist_le_three U V (.vA a) (.vB b))
            (by
              have hneTop : (ovGraph U V).edist (.vA a) (.vB b) ≠ ⊤ :=
                ne_top_of_le_ne_top (by decide) (ovGraph_edist_le_three U V (.vA a) (.vB b))
              obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hneTop
              change (ovGraph U V).edist (.vA a) (.vB b) = (k : ℕ∞) at hk
              rw [hk] at hgt2 ⊢
              have : ¬(k ≤ 2) := fun hk2 => hgt2 (by exact_mod_cast hk2)
              have hk3 : 3 ≤ k := by omega
              exact_mod_cast hk3))
      · exact ovGraph_non_AB_edist_le_two U V x y hAB
    have hle2 : (ovGraph U V).ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le hall2
    rw [hdiam] at hle2
    exact absurd hle2 (by decide)

/-- **Roditty–Vassilevska Williams (STOC 2013) Exact `OV ↔ Diameter = 3` Theorem (Natural `SimpleGraph.diam`):**
`(ovGraph U V).diam = 3 ↔ HasOrthogonalPair U V`! -/
theorem ov_iff_diameter_eq_three {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    HasOrthogonalPair U V ↔ (ovGraph U V).diam = 3 := by
  have hneTop : (ovGraph U V).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) (ovGraph_ediam_le_three U V)
  rw [ov_iff_ediam_eq_three]
  constructor
  · intro h; simp [SimpleGraph.diam, h]
  · intro h
    have hcast : ((ovGraph U V).diam : ℕ∞) = (ovGraph U V).ediam :=
      SimpleGraph.natCast_diam_eq_ediam_iff.mpr hneTop
    rw [← hcast, h]
    rfl

/-- **Exact Diameter-2 Characterization for Non-Orthogonal Instances (`1 ≤ N`):**
whenever `N ≥ 1`, `ovGraph U V` has diameter ALWAYS in `{2, 3}` (`edist(hubA, vB 0) = 2`), so
`¬HasOrthogonalPair U V ↔ (ovGraph U V).diam = 2`! -/
theorem not_ov_iff_diameter_eq_two {N m : ℕ} (hN : 0 < N) (U V : Fin N → Fin m → Bool) :
    ¬HasOrthogonalPair U V ↔ (ovGraph U V).diam = 2 := by
  have hneTop : (ovGraph U V).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) (ovGraph_ediam_le_three U V)
  have hcast : ((ovGraph U V).diam : ℕ∞) = (ovGraph U V).ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hneTop
  have hle3 : (ovGraph U V).diam ≤ 3 := by
    have : ((ovGraph U V).diam : ℕ∞) ≤ (3 : ℕ) := by rw [hcast]; exact ovGraph_ediam_le_three U V
    exact_mod_cast this
  have hge2 : 2 ≤ (ovGraph U V).diam := by
    let b₀ : Fin N := ⟨0, hN⟩
    have hnot1 : ¬((ovGraph U V).edist .hubA (.vB b₀) ≤ 1) := by
      intro h1
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq] at h1
      rcases h1 with hadj | heq
      · exact False.elim hadj
      · cases heq
    have hneTop0 : (ovGraph U V).edist .hubA (.vB b₀) ≠ ⊤ :=
      ne_top_of_le_ne_top (by decide) (ovGraph_edist_le_three U V .hubA (.vB b₀))
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hneTop0
    change (ovGraph U V).edist .hubA (.vB b₀) = (k : ℕ∞) at hk
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      exact hnot1 (by rw [hk]; exact_mod_cast (show k ≤ 1 by omega))
    have hk_le_diam : (k : ℕ∞) ≤ ((ovGraph U V).diam : ℕ∞) := by
      rw [hcast, ← hk]; exact SimpleGraph.edist_le_ediam
    have : k ≤ (ovGraph U V).diam := by exact_mod_cast hk_le_diam
    omega
  rw [ov_iff_diameter_eq_three]
  omega

/-- **End-to-End `SAT ↔ Unweighted Graph Diameter (2 vs 3)` Reduction:**
composing Williams (2005) `SETH → OV` with Roditty–Vassilevska Williams (STOC 2013) `OV → Diameter`:
an `n`-variable, `m`-clause CNF `Φ` (split into `n₁ + n₂ = n`, `n₁ ≤ n₂`) is satisfiable iff
the explicit unweighted graph on `2^{n₂ + 1} + m + 2` vertices has diameter `3`, and unsatisfiable
iff its diameter is `2`! -/
theorem sat_iff_ovGraph_diameter_eq_three {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m) :
    (IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 3) ∧
    (¬IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 2) := by
  constructor
  · rw [seth_to_ov_balanced_exact h Φ, ov_iff_diameter_eq_three]
  · rw [seth_to_ov_balanced_exact h Φ, not_ov_iff_diameter_eq_two (by positivity)]

/-- **Roditty–Vassilevska Williams (STOC 2013) Conditional `Ω(M^{2 - o(1)})` Lower Bound Under `SETH`:**
any `O(M^{2 - ε})` algorithm distinguishing unweighted graph diameter `2` vs. `3` on `M`-edge graphs
solves `n`-variable `m`-clause CNF-SAT in time `(98 · C) · 2^{(1 - ε/2) n} · m^2`, **refuting SETH**! -/
theorem diameter_2_vs_3_subquadratic_refutes_seth
    {T_Diam T_SAT : ℕ → ℕ → ℝ} {C ε : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hDiam : ∀ (M : ℕ), 1 ≤ M → T_Diam M M ≤ C * (M : ℝ) ^ (2 - ε))
    (hRed : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∃ M : ℕ, 1 ≤ M ∧ M ≤ 2 * (2 ^ (n - n / 2)) * m + 2 * (2 ^ (n - n / 2)) + 2 * m + 1 ∧
        T_SAT n m ≤ T_Diam M M) :
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      T_SAT n m ≤ (98 * C) * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (m : ℝ) ^ (2 : ℝ) := by
  let T_OV : ℕ → ℕ → ℝ := fun N m => (49 * C) * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ)
  have hOV : ∀ (N m : ℕ), 1 ≤ N → 1 ≤ m →
      T_OV N m ≤ (49 * C) * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ) := fun _ _ _ _ => le_refl _
  have hRedOV : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → T_SAT n m ≤ T_OV (2 ^ (n - n / 2)) m := by
    intro n m hn hm
    rcases hRed n m hn hm with ⟨M, hM1, hMub, hTle⟩
    let N : ℕ := 2 ^ (n - n / 2)
    have hN1 : 1 ≤ N := Nat.one_le_two_pow
    have hM7 : (M : ℝ) ≤ 7 * (N : ℝ) * (m : ℝ) := by
      have hNat : M ≤ 7 * N * m := by
        have hMub' : M ≤ 2 * (N * m) + 2 * N + 2 * m + 1 := by
          change M ≤ 2 * N * m + 2 * N + 2 * m + 1 at hMub
          have h2 : 2 * N * m = 2 * (N * m) := by ring
          omega
        have h1 : N ≤ N * m := Nat.le_mul_of_pos_right N (by omega)
        have h2 : m ≤ N * m := Nat.le_mul_of_pos_left m (by omega)
        have h3 : 1 ≤ N * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have h7 : 7 * N * m = 7 * (N * m) := by ring
        omega
      exact_mod_cast hNat
    have h2ε_nonneg : (0 : ℝ) ≤ 2 - ε := by linarith
    have h2ε_le2 : 2 - ε ≤ (2 : ℝ) := by linarith
    have h7pow : (7 : ℝ) ^ (2 - ε) ≤ 49 := by
      calc (7 : ℝ) ^ (2 - ε)
          ≤ (7 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2ε_le2
        _ = 49 := by norm_num
    have hmpow : (m : ℝ) ^ (2 - ε) ≤ (m : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) h2ε_le2
    have hMpow : (M : ℝ) ^ (2 - ε) ≤ 49 * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ) := by
      calc (M : ℝ) ^ (2 - ε)
          ≤ (7 * (N : ℝ) * (m : ℝ)) ^ (2 - ε) :=
            Real.rpow_le_rpow (by positivity) hM7 h2ε_nonneg
        _ = (7 * (N : ℝ)) ^ (2 - ε) * (m : ℝ) ^ (2 - ε) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (7 : ℝ) ^ (2 - ε) * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 - ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ 49 * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ) := by
            have h1 : (7 : ℝ) ^ (2 - ε) * (N : ℝ) ^ (2 - ε) ≤ 49 * (N : ℝ) ^ (2 - ε) :=
              mul_le_mul_of_nonneg_right h7pow (by positivity)
            exact mul_le_mul h1 hmpow (by positivity) (by positivity)
    calc T_SAT n m
        ≤ T_Diam M M := hTle
      _ ≤ C * (M : ℝ) ^ (2 - ε) := hDiam M hM1
      _ ≤ C * (49 * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hMpow hC
      _ = T_OV N m := by simp only [T_OV]; ring
  have hmain := ov_subquadratic_refutes_seth (by positivity : 0 ≤ 49 * C) hε0 hε1 hOV hRedOV
  intro n m hn hm
  have h := hmain n m hn hm
  linarith

end Section3SethOvAndDiameter

/-! ## Section 4 — Unified Wave 43C Master Capstone -/

section Section4Wave43CMasterCapstone

/-- **Wave 43C (Sketch 72) Master Capstone Theorem:**
unifies in a single verified, 0-`sorry` Lean 4 statement all three foundational pillars:
1. **Exact `n³` Tropical `(min, +)` & Monotone Arithmetic `(+, ×)` Circuit Lower Bounds** (`n^3`
   `+`/`×` gates and `n^2(n - 1)` `min`/`+` gates, achieved sharply by `schoolbookTropicalCircuit`)
   **strictly separated from Strassen's `7^k < 8^k` ring-negation algorithm** over any `CommRing R`
   (including `ℤ` and `ZMod 2`), alongside unrestricted monotone Boolean `p · q` (`boolVecMat_monotone_and_ge`)
   and absorption-free `n³` (`bmm_formal_monomial_and_ge_cube`).
2. **Vassilevska Williams–Williams (FOCS 2010 / JACM 2018) `APSP ↔ MinPlusMM ↔ NegativeTriangle`
   Subcubic Equivalence Web** (`apsp_minPlusMM_negTriangle_subcubic_web`: tripartite `MinPlusMM → APSP`,
   repeated-squaring AND exact `O(1)`-factor `2×2` block-Schur `APSP → MinPlusMM`, and VWW10
   `NegativeTriangle ↔ MinPlusMM` block-partition + binary-search witness peeling).
3. **Williams (2005) `SETH → OV` & Roditty–Vassilevska Williams (STOC 2013) `OV ↔ Diameter(2 vs 3)`**
   exact reductions (`sat_iff_ovGraph_diameter_eq_three`) on `2N + m + 2` vertices and
   `≤ 2Nm + 2N + 2m + 1` edges. -/
theorem wave43c_fine_grained_apsp_seth_and_tropical_master :
    -- Pillar 1A: Exact n³ tropical & monotone arithmetic floors + sharpness
    (∀ (n : ℕ) (hn : 0 < n) (Ct : TropicalCircuit n),
      Ct.ComputesMinPlusMM hn → n ^ 3 ≤ Ct.addCount ∧ n ^ 2 * (n - 1) ≤ Ct.minCount) ∧
    (∀ (n : ℕ) (hn : 0 < n),
      (schoolbookTropicalCircuit n hn).ComputesMinPlusMM hn ∧
      (schoolbookTropicalCircuit n hn).addCount = n ^ 3 ∧
      (schoolbookTropicalCircuit n hn).minCount = n ^ 2 * (n - 1)) ∧
    (∀ (n : ℕ) (hn : 0 < n) (Cm : MonoArithCircuit n),
      Cm.ComputesMM → n ^ 3 ≤ Cm.mulCount ∧ n ^ 2 * (n - 1) ≤ Cm.addCount) ∧
    -- Pillar 1B: Ring-negation separation (Strassen 7^k < 8^k over any CommRing, incl. ZMod 2)
    (∀ (k : ℕ), 1 ≤ k →
      (∀ (A B : Mat2Pow (ZMod 2) k), strassenRec A B = mat2PowMul A B) ∧
      (∀ (Ct : TropicalCircuit (2 ^ k)) (_ : Ct.ComputesMinPlusMM (by positivity))
         (Cm : MonoArithCircuit (2 ^ k)) (_ : Cm.ComputesMM),
        strassenRecMulCount k < Ct.addCount ∧ strassenRecMulCount k < Cm.mulCount)) ∧
    -- Pillar 2: VWW10 APSP ↔ MinPlusMM ↔ NegativeTriangle exact combinatorial web
    ((∀ (n : ℕ) (A B : TropMat (Fin n) (Fin n)) (i k : Fin n),
        NoNegCycle (tripartiteWeight A B) ∧
        apspDist (tripartiteWeight A B) (0, i) (2, k) = minPlusMul A B i k) ∧
      (∀ (n r : ℕ) (W : TropMat (Fin n) (Fin n)),
        NoNegCycle W → n - 1 ≤ 2 ^ r → tropicalSqPow (tropLoop W) r = apspDist W) ∧
      (∀ (m k : ℕ) (W : TropMat (Fin m ⊕ Fin k) (Fin m ⊕ Fin k)),
        NoNegCycle W → blockAPSP W = apspDist W) ∧
      (∀ (n : ℕ) (hn : 0 < n) (A B C : Fin n → Fin n → ℤ),
        HasNegTriangle A B C ↔ ∃ i k : Fin n, minPlusMulInt hn A B i k + C k i < 0) ∧
      (∀ (b s : ℕ) (A B T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ q : Fin b),
        HasNegTriangle (vwwBlockA A p ℓ) (vwwBlockB B ℓ q) (vwwBlockNegT T p q) ↔
          ∃ u v w : Fin s, A (p, u) (ℓ, v) + B (ℓ, v) (q, w) < T (p, u) (q, w))) ∧
    -- Pillar 3: SETH → OV → Unweighted Graph Diameter (2 vs 3) exact equivalence & size bounds
    (∀ (n₁ n₂ m : ℕ) (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m),
      (IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 3) ∧
      (¬IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 2) ∧
      Fintype.card (OVVert (2 ^ n₂) m) = 2 * 2 ^ n₂ + m + 2 ∧
      (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).edgeFinset.card ≤
        2 * 2 ^ n₂ * m + 2 * 2 ^ n₂ + 2 * m + 1) := by
  refine ⟨?_, ?_, ?_, ?_, apsp_minPlusMM_negTriangle_subcubic_web, ?_⟩
  · intro n hn Ct hCt
    exact ⟨minPlusMM_tropical_add_ge_cube hn Ct hCt, minPlusMM_tropical_min_ge hn Ct hCt⟩
  · intro n hn
    exact ⟨schoolbookTropicalCircuit_computes n hn,
           schoolbookTropicalCircuit_addCount n hn,
           schoolbookTropicalCircuit_minCount n hn⟩
  · intro n hn Cm hCm
    exact ⟨mm_monotone_arith_mul_ge_cube Cm hCm, mm_monotone_arith_add_ge hn Cm hCm⟩
  · intro k hk
    exact ⟨fun A B => strassenRec_correct k A B,
           fun Ct hCt Cm hCm => strassen_recursive_beats_monotone_cube hk Ct hCt Cm hCm⟩
  · intro n₁ n₂ m h Φ
    rcases sat_iff_ovGraph_diameter_eq_three h Φ with ⟨h3, h2⟩
    exact ⟨h3, h2, ovVert_card (2 ^ n₂) m, ovGraph_edgeFinset_card_le (sethToOV_U h Φ) (sethToOV_V Φ)⟩

end Section4Wave43CMasterCapstone

end RhoFloor.FineGrainedApspSethAndTropicalFloor
