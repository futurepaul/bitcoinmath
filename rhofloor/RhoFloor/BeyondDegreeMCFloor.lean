module

public import RhoFloor.LayerSliceMCFloor
public import RhoFloor.ConcreteCircuitPush9
public import RhoFloor.Low20Cert8
public import RhoFloor.Low20Cert9
public import RhoFloor.Low20Cert10
public import RhoFloor.Low20Cert11
public import RhoFloor.PTFDeg9All256Push
public import RhoFloor.Compression

/-!
# Beyond-Degree Multiplicative Complexity (`MC`) Invariants, Affine-Subspace Collapse, Symplectic Rank, Algebraic Immunity, Top-Degree Plücker Rigidity, `AND`-Depth Floors, and the `Missing Lemma #3` Ceiling

This module attacks **Smuggler #3** (multiplicative complexity `MC` with unlimited free `XOR`) beyond
the elementary `f2Degree - 1` floor of `LayerSliceMCFloor`, composing directly with
`LayerSliceMCFloor`, `ConcreteCircuitPush9`, `Low16Cert`, `Low18Cert1..3`, `Low20Cert8..11`,
`PTFDeg9All256Push`, and `Compression`:

1. **Section 1 — Core `𝔽₂` ANF Algebra, Affine-Subspace Collapse, `Mirwald–Schnorr` Symplectic Rank,
   Exact Algebraic Immunity (`AI`), & Universal Top-Degree Plücker Rigidity:**
   * Exact Möbius inversion (`f2_anf_expansion`), ANF product formula (`f2MonomialCoeff_and_eq_sum`),
     and degree subadditivity (`f2Degree_and_le_add`).
   * **Fundamental `MC` Affine-Subspace Collapse (`mcCircuit_affine_on_codim_subspace`):** every
     `MCCircuit n 1` restricts to an affine function on a coset `x₀ + W` of dimension `≥ n - C.mcSize`
     (codimension `≤ C.mcSize`) around any prescribed basepoint `x₀`, yielding the exact
     affine-codimension floor `mc_ge_of_no_affine_subspace`.
   * **Mirwald–Schnorr Symplectic Bilinear-Rank Theorem (`mc_ge_half_symplectic_rank`):** for every
     quadratic (`f2Degree ≤ 2`) Boolean function `q` and every unbounded-depth `MCCircuit n 1`
     computing `q`, `(symplecticMatrix q).rank ≤ 2 * C.mcSize`. Instantiated on `innerProdMod2 k`
     (`deg = 2`, `deg - 1 = 1`), giving `k ≤ C.mcSize` (`128 ≤ C.mcSize` at `n = 256`: an exact
     `128×` beyond-degree separation!).
   * **Exact Algebraic Immunity (`algImmunity`) Lower Bounds:** proves BOTH the universal bound
     `algImmunity_le_mcSize_add_one` (`AI(f) ≤ C.mcSize + 1`, tight at `m = 0, 1`) AND the sharp
     beyond-degree bound `algImmunity_le_mcSize_of_ge_two` (`2 ≤ C.mcSize → AI(f) ≤ C.mcSize`,
     hence `3 ≤ AI(f) → AI(f) ≤ C.mcSize` unconditionally!), instantiated on `majOdd k`
     (`k + 1 ≤ algImmunity (majOdd k)`), proving `4 ≤ MC(maj7)` strictly past `f2Degree maj7 - 1 = 3`!
   * **Universal Top-Degree Exterior Decomposability & Grassmannian Plücker Rigidity
     (`mcCircuit_topDegree_decomposable`, `mcCircuit_topDegree_plucker_zero`):** for EVERY
     `MCCircuit n 1` of size `m`, its degree-`(m + 1)` homogeneous ANF part equals the top
     `(m + 1)`-form of a single product of `m + 1` linear forms, and therefore satisfies every
     3-term Plücker relation `c(A ∪ {i,j}) c(A ∪ {k,l}) + c(A ∪ {i,k}) c(A ∪ {j,l}) + c(A ∪ {i,l}) c(A ∪ {j,k}) = 0`!

2. **Section 2 — Concrete `secp256k1` `Low20` Breakthroughs, `r`-Step Affine Peeling, & Kernel-Verified
   Sketch 13 `secp6k1` Exact Beyond-Degree Witnesses:**
   * Combining the 8 certified `Low20` slices (`{0, 1, 2, 3, 8, 9, 10, 11}`, fixing bit `18 = 0`)
     certifies `19 ≤ anfDegree(isValidSecpXBool)` and `19 ≤ exactRealDeg(isValidSecpXBool)`
     (`+1` past `ConcreteCircuitPush9`!), immediately upgrading Bitcoin's 256-bit `secp256k1`
     curve-membership floors to **`18 ≤ C.mcSize`** (`+4` past `LayerSliceMCFloor`!) and
     **`18 ≤ C.nonlinearGateCount`** in full `B_2` (`+1` past Push #9!), PLUS upgrading
     `secp256k1PatternValid 65536` via `PTFDeg9All256Push` to **`39 ≤ C.mcSize`** (`+4` past `35`)!
   * Formalizes `r`-step affine-hyperplane peeling (`mcCircuit_hyperplane_peel`,
     `mc_ge_of_no_hyperplane_deg_drop`).
   * **Sketch 13 `secp6k1` (`p = 43`, `y² = x³ + 7`, 6-bit `secp`) Kernel-Verified Exact Theorems:**
     - **In-field (`x < 43`, all 21 off-field don't-cares unconstrained):** proves an explicit
       degree-`4` completion exists (so `f2Degree - 1` is capped at `3`), yet proves **`4 ≤ C.mcSize`**
       strictly beyond `deg - 1 = 3` via a single 4-monomial Plücker witness `A = {1, 2}, (0, 3, 4, 5)`
       touching ZERO don't-cares, matched by an explicit verified 4-`AND`-gate circuit (`EXACT MC = 4`)!
     - **Total Boolean (`N = 64`):** proves **`5 ≤ C.mcSize`** (`deg = 6`) and **`3 ≤ mcCircuitAndDepth C`**,
       matched by Sketch 13's verified 5-`AND`-gate, `AND`-depth-`4` circuit (`EXACT MC = 5`)!

3. **Section 3 — `mcCircuitAndDepth` Impossibility Wall (`5 ≤ mcCircuitAndDepth C` on `secp256k1`),
   Single-Subspace `≤ n` Barrier, & Boyar–Find–Peralta `2^{n/2}` Shannon Counting (`Missing Lemma #3`):**
   * Defines `mcCircuitAndDepth`, proves `f2Degree_le_two_pow_andDepth` (`f2Degree ≤ 2 ^ mcCircuitAndDepth C`)
     and `mcCircuit_andDepth_le_mcSize`, yielding **`5 ≤ mcCircuitAndDepth C`** on single-key 256-bit
     `secp256k1` `isValidSecpXBool` — proving NO `MCCircuit` of `AND`-depth `≤ 4` of ANY size
     (even `10^{100}` `AND` gates and unlimited free `XOR`) can compute `isValidSecpXBool`!
   * Proves all single-subspace / degree / symplectic / algebraic-immunity invariants (including
     Courtois–Meier `2 * algImmunity f ≤ n + 1`) are unconditionally capped at `≤ n` (`≤ 256` on
     `secp256k1`), while exact `MCCircuit` counting via `RhoFloor.Compression` proves almost all
     `n`-bit Boolean functions require `C.mcSize > 2 ^ (n / 2) / 2` (`> 2 ^ 127` on `n = 256`),
     formally diagnosing **Missing Lemma #3**.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.BeyondDegreeMCFloor

open scoped BigOperators Matrix
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.ConcreteCircuitPush4
open RhoFloor.ConcreteCircuitPush9
open RhoFloor.Low16Cert
open RhoFloor.Low18Cert1
open RhoFloor.Low18Cert2
open RhoFloor.Low18Cert3
open RhoFloor.Low20Cert8
open RhoFloor.Low20Cert9
open RhoFloor.Low20Cert10
open RhoFloor.Low20Cert11
open RhoFloor.PTFDeg9All256Push
open RhoFloor.Compression

/-! ## Section 1: Core `𝔽₂` ANF Algebra & Beyond-Degree `MC` Engines -/

/-! ### 1.1 Exact `𝔽₂` Möbius Inversion (ANF Expansion) & Product Formula -/

/-- Support of a Boolean vector `x : Fin n → Bool`: indices where `x i = true`. -/
def boolSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

/-- Characteristic Boolean vector of a subset `S : Finset (Fin n)`. -/
def subsetToBoolVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

@[simp] theorem mem_boolSupp {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    i ∈ boolSupp x ↔ x i = true := by
  simp [boolSupp]

@[simp] theorem boolSupp_subsetToBoolVec {n : ℕ} (S : Finset (Fin n)) :
    boolSupp (subsetToBoolVec S) = S := by
  ext i; simp [boolSupp, subsetToBoolVec]

@[simp] theorem subsetToBoolVec_boolSupp {n : ℕ} (x : Fin n → Bool) :
    subsetToBoolVec (boolSupp x) = x := by
  funext i; cases h : x i <;> simp [boolSupp, subsetToBoolVec, h]

theorem mem_f2Cube_iff_boolSupp_subset {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) :
    x ∈ f2Cube S ↔ boolSupp x ⊆ S := by
  simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff, mem_boolSupp]
  constructor
  · intro h i hi
    by_contra hnot
    have := h i hnot
    simp [hi] at this
  · intro h i hnot
    cases hx : x i
    · rfl
    · exact absurd (h hx) hnot

/-- Indicator of the monomial `∏_{i ∈ S} x_i` in `ZMod 2`. -/
def monomialEvalZ2 {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ZMod 2 :=
  ∏ i ∈ S, boolToZ2 (x i)

theorem monomialEvalZ2_eq_ite {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    monomialEvalZ2 S x = if S ⊆ boolSupp x then 1 else 0 := by
  unfold monomialEvalZ2
  by_cases h : S ⊆ boolSupp x
  · simp only [h, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi => ?_
    have hxi : x i = true := (mem_boolSupp x i).mp (h hi)
    simp [hxi, boolToZ2]
  · simp only [h, ↓reduceIte]
    rw [Finset.not_subset] at h
    obtain ⟨i, hiS, hnot⟩ := h
    have hxi : x i = false := by cases hx : x i <;> simp_all [mem_boolSupp]
    exact Finset.prod_eq_zero hiS (by simp [hxi, boolToZ2])

theorem monomialEvalZ2_union {n : ℕ} (A B : Finset (Fin n)) (x : Fin n → Bool) :
    monomialEvalZ2 A x * monomialEvalZ2 B x = monomialEvalZ2 (A ∪ B) x := by
  rw [monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite]
  by_cases hA : A ⊆ boolSupp x <;> by_cases hB : B ⊆ boolSupp x <;>
    simp [hA, hB, Finset.union_subset_iff]

private theorem two_pow_eq_ite_z2 (k : ℕ) :
    ((2 : ZMod 2) ^ k) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k' =>
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [pow_succ, h2]

private theorem card_interval_subsets_z2 {n : ℕ} (A B : Finset (Fin n)) (hAB : A ⊆ B) :
    (((Finset.univ.filter fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B).card : ℕ) : ZMod 2) =
      if A = B then 1 else 0 := by
  have hbij : (Finset.univ.filter fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B).card =
      (B \ A).powerset.card := by
    refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.2 (Finset.Subset.refl A))
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.1, ← Finset.sdiff_union_of_subset hS₂.1, hEq]
    · intro T hT
      have hTsub : T ⊆ B \ A := Finset.mem_powerset.mp hT
      refine ⟨A ∪ T, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.subset_union_left, Finset.union_subset hAB (hTsub.trans Finset.sdiff_subset)⟩
      · have hdisj : Disjoint A T := Finset.disjoint_of_subset_right hTsub disjoint_sdiff_self_right
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hiA | hiT, hnot⟩
          · exact absurd hiA hnot
          · exact hiT
        · intro hiT
          exact ⟨Or.inr hiT, Finset.disjoint_right.mp hdisj hiT⟩
  rw [hbij, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_ite_z2]
  have hiff : (B \ A).card = 0 ↔ A = B := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun hBA => Finset.Subset.antisymm hAB hBA, fun h => h ▸ Finset.Subset.refl A⟩
  by_cases h : A = B
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- **Exact `𝔽₂` Möbius Inversion (ANF Expansion):** every Boolean function equals the `ZMod 2`
sum of its ANF monomials `f2MonomialCoeff f S * ∏_{i ∈ S} x_i`. -/
theorem f2_anf_expansion {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    boolToZ2 (f x) = ∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S x := by
  classical
  simp_rw [f2MonomialCoeff, monomialEvalZ2_eq_ite, Finset.sum_mul]
  have hrewrite :
      (∑ S : Finset (Fin n), ∑ y ∈ f2Cube S, boolToZ2 (f y) * (if S ⊆ boolSupp x then (1 : ZMod 2) else 0)) =
      ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
        if boolSupp y ⊆ S ∧ S ⊆ boolSupp x then boolToZ2 (f y) else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hfilt : f2Cube S = Finset.univ.filter (fun y => y ∈ f2Cube S) := by ext y; simp
    conv_lhs => rw [hfilt]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mem_f2Cube_iff_boolSupp_subset]
    by_cases h1 : boolSupp y ⊆ S <;> by_cases h2 : S ⊆ boolSupp x <;> simp [h1, h2]
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      (∑ S : Finset (Fin n), if boolSupp y ⊆ S ∧ S ⊆ boolSupp x then boolToZ2 (f y) else 0) =
      if y = x then boolToZ2 (f x) else 0 := fun y => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hsub : boolSupp y ⊆ boolSupp x
    · rw [card_interval_subsets_z2 (boolSupp y) (boolSupp x) hsub]
      have heq_iff : boolSupp y = boolSupp x ↔ y = x := by
        constructor
        · intro h; rw [← subsetToBoolVec_boolSupp y, ← subsetToBoolVec_boolSupp x, h]
        · intro h; rw [h]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, mt heq_iff.mp hyx]
    · have hempty : (Finset.univ.filter fun S : Finset (Fin n) =>
          boolSupp y ⊆ S ∧ S ⊆ boolSupp x) = ∅ := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2; exact hsub (h1.trans h2)
      have hne : y ≠ x := fun h => hsub (by rw [h])
      simp [hempty, hne]
  simp_rw [hinner]
  simp

/-- ANF coefficient of a single indicator monomial `A`: `1` iff `A = S`, else `0`. -/
theorem f2MonomialCoeff_monomial {n : ℕ} (A S : Finset (Fin n)) :
    (∑ x ∈ f2Cube S, monomialEvalZ2 A x) = if A = S then 1 else 0 := by
  classical
  simp_rw [monomialEvalZ2_eq_ite]
  have hsum : (∑ x ∈ f2Cube S, if A ⊆ boolSupp x then (1 : ZMod 2) else 0) =
      (((f2Cube S).filter fun x => A ⊆ boolSupp x).card : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hcard : ((f2Cube S).filter fun x => A ⊆ boolSupp x).card =
      (Finset.univ.filter fun T : Finset (Fin n) => A ⊆ T ∧ T ⊆ S).card := by
    refine Finset.card_bij (fun x _ => boolSupp x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, (mem_f2Cube_iff_boolSupp_subset x S).mp hx.1⟩
    · intro x₁ _ x₂ _ hEq
      rw [← subsetToBoolVec_boolSupp x₁, ← subsetToBoolVec_boolSupp x₂, hEq]
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨subsetToBoolVec T, ?_, boolSupp_subsetToBoolVec T⟩
      simp only [Finset.mem_filter, mem_f2Cube_iff_boolSupp_subset, boolSupp_subsetToBoolVec]
      exact ⟨hT.2, hT.1⟩
  rw [hcard]
  by_cases hAS : A ⊆ S
  · exact card_interval_subsets_z2 A S hAS
  · have hempty : (Finset.univ.filter fun T : Finset (Fin n) => A ⊆ T ∧ T ⊆ S) = ∅ := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h1 h2; exact hAS (h1.trans h2)
    have hne : A ≠ S := fun h => hAS (by rw [h])
    simp [hempty, hne]

/-- Uniqueness of ANF representation: summing `c A * monomialEvalZ2 A x` recovers `c S`. -/
theorem f2MonomialCoeff_of_anf_sum {n : ℕ} (c : Finset (Fin n) → ZMod 2)
    (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, boolToZ2 (f x) = ∑ A : Finset (Fin n), c A * monomialEvalZ2 A x)
    (S : Finset (Fin n)) :
    f2MonomialCoeff f S = c S := by
  unfold f2MonomialCoeff
  simp_rw [hf]
  rw [Finset.sum_comm]
  have hterm : ∀ A : Finset (Fin n),
      (∑ x ∈ f2Cube S, c A * monomialEvalZ2 A x) = if A = S then c S else 0 := fun A => by
    rw [← Finset.mul_sum, f2MonomialCoeff_monomial]
    by_cases h : A = S
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

/-- Two Boolean functions with identical ANF coefficients are equal. -/
theorem fun_eq_of_f2MonomialCoeff_eq {n : ℕ} {f g : (Fin n → Bool) → Bool}
    (h : ∀ S : Finset (Fin n), f2MonomialCoeff f S = f2MonomialCoeff g S) :
    f = g := by
  funext x
  have h1 := f2_anf_expansion f x
  have h2 := f2_anf_expansion g x
  simp_rw [h] at h1
  have hz : boolToZ2 (f x) = boolToZ2 (g x) := h1.trans h2.symm
  cases hf : f x <;> cases hg : g x <;> first | rfl | (rw [hf, hg] at hz; exact absurd hz (by decide))

/-- **Exact ANF Product Formula:** the coefficient of `S` in `f && g` is the `ZMod 2` sum of
`f2MonomialCoeff f A * f2MonomialCoeff g B` over all pairs `(A, B)` with `A ∪ B = S`. -/
theorem f2MonomialCoeff_and_eq_sum {n : ℕ} (f g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    f2MonomialCoeff (fun x => f x && g x) S =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if A ∪ B = S then f2MonomialCoeff f A * f2MonomialCoeff g B else 0 := by
  classical
  have hfg : ∀ x : Fin n → Bool,
      boolToZ2 (f x && g x) =
        ∑ U : Finset (Fin n),
          (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
            if A ∪ B = U then f2MonomialCoeff f A * f2MonomialCoeff g B else 0) *
          monomialEvalZ2 U x := fun x => by
    rw [boolToZ2_and, f2_anf_expansion f x, f2_anf_expansion g x, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hmul : ∀ A B : Finset (Fin n),
        f2MonomialCoeff f A * monomialEvalZ2 A x * (f2MonomialCoeff g B * monomialEvalZ2 B x) =
        (f2MonomialCoeff f A * f2MonomialCoeff g B) * monomialEvalZ2 (A ∪ B) x := fun A B => by
      rw [← monomialEvalZ2_union]; ring
    simp_rw [hmul]
    symm
    calc ∑ U : Finset (Fin n),
            (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
              if A ∪ B = U then f2MonomialCoeff f A * f2MonomialCoeff g B else 0) *
            monomialEvalZ2 U x
        = ∑ U : Finset (Fin n), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
            if A ∪ B = U then (f2MonomialCoeff f A * f2MonomialCoeff g B) * monomialEvalZ2 U x else 0 := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
      _ = ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), ∑ U : Finset (Fin n),
            if A ∪ B = U then (f2MonomialCoeff f A * f2MonomialCoeff g B) * monomialEvalZ2 U x else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
            (f2MonomialCoeff f A * f2MonomialCoeff g B) * monomialEvalZ2 (A ∪ B) x := by
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
          simp
  exact f2MonomialCoeff_of_anf_sum _ (fun x => f x && g x) hfg S

/-- **`f2Degree` Subadditivity under `AND`:** `f2Degree (f && g) ≤ f2Degree f + f2Degree g`. -/
theorem f2Degree_and_le_add {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    f2Degree (fun x => f x && g x) ≤ f2Degree f + f2Degree g := by
  rw [f2Degree_le_iff]
  intro S hne
  rw [f2MonomialCoeff_and_eq_sum] at hne
  by_contra hgt
  apply hne
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
  split_ifs with hAB
  · by_cases hA : f2MonomialCoeff f A = 0
    · simp [hA]
    · by_cases hB : f2MonomialCoeff g B = 0
      · simp [hB]
      · have hAd : A.card ≤ f2Degree f := f2Degree_le_iff.mp le_rfl A hA
        have hBd : B.card ≤ f2Degree g := f2Degree_le_iff.mp le_rfl B hB
        have hU : S.card ≤ A.card + B.card := by
          rw [← hAB]; exact Finset.card_union_le A B
        omega
  · rfl

/-- **`f2Degree` under `XOR`:** `f2Degree (xor f g) ≤ max (f2Degree f) (f2Degree g)`. -/
theorem f2Degree_xor_le_max {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    f2Degree (fun x => xor (f x) (g x)) ≤ max (f2Degree f) (f2Degree g) := by
  rw [f2Degree_le_iff]
  intro S hne
  rw [f2MonomialCoeff_xor] at hne
  by_cases hf : f2MonomialCoeff f S = 0
  · rw [hf, zero_add] at hne
    exact le_trans (f2Degree_le_iff.mp le_rfl S hne) (le_max_right _ _)
  · exact le_trans (f2Degree_le_iff.mp le_rfl S hf) (le_max_left _ _)

/-- Constant functions have `f2Degree = 0`. -/
theorem f2Degree_const {n : ℕ} (c : Bool) : f2Degree (fun _ : Fin n → Bool => c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [f2Degree_le_iff]
  intro S hne
  by_contra hpos
  exact hne (f2MonomialCoeff_const c S (Finset.card_pos.mp (by omega)))

/-- Affine forms have `f2Degree ≤ 1`. -/
theorem f2Degree_mcAffine_le_one {n : ℕ} (a : MCAffine n) : f2Degree a.eval ≤ 1 := by
  rw [f2Degree_le_iff]
  intro S hne
  by_contra hgt
  exact hne (f2MonomialCoeff_mcAffine_eq_zero a S (by omega))

/-- Negating a Boolean function (`!f`) does not increase `f2Degree` (preserves it for `deg ≥ 1`). -/
theorem f2Degree_not_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    f2Degree (fun x => !(f x)) ≤ f2Degree f := by
  have heq : (fun x => !(f x)) = fun x => xor true (f x) := by funext x; cases f x <;> rfl
  rw [heq]
  have h := f2Degree_xor_le_max (fun _ : Fin n → Bool => true) f
  simpa [f2Degree_const] using h

/-- `f2Degree` is always bounded above by the number of variables `n`. -/
theorem f2Degree_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) : f2Degree f ≤ n := by
  rw [f2Degree_le_iff]
  intro S _
  simpa using S.card_le_univ

/-- Exact top-degree exterior wedge formula for `f && g`: when `f2Degree f ≤ d₁`,
`f2Degree g ≤ d₂`, and `S.card = d₁ + d₂`, `f2MonomialCoeff (f && g) S` depends ONLY on the
degree-`d₁` coefficients of `f` and degree-`d₂` coefficients of `g`. -/
theorem f2MonomialCoeff_and_topDegree {n d₁ d₂ : ℕ} {f g : (Fin n → Bool) → Bool}
    (hf : f2Degree f ≤ d₁) (hg : f2Degree g ≤ d₂)
    (S : Finset (Fin n)) (hS : S.card = d₁ + d₂) :
    f2MonomialCoeff (fun x => f x && g x) S =
      ∑ A ∈ S.powersetCard d₁, f2MonomialCoeff f A * f2MonomialCoeff g (S \ A) := by
  classical
  rw [f2MonomialCoeff_and_eq_sum]
  have hterm : ∀ A : Finset (Fin n),
      (∑ B : Finset (Fin n), if A ∪ B = S then f2MonomialCoeff f A * f2MonomialCoeff g B else 0) =
      if A ∈ S.powersetCard d₁ then f2MonomialCoeff f A * f2MonomialCoeff g (S \ A) else 0 := fun A => by
    by_cases hA : A ∈ S.powersetCard d₁
    · simp only [hA, ↓reduceIte]
      rw [Finset.mem_powersetCard] at hA
      have huniq : ∀ B : Finset (Fin n),
          (if A ∪ B = S then f2MonomialCoeff f A * f2MonomialCoeff g B else 0) =
          if B = S \ A then f2MonomialCoeff f A * f2MonomialCoeff g (S \ A) else 0 := fun B => by
        by_cases hB : B = S \ A
        · subst hB
          have hu : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset hA.1
          simp [hu]
        · simp only [hB, ↓reduceIte]
          split_ifs with hAB
          · by_cases hgz : f2MonomialCoeff g B = 0
            · simp [hgz]
            · have hBd : B.card ≤ d₂ := le_trans (f2Degree_le_iff.mp le_rfl B hgz) hg
              have hdisj : Disjoint A B := by
                rw [Finset.disjoint_iff_inter_eq_empty]
                have hcu := Finset.card_union_add_card_inter A B
                rw [hAB, hS, hA.2] at hcu
                exact Finset.card_eq_zero.mp (by omega)
              have hBeq : B = S \ A := by
                rw [← hAB, Finset.union_sdiff_cancel_left hdisj]
              exact absurd hBeq hB
          · rfl
      simp_rw [huniq]
      simp
    · simp only [hA, ↓reduceIte]
      refine Finset.sum_eq_zero fun B _ => ?_
      split_ifs with hAB
      · by_cases hfz : f2MonomialCoeff f A = 0
        · simp [hfz]
        · by_cases hgz : f2MonomialCoeff g B = 0
          · simp [hgz]
          · have hAd : A.card ≤ d₁ := le_trans (f2Degree_le_iff.mp le_rfl A hfz) hf
            have hBd : B.card ≤ d₂ := le_trans (f2Degree_le_iff.mp le_rfl B hgz) hg
            have hU : S.card ≤ A.card + B.card := by rw [← hAB]; exact Finset.card_union_le A B
            have hAcard : A.card = d₁ := by omega
            have hAsub : A ⊆ S := by rw [← hAB]; exact Finset.subset_union_left
            exact absurd (Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩) hA
      · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext A
  simp

/-- Shifting inputs by `base` (`shiftCube base`) does not change `f2Degree`. -/
theorem f2Degree_shiftCube_le {n : ℕ} (base : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    f2Degree (fun x => f (shiftCube base x)) ≤ f2Degree f := by
  classical
  -- Induct on Hamming weight of `base` or directly expand `f` via ANF!
  have hexp : ∀ x : Fin n → Bool,
      boolToZ2 (f (shiftCube base x)) =
        ∑ S : Finset (Fin n),
          f2MonomialCoeff f S * ∏ i ∈ S, (boolToZ2 (base i) + boolToZ2 (x i)) := fun x => by
    rw [f2_anf_expansion f (shiftCube base x)]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    unfold monomialEvalZ2 shiftCube
    refine Finset.prod_congr rfl fun i _ => boolToZ2_xor (base i) (x i)
  rw [f2Degree_le_iff]
  intro T hne
  -- Compute coefficient of T directly from `hexp`:
  have hcoeff : f2MonomialCoeff (fun x => f (shiftCube base x)) T =
      ∑ S : Finset (Fin n), f2MonomialCoeff f S *
        (∑ x ∈ f2Cube T, ∏ i ∈ S, (boolToZ2 (base i) + boolToZ2 (x i))) := by
    unfold f2MonomialCoeff
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
  rw [hcoeff] at hne
  by_contra hgt
  apply hne
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hfz : f2MonomialCoeff f S = 0
  · simp [hfz]
  · have hSd : S.card ≤ f2Degree f := f2Degree_le_iff.mp le_rfl S hfz
    have hnot : ¬ T ⊆ S := fun hTS => by
      have := Finset.card_le_card hTS; omega
    obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hnot
    -- The product `∏ i ∈ S, (base i + x i)` is independent of `x j` since `j ∉ S`!
    have hzero : (∑ x ∈ f2Cube T, ∏ i ∈ S, (boolToZ2 (base i) + boolToZ2 (x i))) = 0 := by
      let hfn : (Fin n → Bool) → Bool := fun x =>
        z2ToBool (∏ i ∈ S, (boolToZ2 (base i) + boolToZ2 (x i)))
      have hind : f2MonomialCoeff hfn T = 0 :=
        f2MonomialCoeff_of_indep hfn T hjT fun x => by
          unfold hfn; congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := fun h => hjS (h ▸ hi)
          simp [Function.update_of_ne hij]
      unfold f2MonomialCoeff at hind
      simpa [hfn, boolToZ2_z2ToBool] using hind
    rw [hzero, mul_zero]

/-! ### 1.2 Fundamental `MC` Affine-Subspace Collapse (`mcCircuit_affine_on_codim_subspace`) -/

/-- The linear functional `v ↦ ∑ i, mask i * v i` associated with an `MCAffine n`. -/
def mcAffineLinMap {n : ℕ} (a : MCAffine n) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ i : Fin n, boolToZ2 (a.mask i) * v i
  map_add' u v := by simp_rw [Pi.add_apply, mul_add]; exact Finset.sum_add_distrib
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

theorem mcAffine_eval_z2VecToBool {n : ℕ} (a : MCAffine n) (u : Fin n → ZMod 2) :
    boolToZ2 (a.eval (z2VecToBool u)) = boolToZ2 a.const + mcAffineLinMap a u := by
  rw [MCAffine.boolToZ2_eval]
  unfold MCAffine.evalZ2 mcAffineLinMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, z2VecToBool, boolToZ2_z2ToBool]

theorem mcAffine_eval_const_on_ker {n : ℕ} (a : MCAffine n) (x₀ v : Fin n → ZMod 2)
    (hv : mcAffineLinMap a v = 0) :
    a.eval (z2VecToBool (x₀ + v)) = a.eval (z2VecToBool x₀) := by
  have h1 : boolToZ2 (a.eval (z2VecToBool (x₀ + v))) = boolToZ2 (a.eval (z2VecToBool x₀)) := by
    rw [mcAffine_eval_z2VecToBool, mcAffine_eval_z2VecToBool, map_add, hv, add_zero]
  cases ha : a.eval (z2VecToBool (x₀ + v)) <;> cases hb : a.eval (z2VecToBool x₀) <;>
    first | rfl | (rw [ha, hb] at h1; exact absurd h1 (by decide))

/-- A Boolean function `f` is affine on the coset `x₀ + W` in `𝔽₂^n`. -/
def IsAffineOn {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∃ a : MCAffine n, ∀ v ∈ W, f (z2VecToBool (x₀ + v)) = a.eval (z2VecToBool (x₀ + v))

private theorem finrank_inf_ker_ge {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (W ⊓ LinearMap.ker φ : Submodule (ZMod 2) _) + 1 := by
  let ψ : W →ₗ[ZMod 2] ZMod 2 := φ.domRestrict W
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ 1 := by
    calc Module.finrank (ZMod 2) (LinearMap.range ψ)
        ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
      _ = 1 := Module.finrank_self (ZMod 2)
  have hker : Module.finrank (ZMod 2) (LinearMap.ker ψ) =
      Module.finrank (ZMod 2) (W ⊓ LinearMap.ker φ : Submodule (ZMod 2) _) := by
    let e : LinearMap.ker ψ ≃ₗ[ZMod 2] (W ⊓ LinearMap.ker φ : Submodule (ZMod 2) _) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  omega

/-- Inductive engine for `mcCircuit_affine_on_codim_subspace`: inside ANY subspace `W`, peeling `k`
`AND` gates restricts `C` to an affine function on `x₀ + W'` with `W' ≤ W` and
`finrank W ≤ finrank W' + k`. -/
theorem mcProgram_affine_on_codim_subspace {n : ℕ} :
    ∀ (k : ℕ) (P : MCProgram n k) (out : MCAffine (n + k))
      (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      ∃ (W' : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : MCAffine n),
        W' ≤ W ∧
        Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) W' + k ∧
        ∀ v ∈ W', (⟨k, P, fun _ => out⟩ : MCCircuit n 1).eval (z2VecToBool (x₀ + v)) 0 =
          a.eval (z2VecToBool (x₀ + v))
  | 0, .empty, out, _, W =>
      ⟨W, out, le_rfl, by omega, fun _ _ => rfl⟩
  | k + 1, P, out, x₀, W => by
      let g₀ := P.firstGate
      let φ := mcAffineLinMap g₀.1
      let W₁ : Submodule (ZMod 2) (Fin n → ZMod 2) := W ⊓ LinearMap.ker φ
      have hdim₁ : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) W₁ + 1 :=
        finrank_inf_ker_ge W φ
      let b₀ : Bool := g₀.1.eval (z2VecToBool x₀)
      let r : MCAffine n := if b₀ then g₀.2 else MCAffine.constForm false
      obtain ⟨W', a, hW'1, hdim', hev'⟩ :=
        mcProgram_affine_on_codim_subspace k (P.substFirstGate r) (out.substFirst r) x₀ W₁
      refine ⟨W', a, hW'1.trans inf_le_left, by omega, fun v hv => ?_⟩
      have hv1 : v ∈ W₁ := hW'1 hv
      have hker : φ v = 0 := hv1.2
      have hLconst : g₀.1.eval (z2VecToBool (x₀ + v)) = b₀ :=
        mcAffine_eval_const_on_ker g₀.1 x₀ v hker
      have hr_match : r.eval (z2VecToBool (x₀ + v)) =
          (P.firstGate.1.eval (z2VecToBool (x₀ + v)) && P.firstGate.2.eval (z2VecToBool (x₀ + v))) := by
        change r.eval (z2VecToBool (x₀ + v)) =
          (g₀.1.eval (z2VecToBool (x₀ + v)) && g₀.2.eval (z2VecToBool (x₀ + v)))
        rw [hLconst]
        unfold r
        cases b₀ <;> simp
      have hsub := congrFun (MCCircuit.eval_substFirst r P (fun _ => out) (z2VecToBool (x₀ + v)) hr_match) (0 : Fin 1)
      rw [← hsub]
      exact hev' v hv

/-- **Fundamental `MC` Affine-Subspace Collapse Theorem (`mcCircuit_affine_on_codim_subspace`):**
For EVERY `MCCircuit n 1` and ANY prescribed basepoint `x₀ : Fin n → ZMod 2`, there exists a linear
subspace `W ≤ (Fin n → ZMod 2)` of dimension `≥ n - C.mcSize` (`n ≤ finrank W + C.mcSize`) on
whose affine coset `x₀ + W` the circuit `C` restricts to an **affine (`𝔽₂`-degree `≤ 1`)** function! -/
theorem mcCircuit_affine_on_codim_subspace {n : ℕ} (C : MCCircuit n 1) (x₀ : Fin n → ZMod 2) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      n ≤ Module.finrank (ZMod 2) W + C.mcSize ∧
      IsAffineOn (fun x => C.eval x 0) x₀ W := by
  obtain ⟨W', a, _, hdim, hev⟩ :=
    mcProgram_affine_on_codim_subspace C.mcSize C.program (C.outputs 0) x₀ ⊤
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = n := by
    rw [finrank_top, Module.finrank_pi]
    simp
  refine ⟨W', by omega, a, hev⟩

/-- **Exact Affine-Codimension Lower Bound (`mc_ge_of_no_affine_subspace`):**
If `f` is non-affine on every affine subspace of dimension `≥ d`, then every `MCCircuit n 1`
computing `f` satisfies `n < C.mcSize + d` (hence `n - d + 1 ≤ C.mcSize` whenever `d ≤ n`). -/
theorem mc_ge_of_no_affine_subspace {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hno : ∀ (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      d ≤ Module.finrank (ZMod 2) W → ¬ IsAffineOn f x₀ W)
    (C : MCCircuit n 1) (hC : ∀ x, C.eval x 0 = f x) :
    n < C.mcSize + d := by
  obtain ⟨W, hdim, a, hev⟩ := mcCircuit_affine_on_codim_subspace C 0
  have haff : IsAffineOn f 0 W := ⟨a, fun v hv => by rw [← hC]; exact hev v hv⟩
  have hlt : Module.finrank (ZMod 2) W < d := by
    by_contra hge
    exact hno 0 W (by omega) haff
  omega

theorem mc_ge_sub_add_one_of_no_affine_subspace {n d : ℕ} (hd : d ≤ n)
    {f : (Fin n → Bool) → Bool}
    (hno : ∀ (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      d ≤ Module.finrank (ZMod 2) W → ¬ IsAffineOn f x₀ W)
    (C : MCCircuit n 1) (hC : ∀ x, C.eval x 0 = f x) :
    n - d + 1 ≤ C.mcSize := by
  have h := mc_ge_of_no_affine_subspace hno C hC
  omega

/-! ### 1.3 Mirwald–Schnorr Symplectic Bilinear-Rank Theorem & `IP_{2k}` (`128×` Beyond-Degree Separation!) -/

/-- Second directional derivative at `0` (bilinear derivative form over `ZMod 2`). -/
def bilinearDeriv {n : ℕ} (f : (Fin n → Bool) → Bool) (u v : Fin n → ZMod 2) : ZMod 2 :=
  boolToZ2 (f (z2VecToBool (u + v))) + boolToZ2 (f (z2VecToBool u)) +
  boolToZ2 (f (z2VecToBool v)) + boolToZ2 (f (z2VecToBool 0))

/-- Symplectic derivative matrix `B_f(i, j) = D_{e_i} D_{e_j} f(0)` over `ZMod 2`. -/
def symplecticMatrix {n : ℕ} (f : (Fin n → Bool) → Bool) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => bilinearDeriv f (Pi.single i 1) (Pi.single j 1)

private theorem z2_add_self_loc (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- For any affine function `a.eval`, the second directional derivative vanishes identically. -/
theorem bilinearDeriv_mcAffine_eq_zero {n : ℕ} (a : MCAffine n) (u v : Fin n → ZMod 2) :
    bilinearDeriv a.eval u v = 0 := by
  unfold bilinearDeriv
  simp_rw [mcAffine_eval_z2VecToBool]
  rw [map_add, map_zero]
  have h2 : ∀ z : ZMod 2, z + z = 0 := z2_add_self_loc
  calc (boolToZ2 a.const + (mcAffineLinMap a u + mcAffineLinMap a v)) +
        (boolToZ2 a.const + mcAffineLinMap a u) +
        (boolToZ2 a.const + mcAffineLinMap a v) +
        (boolToZ2 a.const + 0)
      = (boolToZ2 a.const + boolToZ2 a.const) + (boolToZ2 a.const + boolToZ2 a.const) +
        (mcAffineLinMap a u + mcAffineLinMap a u) + (mcAffineLinMap a v + mcAffineLinMap a v) := by ring
    _ = 0 := by simp [h2]

/-- Entry `(i, j)` of `symplecticMatrix f` for a quadratic function `f2Degree f ≤ 2` equals
`f2MonomialCoeff f {i, j}` for `i ≠ j` and `0` on the diagonal `i = j`. -/
private theorem monomial_bilinearDeriv_deg_le_two {n : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ 2)
    (u v : Fin n → ZMod 2) :
    monomialEvalZ2 S (z2VecToBool (u + v)) + monomialEvalZ2 S (z2VecToBool u) +
    monomialEvalZ2 S (z2VecToBool v) + monomialEvalZ2 S (z2VecToBool 0) =
    if S.card = 2 then
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ S = {i, j} then u i * v j else 0
    else 0 := by
  have hev : ∀ w : Fin n → ZMod 2, monomialEvalZ2 S (z2VecToBool w) = ∏ i ∈ S, w i := fun w => by
    unfold monomialEvalZ2 z2VecToBool
    refine Finset.prod_congr rfl fun i _ => boolToZ2_z2ToBool (w i)
  simp_rw [hev]
  have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    subst hSe
    simp only [Finset.prod_empty, Finset.card_empty, OfNat.zero_ne_ofNat, ↓reduceIte]
    decide
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.prod_singleton, Pi.add_apply, Pi.zero_apply, Finset.card_singleton,
      OfNat.one_ne_ofNat, ↓reduceIte]
    have : u a + v a + u a + v a + 0 = (u a + u a) + (v a + v a) := by ring
    rw [this, z2_add_self_loc, z2_add_self_loc, add_zero]
  · simp only [h2, ↓reduceIte]
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    simp only [Finset.prod_pair hab, Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
    have hLHS : (u a + v a) * (u b + v b) + u a * u b + v a * v b = u a * v b + u b * v a := by
      have : (u a + v a) * (u b + v b) + u a * u b + v a * v b =
          (u a * u b + u a * u b) + (v a * v b + v a * v b) + (u a * v b + u b * v a) := by ring
      rw [this, z2_add_self_loc, z2_add_self_loc, zero_add, zero_add]
    rw [hLHS]
    have hRHS : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ ({a, b} : Finset (Fin n)) = {i, j} then u i * v j else 0) =
        u a * v b + u b * v a := by
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, if i ≠ j ∧ ({a, b} : Finset (Fin n)) = {i, j} then u i * v j else 0) =
          (if i = a then u a * v b else 0) + (if i = b then u b * v a else 0) := fun i => by
        by_cases hia : i = a
        · subst hia
          have hj : ∀ j : Fin n,
              (if i ≠ j ∧ ({i, b} : Finset (Fin n)) = {i, j} then u i * v j else 0) =
              if j = b then u i * v b else 0 := fun j => by
            by_cases hjb : j = b
            · subst hjb; simp [hab]
            · have hne_set : ¬ (i ≠ j ∧ ({i, b} : Finset (Fin n)) = {i, j}) := by
                rintro ⟨_, heq⟩
                have hbmem : b ∈ ({i, j} : Finset (Fin n)) :=
                  heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                simp [hab.symm] at hbmem
                exact hjb hbmem.symm
              simp [hjb, hne_set]
          simp_rw [hj]; simp [hab]
        · by_cases hib : i = b
          · subst hib
            have hj : ∀ j : Fin n,
                (if i ≠ j ∧ ({a, i} : Finset (Fin n)) = {i, j} then u i * v j else 0) =
                if j = a then u i * v a else 0 := fun j => by
              by_cases hja : j = a
              · subst hja; simp [hab.symm, Finset.pair_comm]
              · have hne_set : ¬ (i ≠ j ∧ ({a, i} : Finset (Fin n)) = {i, j}) := by
                  rintro ⟨_, heq⟩
                  have hamem : a ∈ ({i, j} : Finset (Fin n)) :=
                    heq ▸ Finset.mem_insert_self a _
                  simp [hab] at hamem
                  exact hja hamem.symm
                simp [hja, hne_set]
            simp_rw [hj]; simp [hab.symm]
          · simp only [hia, hib, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne_set : ¬ (i ≠ j ∧ ({a, b} : Finset (Fin n)) = {i, j}) := by
              rintro ⟨_, heq⟩
              have himem : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i _
              simp [hia, hib] at himem
            simp [hne_set]
      simp_rw [hinner, Finset.sum_add_distrib]
      simp
    rw [hRHS]

/-- **Bilinearity of `bilinearDeriv` for quadratic functions (`f2Degree f ≤ 2`):**
`bilinearDeriv f u v = dotProduct u ((symplecticMatrix f).mulVec v)`. -/
theorem bilinearDeriv_eq_symplectic_of_deg_le_two {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hdeg : f2Degree f ≤ 2) (u v : Fin n → ZMod 2) :
    bilinearDeriv f u v = dotProduct u ((symplecticMatrix f).mulVec v) := by
  have hgen : ∀ u' v' : Fin n → ZMod 2,
      bilinearDeriv f u' v' =
        ∑ i : Fin n, ∑ j : Fin n,
          (if i ≠ j then f2MonomialCoeff f {i, j} else 0) * u' i * v' j := fun u' v' => by
    unfold bilinearDeriv
    rw [f2_anf_expansion f (z2VecToBool (u' + v')), f2_anf_expansion f (z2VecToBool u'),
      f2_anf_expansion f (z2VecToBool v'), f2_anf_expansion f (z2VecToBool 0)]
    have hcomb :
        (∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S (z2VecToBool (u' + v'))) +
        (∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S (z2VecToBool u')) +
        (∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S (z2VecToBool v')) +
        (∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S (z2VecToBool 0)) =
        ∑ S : Finset (Fin n), f2MonomialCoeff f S *
          (monomialEvalZ2 S (z2VecToBool (u' + v')) + monomialEvalZ2 S (z2VecToBool u') +
           monomialEvalZ2 S (z2VecToBool v') + monomialEvalZ2 S (z2VecToBool 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hcomb]
    have hstep : ∀ S : Finset (Fin n),
        f2MonomialCoeff f S *
          (monomialEvalZ2 S (z2VecToBool (u' + v')) + monomialEvalZ2 S (z2VecToBool u') +
           monomialEvalZ2 S (z2VecToBool v') + monomialEvalZ2 S (z2VecToBool 0)) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ S = {i, j} then f2MonomialCoeff f S * (u' i * v' j) else 0 := fun S => by
      by_cases hfz : f2MonomialCoeff f S = 0
      · simp [hfz]
      · have hS2 : S.card ≤ 2 := le_trans (f2Degree_le_iff.mp le_rfl S hfz) hdeg
        rw [monomial_bilinearDeriv_deg_le_two S hS2 u' v']
        by_cases hc2 : S.card = 2
        · simp only [hc2, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        · simp only [hc2, ↓reduceIte, mul_zero]
          symm
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          have hne_pair : ¬ (i ≠ j ∧ S = {i, j}) := fun h =>
            hc2 (by rw [h.2, Finset.card_pair h.1])
          simp [hne_pair]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · have hsingle : (∑ S : Finset (Fin n), if i ≠ j ∧ S = {i, j} then f2MonomialCoeff f S * (u' i * v' j) else 0) =
          f2MonomialCoeff f {i, j} * (u' i * v' j) := by
        simp [hij]
      rw [hsingle]; simp [hij]; ring
    · simp [hij]
  have hentry : ∀ i j : Fin n,
      symplecticMatrix f i j = if i ≠ j then f2MonomialCoeff f {i, j} else 0 := fun i j => by
    unfold symplecticMatrix
    rw [Matrix.of_apply, hgen (Pi.single (M := fun _ => ZMod 2) i 1) (Pi.single (M := fun _ => ZMod 2) j 1)]
    have hsingle : ∀ a b : Fin n,
        (if a ≠ b then f2MonomialCoeff f {a, b} else 0) *
          (Pi.single (M := fun _ => ZMod 2) i 1 a) *
          (Pi.single (M := fun _ => ZMod 2) j 1 b) =
        if a = i ∧ b = j then (if i ≠ j then f2MonomialCoeff f {i, j} else 0) else 0 := fun a b => by
      by_cases ha : a = i <;> by_cases hb : b = j
      · subst ha; subst hb; simp [Pi.single_eq_same]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    simp_rw [hsingle]
    have hsplit : ∀ a : Fin n,
        (∑ b : Fin n, if a = i ∧ b = j then (if i ≠ j then f2MonomialCoeff f {i, j} else 0) else 0) =
        if a = i then (if i ≠ j then f2MonomialCoeff f {i, j} else 0) else 0 := fun a => by
      by_cases ha : a = i
      · subst ha; simp
      · simp [ha]
    simp_rw [hsplit]
    simp
  rw [hgen u v]
  unfold Matrix.mulVec
  simp_rw [dotProduct, hentry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Mirwald–Schnorr (1992) Symplectic Bilinear-Rank Lower Bound (`mc_ge_half_symplectic_rank`):**
For EVERY quadratic Boolean function `f` (`f2Degree f ≤ 2`) and EVERY unbounded-depth `MCCircuit n 1`
computing `f`, `(symplecticMatrix f).rank ≤ 2 * C.mcSize` (equivalently `rank / 2 ≤ C.mcSize`). -/
theorem mc_ge_half_symplectic_rank {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hdeg : f2Degree f ≤ 2) (C : MCCircuit n 1) (hC : ∀ x, C.eval x 0 = f x) :
    (symplecticMatrix f).rank ≤ 2 * C.mcSize := by
  obtain ⟨W, hdim, a, hev⟩ := mcCircuit_affine_on_codim_subspace C 0
  have hzeroW : ∀ u ∈ W, ∀ v ∈ W,
      dotProduct u ((symplecticMatrix f).mulVec v) = 0 := fun u hu v hv => by
    rw [← bilinearDeriv_eq_symplectic_of_deg_le_two hdeg u v]
    have h0 : (0 : Fin n → ZMod 2) ∈ W := W.zero_mem
    have huv : u + v ∈ W := W.add_mem hu hv
    have hfeq : ∀ w ∈ W, f (z2VecToBool w) = a.eval (z2VecToBool w) := fun w hw => by
      have h1 := hev w hw
      dsimp only at h1
      rw [zero_add, hC] at h1
      exact h1
    unfold bilinearDeriv
    rw [hfeq (u + v) huv, hfeq u hu, hfeq v hv, hfeq 0 h0]
    exact bilinearDeriv_mcAffine_eq_zero a u v
  let dotDual : (Fin n → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun w =>
        { toFun := fun u => dotProduct u.1 w
          map_add' := fun u₁ u₂ => add_dotProduct u₁.1 u₂.1 w
          map_smul' := fun c u => by simp [smul_dotProduct] }
      map_add' := fun w₁ w₂ => by ext u; exact dotProduct_add u.1 w₁ w₂
      map_smul' := fun c w => by ext u; simp [dotProduct_smul] }
  let Wperp : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker dotDual
  have hsurj : Function.Surjective dotDual := by
    intro φ
    obtain ⟨Wc, hcompl⟩ := Submodule.exists_isCompl W
    let e := Submodule.prodEquivOfIsCompl W Wc hcompl
    let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (φ.comp (LinearMap.fst (ZMod 2) W Wc)).comp e.symm.toLinearMap
    refine ⟨fun i => ψ (Pi.single (M := fun _ => ZMod 2) i 1), ?_⟩
    ext u
    have hu : e.symm u.1 = (u, 0) := by
      apply e.injective
      simp [e]
    change dotProduct u.1 (fun i => ψ (Pi.single (M := fun _ => ZMod 2) i 1)) = φ u
    have hvec : u.1 = ∑ i : Fin n, u.1 i • Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    have hψu : ψ u.1 = φ u := by simp [ψ, hu]
    rw [← hψu]
    conv_rhs => rw [hvec]
    rw [map_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hperp_dim : Module.finrank (ZMod 2) Wperp + Module.finrank (ZMod 2) W = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dotDual
    have hrange : LinearMap.range dotDual = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top, Subspace.dual_finrank_eq] at hrn
    have htot : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    change Module.finrank (ZMod 2) (LinearMap.ker dotDual) + Module.finrank (ZMod 2) W = n
    omega
  let M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := Matrix.mulVecLin (symplecticMatrix f)
  obtain ⟨Wc, hcompl⟩ := Submodule.exists_isCompl W
  have hWc_dim : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) Wc = n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W Wc
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    have htot : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    omega
  have hWmap_le : W.map M ≤ Wperp := by
    rintro y ⟨v, hv, rfl⟩
    change dotDual (M v) = 0
    ext u
    exact hzeroW u.1 u.2 v hv
  have hrange_eq : LinearMap.range M = W.map M ⊔ Wc.map M := by
    rw [← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_top]
  have hrank_le : Module.finrank (ZMod 2) (LinearMap.range M) ≤
      Module.finrank (ZMod 2) (W.map M) + Module.finrank (ZMod 2) (Wc.map M) := by
    rw [hrange_eq]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (W.map M) (Wc.map M)
    omega
  have h1 : Module.finrank (ZMod 2) (W.map M) ≤ Module.finrank (ZMod 2) Wperp :=
    Submodule.finrank_mono hWmap_le
  have h2 : Module.finrank (ZMod 2) (Wc.map M) ≤ Module.finrank (ZMod 2) Wc :=
    Submodule.finrank_map_le M Wc
  change Module.finrank (ZMod 2) (LinearMap.range M) ≤ 2 * C.mcSize
  omega

/-- Inner product mod 2 on `2k` bits: `IP_{2k}(x) = ⨁_{i < k} (x_{2i} ∧ x_{2i+1})`. -/
def innerProdMod2 (k : ℕ) (x : Fin (2 * k) → Bool) : Bool :=
  z2ToBool (∑ i : Fin k, boolToZ2 (x ⟨2 * i.val, by omega⟩) * boolToZ2 (x ⟨2 * i.val + 1, by omega⟩))

/-- `innerProdMod2 k` has `𝔽₂`-degree `≤ 2` (exact `= 2` for `k ≥ 1`). -/
theorem f2Degree_innerProdMod2_le_two (k : ℕ) : f2Degree (innerProdMod2 k) ≤ 2 := by
  let c : Finset (Fin (2 * k)) → ZMod 2 := fun S =>
    ∑ i : Fin k, if S = ({⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} : Finset (Fin (2 * k)))
      then 1 else 0
  have hanf : ∀ x : Fin (2 * k) → Bool,
      boolToZ2 (innerProdMod2 k x) = ∑ A : Finset (Fin (2 * k)), c A * monomialEvalZ2 A x := fun x => by
    unfold innerProdMod2
    rw [boolToZ2_z2ToBool]
    simp_rw [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hsum : (∑ A : Finset (Fin (2 * k)),
        (if A = {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} then (1 : ZMod 2) else 0) *
          monomialEvalZ2 A x) =
        monomialEvalZ2 {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} x := by
      have hite : ∀ A : Finset (Fin (2 * k)),
          (if A = {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} then (1 : ZMod 2) else 0) *
            monomialEvalZ2 A x =
          if A = {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} then monomialEvalZ2 A x else 0 :=
        fun A => by split_ifs <;> simp
      simp_rw [hite]; simp
    rw [hsum]
    unfold monomialEvalZ2
    exact (Finset.prod_pair (f := fun j => boolToZ2 (x j)) hne).symm
  rw [f2Degree_le_iff]
  intro S hne
  rw [f2MonomialCoeff_of_anf_sum c (innerProdMod2 k) hanf S] at hne
  by_contra hgt
  apply hne
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne_s : S ≠ ({⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} : Finset (Fin (2 * k))) := fun hEq => by
    have hne' : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have : S.card = 2 := by rw [hEq, Finset.card_pair hne']
    omega
  simp [hne_s]

/-- Exact `f2Degree (innerProdMod2 k) = 2` whenever `1 ≤ k` (so `f2Degree - 1 = 1`). -/
theorem f2Degree_innerProdMod2_eq_two {k : ℕ} (hk : 1 ≤ k) :
    f2Degree (innerProdMod2 k) = 2 := by
  apply le_antisymm (f2Degree_innerProdMod2_le_two k)
  let S0 : Finset (Fin (2 * k)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hne01 : (⟨0, by omega⟩ : Fin (2 * k)) ≠ ⟨1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hcard : S0.card = 2 := Finset.card_pair hne01
  have hcoeff : f2MonomialCoeff (innerProdMod2 k) S0 = 1 := by
    let c : Finset (Fin (2 * k)) → ZMod 2 := fun S =>
      ∑ i : Fin k, if S = ({⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} : Finset (Fin (2 * k)))
        then 1 else 0
    have hanf : ∀ x : Fin (2 * k) → Bool,
        boolToZ2 (innerProdMod2 k x) = ∑ A : Finset (Fin (2 * k)), c A * monomialEvalZ2 A x := fun x => by
      unfold innerProdMod2
      rw [boolToZ2_z2ToBool]
      simp_rw [c, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      have hite : ∀ A : Finset (Fin (2 * k)),
          (if A = {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} then (1 : ZMod 2) else 0) *
            monomialEvalZ2 A x =
          if A = {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} then monomialEvalZ2 A x else 0 :=
        fun A => by split_ifs <;> simp
      simp_rw [hite]; simp [monomialEvalZ2, Finset.prod_pair hne]
    rw [f2MonomialCoeff_of_anf_sum c (innerProdMod2 k) hanf S0]
    have hterm : ∀ i : Fin k,
        (if S0 = ({⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} : Finset (Fin (2 * k)))
          then (1 : ZMod 2) else 0) = if i = ⟨0, hk⟩ then 1 else 0 := fun i => by
      by_cases hi : i = ⟨0, hk⟩
      · subst hi; simp [S0]
      · have hne_s : S0 ≠ ({⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} : Finset (Fin (2 * k))) := fun hEq => by
          have h0mem : (⟨0, by omega⟩ : Fin (2 * k)) ∈ ({⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} : Finset (Fin (2 * k))) :=
            hEq ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0mem
          have : i.val = 0 := by omega
          exact hi (Fin.ext this)
        simp [hi, hne_s]
    simp_rw [c, hterm]; simp
  have hle : S0.card ≤ f2Degree (innerProdMod2 k) :=
    f2Degree_le_iff.mp le_rfl S0 (by rw [hcoeff]; decide)
  omega

/-- Symplectic matrix of `innerProdMod2 k` is an involution (`M * M = 1`), hence full rank `2 * k`! -/
theorem symplecticMatrix_innerProdMod2_rank (k : ℕ) :
    (symplecticMatrix (innerProdMod2 k)).rank = 2 * k := by
  let flip : Fin (2 * k) → Fin (2 * k) := fun a =>
    if h : a.val % 2 = 0 then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩
  have hflip_invol : ∀ a : Fin (2 * k), flip (flip a) = a := fun a => by
    unfold flip
    by_cases h : a.val % 2 = 0
    · have h1 : ¬ (a.val + 1) % 2 = 0 := by omega
      simp only [h, ↓reduceDIte, h1]
      exact Fin.ext (by dsimp only; omega)
    · have h1 : (a.val - 1) % 2 = 0 := by omega
      simp only [h, ↓reduceDIte, h1]
      exact Fin.ext (by dsimp only; omega)
  have hentry : ∀ a b : Fin (2 * k),
      symplecticMatrix (innerProdMod2 k) a b = if b = flip a then 1 else 0 := fun a b => by
    unfold symplecticMatrix
    rw [Matrix.of_apply]
    unfold bilinearDeriv innerProdMod2
    simp_rw [boolToZ2_z2ToBool]
    let ea : Fin (2 * k) → ZMod 2 := Pi.single (M := fun _ => ZMod 2) a 1
    let eb : Fin (2 * k) → ZMod 2 := Pi.single (M := fun _ => ZMod 2) b 1
    have hsum :
        (∑ i : Fin k, boolToZ2 (z2VecToBool (ea + eb) ⟨2 * i.val, by omega⟩) *
                      boolToZ2 (z2VecToBool (ea + eb) ⟨2 * i.val + 1, by omega⟩)) +
        (∑ i : Fin k, boolToZ2 (z2VecToBool ea ⟨2 * i.val, by omega⟩) *
                      boolToZ2 (z2VecToBool ea ⟨2 * i.val + 1, by omega⟩)) +
        (∑ i : Fin k, boolToZ2 (z2VecToBool eb ⟨2 * i.val, by omega⟩) *
                      boolToZ2 (z2VecToBool eb ⟨2 * i.val + 1, by omega⟩)) +
        (∑ i : Fin k, boolToZ2 (z2VecToBool (0 : Fin (2 * k) → ZMod 2) ⟨2 * i.val, by omega⟩) *
                      boolToZ2 (z2VecToBool (0 : Fin (2 * k) → ZMod 2) ⟨2 * i.val + 1, by omega⟩)) =
        ∑ i : Fin k,
          (ea ⟨2 * i.val, by omega⟩ * eb ⟨2 * i.val + 1, by omega⟩ +
           eb ⟨2 * i.val, by omega⟩ * ea ⟨2 * i.val + 1, by omega⟩) := by
      simp_rw [z2VecToBool, boolToZ2_z2ToBool, Pi.add_apply, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      set p := ea ⟨2 * i.val, by omega⟩
      set q := eb ⟨2 * i.val, by omega⟩
      set r := ea ⟨2 * i.val + 1, by omega⟩
      set s := eb ⟨2 * i.val + 1, by omega⟩
      have : (p + q) * (r + s) + p * r + q * s = (p * r + p * r) + (q * s + q * s) + (p * s + q * r) := by ring
      rw [this, z2_add_self_loc, z2_add_self_loc, zero_add, zero_add]
    change (∑ i : Fin k, boolToZ2 (z2VecToBool (ea + eb) ⟨2 * i.val, by omega⟩) *
                      boolToZ2 (z2VecToBool (ea + eb) ⟨2 * i.val + 1, by omega⟩)) +
        (∑ i : Fin k, boolToZ2 (z2VecToBool ea ⟨2 * i.val, by omega⟩) *
                      boolToZ2 (z2VecToBool ea ⟨2 * i.val + 1, by omega⟩)) +
        (∑ i : Fin k, boolToZ2 (z2VecToBool eb ⟨2 * i.val, by omega⟩) *
                      boolToZ2 (z2VecToBool eb ⟨2 * i.val + 1, by omega⟩)) +
        (∑ i : Fin k, boolToZ2 (z2VecToBool (0 : Fin (2 * k) → ZMod 2) ⟨2 * i.val, by omega⟩) *
                      boolToZ2 (z2VecToBool (0 : Fin (2 * k) → ZMod 2) ⟨2 * i.val + 1, by omega⟩)) = _
    rw [hsum]
    have hterm : ∀ i : Fin k,
        (ea ⟨2 * i.val, by omega⟩ * eb ⟨2 * i.val + 1, by omega⟩ +
         eb ⟨2 * i.val, by omega⟩ * ea ⟨2 * i.val + 1, by omega⟩) =
        if i = ⟨a.val / 2, by omega⟩ ∧ b = flip a then 1 else 0 := fun i => by
      simp only [ea, eb, Pi.single_apply, Fin.ext_iff]
      by_cases hpar : a.val % 2 = 0
      · have hfl : (flip a).val = a.val + 1 := by simp [flip, hpar]
        by_cases hi : i.val = a.val / 2
        · by_cases hb : b.val = (flip a).val
          · simp only [hi, hb, hfl, ↓reduceIte, true_and]
            split_ifs <;> first | (exfalso; omega) | decide
          · simp only [hi, hb, ↓reduceIte, and_false]
            split_ifs <;> first | (exfalso; omega) | decide
        · simp only [hi, ↓reduceIte, false_and]
          split_ifs <;> first | (exfalso; omega) | decide
      · have hfl : (flip a).val = a.val - 1 := by simp [flip, hpar]
        by_cases hi : i.val = a.val / 2
        · by_cases hb : b.val = (flip a).val
          · simp only [hi, hb, hfl, ↓reduceIte, true_and]
            split_ifs <;> first | (exfalso; omega) | decide
          · simp only [hi, hb, ↓reduceIte, and_false]
            split_ifs <;> first | (exfalso; omega) | decide
        · simp only [hi, ↓reduceIte, false_and]
          split_ifs <;> first | (exfalso; omega) | decide
    simp_rw [hterm]
    by_cases hb : b = flip a
    · simp [hb]
    · simp [hb]
  -- Now prove M * M = 1, hence mulVecLin is bijective, hence rank = 2 * k!
  have hsq : symplecticMatrix (innerProdMod2 k) * symplecticMatrix (innerProdMod2 k) = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hentry]
    have hterm : ∀ b : Fin (2 * k),
        (if b = flip a then (1 : ZMod 2) else 0) * (if c = flip b then 1 else 0) =
        if b = flip a ∧ a = c then 1 else 0 := fun b => by
      by_cases hb : b = flip a
      · subst hb
        rw [hflip_invol]
        by_cases hac : a = c
        · subst hac; simp
        · simp [hac, Ne.symm hac]
      · simp [hb]
    simp_rw [hterm]
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac]
  have hsurj : Function.Surjective (Matrix.mulVecLin (symplecticMatrix (innerProdMod2 k))) := fun y =>
    ⟨(symplecticMatrix (innerProdMod2 k)).mulVec y, by
      change (symplecticMatrix (innerProdMod2 k)).mulVec ((symplecticMatrix (innerProdMod2 k)).mulVec y) = y
      rw [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]⟩
  unfold Matrix.rank
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  simp

/-- **Exact `k×` Beyond-Degree `MC` Separation on `innerProdMod2 k` (`k ≤ C.mcSize` vs `deg - 1 = 1`):**
Every unbounded-depth `MCCircuit (2 * k) 1` computing `innerProdMod2 k` needs at least `k` `AND`
gates even though `f2Degree (innerProdMod2 k) ≤ 2` (`deg - 1 = 1`). -/
theorem innerProdMod2_mc_ge (k : ℕ) (C : MCCircuit (2 * k) 1)
    (hC : ∀ x, C.eval x 0 = innerProdMod2 k x) :
    k ≤ C.mcSize := by
  have h := mc_ge_half_symplectic_rank (f2Degree_innerProdMod2_le_two k) C hC
  rw [symplecticMatrix_innerProdMod2_rank k] at h
  omega

/-- **256-Bit `128×` Beyond-Degree Separation Witness (`128 ≤ MC` vs `deg - 1 = 1`):** -/
theorem innerProdMod2_256_beyond_degree_128x (C : MCCircuit 256 1)
    (hC : ∀ x, C.eval x 0 = innerProdMod2 128 x) :
    f2Degree (innerProdMod2 128) = 2 ∧ 128 ≤ C.mcSize :=
  ⟨f2Degree_innerProdMod2_eq_two (by decide), innerProdMod2_mc_ge 128 C hC⟩

/-! ### 1.4 Hyperplane Restriction, Exact Algebraic Immunity (`algImmunity`), & Sharp `AI ≤ mcSize` -/

/-- Affine form on `Fin n` expressing pivot coordinate `p` on the hyperplane `{x | L.eval x = c}`. -/
def hyperplanePivotForm {n : ℕ} (L : MCAffine (n + 1)) (p : Fin (n + 1)) (c : Bool) : MCAffine n :=
  ⟨xor L.const c, fun j => L.mask (p.succAbove j)⟩

/-- Embed `y : Fin n → Bool` into `{x : Fin (n + 1) → Bool | L.eval x = c}` by solving for `p`. -/
def hyperplaneEmbed {n : ℕ} (L : MCAffine (n + 1)) (p : Fin (n + 1)) (c : Bool)
    (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  p.insertNth ((hyperplanePivotForm L p c).eval y) y

private theorem z2_eq_one_of_ne_zero {z : ZMod 2} (h : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact absurd rfl h
  · rfl

theorem hyperplaneEmbed_eval_eq {n : ℕ} (L : MCAffine (n + 1)) (p : Fin (n + 1)) (c : Bool)
    (hp : L.mask p = true) (y : Fin n → Bool) :
    L.eval (hyperplaneEmbed L p c y) = c := by
  have hz : boolToZ2 (L.eval (hyperplaneEmbed L p c y)) = boolToZ2 c := by
    rw [MCAffine.boolToZ2_eval]
    unfold MCAffine.evalZ2 hyperplaneEmbed
    rw [Fin.sum_univ_succAbove _ p]
    have hhp : boolToZ2 (L.mask p) = 1 := by simp [hp, boolToZ2]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hhp, one_mul]
    rw [MCAffine.boolToZ2_eval]
    unfold MCAffine.evalZ2 hyperplanePivotForm
    rw [boolToZ2_xor]
    set S := ∑ x : Fin n, boolToZ2 (L.mask (p.succAbove x)) * boolToZ2 (y x)
    have hcalc : boolToZ2 L.const + (boolToZ2 L.const + boolToZ2 c + S + S) =
        (boolToZ2 L.const + boolToZ2 L.const) + (S + S) + boolToZ2 c := by ring
    rw [hcalc, z2_add_self_loc, z2_add_self_loc, zero_add, zero_add]
  cases ha : L.eval (hyperplaneEmbed L p c y) <;> cases hc : c <;>
    first | rfl | (rw [ha, hc] at hz; exact absurd hz (by decide))

theorem hyperplaneEmbed_removeNth {n : ℕ} (L : MCAffine (n + 1)) (p : Fin (n + 1)) (c : Bool)
    (hp : L.mask p = true) (x : Fin (n + 1) → Bool) (hL : L.eval x = c) :
    hyperplaneEmbed L p c (p.removeNth x) = x := by
  have hpiv : (hyperplanePivotForm L p c).eval (p.removeNth x) = x p := by
    have hz : boolToZ2 ((hyperplanePivotForm L p c).eval (p.removeNth x)) = boolToZ2 (x p) := by
      have hLx : boolToZ2 (L.eval x) = boolToZ2 c := congrArg boolToZ2 hL
      rw [MCAffine.boolToZ2_eval] at hLx
      unfold MCAffine.evalZ2 at hLx
      have hhp : boolToZ2 (L.mask p) = 1 := by simp [hp, boolToZ2]
      rw [Fin.sum_univ_succAbove _ p, hhp, one_mul] at hLx
      rw [MCAffine.boolToZ2_eval]
      unfold MCAffine.evalZ2 hyperplanePivotForm
      rw [boolToZ2_xor]
      simp only [Fin.removeNth]
      rw [← hLx]
      set S := ∑ i : Fin n, boolToZ2 (L.mask (p.succAbove i)) * boolToZ2 (x (p.succAbove i))
      have hcalc : boolToZ2 L.const + (boolToZ2 L.const + (boolToZ2 (x p) + S)) + S =
          (boolToZ2 L.const + boolToZ2 L.const) + (S + S) + boolToZ2 (x p) := by ring
      rw [hcalc, z2_add_self_loc, z2_add_self_loc, zero_add, zero_add]
    cases ha : (hyperplanePivotForm L p c).eval (p.removeNth x) <;> cases hb : x p <;>
      first | rfl | (rw [ha, hb] at hz; exact absurd hz (by decide))
  unfold hyperplaneEmbed
  rw [hpiv]
  exact Fin.insertNth_self_removeNth p x

/-- Substitute primary input `p : Fin (n + 1)` in an `MCAffine ((n + 1) + g)` by `piv : MCAffine n`. -/
def mcAffineRestrictHyperplane {n g : ℕ} (a : MCAffine ((n + 1) + g))
    (p : Fin (n + 1)) (piv : MCAffine n) : MCAffine (n + g) :=
  a.bind fun idx =>
    if hlt : idx.val < n + 1 then
      let i : Fin (n + 1) := ⟨idx.val, hlt⟩
      if _hi : i = p then
        ⟨piv.const, fun j => if hj : j.val < n then piv.mask ⟨j.val, hj⟩ else false⟩
      else
        if hgt : i.val < p.val then
          MCAffine.var ⟨i.val, by have := p.isLt; omega⟩
        else
          MCAffine.var ⟨i.val - 1, by omega⟩
    else
      MCAffine.var ⟨idx.val - 1, by have := idx.isLt; omega⟩

private def insertAtP {n g : ℕ} (p : Fin (n + 1)) (b : Bool) (w : Fin (n + g) → Bool) :
    Fin ((n + 1) + g) → Bool :=
  fun idx =>
    if hlt : idx.val < n + 1 then
      if heq : idx.val = p.val then b
      else if hltp : idx.val < p.val then w ⟨idx.val, by have := p.isLt; omega⟩
      else w ⟨idx.val - 1, by omega⟩
    else
      w ⟨idx.val - 1, by have := idx.isLt; omega⟩

private theorem insertAtP_zero {n : ℕ} (p : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    insertAtP (g := 0) p b y = p.insertNth b y := by
  funext i
  unfold insertAtP
  have hlt : i.val < n + 1 := i.isLt
  simp only [hlt, ↓reduceDIte]
  cases i using p.succAboveCases with
  | x =>
      simp
  | p j =>
      rw [Fin.insertNth_apply_succAbove]
      have hne : (p.succAbove j).val ≠ p.val := fun h => (p.succAbove_ne j) (Fin.ext h)
      simp only [hne, ↓reduceDIte]
      by_cases hltp : j.castSucc < p
      · have hval : (p.succAbove j).val = j.val := by simp [Fin.succAbove_of_castSucc_lt _ _ hltp]
        have hlt2 : (p.succAbove j).val < p.val := by rw [hval]; exact hltp
        simp only [hlt2, ↓reduceDIte]
        congr 1; exact Fin.ext hval
      · have hval : (p.succAbove j).val = j.val + 1 := by
          have hle : p ≤ j.castSucc := le_of_not_gt hltp
          simp [Fin.succAbove_of_le_castSucc _ _ hle]
        have hnot : ¬ (p.succAbove j).val < p.val := by
          have hle : p.val ≤ j.val := le_of_not_gt hltp
          omega
        simp only [hnot, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega

private theorem insertAtP_snoc {n g : ℕ} (p : Fin (n + 1)) (b last : Bool)
    (w : Fin (n + g) → Bool) :
    insertAtP (g := g + 1) p b (Fin.snoc w last) = Fin.snoc (insertAtP (g := g) p b w) last := by
  funext idx
  have hlt_all : idx.val < n + 1 + g + 1 := idx.isLt
  have hp_lt : p.val < n + 1 := p.isLt
  by_cases hlt : idx.val < n + 1
  · have hlt1 : idx.val < (n + 1) + g := by omega
    have hcast : idx = Fin.castSucc (⟨idx.val, hlt1⟩ : Fin ((n + 1) + g)) := Fin.ext rfl
    conv_rhs => rw [hcast, Fin.snoc_castSucc]
    unfold insertAtP
    simp only [hlt, ↓reduceDIte]
    by_cases heq : idx.val = p.val
    · simp [heq]
    · by_cases hltp : idx.val < p.val
      · simp only [heq, ↓reduceDIte, hltp]
        have hlt_ng : idx.val < n + g := by omega
        have h1 : (⟨idx.val, by omega⟩ : Fin (n + (g + 1))) = Fin.castSucc (⟨idx.val, hlt_ng⟩ : Fin (n + g)) := Fin.ext rfl
        rw [h1, Fin.snoc_castSucc]
      · simp only [heq, ↓reduceDIte, hltp]
        have hlt_ng : idx.val - 1 < n + g := by omega
        have h1 : (⟨idx.val - 1, by omega⟩ : Fin (n + (g + 1))) = Fin.castSucc (⟨idx.val - 1, hlt_ng⟩ : Fin (n + g)) := Fin.ext rfl
        rw [h1, Fin.snoc_castSucc]
  · by_cases htop : idx.val = n + 1 + g
    · have hlast : idx = Fin.last ((n + 1) + g) := Fin.ext (by simp [Fin.val_last]; omega)
      have h2 : (⟨idx.val - 1, by omega⟩ : Fin (n + (g + 1))) = Fin.last (n + g) :=
        Fin.ext (by simp [Fin.val_last]; omega)
      conv_lhs => unfold insertAtP
      simp only [hlt, ↓reduceDIte]
      rw [h2, hlast]
      simp
    · have hlt1 : idx.val < (n + 1) + g := by omega
      have hlt_ng : idx.val - 1 < n + g := by omega
      have hcast : idx = Fin.castSucc (⟨idx.val, hlt1⟩ : Fin ((n + 1) + g)) := Fin.ext rfl
      have h2 : (⟨idx.val - 1, by omega⟩ : Fin (n + (g + 1))) = Fin.castSucc (⟨idx.val - 1, hlt_ng⟩ : Fin (n + g)) := Fin.ext rfl
      conv_rhs => rw [hcast, Fin.snoc_castSucc]
      unfold insertAtP
      simp only [hlt, ↓reduceDIte]
      rw [h2, Fin.snoc_castSucc]

private theorem eval_restrictHyperplane_affine {n g : ℕ} (a : MCAffine ((n + 1) + g))
    (p : Fin (n + 1)) (piv : MCAffine n) (w : Fin (n + g) → Bool) (y : Fin n → Bool)
    (hy : ∀ j : Fin n, w ⟨j.val, by omega⟩ = y j) :
    (mcAffineRestrictHyperplane a p piv).eval w = a.eval (insertAtP p (piv.eval y) w) := by
  unfold mcAffineRestrictHyperplane
  rw [MCAffine.eval_bind]
  congr 1
  funext idx
  unfold insertAtP
  by_cases hlt : idx.val < n + 1
  · simp only [hlt, ↓reduceDIte]
    by_cases hp : (⟨idx.val, hlt⟩ : Fin (n + 1)) = p
    · have hpv : idx.val = p.val := congrArg Fin.val hp
      simp only [hpv, ↓reduceDIte]
      have hz : boolToZ2 ((⟨piv.const, fun j : Fin (n + g) =>
          if hj : j.val < n then piv.mask ⟨j.val, hj⟩ else false⟩ : MCAffine (n + g)).eval w) =
          boolToZ2 (piv.eval y) := by
        rw [MCAffine.boolToZ2_eval, MCAffine.boolToZ2_eval]
        unfold MCAffine.evalZ2
        congr 1
        rw [Fin.sum_univ_add]
        have htail : (∑ j : Fin g,
            boolToZ2 (if hj : (Fin.natAdd n j).val < n then piv.mask ⟨(Fin.natAdd n j).val, hj⟩ else false) *
            boolToZ2 (w (Fin.natAdd n j))) = 0 := by
          refine Finset.sum_eq_zero fun j _ => by simp [boolToZ2]
        rw [htail, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (Fin.castAdd g i).val < n := i.isLt
        simp only [hi, ↓reduceDIte]
        have hwi : w (Fin.castAdd g i) = y i := hy i
        rw [hwi]; rfl
      cases ha : (⟨piv.const, fun j : Fin (n + g) =>
          if hj : j.val < n then piv.mask ⟨j.val, hj⟩ else false⟩ : MCAffine (n + g)).eval w <;>
        cases hb : piv.eval y <;>
        first | rfl | (rw [ha, hb] at hz; exact absurd hz (by decide))
    · have hpv : idx.val ≠ p.val := fun h => hp (Fin.ext h)
      simp only [hp, hpv, ↓reduceDIte]
      by_cases hltp : idx.val < p.val
      · simp [hltp]
      · simp [hltp]
  · simp [hlt]

/-- Restrict an `MCProgram (n + 1) g` to a hyperplane defined by pivot `p` and affine form `piv`. -/
def mcProgramRestrictHyperplane {n : ℕ} (p : Fin (n + 1)) (piv : MCAffine n) :
    ∀ {g : ℕ}, MCProgram (n + 1) g → MCProgram n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      (mcProgramRestrictHyperplane p piv prev).gate
        ⟨mcAffineRestrictHyperplane line.lhs p piv, mcAffineRestrictHyperplane line.rhs p piv⟩

/-- Restrict an `MCCircuit (n + 1) m` to the hyperplane `{x | L.eval x = c}` (`L.mask p = true`),
preserving `mcSize` identically! -/
def mcCircuitRestrictHyperplane {n m : ℕ} (C : MCCircuit (n + 1) m)
    (L : MCAffine (n + 1)) (p : Fin (n + 1)) (c : Bool) : MCCircuit n m :=
  let piv := hyperplanePivotForm L p c
  ⟨C.mcSize, mcProgramRestrictHyperplane p piv C.program,
    fun j => mcAffineRestrictHyperplane (C.outputs j) p piv⟩

private theorem allWires_mcProgramRestrictHyperplane {n : ℕ} (p : Fin (n + 1)) (piv : MCAffine n) :
    ∀ {g : ℕ} (P : MCProgram (n + 1) g) (y : Fin n → Bool),
      insertAtP (g := g) p (piv.eval y) ((mcProgramRestrictHyperplane p piv P).allWires y) =
        P.allWires (p.insertNth (piv.eval y) y)
  | 0, .empty, y => insertAtP_zero p (piv.eval y) y
  | g + 1, .gate prev line, y => by
      have ih := allWires_mcProgramRestrictHyperplane p piv prev y
      change insertAtP (g := g + 1) p (piv.eval y)
        (Fin.snoc ((mcProgramRestrictHyperplane p piv prev).allWires y)
          ((mcAffineRestrictHyperplane line.lhs p piv).eval ((mcProgramRestrictHyperplane p piv prev).allWires y) &&
           (mcAffineRestrictHyperplane line.rhs p piv).eval ((mcProgramRestrictHyperplane p piv prev).allWires y))) =
        Fin.snoc (prev.allWires (p.insertNth (piv.eval y) y))
          (line.lhs.eval (prev.allWires (p.insertNth (piv.eval y) y)) &&
           line.rhs.eval (prev.allWires (p.insertNth (piv.eval y) y)))
      rw [insertAtP_snoc, ih]
      congr 1
      have hL : (mcAffineRestrictHyperplane line.lhs p piv).eval ((mcProgramRestrictHyperplane p piv prev).allWires y) =
          line.lhs.eval (prev.allWires (p.insertNth (piv.eval y) y)) := by
        rw [eval_restrictHyperplane_affine line.lhs p piv ((mcProgramRestrictHyperplane p piv prev).allWires y) y
          ((mcProgramRestrictHyperplane p piv prev).allWires_input y), ih]
      have hR : (mcAffineRestrictHyperplane line.rhs p piv).eval ((mcProgramRestrictHyperplane p piv prev).allWires y) =
          line.rhs.eval (prev.allWires (p.insertNth (piv.eval y) y)) := by
        rw [eval_restrictHyperplane_affine line.rhs p piv ((mcProgramRestrictHyperplane p piv prev).allWires y) y
          ((mcProgramRestrictHyperplane p piv prev).allWires_input y), ih]
      rw [hL, hR]

theorem eval_mcCircuitRestrictHyperplane {n m : ℕ} (C : MCCircuit (n + 1) m)
    (L : MCAffine (n + 1)) (p : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) :
    (mcCircuitRestrictHyperplane C L p c).eval y = C.eval (hyperplaneEmbed L p c y) := by
  funext j
  unfold MCCircuit.eval mcCircuitRestrictHyperplane hyperplaneEmbed
  dsimp only
  rw [eval_restrictHyperplane_affine (C.outputs j) p (hyperplanePivotForm L p c)
    ((mcProgramRestrictHyperplane p (hyperplanePivotForm L p c) C.program).allWires y) y
    ((mcProgramRestrictHyperplane p (hyperplanePivotForm L p c) C.program).allWires_input y),
    allWires_mcProgramRestrictHyperplane p (hyperplanePivotForm L p c) C.program y]

/-- Lifting a function `h : (Fin n → Bool) → Bool` by ignoring coordinate `p : Fin (n + 1)`
preserves `f2Degree ≤ d`. -/
theorem f2Degree_removeNth_le {n : ℕ} (p : Fin (n + 1)) (h : (Fin n → Bool) → Bool) :
    f2Degree (fun x : Fin (n + 1) → Bool => h (p.removeNth x)) ≤ f2Degree h := by
  rw [f2Degree_le_iff]
  intro S hne
  have hpnot : p ∉ S := by
    intro hp
    apply hne
    exact f2MonomialCoeff_of_indep (fun x => h (p.removeNth x)) S hp fun x => by
      congr 1; funext j
      simp [Fin.removeNth]
  let S' : Finset (Fin n) := Finset.univ.filter fun j => p.succAbove j ∈ S
  have hcard : S'.card = S.card := by
    refine Finset.card_bij (fun j _ => p.succAbove j) ?_ ?_ ?_
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ hEq; exact Fin.succAbove_right_injective hEq
    · intro i hi
      cases i using p.succAboveCases with
      | x => exact absurd hi hpnot
      | p j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hcoeff : f2MonomialCoeff (fun x => h (p.removeNth x)) S = f2MonomialCoeff h S' := by
    unfold f2MonomialCoeff
    refine Finset.sum_bij (fun x _ => p.removeNth x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro j hj
      exact hx (p.succAbove j) (by simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj)
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hp1 : x₁ p = false := (Finset.mem_filter.mp hx₁).2 p hpnot
      have hp2 : x₂ p = false := (Finset.mem_filter.mp hx₂).2 p hpnot
      funext i
      cases i using p.succAboveCases with
      | x => rw [hp1, hp2]
      | p j => exact congrFun hEq j
    · intro y hy
      refine ⟨p.insertNth false y, ?_, by funext j; simp [Fin.removeNth]⟩
      simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro i hi
      cases i using p.succAboveCases with
      | x => simp
      | p j =>
          rw [Fin.insertNth_apply_succAbove]
          exact hy j (by simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]; exact hi)
    · intro _ _; rfl
  rw [hcoeff] at hne
  rw [← hcard]
  exact f2Degree_le_iff.mp le_rfl S' hne

/-- `g` is a nonzero Boolean annihilator of `f` or `!f` of `𝔽₂`-degree `≤ d`. -/
def HasAnnihilatorOfDeg {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∃ g : (Fin n → Bool) → Bool,
    (∃ x, g x = true) ∧ f2Degree g ≤ d ∧
    ((∀ x, (g x && f x) = false) ∨ (∀ x, (g x && !(f x)) = false))

/-- **Exact Algebraic Immunity (`algImmunity`):** minimum `𝔽₂`-degree `d` of a nonzero Boolean
annihilator of `f` or `!f`. -/
noncomputable def algImmunity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf { d : ℕ | HasAnnihilatorOfDeg f d }

theorem hasAnnihilatorOfDeg_mono {n d₁ d₂ : ℕ} {f : (Fin n → Bool) → Bool}
    (h : HasAnnihilatorOfDeg f d₁) (hle : d₁ ≤ d₂) : HasAnnihilatorOfDeg f d₂ := by
  rcases h with ⟨g, hnz, hdeg, hann⟩
  exact ⟨g, hnz, hdeg.trans hle, hann⟩

theorem hasAnnihilatorOfDeg_f2Degree {n : ℕ} (f : (Fin n → Bool) → Bool) :
    HasAnnihilatorOfDeg f (f2Degree f) := by
  by_cases hnz : ∃ x, f x = true
  · exact ⟨f, hnz, le_rfl, Or.inr fun x => by cases f x <;> rfl⟩
  · push Not at hnz
    refine ⟨fun _ => true, ⟨fun _ => false, rfl⟩, by rw [f2Degree_const]; exact Nat.zero_le _,
      Or.inl fun x => by simp [hnz x]⟩

theorem algImmunity_le_iff {n d : ℕ} {f : (Fin n → Bool) → Bool} :
    algImmunity f ≤ d ↔ HasAnnihilatorOfDeg f d := by
  have hne : { k : ℕ | HasAnnihilatorOfDeg f k }.Nonempty :=
    ⟨f2Degree f, hasAnnihilatorOfDeg_f2Degree f⟩
  constructor
  · intro hle
    exact hasAnnihilatorOfDeg_mono (Nat.sInf_mem hne) hle
  · intro h
    exact Nat.sInf_le h

theorem algImmunity_le_f2Degree {n : ℕ} (f : (Fin n → Bool) → Bool) :
    algImmunity f ≤ f2Degree f :=
  algImmunity_le_iff.mpr (hasAnnihilatorOfDeg_f2Degree f)

/-- **Universal Algebraic Immunity `MC` Bound (`algImmunity_le_mcSize_add_one`):**
For EVERY `MCCircuit n 1`, `algImmunity (C.eval · 0) ≤ C.mcSize + 1` (tight at `m = 0` via `x_0`
and at `m = 1` via `Maj_3` / `x_0 ∧ x_1 ⊕ x_2`). -/
theorem algImmunity_le_mcSize_add_one {n : ℕ} (C : MCCircuit n 1) :
    algImmunity (fun x => C.eval x 0) ≤ C.mcSize + 1 :=
  (algImmunity_le_f2Degree _).trans (f2Degree_le_mcSize_add_one C)

/-- Helper: if `f` agrees with an affine form `B` on the nonempty hyperplane `{x | A.eval x = false}`,
then `f` has an annihilator of degree `≤ 2` (`(¬A) ∧ B` or `(¬A) ∧ (¬B)`). -/
private theorem hasAnnihilator_deg2_of_affine_on_zero {n : ℕ} {f : (Fin n → Bool) → Bool}
    (A B : MCAffine n) (x₀ : Fin n → Bool) (hAx₀ : A.eval x₀ = false)
    (hagree : ∀ x, A.eval x = false → f x = B.eval x) :
    HasAnnihilatorOfDeg f 2 := by
  by_cases hB : B.eval x₀ = true
  · refine ⟨fun x => !(A.eval x) && B.eval x, ⟨x₀, by simp [hAx₀, hB]⟩, ?_, Or.inr fun x => ?_⟩
    · have h1 : f2Degree (fun x => !(A.eval x)) ≤ 1 :=
        (f2Degree_not_le A.eval).trans (f2Degree_mcAffine_le_one A)
      have h2 : f2Degree B.eval ≤ 1 := f2Degree_mcAffine_le_one B
      exact (f2Degree_and_le_add _ _).trans (by omega)
    · cases hA : A.eval x
      · simp only [hA, Bool.not_false, Bool.true_and]
        rw [hagree x hA]; cases B.eval x <;> rfl
      · simp [hA]
  · have hBf : B.eval x₀ = false := by cases h : B.eval x₀ <;> simp_all
    refine ⟨fun x => !(A.eval x) && !(B.eval x), ⟨x₀, by simp [hAx₀, hBf]⟩, ?_, Or.inl fun x => ?_⟩
    · have h1 : f2Degree (fun x => !(A.eval x)) ≤ 1 :=
        (f2Degree_not_le A.eval).trans (f2Degree_mcAffine_le_one A)
      have h2 : f2Degree (fun x => !(B.eval x)) ≤ 1 :=
        (f2Degree_not_le B.eval).trans (f2Degree_mcAffine_le_one B)
      exact (f2Degree_and_le_add _ _).trans (by omega)
    · cases hA : A.eval x
      · simp only [hA, Bool.not_false, Bool.true_and]
        rw [hagree x hA]; cases B.eval x <;> rfl
      · simp [hA]

/-- Split an `MCAffine (n + 1)` into its primary-input affine part `base : MCAffine n` and
last-wire coefficient `coeff : Bool`. -/
private def splitLastAffine {n : ℕ} (a : MCAffine (n + 1)) : MCAffine n × Bool :=
  (⟨a.const, fun i => a.mask i.castSucc⟩, a.mask (Fin.last n))

private theorem eval_splitLastAffine {n : ℕ} (a : MCAffine (n + 1))
    (x : Fin n → Bool) (b : Bool) :
    a.eval (Fin.snoc x b) =
      xor ((splitLastAffine a).1.eval x) ((splitLastAffine a).2 && b) := by
  have hz : boolToZ2 (a.eval (Fin.snoc x b)) =
      boolToZ2 (xor ((splitLastAffine a).1.eval x) ((splitLastAffine a).2 && b)) := by
    rw [MCAffine.boolToZ2_eval, boolToZ2_xor, MCAffine.boolToZ2_eval, boolToZ2_and]
    unfold MCAffine.evalZ2 splitLastAffine
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  cases h1 : a.eval (Fin.snoc x b) <;>
    cases h2 : xor ((splitLastAffine a).1.eval x) ((splitLastAffine a).2 && b) <;>
    first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))

/-- Split an `MCAffine (n + 2)` into `(base : MCAffine n, c1 : Bool, c2 : Bool)`. -/
private def splitLast2Affine {n : ℕ} (a : MCAffine (n + 2)) : MCAffine n × Bool × Bool :=
  (⟨a.const, fun i => a.mask ⟨i.val, by omega⟩⟩, a.mask ⟨n, by omega⟩, a.mask ⟨n + 1, by omega⟩)

private theorem eval_splitLast2Affine {n : ℕ} (a : MCAffine (n + 2))
    (x : Fin n → Bool) (b1 b2 : Bool) :
    a.eval (Fin.snoc (Fin.snoc x b1) b2) =
      xor ((splitLast2Affine a).1.eval x)
        (xor ((splitLast2Affine a).2.1 && b1) ((splitLast2Affine a).2.2 && b2)) := by
  have hz : boolToZ2 (a.eval (Fin.snoc (Fin.snoc x b1) b2)) =
      boolToZ2 (xor ((splitLast2Affine a).1.eval x)
        (xor ((splitLast2Affine a).2.1 && b1) ((splitLast2Affine a).2.2 && b2))) := by
    rw [MCAffine.boolToZ2_eval, boolToZ2_xor, boolToZ2_xor, MCAffine.boolToZ2_eval,
      boolToZ2_and, boolToZ2_and]
    unfold MCAffine.evalZ2 splitLast2Affine
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    have hl1 : Fin.last (n + 1) = (⟨n + 1, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
    have hl0 : (Fin.last n).castSucc = (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
    rw [hl1, hl0]
    have hsum : (∑ i : Fin n, boolToZ2 (a.mask i.castSucc.castSucc) * boolToZ2 (x i)) =
        ∑ i : Fin n, boolToZ2 (a.mask ⟨i.val, by omega⟩) * boolToZ2 (x i) := rfl
    rw [hsum]; ring
  cases h1 : a.eval (Fin.snoc (Fin.snoc x b1) b2) <;>
    cases h2 : xor ((splitLast2Affine a).1.eval x)
        (xor ((splitLast2Affine a).2.1 && b1) ((splitLast2Affine a).2.2 && b2)) <;>
    first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))

/-- **Exact `m = 2` Base Case for Sharp Algebraic Immunity:**
EVERY `MCCircuit n 1` with `mcSize = 2` has a nonzero annihilator of degree `≤ 2`! -/
theorem mcCircuit_size2_hasAnnihilator_deg2 {n : ℕ}
    (P : MCProgram n 2) (out : MCAffine (n + 2)) :
    HasAnnihilatorOfDeg (fun x => (⟨2, P, fun _ => out⟩ : MCCircuit n 1).eval x 0) 2 := by
  cases P with
  | gate P1 line2 =>
    cases P1 with
    | gate P0 line1 =>
      cases P0 with
      | empty =>
        let f : (Fin n → Bool) → Bool :=
          fun x => (⟨2, (MCProgram.empty.gate line1).gate line2, fun _ => out⟩ : MCCircuit n 1).eval x 0
        let L1 := line1.lhs
        let R1 := line1.rhs
        let L2 := (splitLastAffine line2.lhs).1
        let a := (splitLastAffine line2.lhs).2
        let R2 := (splitLastAffine line2.rhs).1
        let b := (splitLastAffine line2.rhs).2
        let L3 := (splitLast2Affine out).1
        let c := (splitLast2Affine out).2.1
        let d := (splitLast2Affine out).2.2
        have hf_eq : ∀ x : Fin n → Bool,
            f x = xor (L3.eval x)
              (xor (c && (L1.eval x && R1.eval x))
                   (d && (xor (L2.eval x) (a && (L1.eval x && R1.eval x)) &&
                          xor (R2.eval x) (b && (L1.eval x && R1.eval x))))) := fun x => by
          change out.eval (Fin.snoc (Fin.snoc x (L1.eval x && R1.eval x))
            (line2.lhs.eval (Fin.snoc x (L1.eval x && R1.eval x)) &&
             line2.rhs.eval (Fin.snoc x (L1.eval x && R1.eval x)))) = _
          rw [eval_splitLast2Affine, eval_splitLastAffine, eval_splitLastAffine]
        have hdeg2_quad : ∀ (q1 q2 q3 q4 : MCAffine n) (q0 : MCAffine n) (b1 b2 : Bool),
            f2Degree (fun x => xor (q0.eval x) (xor (b1 && (q1.eval x && q2.eval x))
              (b2 && (q3.eval x && q4.eval x)))) ≤ 2 := fun q1 q2 q3 q4 q0 b1 b2 => by
          have h0 : f2Degree q0.eval ≤ 1 := f2Degree_mcAffine_le_one q0
          have h1 : f2Degree (fun x => b1 && (q1.eval x && q2.eval x)) ≤ 2 := by
            cases b1
            · simp [f2Degree_const]
            · simp only [Bool.true_and]
              exact (f2Degree_and_le_add q1.eval q2.eval).trans
                (Nat.add_le_add (f2Degree_mcAffine_le_one q1) (f2Degree_mcAffine_le_one q2))
          have h2 : f2Degree (fun x => b2 && (q3.eval x && q4.eval x)) ≤ 2 := by
            cases b2
            · simp [f2Degree_const]
            · simp only [Bool.true_and]
              exact (f2Degree_and_le_add q3.eval q4.eval).trans
                (Nat.add_le_add (f2Degree_mcAffine_le_one q3) (f2Degree_mcAffine_le_one q4))
          exact (f2Degree_xor_le_max _ _).trans (max_le (by omega)
            ((f2Degree_xor_le_max _ _).trans (max_le h1 h2)))
        cases hd : d
        · have hdeg : f2Degree f ≤ 2 := by
            have heq : f = fun x => xor (L3.eval x) (xor (c && (L1.eval x && R1.eval x))
                (false && (L2.eval x && R2.eval x))) := by
              funext x; rw [hf_eq x, hd]; simp
            rw [heq]; exact hdeg2_quad L1 R1 L2 R2 L3 c false
          exact hasAnnihilatorOfDeg_mono (hasAnnihilatorOfDeg_f2Degree f) hdeg
        · cases ha : a <;> cases hb : b
          · have hdeg : f2Degree f ≤ 2 := by
              have heq : f = fun x => xor (L3.eval x) (xor (c && (L1.eval x && R1.eval x))
                  (true && (L2.eval x && R2.eval x))) := by
                funext x; rw [hf_eq x, hd, ha, hb]; simp
              rw [heq]; exact hdeg2_quad L1 R1 L2 R2 L3 c true
            exact hasAnnihilatorOfDeg_mono (hasAnnihilatorOfDeg_f2Degree f) hdeg
          · let A : MCAffine n := (MCAffine.constForm c).add L2
            let B : MCAffine n := if c then L3.add R2 else L3
            by_cases hex : ∃ x₀, A.eval x₀ = false
            · obtain ⟨x₀, hAx₀⟩ := hex
              refine hasAnnihilator_deg2_of_affine_on_zero A B x₀ hAx₀ fun x hAx => ?_
              change f x = B.eval x
              have hfx := hf_eq x
              rw [hd, ha, hb] at hfx
              have hL2 : L2.eval x = c := by
                simp only [A, MCAffine.eval_add, MCAffine.eval_constForm] at hAx
                cases hc : c <;> cases hl : L2.eval x <;> simp_all
              rw [hfx, hL2]
              cases hc : c
              · simp only [B, hc, Bool.false_eq_true, ↓reduceIte]
                cases L1.eval x <;> cases R1.eval x <;> cases R2.eval x <;> cases L3.eval x <;> rfl
              · simp only [B, hc, ↓reduceIte, MCAffine.eval_add]
                cases L1.eval x <;> cases R1.eval x <;> cases R2.eval x <;> cases L3.eval x <;> rfl
            · push Not at hex
              have hL2c : ∀ x, L2.eval x = !c := fun x => by
                have hAx : A.eval x = true := Bool.eq_true_of_not_eq_false (hex x)
                simp only [A, MCAffine.eval_add, MCAffine.eval_constForm] at hAx
                cases hc : c <;> cases hl : L2.eval x <;> simp_all
              let q0 : MCAffine n := if c then L3 else L3.add R2
              have hdeg : f2Degree f ≤ 2 := by
                have heq : f = fun x => xor (q0.eval x) (xor (true && (L1.eval x && R1.eval x))
                    (false && (L2.eval x && R2.eval x))) := by
                  funext x
                  have hfx := hf_eq x
                  rw [hd, ha, hb, hL2c x] at hfx
                  rw [hfx]
                  cases hc : c
                  · simp only [q0, hc, Bool.false_eq_true, ↓reduceIte, MCAffine.eval_add]
                    cases L1.eval x <;> cases R1.eval x <;> cases R2.eval x <;> cases L3.eval x <;> rfl
                  · simp only [q0, hc, ↓reduceIte]
                    cases L1.eval x <;> cases R1.eval x <;> cases R2.eval x <;> cases L3.eval x <;> rfl
                rw [heq]; exact hdeg2_quad L1 R1 L2 R2 q0 true false
              exact hasAnnihilatorOfDeg_mono (hasAnnihilatorOfDeg_f2Degree f) hdeg
          · let A : MCAffine n := (MCAffine.constForm c).add R2
            let B : MCAffine n := if c then L3.add L2 else L3
            by_cases hex : ∃ x₀, A.eval x₀ = false
            · obtain ⟨x₀, hAx₀⟩ := hex
              refine hasAnnihilator_deg2_of_affine_on_zero A B x₀ hAx₀ fun x hAx => ?_
              change f x = B.eval x
              have hfx := hf_eq x
              rw [hd, ha, hb] at hfx
              have hR2 : R2.eval x = c := by
                simp only [A, MCAffine.eval_add, MCAffine.eval_constForm] at hAx
                cases hc : c <;> cases hr : R2.eval x <;> simp_all
              rw [hfx, hR2]
              cases hc : c
              · simp only [B, hc, Bool.false_eq_true, ↓reduceIte]
                cases L1.eval x <;> cases R1.eval x <;> cases L2.eval x <;> cases L3.eval x <;> rfl
              · simp only [B, hc, ↓reduceIte, MCAffine.eval_add]
                cases L1.eval x <;> cases R1.eval x <;> cases L2.eval x <;> cases L3.eval x <;> rfl
            · push Not at hex
              have hR2c : ∀ x, R2.eval x = !c := fun x => by
                have hAx : A.eval x = true := Bool.eq_true_of_not_eq_false (hex x)
                simp only [A, MCAffine.eval_add, MCAffine.eval_constForm] at hAx
                cases hc : c <;> cases hr : R2.eval x <;> simp_all
              let q0 : MCAffine n := if c then L3 else L3.add L2
              have hdeg : f2Degree f ≤ 2 := by
                have heq : f = fun x => xor (q0.eval x) (xor (true && (L1.eval x && R1.eval x))
                    (false && (L2.eval x && R2.eval x))) := by
                  funext x
                  have hfx := hf_eq x
                  rw [hd, ha, hb, hR2c x] at hfx
                  rw [hfx]
                  cases hc : c
                  · simp only [q0, hc, Bool.false_eq_true, ↓reduceIte, MCAffine.eval_add]
                    cases L1.eval x <;> cases R1.eval x <;> cases L2.eval x <;> cases L3.eval x <;> rfl
                  · simp only [q0, hc, ↓reduceIte]
                    cases L1.eval x <;> cases R1.eval x <;> cases L2.eval x <;> cases L3.eval x <;> rfl
                rw [heq]; exact hdeg2_quad L1 R1 L2 R2 q0 true false
              exact hasAnnihilatorOfDeg_mono (hasAnnihilatorOfDeg_f2Degree f) hdeg
          · let A : MCAffine n := ((MCAffine.constForm (!c)).add L2).add R2
            let B : MCAffine n := if c then L3.add L2 else L3
            by_cases hex : ∃ x₀, A.eval x₀ = false
            · obtain ⟨x₀, hAx₀⟩ := hex
              refine hasAnnihilator_deg2_of_affine_on_zero A B x₀ hAx₀ fun x hAx => ?_
              change f x = B.eval x
              have hfx := hf_eq x
              rw [hd, ha, hb] at hfx
              have hrel : R2.eval x = xor (!c) (L2.eval x) := by
                simp only [A, MCAffine.eval_add, MCAffine.eval_constForm] at hAx
                cases hc : c <;> cases h1 : L2.eval x <;> cases h2 : R2.eval x <;> simp_all
              rw [hfx, hrel]
              cases hc : c
              · simp only [B, hc, Bool.false_eq_true, ↓reduceIte]
                cases L1.eval x <;> cases R1.eval x <;> cases L2.eval x <;> cases L3.eval x <;> rfl
              · simp only [B, hc, ↓reduceIte, MCAffine.eval_add]
                cases L1.eval x <;> cases R1.eval x <;> cases L2.eval x <;> cases L3.eval x <;> rfl
            · push Not at hex
              have hrel : ∀ x, R2.eval x = xor c (L2.eval x) := fun x => by
                have hAx : A.eval x = true := Bool.eq_true_of_not_eq_false (hex x)
                simp only [A, MCAffine.eval_add, MCAffine.eval_constForm] at hAx
                cases hc : c <;> cases h1 : L2.eval x <;> cases h2 : R2.eval x <;> simp_all
              let q0 : MCAffine n := if c then L3 else L3.add L2
              have hdeg : f2Degree f ≤ 2 := by
                have heq : f = fun x => xor (q0.eval x) (xor (true && (L1.eval x && R1.eval x))
                    (false && (L2.eval x && R2.eval x))) := by
                  funext x
                  have hfx := hf_eq x
                  rw [hd, ha, hb, hrel x] at hfx
                  rw [hfx]
                  cases hc : c
                  · simp only [q0, hc, Bool.false_eq_true, ↓reduceIte, MCAffine.eval_add]
                    cases L1.eval x <;> cases R1.eval x <;> cases L2.eval x <;> cases L3.eval x <;> rfl
                  · simp only [q0, hc, ↓reduceIte]
                    cases L1.eval x <;> cases R1.eval x <;> cases L2.eval x <;> cases L3.eval x <;> rfl
                rw [heq]; exact hdeg2_quad L1 R1 L2 R2 q0 true false
              exact hasAnnihilatorOfDeg_mono (hasAnnihilatorOfDeg_f2Degree f) hdeg

/-- Inductive engine for sharp Algebraic Immunity: every `MCCircuit n 1` with `k + 2` `AND` gates
has a nonzero annihilator of degree `≤ k + 2`. -/
private theorem mcProgram_hasAnnihilator_ge2 :
    ∀ (k n : ℕ) (P : MCProgram n (k + 2)) (out : MCAffine (n + (k + 2))),
      HasAnnihilatorOfDeg (fun x => (⟨k + 2, P, fun _ => out⟩ : MCCircuit n 1).eval x 0) (k + 2)
  | 0, n, P, out => mcCircuit_size2_hasAnnihilator_deg2 P out
  | k + 1, n, P, out => by
      let C : MCCircuit n 1 := ⟨k + 3, P, fun _ => out⟩
      let L0 := P.firstGate.1
      let R0 := P.firstGate.2
      by_cases hmask : ∃ p : Fin n, L0.mask p = true
      · obtain ⟨p, hp⟩ := hmask
        cases n with
        | zero => exact Fin.elim0 p
        | succ n' =>
            let piv := hyperplanePivotForm L0 p false
            let P0 : MCProgram (n' + 1) (k + 2) := P.substFirstGate (MCAffine.constForm false)
            let out0 : MCAffine ((n' + 1) + (k + 2)) := out.substFirst (MCAffine.constForm false)
            let C0 : MCCircuit (n' + 1) 1 := ⟨k + 2, P0, fun _ => out0⟩
            let Pr : MCProgram n' (k + 2) := mcProgramRestrictHyperplane p piv P0
            let outr : MCAffine (n' + (k + 2)) := mcAffineRestrictHyperplane out0 p piv
            let Cr : MCCircuit n' 1 := ⟨k + 2, Pr, fun _ => outr⟩
            obtain ⟨h', ⟨y₀, hy₀⟩, hdeg', hann'⟩ :=
              mcProgram_hasAnnihilator_ge2 k n' Pr outr
            let g : (Fin (n' + 1) → Bool) → Bool := fun x => !(L0.eval x) && h' (p.removeNth x)
            refine ⟨g, ?_, ?_, ?_⟩
            · refine ⟨hyperplaneEmbed L0 p false y₀, ?_⟩
              unfold g
              rw [hyperplaneEmbed_eval_eq L0 p false hp y₀]
              have hrem : p.removeNth (hyperplaneEmbed L0 p false y₀) = y₀ := by
                funext j; simp [hyperplaneEmbed, Fin.removeNth]
              rw [hrem, hy₀]; rfl
            · have h1 : f2Degree (fun x => !(L0.eval x)) ≤ 1 :=
                (f2Degree_not_le L0.eval).trans (f2Degree_mcAffine_le_one L0)
              have h2 : f2Degree (fun x => h' (p.removeNth x)) ≤ k + 2 :=
                (f2Degree_removeNth_le p h').trans hdeg'
              exact (f2Degree_and_le_add _ _).trans (by omega)
            · have hmatch : ∀ x : Fin (n' + 1) → Bool, L0.eval x = false →
                  C.eval x 0 = Cr.eval (p.removeNth x) 0 := fun x hLx => by
                have hcr : Cr.eval (p.removeNth x) 0 = C0.eval (hyperplaneEmbed L0 p false (p.removeNth x)) 0 :=
                  congrFun (eval_mcCircuitRestrictHyperplane C0 L0 p false (p.removeNth x)) (0 : Fin 1)
                rw [hyperplaneEmbed_removeNth L0 p false hp x hLx] at hcr
                rw [hcr]
                have hsub := congrFun (MCCircuit.eval_substFirst (MCAffine.constForm false) P
                  (fun _ => out) x (by simp [L0, hLx])) (0 : Fin 1)
                exact hsub.symm
              rcases hann' with h0 | h1
              · refine Or.inl fun x => ?_
                unfold g
                cases hLx : L0.eval x
                · simp only [Bool.not_false, Bool.true_and]
                  change (h' (p.removeNth x) && C.eval x 0) = false
                  rw [hmatch x hLx]; exact h0 (p.removeNth x)
                · simp
              · refine Or.inr fun x => ?_
                unfold g
                cases hLx : L0.eval x
                · simp only [Bool.not_false, Bool.true_and]
                  change (h' (p.removeNth x) && !(C.eval x 0)) = false
                  rw [hmatch x hLx]; exact h1 (p.removeNth x)
                · simp
      · -- L0 has all-false mask, so L0 is constant `L0.const` everywhere!
        push Not at hmask
        have hLconst : ∀ x : Fin n → Bool, L0.eval x = L0.const := fun x => by
          have hz : boolToZ2 (L0.eval x) = boolToZ2 L0.const := by
            rw [MCAffine.boolToZ2_eval]
            unfold MCAffine.evalZ2
            have hs : (∑ i : Fin n, boolToZ2 (L0.mask i) * boolToZ2 (x i)) = 0 :=
              Finset.sum_eq_zero fun i _ => by simp [hmask i, boolToZ2]
            rw [hs, add_zero]
          cases h1 : L0.eval x <;> cases h2 : L0.const <;>
            first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))
        let r : MCAffine n := if L0.const then R0 else MCAffine.constForm false
        let C' : MCCircuit n 1 := MCCircuit.substFirst r P (fun _ => out)
        have heq : (fun x => C.eval x 0) = (fun x => C'.eval x 0) := by
          funext x
          have hmatch : r.eval x = (P.firstGate.1.eval x && P.firstGate.2.eval x) := by
            change r.eval x = (L0.eval x && R0.eval x)
            rw [hLconst x]
            unfold r; cases L0.const <;> simp
          exact (congrFun (MCCircuit.eval_substFirst r P (fun _ => out) x hmatch) (0 : Fin 1)).symm
        change HasAnnihilatorOfDeg (fun x => C.eval x 0) (k + 3)
        rw [heq]
        exact hasAnnihilatorOfDeg_mono
          (mcProgram_hasAnnihilator_ge2 k n (P.substFirstGate r) (out.substFirst r)) (by omega)

/-- **Sharp Beyond-Degree Algebraic Immunity `MC` Bound (`algImmunity_le_mcSize_of_ge_two`):**
For EVERY `MCCircuit n 1` with `2 ≤ C.mcSize`, `algImmunity (C.eval · 0) ≤ C.mcSize`! -/
theorem algImmunity_le_mcSize_of_ge_two {n : ℕ} (C : MCCircuit n 1) (h2 : 2 ≤ C.mcSize) :
    algImmunity (fun x => C.eval x 0) ≤ C.mcSize := by
  rcases C with ⟨m, P, outs⟩
  dsimp only at h2 ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [algImmunity_le_iff]
  have hout : (fun x => (⟨k + 2, P, outs⟩ : MCCircuit n 1).eval x 0) =
      (fun x => (⟨k + 2, P, fun _ => outs 0⟩ : MCCircuit n 1).eval x 0) := rfl
  rw [hout]
  exact mcProgram_hasAnnihilator_ge2 k n P (outs 0)

/-- **Unconditional Algebraic Immunity `MC` Lower Bound (`mc_ge_algImmunity_of_three_le`):**
Whenever `3 ≤ algImmunity f`, EVERY unbounded-depth `MCCircuit n 1` computing `f` satisfies
`algImmunity f ≤ C.mcSize` (strictly beating `f2Degree - 1` whenever `algImmunity f = f2Degree f ≥ 3`)! -/
theorem mc_ge_algImmunity_of_three_le {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h3 : 3 ≤ algImmunity f) (C : MCCircuit n 1) (hC : ∀ x, C.eval x 0 = f x) :
    algImmunity f ≤ C.mcSize := by
  have heq : (fun x => C.eval x 0) = f := funext hC
  have h2 : 2 ≤ C.mcSize := by
    have h1 := algImmunity_le_mcSize_add_one C
    rw [heq] at h1
    omega
  have hle := algImmunity_le_mcSize_of_ge_two C h2
  rwa [heq] at hle

/-- Odd majority function `Maj_{2k+1}(x) = [wt(x) ≥ k + 1]`. -/
def majOdd (k : ℕ) (x : Fin (2 * k + 1) → Bool) : Bool :=
  decide (k + 1 ≤ (boolSupp x).card)

/-- **Exact Algebraic Immunity of Odd Majority (`k + 1 ≤ algImmunity (majOdd k)`):**
Proved purely algebraically for ALL `k : ℕ` (no `decide` enumeration)! -/
theorem algImmunity_majOdd_ge (k : ℕ) : k + 1 ≤ algImmunity (majOdd k) := by
  by_contra hlt
  have hle : algImmunity (majOdd k) ≤ k := by omega
  obtain ⟨g, ⟨x₀, hx₀⟩, hdeg, hann⟩ := algImmunity_le_iff.mp hle
  have hzero_of_low : ∀ (h : (Fin (2 * k + 1) → Bool) → Bool),
      f2Degree h ≤ k → (∀ x, (boolSupp x).card ≤ k → h x = false) → ∀ x, h x = false := by
    intro h hdh hlow
    have hcoeff : ∀ S : Finset (Fin (2 * k + 1)), f2MonomialCoeff h S = 0 := fun S => by
      by_cases hSk : S.card ≤ k
      · unfold f2MonomialCoeff
        refine Finset.sum_eq_zero fun x hx => ?_
        have hsub : boolSupp x ⊆ S := (mem_f2Cube_iff_boolSupp_subset x S).mp hx
        have hcard : (boolSupp x).card ≤ k := (Finset.card_le_card hsub).trans hSk
        simp [hlow x hcard, boolToZ2]
      · by_contra hne
        have := le_trans (f2Degree_le_iff.mp le_rfl S hne) hdh
        omega
    have hfun : h = fun _ => false := fun_eq_of_f2MonomialCoeff_eq fun S => by
      rw [hcoeff S]; unfold f2MonomialCoeff; simp [boolToZ2]
    intro x; rw [hfun]
  rcases hann with h0 | h1
  · -- g vanishes on all inputs with weight ≥ k + 1 → shift by all-true!
    let g' : (Fin (2 * k + 1) → Bool) → Bool := fun x => g (shiftCube (fun _ => true) x)
    have hdeg' : f2Degree g' ≤ k := (f2Degree_shiftCube_le _ g).trans hdeg
    have hlow' : ∀ x, (boolSupp x).card ≤ k → g' x = false := fun x hcard => by
      have hcomp : (boolSupp (shiftCube (fun _ => true) x)).card = (2 * k + 1) - (boolSupp x).card := by
        have hdisj : Disjoint (boolSupp x) (boolSupp (shiftCube (fun _ => true) x)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [mem_boolSupp, shiftCube, Bool.true_xor] at hi1 hi2
          simp [hi1] at hi2
        have hunion : boolSupp x ∪ boolSupp (shiftCube (fun _ => true) x) = Finset.univ := by
          ext i; simp only [Finset.mem_union, mem_boolSupp, shiftCube, Bool.true_xor,
            Finset.mem_univ, iff_true]
          cases x i <;> simp
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have hmaj : majOdd k (shiftCube (fun _ => true) x) = true := by
        unfold majOdd; simp [hcomp]; omega
      have hgx := h0 (shiftCube (fun _ => true) x)
      rw [hmaj, Bool.and_true] at hgx
      exact hgx
    have hfalse := hzero_of_low g' hdeg' hlow' (shiftCube (fun _ => true) x₀)
    have hinv : shiftCube (fun _ => true) (shiftCube (fun _ => true) x₀) = x₀ := by
      funext i; simp [shiftCube]
    unfold g' at hfalse
    rw [hinv, hx₀] at hfalse
    exact Bool.noConfusion hfalse
  · -- g vanishes on all inputs with weight ≤ k!
    have hlow : ∀ x, (boolSupp x).card ≤ k → g x = false := fun x hcard => by
      have hmaj : majOdd k x = false := by unfold majOdd; simp; omega
      have hgx := h1 x
      rw [hmaj] at hgx
      simpa using hgx
    have hfalse := hzero_of_low g hdeg hlow x₀
    rw [hx₀] at hfalse
    exact Bool.noConfusion hfalse

/-- **Infinite Family of AI-Driven `MC` Floors (`k + 1 ≤ MC(Maj_{2k+1})` for all `k ≥ 2`):** -/
theorem majOdd_mc_ge {k : ℕ} (hk : 2 ≤ k) (C : MCCircuit (2 * k + 1) 1)
    (hC : ∀ x, C.eval x 0 = majOdd k x) :
    k + 1 ≤ C.mcSize := by
  have hai := algImmunity_majOdd_ge k
  exact hai.trans (mc_ge_algImmunity_of_three_le (by omega) C hC)

/-- **Concrete Algebraic-Immunity Beyond-Degree Witness (`Maj_7`: `deg = 4`, `deg - 1 = 3`, YET `4 ≤ MC`!):** -/
theorem maj7_f2Degree_eq_4 : f2Degree (majOdd 3) = 4 := by
  decide +kernel

theorem maj7_beyond_degree_mc_ge_4 (C : MCCircuit 7 1)
    (hC : ∀ x, C.eval x 0 = majOdd 3 x) :
    f2Degree (majOdd 3) = 4 ∧ 4 ≤ algImmunity (majOdd 3) ∧ 4 ≤ C.mcSize :=
  ⟨maj7_f2Degree_eq_4, algImmunity_majOdd_ge 3, majOdd_mc_ge (k := 3) (by decide) C hC⟩

/-! ### 1.5 Universal Top-Degree Exterior Decomposability & Grassmannian Plücker Rigidity -/

/-- Product of `k` homogeneous linear forms `M : Fin k → Fin n → ZMod 2` over `𝔽₂`. -/
def linProd {n k : ℕ} (M : Fin k → Fin n → ZMod 2) (x : Fin n → Bool) : Bool :=
  z2ToBool (∏ r : Fin k, ∑ i : Fin n, M r i * boolToZ2 (x i))

theorem f2Degree_linProd_le {n : ℕ} :
    ∀ {k : ℕ} (M : Fin k → Fin n → ZMod 2), f2Degree (linProd M) ≤ k
  | 0, M => by
      have heq : linProd M = fun _ => true := by funext x; simp [linProd, z2ToBool]
      rw [heq, f2Degree_const]
  | k + 1, M => by
      let f1 : (Fin n → Bool) → Bool := linProd (fun r : Fin k => M r.castSucc)
      let a : MCAffine n := ⟨false, fun i => z2ToBool (M (Fin.last k) i)⟩
      have heq : linProd M = fun x => f1 x && a.eval x := by
        funext x
        have hz : boolToZ2 (linProd M x) = boolToZ2 (f1 x && a.eval x) := by
          rw [boolToZ2_and, MCAffine.boolToZ2_eval]
          unfold f1 linProd MCAffine.evalZ2 a
          simp only [boolToZ2_z2ToBool]
          have h0 : boolToZ2 false = 0 := rfl
          rw [h0, zero_add, Fin.prod_univ_castSucc]
        cases h1 : linProd M x <;> cases h2 : f1 x && a.eval x <;>
          first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))
      rw [heq]
      exact (f2Degree_and_le_add f1 a.eval).trans
        (Nat.add_le_add (f2Degree_linProd_le _) (f2Degree_mcAffine_le_one a))

private theorem z2_perm_sign_eq_one {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ((Equiv.Perm.sign σ : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide

/-- **Exact Determinant Formula for Top-Degree ANF Coefficients of `linProd M`:**
For any `S : Finset (Fin n)` with bijection `e : Fin k ≃ S`,
`f2MonomialCoeff (linProd M) S = Matrix.det (Matrix.of fun r c => M r (e c).1)`. -/
theorem f2MonomialCoeff_linProd_eq_det {n k : ℕ} (M : Fin k → Fin n → ZMod 2)
    (S : Finset (Fin n)) (e : Fin k ≃ S) :
    f2MonomialCoeff (linProd M) S = Matrix.det (Matrix.of fun r c : Fin k => M r (e c).1) := by
  classical
  have hexp : ∀ x : Fin n → Bool,
      boolToZ2 (linProd M x) =
        ∑ U : Finset (Fin n),
          (∑ φ : Fin k → Fin n, if Finset.univ.image φ = U then ∏ r : Fin k, M r (φ r) else 0) *
          monomialEvalZ2 U x := fun x => by
    unfold linProd
    rw [boolToZ2_z2ToBool, Fintype.prod_sum]
    have hprod : ∀ φ : Fin k → Fin n,
        (∏ r : Fin k, M r (φ r) * boolToZ2 (x (φ r))) =
        (∏ r : Fin k, M r (φ r)) * monomialEvalZ2 (Finset.univ.image φ) x := fun φ => by
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [monomialEvalZ2_eq_ite]
      by_cases hsub : Finset.univ.image φ ⊆ boolSupp x
      · simp only [hsub, ↓reduceIte]
        refine Finset.prod_eq_one fun r _ => ?_
        have hx : x (φ r) = true := (mem_boolSupp x (φ r)).mp (hsub (Finset.mem_image_of_mem φ (Finset.mem_univ r)))
        simp [hx, boolToZ2]
      · simp only [hsub, ↓reduceIte]
        obtain ⟨i, hi_img, hi_not⟩ := Finset.not_subset.mp hsub
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi_img
        have hx : x (φ r) = false := by cases h : x (φ r) <;> simp_all [mem_boolSupp]
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hx, boolToZ2])
    simp_rw [hprod]
    symm
    calc ∑ U : Finset (Fin n),
            (∑ φ : Fin k → Fin n, if Finset.univ.image φ = U then ∏ r : Fin k, M r (φ r) else 0) *
            monomialEvalZ2 U x
        = ∑ U : Finset (Fin n), ∑ φ : Fin k → Fin n,
            if Finset.univ.image φ = U then (∏ r : Fin k, M r (φ r)) * monomialEvalZ2 U x else 0 := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp
      _ = ∑ φ : Fin k → Fin n, ∑ U : Finset (Fin n),
            if Finset.univ.image φ = U then (∏ r : Fin k, M r (φ r)) * monomialEvalZ2 U x else 0 :=
          Finset.sum_comm
      _ = ∑ φ : Fin k → Fin n, (∏ r : Fin k, M r (φ r)) * monomialEvalZ2 (Finset.univ.image φ) x := by
          refine Finset.sum_congr rfl fun φ _ => by simp
  rw [f2MonomialCoeff_of_anf_sum _ (linProd M) hexp S, Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul, z2_perm_sign_eq_one, one_mul, Matrix.of_apply]
  rw [← Finset.sum_filter]
  -- Biject `{φ | image φ = S}` with `Equiv.Perm (Fin k)` via `σ ↦ fun r => (e (σ⁻¹ r)).1`!
  have hScard : S.card = k := by
    have := Fintype.card_congr e
    simpa using this.symm
  symm
  refine Finset.sum_bij (fun σ _ => fun r : Fin k => (e (σ⁻¹ r)).1) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩; exact (e (σ⁻¹ r)).2
    · intro hi
      refine ⟨σ (e.symm ⟨i, hi⟩), ?_⟩
      simp
  · intro σ₁ _ σ₂ _ hEq
    have hinv : σ₁⁻¹ = σ₂⁻¹ := Equiv.ext fun r =>
      e.injective (Subtype.ext (congrFun hEq r))
    exact inv_injective hinv
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    have hmem : ∀ r : Fin k, φ r ∈ S := fun r => hφ ▸ Finset.mem_image_of_mem φ (Finset.mem_univ r)
    let g : Fin k → Fin k := fun r => e.symm ⟨φ r, hmem r⟩
    have hsurj : Function.Surjective g := by
      intro c
      have hc : (e c).1 ∈ Finset.univ.image φ := hφ.symm ▸ (e c).2
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
      refine ⟨r, ?_⟩
      simp only [g]
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext hr
    have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g hbij
    refine ⟨τ⁻¹, Finset.mem_univ _, ?_⟩
    funext r
    simp [τ, g]
  · intro σ _
    rw [← Equiv.prod_comp σ⁻¹ (fun r : Fin k => M (σ r) (e r).1)]
    refine Finset.prod_congr rfl fun r _ => by simp

/-- Strip the first `AND` gate of `P : MCProgram n (g + 1)`, turning wire `n` into a fresh primary
input of an `MCProgram (n + 1) g`. -/
private def mcAffineCastAssoc {n g : ℕ} (a : MCAffine (n + (g + 1))) : MCAffine ((n + 1) + g) :=
  ⟨a.const, fun i => a.mask (Fin.cast (by omega) i)⟩

private def mcProgramStripFirst {n : ℕ} : ∀ {g : ℕ}, MCProgram n (g + 1) → MCProgram (n + 1) g
  | 0, .gate .empty _ => .empty
  | _ + 1, .gate prev line =>
      (mcProgramStripFirst prev).gate ⟨mcAffineCastAssoc line.lhs, mcAffineCastAssoc line.rhs⟩

private theorem eval_mcAffineCastAssoc {n g : ℕ} (a : MCAffine (n + (g + 1)))
    (w : Fin ((n + 1) + g) → Bool) :
    (mcAffineCastAssoc a).eval w = a.eval (fun i => w (Fin.cast (by omega) i)) := by
  unfold MCAffine.eval MCAffine.evalZ2 mcAffineCastAssoc
  congr 2
  let e : Fin ((n + 1) + g) ≃ Fin (n + (g + 1)) := finCongr (by omega)
  rw [← e.sum_comp (fun i => boolToZ2 (a.mask i) * boolToZ2 (w (Fin.cast (by omega) i)))]
  refine Finset.sum_congr rfl fun i _ => rfl

private theorem allWires_mcProgramStripFirst {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n (g + 1)) (x : Fin n → Bool) (idx : Fin ((n + 1) + g)),
      (mcProgramStripFirst P).allWires (Fin.snoc x (P.firstGate.1.eval x && P.firstGate.2.eval x)) idx =
        P.allWires x (Fin.cast (by omega) idx)
  | 0, .gate .empty line, x, idx => rfl
  | g + 1, .gate prev line, x, idx => by
      have ih := allWires_mcProgramStripFirst prev x
      change (Fin.snoc (α := fun _ => Bool)
        ((mcProgramStripFirst prev).allWires (Fin.snoc x (prev.firstGate.1.eval x && prev.firstGate.2.eval x)))
        ((mcAffineCastAssoc line.lhs).eval _ && (mcAffineCastAssoc line.rhs).eval _)) idx =
        (Fin.snoc (α := fun _ => Bool) (prev.allWires x)
          (line.lhs.eval (prev.allWires x) && line.rhs.eval (prev.allWires x))) (Fin.cast (by omega) idx)
      by_cases htop : idx.val = (n + 1) + g
      · have h1 : idx = Fin.last ((n + 1) + g) := Fin.ext (by simp [Fin.val_last]; omega)
        have h2 : (Fin.cast (by omega) idx : Fin (n + (g + 1) + 1)) =
            Fin.last (n + (g + 1)) := Fin.ext (by simp [Fin.val_last]; omega)
        rw [h2, h1, Fin.snoc_last, Fin.snoc_last, eval_mcAffineCastAssoc, eval_mcAffineCastAssoc]
        have hw : (fun i : Fin (n + (g + 1)) =>
            (mcProgramStripFirst prev).allWires (Fin.snoc x (prev.firstGate.1.eval x && prev.firstGate.2.eval x))
              (Fin.cast (by omega) i)) = prev.allWires x := by
          funext i; rw [ih]; rfl
        erw [hw]
      · have hlt : idx.val < (n + 1) + g := by have := idx.isLt; omega
        let idx' : Fin ((n + 1) + g) := ⟨idx.val, hlt⟩
        have h1 : idx = idx'.castSucc := Fin.ext rfl
        have h2 : (Fin.cast (by omega) idx : Fin (n + (g + 1) + 1)) =
            (Fin.cast (by omega) idx' : Fin (n + (g + 1))).castSucc := Fin.ext rfl
        conv_rhs => rw [h2]
        conv_lhs => rw [h1]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ih idx'

/-- Helper bijection `Fin (k + 1) ≃ insert (Fin.last n) (T.map Fin.castSuccEmb)` given `eT : Fin k ≃ T`. -/
private noncomputable def insertLastEquiv {n k : ℕ} (T : Finset (Fin n)) (eT : Fin k ≃ T) :
    Fin (k + 1) ≃ (insert (Fin.last n) (T.map Fin.castSuccEmb) : Finset (Fin (n + 1))) :=
  { toFun := Fin.lastCases ⟨Fin.last n, Finset.mem_insert_self _ _⟩
      (fun c => ⟨(eT c).1.castSucc, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (eT c).2)⟩)
    invFun := fun s =>
      if hs : s.1 = Fin.last n then Fin.last k
      else
        have hmem : s.1 ∈ T.map Fin.castSuccEmb := by
          rcases Finset.mem_insert.mp s.2 with h | h
          · exact absurd h hs
          · exact h
        (eT.symm ⟨(Finset.mem_map.mp hmem).choose, (Finset.mem_map.mp hmem).choose_spec.1⟩).castSucc
    left_inv := fun c => by
      cases c using Fin.lastCases with
      | last => simp
      | cast c' =>
          have hne : (eT c').1.castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
          simp only [Fin.lastCases_castSucc, hne, ↓reduceDIte]
          congr 1
          apply eT.injective
          rw [eT.apply_symm_apply]
          apply Subtype.ext
          have hmem : (eT c').1.castSucc ∈ T.map Fin.castSuccEmb :=
            Finset.mem_map_of_mem _ (eT c').2
          have hspec := (Finset.mem_map.mp hmem).choose_spec.2
          exact Fin.castSucc_inj.mp hspec
    right_inv := fun s => by
      by_cases hs : s.1 = Fin.last n
      · simp only [hs, ↓reduceDIte, Fin.lastCases_last]; exact Subtype.ext hs.symm
      · simp only [hs, ↓reduceDIte, Fin.lastCases_castSucc]
        have hmem : s.1 ∈ T.map Fin.castSuccEmb := by
          rcases Finset.mem_insert.mp s.2 with h | h
          · exact absurd h hs
          · exact h
        have hspec := (Finset.mem_map.mp hmem).choose_spec.2
        exact Subtype.ext (by simpa using hspec) }

/-- Gaussian-elimination + Laplace-expansion contraction of `linProd M` at coordinate `Fin.last n`:
returns `(c, M')` such that every `k`-subset `T` satisfies
`f2MonomialCoeff (linProd M) (insert (Fin.last n) (T.map castSucc)) = c * f2MonomialCoeff (linProd M') T`. -/
private theorem linProd_contract_last {n k : ℕ} (M : Fin (k + 1) → Fin (n + 1) → ZMod 2) :
    ∃ (c : ZMod 2) (M' : Fin k → Fin n → ZMod 2),
      ∀ T : Finset (Fin n), T.card = k →
        f2MonomialCoeff (linProd M) (insert (Fin.last n) (T.map Fin.castSuccEmb)) =
          c * f2MonomialCoeff (linProd M') T := by
  classical
  by_cases hzero : ∀ r : Fin (k + 1), M r (Fin.last n) = 0
  · refine ⟨0, fun _ _ => 0, fun T hT => ?_⟩
    obtain ⟨eT⟩ : Nonempty (Fin k ≃ T) := ⟨Fintype.equivOfCardEq (by simp [hT])⟩
    let S : Finset (Fin (n + 1)) := insert (Fin.last n) (T.map Fin.castSuccEmb)
    let eS := insertLastEquiv T eT
    rw [f2MonomialCoeff_linProd_eq_det M S eS, zero_mul]
    exact Matrix.det_eq_zero_of_column_eq_zero (Fin.last k) fun r => by simp [eS, insertLastEquiv, hzero r]
  · push Not at hzero
    obtain ⟨r₀, hr₀_ne⟩ := hzero
    have hr₀ : M r₀ (Fin.last n) = 1 := z2_eq_one_of_ne_zero hr₀_ne
    let M_elim : Fin (k + 1) → Fin (n + 1) → ZMod 2 := fun r i =>
      if r = r₀ then M r₀ i else M r i + M r (Fin.last n) * M r₀ i
    let M' : Fin k → Fin n → ZMod 2 := fun r i => M_elim (r₀.succAbove r) i.castSucc
    refine ⟨1, M', fun T hT => ?_⟩
    rw [one_mul]
    obtain ⟨eT⟩ : Nonempty (Fin k ≃ T) := ⟨Fintype.equivOfCardEq (by simp [hT])⟩
    let S : Finset (Fin (n + 1)) := insert (Fin.last n) (T.map Fin.castSuccEmb)
    let eS := insertLastEquiv T eT
    rw [f2MonomialCoeff_linProd_eq_det M S eS, f2MonomialCoeff_linProd_eq_det M' T eT]
    let A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) := Matrix.of fun r c => M r (eS c).1
    let E : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) := Matrix.of fun r s =>
      (if r = s then 1 else 0) + (if r ≠ r₀ ∧ s = r₀ then M r (Fin.last n) else 0)
    have hEE : E * E = 1 := by
      ext r t
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm : ∀ s : Fin (k + 1), E r s * E s t =
          (if r = s ∧ s = t then 1 else 0) +
          (if r = s ∧ s ≠ r₀ ∧ t = r₀ then M s (Fin.last n) else 0) +
          (if r ≠ r₀ ∧ s = r₀ ∧ r₀ = t then M r (Fin.last n) else 0) := fun s => by
        unfold E; simp only [Matrix.of_apply]
        by_cases hrs : r = s <;> by_cases hst : s = t <;> by_cases hr : r = r₀ <;>
          by_cases hs : s = r₀ <;> by_cases ht : t = r₀ <;>
          (subst_vars; simp_all)
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ s : Fin (k + 1), if r = s ∧ s = t then (1 : ZMod 2) else 0) =
          if r = t then 1 else 0 := by
        by_cases hrt : r = t
        · subst hrt
          have : ∀ s : Fin (k + 1), (if r = s ∧ s = r then (1 : ZMod 2) else 0) =
              if s = r then 1 else 0 := fun s => by by_cases h : s = r <;> simp [h]
          simp_rw [this]; simp
        · simp only [hrt, ↓reduceIte]
          refine Finset.sum_eq_zero fun s _ => ?_
          have hne : ¬ (r = s ∧ s = t) := fun ⟨h1, h2⟩ => hrt (h1.trans h2)
          simp [hne]
      have h2 : (∑ s : Fin (k + 1), if r = s ∧ s ≠ r₀ ∧ t = r₀ then M s (Fin.last n) else 0) =
          if r ≠ r₀ ∧ t = r₀ then M r (Fin.last n) else 0 := by
        by_cases hc : r ≠ r₀ ∧ t = r₀
        · have : ∀ s : Fin (k + 1), (if r = s ∧ s ≠ r₀ ∧ t = r₀ then M s (Fin.last n) else 0) =
              if s = r then M r (Fin.last n) else 0 := fun s => by
            by_cases h : s = r
            · subst h; simp [hc.1, hc.2]
            · simp [h, Ne.symm h]
          simp_rw [this]; simp [hc.1, hc.2]
        · simp only [hc, ↓reduceIte]
          refine Finset.sum_eq_zero fun s _ => ?_
          have hne : ¬ (r = s ∧ s ≠ r₀ ∧ t = r₀) := fun ⟨h1, h2, h3⟩ => hc ⟨h1 ▸ h2, h3⟩
          simp [hne]
      have h3 : (∑ s : Fin (k + 1), if r ≠ r₀ ∧ s = r₀ ∧ r₀ = t then M r (Fin.last n) else 0) =
          if r ≠ r₀ ∧ t = r₀ then M r (Fin.last n) else 0 := by
        by_cases hc : r ≠ r₀ ∧ t = r₀
        · have : ∀ s : Fin (k + 1), (if r ≠ r₀ ∧ s = r₀ ∧ r₀ = t then M r (Fin.last n) else 0) =
              if s = r₀ then M r (Fin.last n) else 0 := fun s => by
            by_cases h : s = r₀
            · subst h; simp [hc.1, hc.2]
            · simp [h]
          simp_rw [this]; simp [hc.1, hc.2]
        · simp only [hc, ↓reduceIte]
          refine Finset.sum_eq_zero fun s _ => ?_
          have hne : ¬ (r ≠ r₀ ∧ s = r₀ ∧ r₀ = t) := fun ⟨h1, _, h3⟩ => hc ⟨h1, h3.symm⟩
          simp [hne]
      rw [h1, h2, h3, add_assoc, z2_add_self_loc, add_zero]
    have hEdet : E.det = 1 := by
      have hsq : E.det * E.det = 1 := by rw [← Matrix.det_mul, hEE, Matrix.det_one]
      apply z2_eq_one_of_ne_zero
      intro hz
      rw [hz, zero_mul] at hsq
      exact absurd hsq (by decide)
    have hEA : (E * A) = Matrix.of fun r c => M_elim r (eS c).1 := by
      ext r c
      rw [Matrix.mul_apply, Matrix.of_apply]
      unfold E A M_elim
      simp only [Matrix.of_apply]
      have hterm : ∀ s : Fin (k + 1),
          ((if r = s then (1 : ZMod 2) else 0) + (if r ≠ r₀ ∧ s = r₀ then M r (Fin.last n) else 0)) *
            M s (eS c).1 =
          (if s = r then M r (eS c).1 else 0) +
          (if r ≠ r₀ ∧ s = r₀ then M r (Fin.last n) * M r₀ (eS c).1 else 0) := fun s => by
        by_cases hrs : s = r
        · subst hrs
          by_cases hr0 : s = r₀
          · subst hr0; simp
          · simp [hr0]
        · have hrs' : r ≠ s := Ne.symm hrs
          by_cases hs0 : s = r₀
          · subst hs0
            by_cases hr0 : r = s
            · exact absurd hr0 hrs'
            · simp [hrs, hrs']
          · simp [hrs, hrs', hs0]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ s : Fin (k + 1), if s = r then M r (eS c).1 else 0) = M r (eS c).1 := by simp
      have h2 : (∑ s : Fin (k + 1), if r ≠ r₀ ∧ s = r₀ then M r (Fin.last n) * M r₀ (eS c).1 else 0) =
          if r ≠ r₀ then M r (Fin.last n) * M r₀ (eS c).1 else 0 := by
        by_cases hr0 : r ≠ r₀
        · simp [hr0]
        · simp [hr0]
      rw [h1, h2]
      by_cases hr0 : r = r₀
      · subst hr0; simp
      · simp [hr0]
    have hdet_eq : A.det = (Matrix.of fun r c => M_elim r (eS c).1).det := by
      rw [← hEA, Matrix.det_mul, hEdet, one_mul]
    rw [hdet_eq]
    -- Expand along last column `Fin.last k` (which is `Pi.single r₀ 1`)!
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) := Matrix.of fun r c => M_elim r (eS c).1
    change B.det = _
    rw [Matrix.det_succ_column B (Fin.last k)]
    have hcol : ∀ r : Fin (k + 1), B r (Fin.last k) = if r = r₀ then 1 else 0 := fun r => by
      unfold B M_elim
      simp only [Matrix.of_apply, eS, insertLastEquiv, Equiv.coe_fn_mk, Fin.lastCases_last]
      by_cases hr : r = r₀
      · subst hr; simp [hr₀]
      · simp only [hr, ↓reduceIte, hr₀, mul_one, z2_add_self_loc]
    have hterm : ∀ r : Fin (k + 1),
        (-1 : ZMod 2) ^ ((r : ℕ) + (Fin.last k : ℕ)) * B r (Fin.last k) *
          (B.submatrix r.succAbove (Fin.last k).succAbove).det =
        if r = r₀ then (Matrix.of fun r' c' : Fin k => M' r' (eT c').1).det else 0 := fun r => by
      rw [hcol r]
      by_cases hr : r = r₀
      · subst hr
        have hm1 : (-1 : ZMod 2) = 1 := rfl
        simp only [hm1, one_pow, ↓reduceIte, one_mul]
        congr 1
        ext r' c'
        simp only [Matrix.submatrix_apply, B, M', Matrix.of_apply, Fin.succAbove_last, eS,
          insertLastEquiv, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
      · simp [hr]
    simp_rw [hterm]
    simp

/-- Helper: multiplying two `linProd`s concatenates their row matrices. -/
private theorem linProd_append {n k₁ k₂ : ℕ}
    (M₁ : Fin k₁ → Fin n → ZMod 2) (M₂ : Fin k₂ → Fin n → ZMod 2) (x : Fin n → Bool) :
    (linProd M₁ x && linProd M₂ x) = linProd (Fin.append M₁ M₂) x := by
  have hz : boolToZ2 (linProd M₁ x && linProd M₂ x) = boolToZ2 (linProd (Fin.append M₁ M₂) x) := by
    rw [boolToZ2_and]
    unfold linProd
    simp only [boolToZ2_z2ToBool]
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => by simp [Fin.append_left]
    · refine Finset.prod_congr rfl fun r _ => by simp [Fin.append_right]
  cases h1 : linProd M₁ x && linProd M₂ x <;> cases h2 : linProd (Fin.append M₁ M₂) x <;>
    first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))

/-- Top-degree coefficients of `a.eval && b.eval` (`a, b : MCAffine n`) match `linProd [a.mask, b.mask]`
for every `2`-subset `S`. -/
private theorem f2MonomialCoeff_and_two_mcAffine {n : ℕ} (a b : MCAffine n)
    (S : Finset (Fin n)) (hS : S.card = 2) :
    f2MonomialCoeff (fun x => a.eval x && b.eval x) S =
      f2MonomialCoeff (linProd ![fun i => boolToZ2 (a.mask i), fun i => boolToZ2 (b.mask i)]) S := by
  let a0 : MCAffine n := ⟨false, a.mask⟩
  let b0 : MCAffine n := ⟨false, b.mask⟩
  have ha_eq : ∀ x, a.eval x = xor a.const (a0.eval x) := fun x => by
    have hz : boolToZ2 (a.eval x) = boolToZ2 (xor a.const (a0.eval x)) := by
      rw [MCAffine.boolToZ2_eval, boolToZ2_xor, MCAffine.boolToZ2_eval]
      unfold MCAffine.evalZ2 a0; simp [boolToZ2]
    cases h1 : a.eval x <;> cases h2 : xor a.const (a0.eval x) <;>
      first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))
  have hb_eq : ∀ x, b.eval x = xor b.const (b0.eval x) := fun x => by
    have hz : boolToZ2 (b.eval x) = boolToZ2 (xor b.const (b0.eval x)) := by
      rw [MCAffine.boolToZ2_eval, boolToZ2_xor, MCAffine.boolToZ2_eval]
      unfold MCAffine.evalZ2 b0; simp [boolToZ2]
    cases h1 : b.eval x <;> cases h2 : xor b.const (b0.eval x) <;>
      first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))
  have hprod : (fun x => a.eval x && b.eval x) =
      fun x => xor (a0.eval x && b0.eval x)
        (xor (a.const && b.const) (xor (a.const && b0.eval x) (b.const && a0.eval x))) := by
    funext x; rw [ha_eq x, hb_eq x]
    cases a.const <;> cases b.const <;> cases a0.eval x <;> cases b0.eval x <;> rfl
  rw [hprod, f2MonomialCoeff_xor, f2MonomialCoeff_xor, f2MonomialCoeff_xor]
  have hz1 : f2MonomialCoeff (fun _ => a.const && b.const) S = 0 :=
    f2MonomialCoeff_const _ S (Finset.card_pos.mp (by omega))
  have hz2 : f2MonomialCoeff (fun x => a.const && b0.eval x) S = 0 := by
    cases a.const
    · simpa using f2MonomialCoeff_const false S (Finset.card_pos.mp (by omega))
    · simpa using f2MonomialCoeff_mcAffine_eq_zero b0 S (by omega)
  have hz3 : f2MonomialCoeff (fun x => b.const && a0.eval x) S = 0 := by
    cases b.const
    · simpa using f2MonomialCoeff_const false S (Finset.card_pos.mp (by omega))
    · simpa using f2MonomialCoeff_mcAffine_eq_zero a0 S (by omega)
  rw [hz1, hz2, hz3, add_zero, add_zero, add_zero]
  congr 1
  funext x
  have hz : boolToZ2 (a0.eval x && b0.eval x) =
      boolToZ2 (linProd ![fun i => boolToZ2 (a.mask i), fun i => boolToZ2 (b.mask i)] x) := by
    rw [boolToZ2_and, MCAffine.boolToZ2_eval, MCAffine.boolToZ2_eval]
    unfold linProd MCAffine.evalZ2 a0 b0
    simp only [boolToZ2_z2ToBool]
    have h0 : boolToZ2 false = 0 := rfl
    simp only [h0, zero_add, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases h1 : a0.eval x && b0.eval x <;>
    cases h2 : linProd ![fun i => boolToZ2 (a.mask i), fun i => boolToZ2 (b.mask i)] x <;>
    first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))

/-- **Universal Top-Degree Exterior Decomposability of `MCCircuit` (`mcCircuit_topDegree_decomposable`):**
For EVERY `n, m : ℕ` and EVERY `MCCircuit n 1` of size `m = C.mcSize`, there exist `m + 1` linear
functionals `M : Fin (m + 1) → Fin n → ZMod 2` such that for EVERY `(m + 1)`-subset `S : Finset (Fin n)`:
`f2MonomialCoeff (C.eval · 0) S = f2MonomialCoeff (linProd M) S`! -/
theorem mcProgram_topDegree_decomposable :
    ∀ (m n : ℕ) (P : MCProgram n m) (out : MCAffine (n + m)),
      ∃ M : Fin (m + 1) → Fin n → ZMod 2,
        ∀ S : Finset (Fin n), S.card = m + 1 →
          f2MonomialCoeff (fun x => (⟨m, P, fun _ => out⟩ : MCCircuit n 1).eval x 0) S =
            f2MonomialCoeff (linProd M) S
  | 0, n, .empty, out => by
      refine ⟨fun _ i => boolToZ2 (out.mask i), fun S hS => ?_⟩
      have heq : (fun x => (⟨0, .empty, fun _ => out⟩ : MCCircuit n 1).eval x 0) =
          fun x => xor out.const (linProd (fun (_ : Fin 1) i => boolToZ2 (out.mask i)) x) := by
        funext x
        have hz : boolToZ2 (out.eval x) =
            boolToZ2 (xor out.const (linProd (fun (_ : Fin 1) i => boolToZ2 (out.mask i)) x)) := by
          rw [MCAffine.boolToZ2_eval, boolToZ2_xor]
          unfold MCAffine.evalZ2 linProd
          simp [boolToZ2_z2ToBool]
        change out.eval x = _
        cases h1 : out.eval x <;>
          cases h2 : xor out.const (linProd (fun (_ : Fin 1) i => boolToZ2 (out.mask i)) x) <;>
          first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))
      have hconst0 : f2MonomialCoeff (fun _ : Fin n → Bool => out.const) S = 0 :=
        f2MonomialCoeff_const out.const S (Finset.card_pos.mp (by omega))
      rw [heq, f2MonomialCoeff_xor (fun _ => out.const) (linProd (fun (_ : Fin 1) i => boolToZ2 (out.mask i)))]
      erw [hconst0]
      exact zero_add _
  | m + 1, n, P, out => by
      let C : MCCircuit n 1 := ⟨m + 1, P, fun _ => out⟩
      let L0 := P.firstGate.1
      let R0 := P.firstGate.2
      let Cz : MCCircuit (n + 1) 1 := ⟨m, mcProgramStripFirst P, fun _ => mcAffineCastAssoc out⟩
      obtain ⟨Mz, hMz⟩ := mcProgram_topDegree_decomposable m (n + 1) (mcProgramStripFirst P) (mcAffineCastAssoc out)
      obtain ⟨c, Mrem, hMrem⟩ := linProd_contract_last Mz
      let C0 : MCCircuit n 1 := MCCircuit.substFirst (MCAffine.constForm false) P (fun _ => out)
      let f0 : (Fin n → Bool) → Bool := fun x => Cz.eval (Fin.snoc x false) 0
      let f1 : (Fin n → Bool) → Bool := fun x => Cz.eval (Fin.snoc x true) 0
      let H : (Fin n → Bool) → Bool := fun x => xor (f0 x) (f1 x)
      have hC_eval : ∀ x : Fin n → Bool,
          C.eval x 0 = Cz.eval (Fin.snoc x (L0.eval x && R0.eval x)) 0 := fun x => by
        unfold C Cz MCCircuit.eval
        dsimp only
        rw [eval_mcAffineCastAssoc]
        congr 1; funext idx
        have h := allWires_mcProgramStripFirst P x (Fin.cast (by omega) idx)
        simpa [L0, R0] using h.symm
      have hdecomp : (fun x => C.eval x 0) =
          fun x => xor (f0 x) ((L0.eval x && R0.eval x) && H x) := by
        funext x
        rw [hC_eval x]
        change Cz.eval (Fin.snoc x (L0.eval x && R0.eval x)) 0 =
          xor (Cz.eval (Fin.snoc x false) 0)
            ((L0.eval x && R0.eval x) && xor (Cz.eval (Fin.snoc x false) 0) (Cz.eval (Fin.snoc x true) 0))
        cases L0.eval x && R0.eval x <;> simp
      have hf0_eq : f0 = fun x => C0.eval x 0 := by
        funext x
        unfold f0 C0 Cz MCCircuit.eval MCCircuit.substFirst
        dsimp only
        rw [eval_mcAffineCastAssoc, MCAffine.eval_substFirst out (MCAffine.constForm false)
          ((P.substFirstGate (MCAffine.constForm false)).allWires x) x
          ((P.substFirstGate (MCAffine.constForm false)).allWires_input x)]
        congr 1
        have hw : ∀ {g : ℕ} (Q : MCProgram n (g + 1)) (idx : Fin (n + (g + 1))),
            (mcProgramStripFirst Q).allWires (Fin.snoc x false) (Fin.cast (by omega) idx) =
              MCAffine.insertAtN (g := g) false ((Q.substFirstGate (MCAffine.constForm false)).allWires x) idx := by
          intro g Q
          induction g with
          | zero =>
              cases Q with
              | gate prev line =>
                cases prev with
                | empty =>
                  intro idx
                  rw [MCAffine.insertAtN_zero]
                  rfl
          | succ g' ih =>
              cases Q with
              | gate prev line =>
                intro idx
                have hprev := ih prev
                have hprev_fn : (fun i : Fin (n + (g' + 1)) =>
                    (mcProgramStripFirst prev).allWires (Fin.snoc x false) (Fin.cast (by omega) i)) =
                    MCAffine.insertAtN (g := g') false ((prev.substFirstGate (MCAffine.constForm false)).allWires x) :=
                  funext hprev
                change (Fin.snoc (α := fun _ => Bool) ((mcProgramStripFirst prev).allWires (Fin.snoc x false))
                  ((mcAffineCastAssoc line.lhs).eval _ && (mcAffineCastAssoc line.rhs).eval _)) (Fin.cast (by omega) idx) =
                  MCAffine.insertAtN (g := g' + 1) false
                    (Fin.snoc ((prev.substFirstGate (MCAffine.constForm false)).allWires x)
                      ((line.lhs.substFirst (MCAffine.constForm false)).eval _ &&
                       (line.rhs.substFirst (MCAffine.constForm false)).eval _)) idx
                rw [MCAffine.insertAtN_snoc]
                by_cases htop : idx.val = n + (g' + 1)
                · have h1 : idx = Fin.last (n + (g' + 1)) := Fin.ext (by simp [Fin.val_last]; omega)
                  have h2 : (Fin.cast (by omega) idx : Fin ((n + 1) + g' + 1)) =
                      Fin.last ((n + 1) + g') := Fin.ext (by simp [Fin.val_last]; omega)
                  rw [h2, h1]
                  simp only [Fin.snoc_last]
                  rw [eval_mcAffineCastAssoc, eval_mcAffineCastAssoc, hprev_fn]
                  rw [MCAffine.eval_substFirst line.lhs (MCAffine.constForm false) _ x
                    ((prev.substFirstGate _).allWires_input x),
                    MCAffine.eval_substFirst line.rhs (MCAffine.constForm false) _ x
                    ((prev.substFirstGate _).allWires_input x)]
                  simp
                · have hlt : idx.val < n + (g' + 1) := by have := idx.isLt; omega
                  let idx' : Fin (n + (g' + 1)) := ⟨idx.val, hlt⟩
                  have h1 : idx = idx'.castSucc := Fin.ext rfl
                  have h2 : (Fin.cast (by omega) idx : Fin ((n + 1) + g' + 1)) =
                      (Fin.cast (by omega) idx' : Fin ((n + 1) + g')).castSucc := Fin.ext rfl
                  conv_lhs => rw [h2]
                  conv_rhs => rw [h1]
                  simp only [Fin.snoc_castSucc]
                  exact hprev idx'
        funext idx; simpa using hw P idx
      have hf0_deg : f2Degree f0 ≤ m + 1 := by
        rw [hf0_eq]; exact f2Degree_le_mcSize_add_one C0
      have hH_coeff : ∀ T : Finset (Fin n),
          f2MonomialCoeff H T =
            f2MonomialCoeff (fun x => Cz.eval x 0) (insert (Fin.last n) (T.map Fin.castSuccEmb)) := fun T => by
        have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro j _ hEq; exact Fin.castSucc_ne_last j hEq
        rw [f2MonomialCoeff_split _ _ (Finset.mem_insert_self (Fin.last n) _),
          Finset.erase_insert hnot]
        unfold H; rw [f2MonomialCoeff_xor]
        have hlift : ∀ (b : Bool),
            f2MonomialCoeff (fun x => Cz.eval (Function.update x (Fin.last n) b) 0) (T.map Fin.castSuccEmb) =
            f2MonomialCoeff (fun y => Cz.eval (Fin.snoc y b) 0) T := fun b => by
          unfold f2MonomialCoeff
          refine Finset.sum_bij (fun x _ => Fin.init x) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            intro j hj
            exact hx j.castSucc (by simp [hj])
          · intro x₁ hx₁ x₂ hx₂ hEq
            have hl1 : x₁ (Fin.last n) = false := (Finset.mem_filter.mp hx₁).2 (Fin.last n) hnot
            have hl2 : x₂ (Fin.last n) = false := (Finset.mem_filter.mp hx₂).2 (Fin.last n) hnot
            funext i
            cases i using Fin.lastCases with
            | last => rw [hl1, hl2]
            | cast j => exact congrFun hEq j
          · intro y hy
            refine ⟨Fin.snoc y false, ?_, by funext j; simp [Fin.init]⟩
            simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            intro i hi
            cases i using Fin.lastCases with
            | last => simp
            | cast j =>
                rw [Fin.snoc_castSucc]
                exact hy j (fun hj => hi (Finset.mem_map_of_mem _ hj))
          · intro x _
            have harg : Function.update x (Fin.last n) b = Fin.snoc (Fin.init x) b := by
              funext i
              cases i using Fin.lastCases with
              | last => simp
              | cast j => simp [Fin.init]
            dsimp only
            rw [harg]
        rw [hlift false, hlift true]
      have hH_deg : f2Degree H ≤ m := by
        rw [f2Degree_le_iff]
        intro T hne
        rw [hH_coeff T] at hne
        have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro j _ hEq; exact Fin.castSucc_ne_last j hEq
        have hcz := f2Degree_le_mcSize_add_one Cz
        have hcard := le_trans (f2Degree_le_iff.mp le_rfl _ hne) hcz
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard
        dsimp only [Cz] at hcard
        omega
      let M2 : Fin 2 → Fin n → ZMod 2 := ![fun i => boolToZ2 (L0.mask i), fun i => boolToZ2 (R0.mask i)]
      let M' : Fin (m + 2) → Fin n → ZMod 2 := fun r =>
        if c = 0 then fun _ => 0
        else Fin.append M2 Mrem (Fin.cast (by omega) r)
      refine ⟨M', fun S hS => ?_⟩
      change f2MonomialCoeff (fun x => C.eval x 0) S = f2MonomialCoeff (linProd M') S
      rw [hdecomp, f2MonomialCoeff_xor]
      have hf0_zero : f2MonomialCoeff f0 S = 0 := by
        by_contra hne
        have := le_trans (f2Degree_le_iff.mp le_rfl S hne) hf0_deg
        omega
      rw [hf0_zero, zero_add]
      have hLR_deg : f2Degree (fun x => L0.eval x && R0.eval x) ≤ 2 :=
        (f2Degree_and_le_add L0.eval R0.eval).trans
          (Nat.add_le_add (f2Degree_mcAffine_le_one L0) (f2Degree_mcAffine_le_one R0))
      rw [f2MonomialCoeff_and_topDegree hLR_deg hH_deg S (by omega)]
      have hterm : ∀ A ∈ S.powersetCard 2,
          f2MonomialCoeff (fun x => L0.eval x && R0.eval x) A * f2MonomialCoeff H (S \ A) =
          c * (f2MonomialCoeff (linProd M2) A * f2MonomialCoeff (linProd Mrem) (S \ A)) := fun A hA => by
        rw [Finset.mem_powersetCard] at hA
        rw [f2MonomialCoeff_and_two_mcAffine L0 R0 A hA.2, hH_coeff (S \ A)]
        have hSA_card : (S \ A).card = m := by
          rw [Finset.card_sdiff_of_subset hA.1, hS, hA.2]; omega
        have hnot : Fin.last n ∉ (S \ A).map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro j _ hEq; exact Fin.castSucc_ne_last j hEq
        have hcard_ins : (insert (Fin.last n) ((S \ A).map Fin.castSuccEmb)).card = m + 1 := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hSA_card]
        rw [hMz _ hcard_ins, hMrem (S \ A) hSA_card]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ← f2MonomialCoeff_and_topDegree (f2Degree_linProd_le M2) (f2Degree_linProd_le Mrem) S (by omega)]
      by_cases hc0 : c = 0
      · rw [hc0, zero_mul]
        obtain ⟨eS⟩ : Nonempty (Fin (m + 2) ≃ S) := ⟨Fintype.equivOfCardEq (by simp [hS])⟩
        rw [f2MonomialCoeff_linProd_eq_det M' S eS]
        symm
        exact Matrix.det_eq_zero_of_row_eq_zero 0 fun col => by simp [M', hc0]
      · have hc1 : c = 1 := z2_eq_one_of_ne_zero hc0
        rw [hc1, one_mul]
        congr 1; funext x
        rw [linProd_append M2 Mrem x]
        unfold linProd
        congr 1
        let e : Fin (2 + m) ≃ Fin (m + 2) := finCongr (by omega)
        rw [← e.prod_comp (fun r : Fin (m + 2) => ∑ i : Fin n, M' r i * boolToZ2 (x i))]
        refine Finset.prod_congr rfl fun r _ => by simp [M', hc0, e]

/-- **Public Theorem (`mcCircuit_topDegree_decomposable`):**
For EVERY `MCCircuit n 1` of size `m = C.mcSize`, its degree-`(m + 1)` homogeneous ANF part is a
decomposable `(m + 1)`-form `linProd M` for some `M : Fin (m + 1) → Fin n → ZMod 2`. -/
theorem mcCircuit_topDegree_decomposable {n : ℕ} (C : MCCircuit n 1) :
    ∃ M : Fin (C.mcSize + 1) → Fin n → ZMod 2,
      ∀ S : Finset (Fin n), S.card = C.mcSize + 1 →
        f2MonomialCoeff (fun x => C.eval x 0) S = f2MonomialCoeff (linProd M) S :=
  mcProgram_topDegree_decomposable C.mcSize n C.program (C.outputs 0)

private theorem plucker_z2_alg (a0 a1 b0 b1 c0 c1 d0 d1 δ : ZMod 2) :
    (a0 * b1 + a1 * b0) * δ * ((c0 * d1 + c1 * d0) * δ) +
    (a0 * c1 + a1 * c0) * δ * ((b0 * d1 + b1 * d0) * δ) +
    (a0 * d1 + a1 * d0) * δ * ((b0 * c1 + b1 * c0) * δ) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc (a0 * b1 + a1 * b0) * δ * ((c0 * d1 + c1 * d0) * δ) +
       (a0 * c1 + a1 * c0) * δ * ((b0 * d1 + b1 * d0) * δ) +
       (a0 * d1 + a1 * d0) * δ * ((b0 * c1 + b1 * c0) * δ)
      = 2 * (a0 * b1 * c0 * d1 + a0 * b1 * c1 * d0 + a1 * b0 * c0 * d1 +
             a1 * b0 * c1 * d0 + a0 * c1 * b0 * d1 + a1 * c0 * b1 * d0) * (δ * δ) := by ring
    _ = 0 := by rw [h2, zero_mul, zero_mul]

/-- **3-Term Grassmannian Plücker Identity over `ZMod 2` for `(m + 1) × n` Matrices:**
For ANY `m ≥ 1`, `M : Fin (m + 1) → Fin n → ZMod 2`, any `(m - 1)`-subset `A : Finset (Fin n)`,
and any 4 distinct indices `i, j, k, l ∉ A`, the 3-term Plücker relation vanishes in `ZMod 2`! -/
theorem linProd_plucker_zero {n m : ℕ} (hm : 1 ≤ m) (M : Fin (m + 1) → Fin n → ZMod 2)
    (A : Finset (Fin n)) (hA : A.card = m - 1)
    {i j k l : Fin n}
    (hi : i ∉ A) (hj : j ∉ A) (hk : k ∉ A) (hl : l ∉ A)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    f2MonomialCoeff (linProd M) (insert i (insert j A)) *
      f2MonomialCoeff (linProd M) (insert k (insert l A)) +
    f2MonomialCoeff (linProd M) (insert i (insert k A)) *
      f2MonomialCoeff (linProd M) (insert j (insert l A)) +
    f2MonomialCoeff (linProd M) (insert i (insert l A)) *
      f2MonomialCoeff (linProd M) (insert j (insert k A)) = 0 := by
  classical
  obtain ⟨eA⟩ : Nonempty (Fin (m - 1) ≃ A) := ⟨Fintype.equivOfCardEq (by simp [hA])⟩
  let colOf : Fin n → (Fin (m + 1) → ZMod 2) := fun x r => M r x
  let matOf (u v : Fin (m + 1) → ZMod 2) : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
    Matrix.of fun r c =>
      if h1 : c.val < m - 1 then colOf (eA ⟨c.val, h1⟩).1 r
      else if c.val = m - 1 then u r
      else v r
  let D (u v : Fin (m + 1) → ZMod 2) : ZMod 2 := (matOf u v).det
  have hD_eq : ∀ {a b : Fin n}, a ∉ A → b ∉ A → a ≠ b →
      f2MonomialCoeff (linProd M) (insert a (insert b A)) = D (colOf a) (colOf b) := by
    intro a b ha hb hab
    let S : Finset (Fin n) := insert a (insert b A)
    let fTo : Fin (m + 1) → S := fun c =>
      if h1 : c.val < m - 1 then
        ⟨(eA ⟨c.val, h1⟩).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (eA ⟨c.val, h1⟩).2)⟩
      else if c.val = m - 1 then
        ⟨a, Finset.mem_insert_self a _⟩
      else
        ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩
    let fInv : S → Fin (m + 1) := fun s =>
      if hsA : s.1 ∈ A then ⟨(eA.symm ⟨s.1, hsA⟩).val, by omega⟩
      else if s.1 = a then ⟨m - 1, by omega⟩
      else ⟨m, by omega⟩
    let eS : Fin (m + 1) ≃ S :=
      { toFun := fTo
        invFun := fInv
        left_inv := fun c => by
          by_cases h1 : c.val < m - 1
          · have hf : fTo c = ⟨(eA ⟨c.val, h1⟩).1,
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (eA ⟨c.val, h1⟩).2)⟩ := by
              simp only [fTo, h1, ↓reduceDIte]
            rw [hf]
            simp only [fInv, (eA ⟨c.val, h1⟩).2, ↓reduceDIte]
            apply Fin.ext; dsimp only
            exact congrArg Fin.val (eA.symm_apply_apply ⟨c.val, h1⟩)
          · by_cases h2 : c.val = m - 1
            · have hf : fTo c = ⟨a, Finset.mem_insert_self a _⟩ := by
                simp only [fTo, h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
              rw [hf]
              simp only [fInv, ha, ↓reduceDIte, ↓reduceIte]
              exact Fin.ext h2.symm
            · have hf : fTo c = ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩ := by
                simp only [fTo, h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
              rw [hf]
              simp only [fInv, hb, hab.symm, ↓reduceDIte, ↓reduceIte]
              have hclt : c.val < m + 1 := c.isLt
              apply Fin.ext; dsimp only; omega
        right_inv := fun s => by
          by_cases hsA : s.1 ∈ A
          · let t : Fin (m - 1) := eA.symm ⟨s.1, hsA⟩
            have hg : fInv s = ⟨t.val, by omega⟩ := by
              simp only [fInv, hsA, ↓reduceDIte, t]
            rw [hg]
            have ht : t.val < m - 1 := t.isLt
            simp only [fTo, ht, ↓reduceDIte]
            apply Subtype.ext; dsimp only
            exact congrArg Subtype.val (eA.apply_symm_apply ⟨s.1, hsA⟩)
          · by_cases hsa : s.1 = a
            · have hg : fInv s = ⟨m - 1, by omega⟩ := by
                simp only [fInv, hsA, ↓reduceDIte]; simp only [hsa, ↓reduceIte]
              rw [hg]
              have hnot : ¬ (m - 1 < m - 1) := lt_irrefl _
              simp only [fTo, hnot, ↓reduceDIte, ↓reduceIte]
              exact Subtype.ext hsa.symm
            · have hsb : s.1 = b := by
                rcases Finset.mem_insert.mp s.2 with h | h
                · exact absurd h hsa
                · rcases Finset.mem_insert.mp h with h | h
                  · exact h
                  · exact absurd h hsA
              have hg : fInv s = ⟨m, by omega⟩ := by
                simp only [fInv, hsA, ↓reduceDIte]; simp only [hsa, ↓reduceIte]
              rw [hg]
              have hnot1 : ¬ (m < m - 1) := by omega
              have hnot2 : ¬ (m = m - 1) := by omega
              simp only [fTo, hnot1, hnot2, ↓reduceDIte, ↓reduceIte]
              exact Subtype.ext hsb.symm }
    rw [f2MonomialCoeff_linProd_eq_det M S eS]
    unfold D matOf colOf
    congr 1; ext r c
    simp only [Matrix.of_apply, eS, Equiv.coe_fn_mk, fTo]
    split_ifs <;> rfl
  rw [hD_eq hi hj hij, hD_eq hk hl hkl, hD_eq hi hk hik, hD_eq hj hl hjl,
    hD_eq hi hl hil, hD_eq hj hk hjk]
  let cU : Fin (m + 1) := ⟨m - 1, by omega⟩
  let cV : Fin (m + 1) := ⟨m, by omega⟩
  have hmat_u : ∀ u v, matOf u v = (matOf 0 v).updateCol cU u := fun u v => by
    ext r c; unfold matOf; simp only [Matrix.updateCol_apply, Matrix.of_apply]
    by_cases hc : c = cU
    · subst hc; have heq : cU.val = m - 1 := rfl; simp [heq]
    · have hne : c.val ≠ m - 1 := fun h => hc (Fin.ext h)
      simp [hc, hne]
  have hmat_v : ∀ u v, matOf u v = (matOf u 0).updateCol cV v := fun u v => by
    ext r c; unfold matOf; simp only [Matrix.updateCol_apply, Matrix.of_apply]
    by_cases hc : c = cV
    · subst hc
      have hnot1 : ¬ (cV.val < m - 1) := by dsimp [cV]; omega
      have hnot2 : ¬ (cV.val = m - 1) := by dsimp [cV]; omega
      simp [hnot1, hnot2]
    · have hne : c.val ≠ m := fun h => hc (Fin.ext h)
      by_cases h1 : c.val < m - 1
      · simp [hc, h1]
      · have h2 : c.val = m - 1 := by have := c.isLt; omega
        simp [hc, h2]
  have hD_add_left : ∀ u₁ u₂ v, D (u₁ + u₂) v = D u₁ v + D u₂ v := fun u₁ u₂ v => by
    unfold D; rw [hmat_u (u₁ + u₂) v, hmat_u u₁ v, hmat_u u₂ v, Matrix.det_updateCol_add]
  have hD_smul_left : ∀ (a : ZMod 2) u v, D (a • u) v = a * D u v := fun a u v => by
    unfold D; rw [hmat_u (a • u) v, hmat_u u v, Matrix.det_updateCol_smul]
  have hD_add_right : ∀ u v₁ v₂, D u (v₁ + v₂) = D u v₁ + D u v₂ := fun u v₁ v₂ => by
    unfold D; rw [hmat_v u (v₁ + v₂), hmat_v u v₁, hmat_v u v₂, Matrix.det_updateCol_add]
  have hD_smul_right : ∀ (a : ZMod 2) u v, D u (a • v) = a * D u v := fun a u v => by
    unfold D; rw [hmat_v u (a • v), hmat_v u v, Matrix.det_updateCol_smul]
  have hD_self : ∀ u, D u u = 0 := fun u => by
    unfold D
    refine Matrix.det_zero_of_column_eq (i := cU) (j := cV)
      (by intro h; have := congrArg Fin.val h; dsimp [cU, cV] at this; omega) fun r => ?_
    unfold matOf
    have h2 : cU.val = m - 1 := rfl
    have h3 : ¬ (cV.val < m - 1) := by dsimp [cV]; omega
    simp [h2, h3]
  have hD_swap : ∀ u v, D v u = D u v := fun u v => by
    have h0 := hD_self (u + v)
    rw [hD_add_left, hD_add_right, hD_add_right, hD_self u, hD_self v, zero_add, add_zero] at h0
    have hadd := congrArg (· + D u v) h0
    rw [add_comm (D u v) (D v u), add_assoc, z2_add_self_loc, add_zero, zero_add] at hadd
    exact hadd
  let U : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun t : Fin (m - 1) => colOf (eA t).1)
  have hD_mem_U_left : ∀ u ∈ U, ∀ v, D u v = 0 := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ∀ v, D u v = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨t, rfl⟩ v
      unfold D
      refine Matrix.det_zero_of_column_eq (i := ⟨t.val, by omega⟩) (j := cU)
        (by intro h; have hv := congrArg Fin.val h; dsimp [cU] at hv; omega) fun r => ?_
      unfold matOf
      have h2 : cU.val = m - 1 := rfl
      simp [t.isLt, h2]
    · intro v; have := hD_smul_left 0 0 v; simpa using this
    · intro x y _ _ hx hy v; rw [hD_add_left, hx v, hy v, add_zero]
    · intro a x _ hx v; rw [hD_smul_left, hx v, mul_zero]
  have hD_mem_U_right : ∀ u, ∀ v ∈ U, D u v = 0 := fun u v hv => by
    rw [hD_swap]; exact hD_mem_U_left v hv u
  have hU_le : Module.finrank (ZMod 2) U ≤ m - 1 := by
    calc Module.finrank (ZMod 2) U
        ≤ (Set.range fun t : Fin (m - 1) => colOf (eA t).1).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin (m - 1)) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = m - 1 := Fintype.card_fin _
  by_cases hdep : Module.finrank (ZMod 2) U < m - 1
  · have hD0 : ∀ u v, D u v = 0 := fun u v => by
      have hnot_li : ¬ LinearIndependent (ZMod 2) (fun t : Fin (m - 1) => colOf (eA t).1) := by
        intro hli
        have hfr : Module.finrank (ZMod 2) U = Fintype.card (Fin (m - 1)) := finrank_span_eq_card hli
        rw [Fintype.card_fin] at hfr
        omega
      rw [Fintype.not_linearIndependent_iff] at hnot_li
      obtain ⟨g, hsum, t₀, hgt₀⟩ := hnot_li
      have hmat_dep : ¬ LinearIndependent (ZMod 2) (fun c : Fin (m + 1) => fun r => matOf u v r c) := by
        rw [Fintype.not_linearIndependent_iff]
        let g' : Fin (m + 1) → ZMod 2 := fun c => if hc : c.val < m - 1 then g ⟨c.val, hc⟩ else 0
        refine ⟨g', ?_, ⟨t₀.val, by omega⟩, by simp [g', t₀.isLt, hgt₀]⟩
        funext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hsub : (∑ c : Fin (m + 1), g' c * matOf u v r c) =
            ∑ t : Fin (m - 1), g t * colOf (eA t).1 r := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin (m + 1) => c.val < m - 1)]
          have hhi : (∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => ¬ c.val < m - 1),
              g' c * matOf u v r c) = 0 :=
            Finset.sum_eq_zero fun c hc => by
              have hnot : ¬ c.val < m - 1 := (Finset.mem_filter.mp hc).2
              simp [g', hnot]
          rw [hhi, add_zero]
          refine Finset.sum_bij (fun c hc => (⟨c.val, (Finset.mem_filter.mp hc).2⟩ : Fin (m - 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun c₁ _ c₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
            (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩)
            (fun c hc => by
              have hlt : c.val < m - 1 := (Finset.mem_filter.mp hc).2
              simp [g', matOf, hlt])
        rw [hsub]
        have hr := congrFun hsum r
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hr
      by_contra hdet_ne
      apply hmat_dep
      have hdet1 : (matOf u v).det = 1 := z2_eq_one_of_ne_zero hdet_ne
      have hadj : (matOf u v).adjugate * matOf u v = 1 := by
        rw [Matrix.adjugate_mul, hdet1, one_smul]
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hmv : (matOf u v).mulVec f = 0 := by
        funext r
        have hr := congrFun hf r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
        rw [← hr]
        refine Finset.sum_congr rfl fun c _ => mul_comm _ _
      have hf0 : f = 0 := by
        calc f = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)).mulVec f := by simp
          _ = ((matOf u v).adjugate * matOf u v).mulVec f := by rw [hadj]
          _ = (matOf u v).adjugate.mulVec ((matOf u v).mulVec f) := by rw [Matrix.mulVec_mulVec]
          _ = (matOf u v).adjugate.mulVec 0 := by rw [hmv]
          _ = 0 := by simp
      exact fun c => congrFun hf0 c
    simp [hD0]
  · have hU_eq : Module.finrank (ZMod 2) U = m - 1 := by omega
    have hQ_dim : Module.finrank (ZMod 2) ((Fin (m + 1) → ZMod 2) ⧸ U) = 2 := by
      have h := Submodule.finrank_quotient_add_finrank U
      have htot : Module.finrank (ZMod 2) (Fin (m + 1) → ZMod 2) = m + 1 := by simp
      omega
    let eQ : ((Fin (m + 1) → ZMod 2) ⧸ U) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hQ_dim]; simp)
    let π : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) := eQ.toLinearMap.comp U.mkQ
    have hπ_surj : Function.Surjective π := eQ.surjective.comp (Submodule.mkQ_surjective U)
    obtain ⟨w₀, hw₀⟩ := hπ_surj ![1, 0]
    obtain ⟨w₁, hw₁⟩ := hπ_surj ![0, 1]
    have hker : ∀ x : Fin (m + 1) → ZMod 2, π x = 0 → x ∈ U := fun x hx => by
      have hq : U.mkQ x = 0 := eQ.injective (by simpa [π] using hx)
      exact (Submodule.Quotient.mk_eq_zero U).mp hq
    have hD_formula : ∀ u v : Fin (m + 1) → ZMod 2,
        D u v = (π u 0 * π v 1 + π u 1 * π v 0) * D w₀ w₁ := fun u v => by
      let u' := u - (π u 0 • w₀ + π u 1 • w₁)
      let v' := v - (π v 0 • w₀ + π v 1 • w₁)
      have hu' : u' ∈ U := hker u' (by
        simp only [u', map_sub, map_add, map_smul, hw₀, hw₁]
        ext idx; fin_cases idx <;> simp)
      have hv' : v' ∈ U := hker v' (by
        simp only [v', map_sub, map_add, map_smul, hw₀, hw₁]
        ext idx; fin_cases idx <;> simp)
      have hu_eq : u = u' + (π u 0 • w₀ + π u 1 • w₁) := by simp [u']
      have hv_eq : v = v' + (π v 0 • w₀ + π v 1 • w₁) := by simp [v']
      conv_lhs => rw [hu_eq, hv_eq]
      rw [hD_add_left, hD_mem_U_left u' hu', zero_add,
        hD_add_right, hD_mem_U_right _ v' hv', zero_add,
        hD_add_left, hD_add_right, hD_add_right,
        hD_smul_left, hD_smul_right, hD_self w₀, mul_zero, mul_zero, zero_add,
        hD_smul_left, hD_smul_right,
        hD_smul_left, hD_smul_right, hD_swap w₀ w₁,
        hD_smul_left, hD_smul_right, hD_self w₁, mul_zero, mul_zero, add_zero]
      ring
    rw [hD_formula (colOf i) (colOf j), hD_formula (colOf k) (colOf l),
      hD_formula (colOf i) (colOf k), hD_formula (colOf j) (colOf l),
      hD_formula (colOf i) (colOf l), hD_formula (colOf j) (colOf k)]
    exact plucker_z2_alg (π (colOf i) 0) (π (colOf i) 1) (π (colOf j) 0) (π (colOf j) 1)
      (π (colOf k) 0) (π (colOf k) 1) (π (colOf l) 0) (π (colOf l) 1) (D w₀ w₁)

/-- **Universal Grassmannian / Plücker Beyond-Degree `MC` Obstruction (`mcCircuit_topDegree_plucker_zero`):**
For EVERY `MCCircuit n 1` of size `m = C.mcSize` (`1 ≤ m`), EVERY `(m - 1)`-subset `A : Finset (Fin n)`,
and EVERY 4 distinct coordinates `i, j, k, l ∉ A`, the 3-term Plücker relation on the degree-`(m + 1)`
ANF coefficients of `C` MUST vanish identically in `ZMod 2`!
Equivalently: a SINGLE nonzero 3-term Plücker relation at degree `m + 1` proves `m + 1 ≤ C.mcSize`
(strictly beating `f2Degree - 1 = m`!)! -/
theorem mcCircuit_topDegree_plucker_zero {n : ℕ} (C : MCCircuit n 1) (hm : 1 ≤ C.mcSize)
    (A : Finset (Fin n)) (hA : A.card = C.mcSize - 1)
    {i j k l : Fin n}
    (hi : i ∉ A) (hj : j ∉ A) (hk : k ∉ A) (hl : l ∉ A)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    f2MonomialCoeff (fun x => C.eval x 0) (insert i (insert j A)) *
      f2MonomialCoeff (fun x => C.eval x 0) (insert k (insert l A)) +
    f2MonomialCoeff (fun x => C.eval x 0) (insert i (insert k A)) *
      f2MonomialCoeff (fun x => C.eval x 0) (insert j (insert l A)) +
    f2MonomialCoeff (fun x => C.eval x 0) (insert i (insert l A)) *
      f2MonomialCoeff (fun x => C.eval x 0) (insert j (insert k A)) = 0 := by
  obtain ⟨M, hM⟩ := mcCircuit_topDegree_decomposable C
  have hcard : ∀ {a b : Fin n}, a ∉ A → b ∉ A → a ≠ b →
      (insert a (insert b A)).card = C.mcSize + 1 := fun {a b} ha hb hab => by
    rw [Finset.card_insert_of_notMem (by simp [ha, hab]), Finset.card_insert_of_notMem hb, hA]
    omega
  rw [hM _ (hcard hi hj hij), hM _ (hcard hk hl hkl),
    hM _ (hcard hi hk hik), hM _ (hcard hj hl hjl),
    hM _ (hcard hi hl hil), hM _ (hcard hj hk hjk)]
  exact linProd_plucker_zero hm M A hA hi hj hk hl hij hik hil hjk hjl hkl

/-- Contrapositive beyond-degree `MC` criterion: if `f` has a nonzero degree-`(m + 1)` Plücker
relation (`1 ≤ m`) AND some nonzero degree-`(m + 1)` monomial (or `m ≤ C.mcSize`), then
`m + 1 ≤ C.mcSize` — strictly beating `f2Degree - 1 = m`! -/
theorem mc_ge_of_nonzero_plucker {n m : ℕ} (hm : 1 ≤ m) {f : (Fin n → Bool) → Bool}
    (A : Finset (Fin n)) (hA : A.card = m - 1)
    {i j k l : Fin n}
    (hi : i ∉ A) (hj : j ∉ A) (hk : k ∉ A) (hl : l ∉ A)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hpl : f2MonomialCoeff f (insert i (insert j A)) * f2MonomialCoeff f (insert k (insert l A)) +
           f2MonomialCoeff f (insert i (insert k A)) * f2MonomialCoeff f (insert j (insert l A)) +
           f2MonomialCoeff f (insert i (insert l A)) * f2MonomialCoeff f (insert j (insert k A)) ≠ 0)
    (C : MCCircuit n 1) (hC : ∀ x, C.eval x 0 = f x) :
    m + 1 ≤ C.mcSize := by
  have heq : (fun x => C.eval x 0) = f := funext hC
  -- First show `m ≤ C.mcSize`: if `C.mcSize < m`, then `f2Degree f ≤ m`, so all 6 terms of size `m + 1` vanish!
  have hge_m : m ≤ C.mcSize := by
    by_contra hlt
    have hdeg := f2Degree_le_mcSize_add_one C
    rw [heq] at hdeg
    have hzero : ∀ {a b : Fin n}, a ∉ A → b ∉ A → a ≠ b →
        f2MonomialCoeff f (insert a (insert b A)) = 0 := fun {a b} ha hb hab => by
      by_contra hne
      have hle := le_trans (f2Degree_le_iff.mp le_rfl _ hne) hdeg
      rw [Finset.card_insert_of_notMem (by simp [ha, hab]), Finset.card_insert_of_notMem hb, hA] at hle
      omega
    rw [hzero hi hj hij, hzero hk hl hkl, hzero hi hk hik, hzero hj hl hjl,
      hzero hi hl hil, hzero hj hk hjk] at hpl
    exact hpl (by decide)
  by_contra hlt
  have hmeq : C.mcSize = m := by omega
  have hz := mcCircuit_topDegree_plucker_zero C (by omega) A (by omega)
    hi hj hk hl hij hik hil hjk hjl hkl
  rw [heq] at hz
  exact hpl hz

/-! ## Section 2: Concrete `secp256k1` `Low20` Breakthroughs, `r`-Step Affine Peeling, & Sketch 13 `secp6k1` Exact Witnesses -/

section ConcreteAndPeeling

open RhoFloor.MAJ3SpectralPush
open RhoFloor.LiftingQueryCommFloor
open RhoFloor.PTFSensitivityFloor
open RhoFloor.DecisionTreeSpectralFloor
open RhoFloor.CommunicationFloor

/-! ### 2.1 Certified `Low20` 8-Slice ANF Degree `≥ 19` & Bitcoin `secp256k1` Records -/

/-- Fast `k`-step XOR fold computing the `𝔽₂` parity of `2 ^ k` consecutive bits in `k` GMP shifts. -/
private def xorFoldPow2Loc : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => xorFoldPow2Loc k (x ^^^ (x >>> (2 ^ k)))

private theorem xorFoldPow2Loc_testBit_z2 :
    ∀ (k x j : ℕ),
      boolToZ2 ((xorFoldPow2Loc k x).testBit j) =
        ∑ t ∈ Finset.range (2 ^ k), boolToZ2 (x.testBit (j + t))
  | 0, x, j => by simp [xorFoldPow2Loc]
  | k + 1, x, j => by
      rw [xorFoldPow2Loc, xorFoldPow2Loc_testBit_z2 k _ j]
      have hstep : ∀ t, boolToZ2 ((x ^^^ (x >>> 2 ^ k)).testBit (j + t)) =
          boolToZ2 (x.testBit (j + t)) + boolToZ2 (x.testBit (j + (2 ^ k + t))) := fun t => by
        rw [Nat.testBit_xor, Nat.testBit_shiftRight, boolToZ2_xor,
          show 2 ^ k + (j + t) = j + (2 ^ k + t) by omega]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ, mul_two],
        Finset.sum_range_add]

private theorem encodeNat_decodeNat_loc {w : ℕ} (x : Fin w → Bool) :
    encodeNat w (decodeNat x) = x := by
  have hinj : Function.Injective (fun t : Fin (2 ^ w) => encodeNat w t.val) := by
    intro a b hab
    dsimp only at hab
    exact Fin.ext (by
      rw [← decodeNat_encodeNat w a.val a.isLt, ← decodeNat_encodeNat w b.val b.isLt, hab])
  have hbij : Function.Bijective (fun t : Fin (2 ^ w) => encodeNat w t.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  obtain ⟨t, ht⟩ := hbij.2 x
  rw [← ht, decodeNat_encodeNat w t.val t.isLt]

private theorem slice16_sum_eq_parity (val off : ℕ) (b : Bool)
    (hpar : (xorFoldPow2Loc 16 val).testBit 0 = b)
    (hbit : ∀ t < 65536, val.testBit t = isValidSecpXBool (encodeNat 256 (off + t)))
    (hlt : off + 65536 ≤ 2 ^ 256) :
    ∑ t ∈ Finset.range 65536, boolToZ2 (isValidSecpXNat (off + t)) = boolToZ2 b := by
  have h1 := xorFoldPow2Loc_testBit_z2 16 val 0
  rw [hpar] at h1
  change boolToZ2 b = ∑ t ∈ Finset.range 65536, boolToZ2 (val.testBit (0 + t)) at h1
  rw [h1]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < 65536 := Finset.mem_range.mp ht
  rw [Nat.zero_add, hbit t ht']
  unfold isValidSecpXBool
  rw [decodeNat_encodeNat 256 (off + t) (by omega)]

-- Certified individual 16-bit slice parities (8 slices: `{0, 1, 2, 3, 8, 9, 10, 11}`):
private theorem tt16LowVal_par : (xorFoldPow2Loc 16 tt16LowVal).testBit 0 = false := by decide +kernel
private theorem tt16Slice1Val_par : (xorFoldPow2Loc 16 tt16Slice1Val).testBit 0 = false := by decide +kernel
private theorem tt16Slice2Val_par : (xorFoldPow2Loc 16 tt16Slice2Val).testBit 0 = true := by decide +kernel
private theorem tt16Slice3Val_par : (xorFoldPow2Loc 16 tt16Slice3Val).testBit 0 = false := by decide +kernel
private theorem tt16Slice8Val_par : (xorFoldPow2Loc 16 tt16Slice8Val).testBit 0 = true := by decide +kernel
private theorem tt16Slice9Val_par : (xorFoldPow2Loc 16 tt16Slice9Val).testBit 0 = false := by decide +kernel
private theorem tt16Slice10Val_par : (xorFoldPow2Loc 16 tt16Slice10Val).testBit 0 = true := by decide +kernel
private theorem tt16Slice11Val_par : (xorFoldPow2Loc 16 tt16Slice11Val).testBit 0 = false := by decide +kernel

private theorem sum_range_262144_lo_eq_one :
    ∑ t ∈ Finset.range 262144, boolToZ2 (isValidSecpXNat t) = (1 : ZMod 2) := by
  have hs0 : ∑ t ∈ Finset.range 65536, boolToZ2 (isValidSecpXNat (0 + t)) = 0 :=
    slice16_sum_eq_parity tt16LowVal 0 false tt16LowVal_par
      (fun t ht => by simpa using tt16LowVal_testBit_eq t ht) (by decide)
  have hs1 : ∑ t ∈ Finset.range 65536, boolToZ2 (isValidSecpXNat (65536 + t)) = 0 :=
    slice16_sum_eq_parity tt16Slice1Val 65536 false tt16Slice1Val_par tt16Slice1Val_testBit_eq (by decide)
  have hs2 : ∑ t ∈ Finset.range 65536, boolToZ2 (isValidSecpXNat (131072 + t)) = 1 :=
    slice16_sum_eq_parity tt16Slice2Val 131072 true tt16Slice2Val_par tt16Slice2Val_testBit_eq (by decide)
  have hs3 : ∑ t ∈ Finset.range 65536, boolToZ2 (isValidSecpXNat (196608 + t)) = 0 :=
    slice16_sum_eq_parity tt16Slice3Val 196608 false tt16Slice3Val_par tt16Slice3Val_testBit_eq (by decide)
  rw [show (262144 : ℕ) = 196608 + 65536 by decide, Finset.sum_range_add, hs3, add_zero,
    show (196608 : ℕ) = 131072 + 65536 by decide, Finset.sum_range_add, hs2,
    show (131072 : ℕ) = 65536 + 65536 by decide, Finset.sum_range_add, hs1, add_zero]
  simpa using hs0

private theorem sum_range_262144_hi_eq_zero :
    ∑ t ∈ Finset.range 262144, boolToZ2 (isValidSecpXNat (524288 + t)) = (0 : ZMod 2) := by
  have hs8 : ∑ t ∈ Finset.range 65536, boolToZ2 (isValidSecpXNat (524288 + t)) = 1 :=
    slice16_sum_eq_parity tt16Slice8Val 524288 true tt16Slice8Val_par tt16Slice8Val_testBit_eq (by decide)
  have hs9 : ∑ t ∈ Finset.range 65536, boolToZ2 (isValidSecpXNat (589824 + t)) = 0 :=
    slice16_sum_eq_parity tt16Slice9Val 589824 false tt16Slice9Val_par tt16Slice9Val_testBit_eq (by decide)
  have hs10 : ∑ t ∈ Finset.range 65536, boolToZ2 (isValidSecpXNat (655360 + t)) = 1 :=
    slice16_sum_eq_parity tt16Slice10Val 655360 true tt16Slice10Val_par tt16Slice10Val_testBit_eq (by decide)
  have hs11 : ∑ t ∈ Finset.range 65536, boolToZ2 (isValidSecpXNat (720896 + t)) = 0 :=
    slice16_sum_eq_parity tt16Slice11Val 720896 false tt16Slice11Val_par tt16Slice11Val_testBit_eq (by decide)
  rw [show (262144 : ℕ) = 196608 + 65536 by decide, Finset.sum_range_add,
    show (196608 : ℕ) = 131072 + 65536 by decide, Finset.sum_range_add,
    show (131072 : ℕ) = 65536 + 65536 by decide, Finset.sum_range_add]
  have ha1 : ∀ t, 524288 + (65536 + t) = 589824 + t := fun t => by omega
  have ha2 : ∀ t, 524288 + (131072 + t) = 655360 + t := fun t => by omega
  have ha3 : ∀ t, 524288 + (196608 + t) = 720896 + t := fun t => by omega
  simp_rw [ha1, ha2, ha3]
  rw [hs8, hs9, hs10, hs11]
  decide

/-- The 19-coordinate subcube `{0, 1, ..., 17, 19} ⊆ Fin 256` (fixing bit `18 = 0` and bits `≥ 20 = 0`),
whose `2 ^ 19 = 524,288` points partition exactly into the 8 certified slices `[0, 262144) ∪ [524288, 786432)`. -/
def dirs19Low : Finset (Fin 256) := Finset.univ.filter fun j => j.val < 18 ∨ j.val = 19

theorem dirs19Low_card : dirs19Low.card = 19 := by decide

private def dirs18LowLoc : Finset (Fin 256) := Finset.univ.filter fun j => j.val < 18

private theorem sum_pow2_dirs18LowLoc :
    ∑ j ∈ dirs18LowLoc, 2 ^ j.val < 2 ^ 18 := by decide

/-- **NEW 256-BIT `secp256k1` ANF DEGREE RECORD (`19 ≤ deg_{𝔽₂}(isValidSecpXBool)`, `+1` Past Push #9!):**
Combining the 8 certified slices `{0, 1, 2, 3, 8, 9, 10, 11}` (`Low16Cert`, `Low18Cert1..3`,
`Low20Cert8..11`) proves that the degree-`19` monomial coefficient on `dirs19Low = {0..17, 19}`
equals `1 + 0 = 1 (mod 2)` (`popcount = 262,141`, odd)! -/
theorem secp256k1_isValidSecpX_anfDegree_ge_19 :
    HasANFDegreeAtLeast isValidSecpXBool 19 := by
  refine ⟨fun _ => false, dirs19Low, dirs19Low_card, ?_⟩
  rw [subcubeParity_zero_base]
  unfold f2MonomialCoeff
  let bit19 : Fin 256 := ⟨19, by decide⟩
  rw [← Finset.sum_filter_add_sum_filter_not (f2Cube dirs19Low) (fun x : Fin 256 → Bool => x bit19 = false)]
  have hlo : ∑ x ∈ (f2Cube dirs19Low).filter (fun x => x bit19 = false), boolToZ2 (isValidSecpXBool x) =
      ∑ t ∈ Finset.range 262144, boolToZ2 (isValidSecpXNat t) := by
    refine Finset.sum_bij (fun x _ => decodeNat x) ?_ ?_ ?_ ?_
    · intro x hx
      have hcube := (Finset.mem_filter.mp hx).1
      have h19 : x bit19 = false := (Finset.mem_filter.mp hx).2
      have hzero : ∀ j : Fin 256, 18 ≤ j.val → x j = false := fun j hj => by
        by_cases hj19 : j.val = 19
        · have heq : j = bit19 := Fin.ext hj19
          rw [heq]; exact h19
        · exact (Finset.mem_filter.mp hcube).2 j (by simp [dirs19Low]; omega)
      have hsum : decodeNat x = ∑ j ∈ dirs18LowLoc, if x j then 2 ^ j.val else 0 := by
        unfold decodeNat; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
        have hj18 : 18 ≤ j.val := by simp [dirs18LowLoc] at hnot; omega
        simp [hzero j hj18]
      have hlt : decodeNat x < 2 ^ 18 := by
        rw [hsum]
        calc ∑ j ∈ dirs18LowLoc, (if x j then 2 ^ j.val else 0)
            ≤ ∑ j ∈ dirs18LowLoc, 2 ^ j.val :=
              Finset.sum_le_sum fun j _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
          _ < 2 ^ 18 := sum_pow2_dirs18LowLoc
      exact Finset.mem_range.mpr hlt
    · intro x₁ _ x₂ _ hEq
      rw [← encodeNat_decodeNat_loc x₁, ← encodeNat_decodeNat_loc x₂, hEq]
    · intro t ht
      have ht18 : t < 2 ^ 18 := Finset.mem_range.mp ht
      have ht256 : t < 2 ^ 256 := lt_trans ht18 (by decide)
      refine ⟨encodeNat 256 t, ?_, decodeNat_encodeNat 256 t ht256⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
      · have hj18 : 18 ≤ j.val := by simp [dirs19Low] at hj; omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ht18 (Nat.pow_le_pow_right (by decide) hj18))
      · exact Nat.testBit_lt_two_pow (lt_trans ht18 (by decide : 2 ^ 18 < 2 ^ 19))
    · intro x _; rfl
  have hhi : ∑ x ∈ (f2Cube dirs19Low).filter (fun x => ¬ x bit19 = false), boolToZ2 (isValidSecpXBool x) =
      ∑ t ∈ Finset.range 262144, boolToZ2 (isValidSecpXNat (524288 + t)) := by
    refine Finset.sum_bij (fun x _ => decodeNat x - 524288) ?_ ?_ ?_ ?_
    · intro x hx
      have hcube := (Finset.mem_filter.mp hx).1
      have h19 : x bit19 = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hx).2
      have hsum : decodeNat x = (if x bit19 then 2 ^ 19 else 0) +
          ∑ j ∈ dirs18LowLoc, if x j then 2 ^ j.val else 0 := by
        unfold decodeNat
        have hsub : insert bit19 dirs18LowLoc = dirs19Low := by
          ext j; simp [dirs19Low, dirs18LowLoc, bit19, Fin.ext_iff]; omega
        have hnot19 : bit19 ∉ dirs18LowLoc := by simp [dirs18LowLoc, bit19]
        have hfull : (∑ j : Fin 256, if x j then 2 ^ j.val else 0) =
            ∑ j ∈ dirs19Low, if x j then 2 ^ j.val else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
          simp [(Finset.mem_filter.mp hcube).2 j hnot]
        rw [hfull, ← hsub, Finset.sum_insert hnot19]
      rw [h19] at hsum
      simp only [↓reduceIte] at hsum
      have hpart : (∑ j ∈ dirs18LowLoc, if x j then 2 ^ j.val else 0) < 2 ^ 18 :=
        lt_of_le_of_lt (Finset.sum_le_sum fun j _ => by split_ifs; exact le_refl _; exact Nat.zero_le _)
          sum_pow2_dirs18LowLoc
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hge : ∀ x, x ∈ (f2Cube dirs19Low).filter (fun x => ¬ x bit19 = false) → 524288 ≤ decodeNat x := by
        intro x hx
        have h19 : x bit19 = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hx).2
        unfold decodeNat
        have hle := Finset.single_le_sum (f := fun j : Fin 256 => if x j then 2 ^ j.val else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ bit19)
        rw [h19] at hle
        exact le_trans (by decide : 524288 ≤ 2 ^ bit19.val) hle
      have h1 := hge x₁ hx₁
      have h2 := hge x₂ hx₂
      have hdec : decodeNat x₁ = decodeNat x₂ := by omega
      rw [← encodeNat_decodeNat_loc x₁, ← encodeNat_decodeNat_loc x₂, hdec]
    · intro t ht
      have ht18 : t < 262144 := Finset.mem_range.mp ht
      have ht256 : 524288 + t < 2 ^ 256 := lt_trans (by omega : 524288 + t < 786432) (by decide)
      refine ⟨encodeNat 256 (524288 + t), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
        · have hj' : j.val = 18 ∨ 20 ≤ j.val := by simp [dirs19Low] at hj; omega
          rcases hj' with hj18 | hj20
          · unfold encodeNat; rw [hj18, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (524288 + t) / 2 ^ 18 = 2 := by omega
            rw [hdiv]; decide
          · exact Nat.testBit_lt_two_pow
              (lt_of_lt_of_le (by omega : 524288 + t < 2 ^ 20) (Nat.pow_le_pow_right (by decide) hj20))
        · unfold encodeNat
          have hdiv : (524288 + t) / 2 ^ 19 = 1 := by omega
          have hbit : (524288 + t).testBit 19 = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
          change ¬ (524288 + t).testBit 19 = false
          rw [hbit]; decide
      · rw [decodeNat_encodeNat 256 (524288 + t) ht256]; omega
    · intro x hx
      have h19 : x bit19 = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hx).2
      have hge : 524288 ≤ decodeNat x := by
        unfold decodeNat
        have hle := Finset.single_le_sum (f := fun j : Fin 256 => if x j then 2 ^ j.val else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ bit19)
        rw [h19] at hle
        exact le_trans (by decide : 524288 ≤ 2 ^ bit19.val) hle
      unfold isValidSecpXBool
      rw [show 524288 + (decodeNat x - 524288) = decodeNat x by omega]
  rw [hlo, hhi, sum_range_262144_lo_eq_one, sum_range_262144_hi_eq_zero, add_zero]
  decide

/-- **NEW EXACT REAL DEGREE RECORD (`19 ≤ exactRealDeg isValidSecpXBool`, `+1` Past Push #9!):** -/
theorem secp256k1_isValidSecpX_exactRealDeg_ge_19 :
    19 ≤ exactRealDeg isValidSecpXBool :=
  exactRealDeg_ge_of_anfDegree secp256k1_isValidSecpX_anfDegree_ge_19

/-- **NEW UNBOUNDED-DEPTH FREE-`XOR` `MC` RECORD (`18 ≤ C.mcSize`, `+4` Past `LayerSliceMCFloor`'s `14`!):**
Every unrestricted-depth `MCCircuit 256 1` (with unlimited free `XOR`) computing Bitcoin's 256-bit
`secp256k1` curve-membership predicate `isValidSecpXBool` (or its negation) MUST use at least
**`18` `AND` gates**! -/
theorem secp256k1_isValidSecpX_mc_ge_18 (b : Bool) (C : MCCircuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (isValidSecpXBool xb)) :
    18 ≤ C.mcSize := by
  have h := mcCircuit_anfDegree_le_mcSize_add_one secp256k1_isValidSecpX_anfDegree_ge_19 b C hcomp
  omega

/-- **NEW FULL-`B_2` NONLINEAR GATE RECORD (`18 ≤ C.nonlinearGateCount`, `+1` Past Push #9's `17`!):**
Every unrestricted full-16-gate `B2Circuit 256 1` computing `isValidSecpXBool` (or its negation)
requires **at least `18` nonlinear (`AND`-type) gates**! -/
theorem secp256k1_isValidSecpX_b2_nonlinear_ge_18 (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (isValidSecpXBool xb)) :
    18 ≤ C.nonlinearGateCount :=
  b2Circuit_nonlinear_ge_anfDegree_sub_one secp256k1_isValidSecpX_anfDegree_ge_19 b C hcomp

/-- **UPGRADED PATTERN-LIFTED `secp256k1` `MC` RECORD (`39 ≤ C.mcSize`, `+4` Past `LayerSliceMCFloor`'s `35`!):**
Wired directly via `mcCircuit_to_commProtocol` (`depth ≤ 2 * C.mcSize + 2`) into
`PTFDeg9All256Push.secp256k1_pattern_width_65536_comm_ge_80`! -/
theorem secp256k1_patternValid_mc_ge_39 {nA nB : ℕ}
    (encA : Alice 256 65536 → Cube nA) (encB : Bob 256 65536 → Cube nB)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ x y, C.eval (Fin.append (encA x) (encB y)) 0 = secp256k1PatternValid 65536 x y) :
    39 ≤ C.mcSize := by
  let prot : CommProtocol (Alice 256 65536) (Bob 256 65536) Bool :=
    (mcCircuit_to_commProtocol C).comap encA encB
  let RProt : RandomizedProtocol Unit (Alice 256 65536) (Bob 256 65536) :=
    { tree := fun _ => prot
      weight := fun _ => 1
      weight_nonneg := fun _ => zero_le_one
      weight_sum := by simp }
  have herr : RProt.ErrorLe (secp256k1PatternValid 65536) 0 := fun x y => by
    have hev : prot.eval x y = secp256k1PatternValid 65536 x y := by
      rw [CommProtocol.eval_comap, mcCircuit_to_commProtocol_eval, hC x y]
    simp [RProt, hev]
  have hdep : ∀ r : Unit, (RProt.tree r).depth ≤ 2 * C.mcSize + 2 := fun _ => by
    simp [RProt, prot, mcCircuit_to_commProtocol_depth]
  have h80 := secp256k1_pattern_width_65536_comm_ge_80 (by norm_num : (0 : ℝ) < 1 / 6) RProt hdep herr
  omega

/-! ### 2.2 General `r`-Step Affine-Hyperplane Peeling Engine (`mcCircuit_hyperplane_peel`) -/

/-- **Single-Step Affine-Hyperplane Peeling (`mcCircuit_hyperplane_peel`):**
Every `MCCircuit (n + 1) 1` of size `m + 1` EITHER collapses globally to an equivalent `MCCircuit`
of size `m` (when the first `AND` gate's left affine wire is constant), OR admits an affine
hyperplane `(L, p)` with `L.mask p = true` on which BOTH cosets `L(x) = false` and `L(x) = true`
restrict to `MCCircuit n 1`s of size `m`! -/
theorem mcCircuit_hyperplane_peel {n m : ℕ} (C : MCCircuit (n + 1) 1) (hm : C.mcSize = m + 1) :
    (∃ C' : MCCircuit (n + 1) 1, C'.mcSize = m ∧ ∀ x, C'.eval x 0 = C.eval x 0) ∨
    (∃ (L : MCAffine (n + 1)) (p : Fin (n + 1)), L.mask p = true ∧
      (∃ C₀ : MCCircuit n 1, C₀.mcSize = m ∧
        ∀ y, C₀.eval y 0 = C.eval (hyperplaneEmbed L p false y) 0) ∧
      (∃ C₁ : MCCircuit n 1, C₁.mcSize = m ∧
        ∀ y, C₁.eval y 0 = C.eval (hyperplaneEmbed L p true y) 0)) := by
  cases C with
  | mk mcSize P outputs =>
    dsimp only at hm
    subst hm
    let L0 := P.firstGate.1
    let R0 := P.firstGate.2
    by_cases hmask : ∃ p : Fin (n + 1), L0.mask p = true
    · obtain ⟨p, hp⟩ := hmask
      right
      let C0 : MCCircuit (n + 1) 1 := MCCircuit.substFirst (MCAffine.constForm false) P outputs
      let C1 : MCCircuit (n + 1) 1 := MCCircuit.substFirst R0 P outputs
      let Cr0 : MCCircuit n 1 := mcCircuitRestrictHyperplane C0 L0 p false
      let Cr1 : MCCircuit n 1 := mcCircuitRestrictHyperplane C1 L0 p true
      refine ⟨L0, p, hp, ⟨Cr0, rfl, fun y => ?_⟩, ⟨Cr1, rfl, fun y => ?_⟩⟩
      · have h1 := congrFun (eval_mcCircuitRestrictHyperplane C0 L0 p false y) 0
        have hL : L0.eval (hyperplaneEmbed L0 p false y) = false :=
          hyperplaneEmbed_eval_eq L0 p false hp y
        have h2 := congrFun (MCCircuit.eval_substFirst (MCAffine.constForm false) P outputs
          (hyperplaneEmbed L0 p false y) (by simp [L0, hL])) 0
        exact h1.trans h2
      · have h1 := congrFun (eval_mcCircuitRestrictHyperplane C1 L0 p true y) 0
        have hL : L0.eval (hyperplaneEmbed L0 p true y) = true :=
          hyperplaneEmbed_eval_eq L0 p true hp y
        have h2 := congrFun (MCCircuit.eval_substFirst R0 P outputs
          (hyperplaneEmbed L0 p true y) (by simp [L0, R0, hL])) 0
        exact h1.trans h2
    · left
      push Not at hmask
      have hLconst : ∀ x : Fin (n + 1) → Bool, L0.eval x = L0.const := fun x => by
        have hz : boolToZ2 (L0.eval x) = boolToZ2 L0.const := by
          rw [MCAffine.boolToZ2_eval]; unfold MCAffine.evalZ2
          have hs : (∑ i : Fin (n + 1), boolToZ2 (L0.mask i) * boolToZ2 (x i)) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [hmask i, boolToZ2]
          rw [hs, add_zero]
        cases h1 : L0.eval x <;> cases h2 : L0.const <;>
          first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))
      let r : MCAffine (n + 1) := if L0.const then R0 else MCAffine.constForm false
      refine ⟨MCCircuit.substFirst r P outputs, rfl, fun x => ?_⟩
      refine congrFun (MCCircuit.eval_substFirst r P outputs x ?_) 0
      change r.eval x = (L0.eval x && R0.eval x)
      rw [hLconst x]
      cases hlc : L0.const <;> simp [r, hlc]

/-- **One-Step Beyond-Degree Hyperplane Peeling Floor (`mc_ge_of_no_hyperplane_deg_drop`):**
If `1 ≤ d ≤ f2Degree f` and NO affine hyperplane `(L, p)` drops BOTH cosets `L(x) = 0` and
`L(x) = 1` strictly below degree `d`, then EVERY `MCCircuit (n + 1) 1` computing `f` requires
**`d ≤ C.mcSize`** (strictly beating `f2Degree - 1 = d - 1` by `+1`)! -/
theorem mc_ge_of_no_hyperplane_deg_drop {n d : ℕ} (hd : 1 ≤ d)
    {f : (Fin (n + 1) → Bool) → Bool} (hdeg : d ≤ f2Degree f)
    (hnodrop : ∀ (L : MCAffine (n + 1)) (p : Fin (n + 1)), L.mask p = true →
      d ≤ max (f2Degree (fun y => f (hyperplaneEmbed L p false y)))
              (f2Degree (fun y => f (hyperplaneEmbed L p true y))))
    (C : MCCircuit (n + 1) 1) (hC : ∀ x, C.eval x 0 = f x) :
    d ≤ C.mcSize := by
  have heq : (fun x => C.eval x 0) = f := funext hC
  by_contra hlt
  cases hm : C.mcSize with
  | zero =>
      cases C with
      | mk mcSize P outputs =>
        dsimp only at hm; subst hm
        cases P with
        | empty =>
            let out := outputs 0
            have hf_out : f = out.eval := by funext x; exact (hC x).symm
            by_cases hmask : ∃ p : Fin (n + 1), out.mask p = true
            · obtain ⟨p, hp⟩ := hmask
              have hmax := hnodrop out p hp
              have h0 : (fun y => f (hyperplaneEmbed out p false y)) = fun _ => false := by
                funext y; rw [hf_out]; exact hyperplaneEmbed_eval_eq out p false hp y
              have h1 : (fun y => f (hyperplaneEmbed out p true y)) = fun _ => true := by
                funext y; rw [hf_out]; exact hyperplaneEmbed_eval_eq out p true hp y
              rw [h0, h1, f2Degree_const, f2Degree_const] at hmax
              omega
            · push Not at hmask
              have hconst : f = fun _ => out.const := by
                funext x; rw [hf_out]
                have hz : boolToZ2 (out.eval x) = boolToZ2 out.const := by
                  rw [MCAffine.boolToZ2_eval]; unfold MCAffine.evalZ2
                  have hs : (∑ i : Fin (n + 1), boolToZ2 (out.mask i) * boolToZ2 (x i)) = 0 :=
                    Finset.sum_eq_zero fun i _ => by simp [hmask i, boolToZ2]
                  rw [hs, add_zero]
                cases h1 : out.eval x <;> cases h2 : out.const <;>
                  first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))
              rw [hconst, f2Degree_const] at hdeg
              omega
  | succ m =>
      have hdeg_le : f2Degree f ≤ m + 2 := by
        rw [← heq]; exact (f2Degree_le_mcSize_add_one C).trans (by omega)
      have hdm : d = m + 2 := by omega
      rcases mcCircuit_hyperplane_peel C hm with
        ⟨C', hsz', hev'⟩ | ⟨L, p, hp, ⟨C₀, hsz0, hev0⟩, ⟨C₁, hsz1, hev1⟩⟩
      · have hle : f2Degree f ≤ m + 1 := by
          have h1 : f = fun x => C'.eval x 0 := funext fun x => (hC x).symm.trans (hev' x).symm
          rw [h1]; exact (f2Degree_le_mcSize_add_one C').trans (by omega)
        omega
      · have hle0 : f2Degree (fun y => f (hyperplaneEmbed L p false y)) ≤ m + 1 := by
          have h1 : (fun y => f (hyperplaneEmbed L p false y)) = fun y => C₀.eval y 0 :=
            funext fun y => (hC _).symm.trans (hev0 y).symm
          rw [h1]; exact (f2Degree_le_mcSize_add_one C₀).trans (by omega)
        have hle1 : f2Degree (fun y => f (hyperplaneEmbed L p true y)) ≤ m + 1 := by
          have h1 : (fun y => f (hyperplaneEmbed L p true y)) = fun y => C₁.eval y 0 :=
            funext fun y => (hC _).symm.trans (hev1 y).symm
          rw [h1]; exact (f2Degree_le_mcSize_add_one C₁).trans (by omega)
        have hmax := hnodrop L p hp
        omega

/-- **Iterated `r`-Step Affine-Hyperplane Peeling Predicate (`HasDegreeUnderPeelTree`):**
`HasDegreeUnderPeelTree r d f` certifies that after peeling `r` arbitrary affine hyperplanes
(choosing at each step whichever coset `L(x) = 0` or `L(x) = 1` preserves the tree), `f` still
retains ANF degree `≥ d` (or already has degree `≥ d + r`). -/
def HasDegreeUnderPeelTree : (r : ℕ) → {n : ℕ} → ℕ → ((Fin n → Bool) → Bool) → Prop
  | 0, _, d, f => d ≤ f2Degree f
  | _ + 1, 0, _, _ => False
  | r + 1, n + 1, d, f =>
      d + r + 1 ≤ f2Degree f ∨
      ∀ (L : MCAffine (n + 1)) (p : Fin (n + 1)), L.mask p = true →
        HasDegreeUnderPeelTree r d (fun y => f (hyperplaneEmbed L p false y)) ∨
        HasDegreeUnderPeelTree r d (fun y => f (hyperplaneEmbed L p true y))

private theorem not_hasDegreeUnderPeelTree_const :
    ∀ (r n d : ℕ), 1 ≤ d → ∀ (c : Bool),
      ¬ HasDegreeUnderPeelTree r d (fun _ : Fin n → Bool => c)
  | 0, _, d, hd, c => by
      simp only [HasDegreeUnderPeelTree, f2Degree_const]; omega
  | _ + 1, 0, _, _, _ => by
      simp [HasDegreeUnderPeelTree]
  | r + 1, n + 1, d, hd, c => by
      simp only [HasDegreeUnderPeelTree, f2Degree_const]
      rintro (h | hall)
      · omega
      · have h0 := hall (MCAffine.var 0) 0 (by simp [MCAffine.var])
        rcases h0 with hf | ht
        · exact not_hasDegreeUnderPeelTree_const r n d hd c hf
        · exact not_hasDegreeUnderPeelTree_const r n d hd c ht

/-- **`r`-Step Iterated Affine-Peeling `MC` Lower Bound (`mc_ge_of_peelTree`):**
If `1 ≤ d` and `HasDegreeUnderPeelTree r d f`, then EVERY `MCCircuit n 1` computing `f` requires
**`d + r - 1 ≤ C.mcSize`** (beating `f2Degree - 1 = d - 1` by `+r`!)! -/
theorem mc_ge_of_peelTree :
    ∀ (r : ℕ) {n d : ℕ}, 1 ≤ d → ∀ {f : (Fin n → Bool) → Bool},
      HasDegreeUnderPeelTree r d f →
      ∀ C : MCCircuit n 1, (∀ x, C.eval x 0 = f x) → d + r - 1 ≤ C.mcSize
  | 0, _, d, _, f, htree, C, hC => by
      have hle := f2Degree_le_mcSize_add_one C
      rw [show (fun x => C.eval x 0) = f from funext hC] at hle
      have hdeg : d ≤ f2Degree f := htree
      omega
  | _ + 1, 0, _, _, _, htree, _, _ => False.elim htree
  | r + 1, n + 1, d, hd, f, htree, C, hC => by
      rcases htree with hdeg | hall
      · have hle := f2Degree_le_mcSize_add_one C
        rw [show (fun x => C.eval x 0) = f from funext hC] at hle
        omega
      · cases hm : C.mcSize with
        | zero =>
            cases C with
            | mk mcSize P outputs =>
              dsimp only at hm; subst hm
              cases P with
              | empty =>
                  let out := outputs 0
                  have hf_out : f = out.eval := funext fun x => (hC x).symm
                  by_cases hmask : ∃ p : Fin (n + 1), out.mask p = true
                  · obtain ⟨p, hp⟩ := hmask
                    rcases hall out p hp with h0 | h1
                    · have hconst : (fun y => f (hyperplaneEmbed out p false y)) = fun _ => false := by
                        funext y; rw [hf_out]; exact hyperplaneEmbed_eval_eq out p false hp y
                      rw [hconst] at h0
                      exact False.elim (not_hasDegreeUnderPeelTree_const r n d hd false h0)
                    · have hconst : (fun y => f (hyperplaneEmbed out p true y)) = fun _ => true := by
                        funext y; rw [hf_out]; exact hyperplaneEmbed_eval_eq out p true hp y
                      rw [hconst] at h1
                      exact False.elim (not_hasDegreeUnderPeelTree_const r n d hd true h1)
                  · push Not at hmask
                    have hconst : f = fun _ => out.const := by
                      funext x; rw [hf_out]
                      have hz : boolToZ2 (out.eval x) = boolToZ2 out.const := by
                        rw [MCAffine.boolToZ2_eval]; unfold MCAffine.evalZ2
                        have hs : (∑ i : Fin (n + 1), boolToZ2 (out.mask i) * boolToZ2 (x i)) = 0 :=
                          Finset.sum_eq_zero fun i _ => by simp [hmask i, boolToZ2]
                        rw [hs, add_zero]
                      cases h1 : out.eval x <;> cases h2 : out.const <;>
                        first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))
                    rw [hconst] at hall
                    rcases hall (MCAffine.var 0) 0 (by simp [MCAffine.var]) with h0 | h1
                    · exact False.elim (not_hasDegreeUnderPeelTree_const r n d hd out.const h0)
                    · exact False.elim (not_hasDegreeUnderPeelTree_const r n d hd out.const h1)
        | succ m =>
            rcases mcCircuit_hyperplane_peel C hm with
              ⟨C', hsz', hev'⟩ | ⟨L, p, hp, ⟨C₀, hsz0, hev0⟩, ⟨C₁, hsz1, hev1⟩⟩
            · rcases hall (MCAffine.var 0) 0 (by simp [MCAffine.var]) with h0 | h1
              · let Cr := mcCircuitRestrictHyperplane C' (MCAffine.var 0) 0 false
                have hrec := mc_ge_of_peelTree r hd h0 Cr fun y => by
                  rw [congrFun (eval_mcCircuitRestrictHyperplane C' (MCAffine.var 0) 0 false y) 0,
                    hev', hC]
                have hszr : Cr.mcSize = m := hsz'
                omega
              · let Cr := mcCircuitRestrictHyperplane C' (MCAffine.var 0) 0 true
                have hrec := mc_ge_of_peelTree r hd h1 Cr fun y => by
                  rw [congrFun (eval_mcCircuitRestrictHyperplane C' (MCAffine.var 0) 0 true y) 0,
                    hev', hC]
                have hszr : Cr.mcSize = m := hsz'
                omega
            · rcases hall L p hp with h0 | h1
              · have hrec := mc_ge_of_peelTree r hd h0 C₀ fun y => (hev0 y).trans (hC _)
                omega
              · have hrec := mc_ge_of_peelTree r hd h1 C₁ fun y => (hev1 y).trans (hC _)
                omega

/-! ### 2.3 Sketch 13 Kernel-Verified `secp6k1` (`p = 43`, `y² = x³ + 7`, `b = 6`) Exact `MC` & Beyond-Degree Separation -/

/-- Exact 6-bit `secp6k1` (`p = 43`, `y² ≡ x³ + 7 (mod 43)`) curve-membership predicate on `ℕ`:
`true` iff `x < 43` and `∃ y < 43, y² ≡ x³ + 7 (mod 43)`. -/
def isValidSecp6k1Nat (x : ℕ) : Bool :=
  decide (x < 43) && (List.range 43).any fun y => decide ((y * y) % 43 = (x * x * x + 7) % 43)

/-- Total 6-bit Boolean version of `secp6k1` (`false` on the `21` off-field inputs `43 ≤ decodeNat x < 64`). -/
def isValidSecp6k1Total (x : Fin 6 → Bool) : Bool :=
  isValidSecp6k1Nat (decodeNat x)

/-- Explicit degree-`4` completion of `secp6k1` (`0x1015d6d22303084`), agreeing with
`isValidSecp6k1Nat` on ALL `43` in-field inputs `x < 43` and attaining exact ANF degree `4`
(capping the elementary `f2Degree - 1` floor at `3`!). -/
def secp6k1Deg4Completion (x : Fin 6 → Bool) : Bool :=
  (0x1015d6d22303084 : ℕ).testBit (decodeNat x)

private theorem decodeNat_lt_64 (x : Fin 6 → Bool) : decodeNat x < 64 := by
  unfold decodeNat
  calc ∑ i : Fin 6, (if x i then 2 ^ i.val else 0)
      ≤ ∑ i : Fin 6, 2 ^ i.val :=
        Finset.sum_le_sum fun i _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
    _ < 64 := by decide

/-- Fast helper converting `f2MonomialCoeff` on `Fin 6 → Bool` to a 64-term sum over `Finset.range 64`. -/
private theorem f2MonomialCoeff_fin6_eq_sum (f : (Fin 6 → Bool) → Bool) (S : Finset (Fin 6)) :
    f2MonomialCoeff f S =
      ∑ t ∈ (Finset.range 64).filter (fun t => ∀ i : Fin 6, i ∉ S → t.testBit i.val = false),
        boolToZ2 (f (encodeNat 6 t)) := by
  unfold f2MonomialCoeff
  refine Finset.sum_bij (fun x _ => decodeNat x) ?_ ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun i hi => ?_⟩
    · exact decodeNat_lt_64 x
    · have hbit : (decodeNat x).testBit i.val = x i := by
        have h := congrFun (encodeNat_decodeNat_loc x) i
        simpa [encodeNat] using h
      rw [hbit]
      exact (Finset.mem_filter.mp hx).2 i hi
  · intro x₁ _ x₂ _ hEq
    rw [← encodeNat_decodeNat_loc x₁, ← encodeNat_decodeNat_loc x₂, hEq]
  · intro t ht
    have ht64 : t < 64 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    refine ⟨encodeNat 6 t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi =>
      (Finset.mem_filter.mp ht).2 i hi⟩, decodeNat_encodeNat 6 t ht64⟩
  · intro x _
    rw [encodeNat_decodeNat_loc x]

/-- Congruence lemma: if `f` and `g` agree on all `encodeNat 6 t` with `t < 43`, and every element
of `S`-subcube stays `< 43`, then `f2MonomialCoeff f S = f2MonomialCoeff g S`! -/
private theorem f2MonomialCoeff_fin6_eq_of_agree_lt43 {f g : (Fin 6 → Bool) → Bool}
    (hagree : ∀ t < 43, f (encodeNat 6 t) = g (encodeNat 6 t))
    (S : Finset (Fin 6))
    (hlt43 : ∀ t < 64, (∀ i : Fin 6, i ∉ S → t.testBit i.val = false) → t < 43) :
    f2MonomialCoeff f S = f2MonomialCoeff g S := by
  rw [f2MonomialCoeff_fin6_eq_sum, f2MonomialCoeff_fin6_eq_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht64 : t < 64 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hbits := (Finset.mem_filter.mp ht).2
  rw [hagree t (hlt43 t ht64 hbits)]

private def maskSet6 (m : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter fun i : Fin 6 => m.testBit i.val = true

private theorem secp6k1_deg4_agree_lt43 :
    ∀ t < 43, secp6k1Deg4Completion (encodeNat 6 t) = isValidSecp6k1Nat t := by
  have h : ∀ t : Fin 43, (0x1015d6d22303084 : ℕ).testBit t.val = isValidSecp6k1Nat t.val := by
    decide +kernel
  intro t ht
  unfold secp6k1Deg4Completion
  rw [decodeNat_encodeNat 6 t (by omega)]
  exact h ⟨t, ht⟩

/-- **In-Field Degree-`4` Completion Exists (`f2Degree = 4`, capping `deg - 1` at `3`!):** -/
theorem secp6k1_inField_exists_deg4_completion :
    (∀ x : Fin 6 → Bool, decodeNat x < 43 → secp6k1Deg4Completion x = isValidSecp6k1Nat (decodeNat x)) ∧
    f2Degree secp6k1Deg4Completion = 4 := by
  have hagree : ∀ x : Fin 6 → Bool, decodeNat x < 43 →
      secp6k1Deg4Completion x = isValidSecp6k1Nat (decodeNat x) := fun x hx => by
    have h := secp6k1_deg4_agree_lt43 (decodeNat x) hx
    rwa [encodeNat_decodeNat_loc x] at h
  refine ⟨hagree, le_antisymm ?_ ?_⟩
  · rw [f2Degree_le_iff]
    intro S hne
    by_contra hgt
    have h5 : 5 ≤ S.card := by omega
    have hS_cases : S = Finset.univ ∨ ∃ j : Fin 6, S = Finset.univ.erase j := by
      have hcompl : Sᶜ.card ≤ 1 := by
        have := Finset.card_compl S
        simp only [Fintype.card_fin] at this
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcompl with h0 | h1
      · left
        have he : Sᶜ = ∅ := Finset.card_eq_zero.mp h0
        ext i
        simp only [Finset.mem_univ, iff_true]
        by_contra hnot
        exact Finset.notMem_empty i (he ▸ Finset.mem_compl.mpr hnot)
      · right
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
        refine ⟨j, ?_⟩
        ext i
        have hi : i ∈ Sᶜ ↔ i = j := by rw [hj, Finset.mem_singleton]
        simp only [Finset.mem_compl] at hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        tauto
    have hall0 :
        (∑ t ∈ Finset.range 64, boolToZ2 ((0x1015d6d22303084 : ℕ).testBit t)) = 0 ∧
        (∀ j : Fin 6,
          (∑ t ∈ (Finset.range 64).filter (fun t => t.testBit j.val = false),
            boolToZ2 ((0x1015d6d22303084 : ℕ).testBit t)) = 0) := by
      decide +kernel
    apply hne
    rw [f2MonomialCoeff_fin6_eq_sum]
    have hsimp : ∀ t < 64, secp6k1Deg4Completion (encodeNat 6 t) = (0x1015d6d22303084 : ℕ).testBit t :=
      fun t ht => by unfold secp6k1Deg4Completion; rw [decodeNat_encodeNat 6 t ht]
    rcases hS_cases with rfl | ⟨j, rfl⟩
    · have hfilt : (Finset.range 64).filter (fun t => ∀ i : Fin 6, i ∉ (Finset.univ : Finset (Fin 6)) → t.testBit i.val = false) =
          Finset.range 64 := by ext t; simp
      rw [hfilt]
      calc ∑ t ∈ Finset.range 64, boolToZ2 (secp6k1Deg4Completion (encodeNat 6 t))
          = ∑ t ∈ Finset.range 64, boolToZ2 ((0x1015d6d22303084 : ℕ).testBit t) :=
            Finset.sum_congr rfl fun t ht => by rw [hsimp t (Finset.mem_range.mp ht)]
        _ = 0 := hall0.1
    · have hfilt : (Finset.range 64).filter (fun t => ∀ i : Fin 6, i ∉ Finset.univ.erase j → t.testBit i.val = false) =
          (Finset.range 64).filter (fun t => t.testBit j.val = false) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_ne_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 j rfl⟩, fun ⟨h1, h2⟩ => ⟨h1, fun i hi => hi ▸ h2⟩⟩
      rw [hfilt]
      calc ∑ t ∈ (Finset.range 64).filter (fun t => t.testBit j.val = false),
            boolToZ2 (secp6k1Deg4Completion (encodeNat 6 t))
          = ∑ t ∈ (Finset.range 64).filter (fun t => t.testBit j.val = false),
              boolToZ2 ((0x1015d6d22303084 : ℕ).testBit t) :=
            Finset.sum_congr rfl fun t ht => by rw [hsimp t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)]
        _ = 0 := hall0.2 j
  · let S1234 : Finset (Fin 6) := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
    have hcard : S1234.card = 4 := by decide
    have hne : f2MonomialCoeff secp6k1Deg4Completion S1234 ≠ 0 := by
      rw [f2MonomialCoeff_fin6_eq_sum]
      have hval : (∑ t ∈ (Finset.range 64).filter (fun t => ∀ i : Fin 6, i ∉ S1234 → t.testBit i.val = false),
          boolToZ2 ((0x1015d6d22303084 : ℕ).testBit t)) = 1 := by decide +kernel
      have hsum : (∑ t ∈ (Finset.range 64).filter (fun t => ∀ i : Fin 6, i ∉ S1234 → t.testBit i.val = false),
          boolToZ2 (secp6k1Deg4Completion (encodeNat 6 t))) = 1 := by
        rw [← hval]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht64 : t < 64 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        unfold secp6k1Deg4Completion; rw [decodeNat_encodeNat 6 t ht64]
      rw [hsum]; decide
    have hle := f2Degree_le_iff.mp (le_refl (f2Degree secp6k1Deg4Completion)) S1234 hne
    omega

/-- **BEYOND-DEGREE `secp6k1` IN-FIELD `MC` LOWER BOUND (`4 ≤ C.mcSize > min_deg - 1 = 3`!):**
For EVERY `MCCircuit 6 1` agreeing with `secp6k1` (`p = 43`, `y² = x³ + 7`) on all `43` in-field
inputs `x < 43` (with ALL `21` off-field inputs `43 ≤ x < 64` completely unconstrained!),
**`4 ≤ C.mcSize`** — strictly beating the degree bound `min_deg - 1 = 3` via a SINGLE 4-monomial
Grassmannian Plücker witness `A = {1, 2}, (i, j, k, l) = (0, 3, 4, 5)` touching ZERO don't-cares! -/
theorem secp6k1_inField_mc_ge_4 (C : MCCircuit 6 1)
    (hC : ∀ x : Fin 6 → Bool, decodeNat x < 43 → C.eval x 0 = isValidSecp6k1Nat (decodeNat x)) :
    4 ≤ C.mcSize := by
  let f : (Fin 6 → Bool) → Bool := fun x => C.eval x 0
  have hagree : ∀ t < 43, f (encodeNat 6 t) = isValidSecp6k1Total (encodeNat 6 t) := fun t ht => by
    have h := hC (encodeNat 6 t) (by rw [decodeNat_encodeNat 6 t (by omega)]; exact ht)
    unfold f isValidSecp6k1Total
    rw [h]
  let i0 : Fin 6 := ⟨0, by decide⟩
  let i1 : Fin 6 := ⟨1, by decide⟩
  let i2 : Fin 6 := ⟨2, by decide⟩
  let i3 : Fin 6 := ⟨3, by decide⟩
  let i4 : Fin 6 := ⟨4, by decide⟩
  let i5 : Fin 6 := ⟨5, by decide⟩
  let A : Finset (Fin 6) := {i1, i2}
  have h0123 : f2MonomialCoeff f (insert i0 (insert i3 A)) = 0 := by
    rw [f2MonomialCoeff_fin6_eq_of_agree_lt43 hagree (insert i0 (insert i3 A)) (by decide +kernel),
      f2MonomialCoeff_fin6_eq_sum]
    have hval : (∑ t ∈ (Finset.range 64).filter
        (fun t => ∀ i : Fin 6, i ∉ insert i0 (insert i3 A) → t.testBit i.val = false),
        boolToZ2 (isValidSecp6k1Nat t)) = 0 := by decide +kernel
    rw [← hval]
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold isValidSecp6k1Total
    rw [decodeNat_encodeNat 6 t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)]
  have h0124 : f2MonomialCoeff f (insert i0 (insert i4 A)) = 0 := by
    rw [f2MonomialCoeff_fin6_eq_of_agree_lt43 hagree (insert i0 (insert i4 A)) (by decide +kernel),
      f2MonomialCoeff_fin6_eq_sum]
    have hval : (∑ t ∈ (Finset.range 64).filter
        (fun t => ∀ i : Fin 6, i ∉ insert i0 (insert i4 A) → t.testBit i.val = false),
        boolToZ2 (isValidSecp6k1Nat t)) = 0 := by decide +kernel
    rw [← hval]
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold isValidSecp6k1Total
    rw [decodeNat_encodeNat 6 t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)]
  have h0125 : f2MonomialCoeff f (insert i0 (insert i5 A)) = 1 := by
    rw [f2MonomialCoeff_fin6_eq_of_agree_lt43 hagree (insert i0 (insert i5 A)) (by decide +kernel),
      f2MonomialCoeff_fin6_eq_sum]
    have hval : (∑ t ∈ (Finset.range 64).filter
        (fun t => ∀ i : Fin 6, i ∉ insert i0 (insert i5 A) → t.testBit i.val = false),
        boolToZ2 (isValidSecp6k1Nat t)) = 1 := by decide +kernel
    rw [← hval]
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold isValidSecp6k1Total
    rw [decodeNat_encodeNat 6 t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)]
  have h1234 : f2MonomialCoeff f (insert i3 (insert i4 A)) = 1 := by
    rw [f2MonomialCoeff_fin6_eq_of_agree_lt43 hagree (insert i3 (insert i4 A)) (by decide +kernel),
      f2MonomialCoeff_fin6_eq_sum]
    have hval : (∑ t ∈ (Finset.range 64).filter
        (fun t => ∀ i : Fin 6, i ∉ insert i3 (insert i4 A) → t.testBit i.val = false),
        boolToZ2 (isValidSecp6k1Nat t)) = 1 := by decide +kernel
    rw [← hval]
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold isValidSecp6k1Total
    rw [decodeNat_encodeNat 6 t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)]
  have hpl : f2MonomialCoeff f (insert i0 (insert i3 A)) * f2MonomialCoeff f (insert i4 (insert i5 A)) +
             f2MonomialCoeff f (insert i0 (insert i4 A)) * f2MonomialCoeff f (insert i3 (insert i5 A)) +
             f2MonomialCoeff f (insert i0 (insert i5 A)) * f2MonomialCoeff f (insert i3 (insert i4 A)) ≠ 0 := by
    rw [h0123, h0124, h0125, h1234, zero_mul, zero_mul, one_mul, zero_add, zero_add]
    decide
  exact mc_ge_of_nonzero_plucker (m := 3) (by decide) A (by decide)
    (i := i0) (j := i3) (k := i4) (l := i5)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpl C (fun _ => rfl)

/-- Helper building an `MCAffine k` (constant `false`) from a list of wire indices. -/
def mkAffOfIndices (k : ℕ) (idxs : List ℕ) : MCAffine k :=
  ⟨false, fun i => idxs.contains i.val⟩

/-- **Sketch 13 Exact 4-`AND`-Gate In-Field `secp6k1` Circuit (`mcSize = 4`):**
Computes `isValidSecp6k1Nat` on ALL `43` in-field inputs `x < 43` using exactly `4` `AND` gates
(matching `secp6k1_inField_mc_ge_4` tightly!). -/
def secp6k1InFieldCircuit4 : MCCircuit 6 1 :=
  let p1 : MCProgram 6 1 := MCProgram.empty.gate
    ⟨mkAffOfIndices 6 [0, 1, 4], mkAffOfIndices 6 [0, 1, 2, 3, 4, 5]⟩
  let p2 : MCProgram 6 2 := p1.gate
    ⟨mkAffOfIndices 7 [1, 2], mkAffOfIndices 7 [0, 1, 6]⟩
  let p3 : MCProgram 6 3 := p2.gate
    ⟨mkAffOfIndices 8 [5, 6, 7], mkAffOfIndices 8 [1, 3, 6, 7]⟩
  let p4 : MCProgram 6 4 := p3.gate
    ⟨mkAffOfIndices 9 [0, 3, 4, 5, 8], mkAffOfIndices 9 [0, 1, 2, 5, 6, 8]⟩
  ⟨4, p4, fun _ => mkAffOfIndices 10 [6, 7, 8, 9]⟩

theorem secp6k1InFieldCircuit4_sound (x : Fin 6 → Bool) (hx : decodeNat x < 43) :
    secp6k1InFieldCircuit4.eval x 0 = isValidSecp6k1Nat (decodeNat x) := by
  have h : ∀ t : Fin 43,
      secp6k1InFieldCircuit4.eval (encodeNat 6 t.val) 0 = isValidSecp6k1Nat t.val := by
    decide +kernel
  have ht := h ⟨decodeNat x, hx⟩
  rwa [encodeNat_decodeNat_loc x] at ht

/-- **EXACT IN-FIELD MULTIPLICATIVE COMPLEXITY OF `secp6k1` = `4` (Strictly Beating `min_deg - 1 = 3`!):** -/
theorem secp6k1_inField_exact_mc_eq_4 :
    (∃ f : (Fin 6 → Bool) → Bool,
      (∀ x, decodeNat x < 43 → f x = isValidSecp6k1Nat (decodeNat x)) ∧ f2Degree f = 4) ∧
    (∃ C : MCCircuit 6 1, C.mcSize = 4 ∧
      ∀ x, decodeNat x < 43 → C.eval x 0 = isValidSecp6k1Nat (decodeNat x)) ∧
    (∀ C : MCCircuit 6 1,
      (∀ x, decodeNat x < 43 → C.eval x 0 = isValidSecp6k1Nat (decodeNat x)) → 4 ≤ C.mcSize) :=
  ⟨⟨secp6k1Deg4Completion, secp6k1_inField_exists_deg4_completion⟩,
   ⟨secp6k1InFieldCircuit4, rfl, secp6k1InFieldCircuit4_sound⟩,
   secp6k1_inField_mc_ge_4⟩

/-- Exact ANF degree of total 6-bit `secp6k1` (`isValidSecp6k1Total`) is `6` (`popcount = 15`, odd!). -/
theorem secp6k1_total_f2Degree_eq_6 : f2Degree isValidSecp6k1Total = 6 := by
  refine le_antisymm (f2Degree_le_n isValidSecp6k1Total) ?_
  have hne : f2MonomialCoeff isValidSecp6k1Total Finset.univ ≠ 0 := by
    rw [f2MonomialCoeff_fin6_eq_sum]
    have hfilt : (Finset.range 64).filter
        (fun t => ∀ i : Fin 6, i ∉ (Finset.univ : Finset (Fin 6)) → t.testBit i.val = false) =
        Finset.range 64 := by ext t; simp
    rw [hfilt]
    have hval : (∑ t ∈ Finset.range 64, boolToZ2 (isValidSecp6k1Nat t)) = 1 := by decide +kernel
    have hsum : (∑ t ∈ Finset.range 64, boolToZ2 (isValidSecp6k1Total (encodeNat 6 t))) = 1 := by
      rw [← hval]
      refine Finset.sum_congr rfl fun t ht => ?_
      unfold isValidSecp6k1Total
      rw [decodeNat_encodeNat 6 t (Finset.mem_range.mp ht)]
    rw [hsum]; decide
  have hle := f2Degree_le_iff.mp (le_refl (f2Degree isValidSecp6k1Total)) Finset.univ hne
  simpa using hle

/-- **Total-Boolean `secp6k1` `MC` Lower Bound (`5 ≤ C.mcSize`):** -/
theorem secp6k1_total_mc_ge_5 (C : MCCircuit 6 1)
    (hC : ∀ x : Fin 6 → Bool, C.eval x 0 = isValidSecp6k1Total x) :
    5 ≤ C.mcSize := by
  have hle := f2Degree_le_mcSize_add_one C
  rw [show (fun x => C.eval x 0) = isValidSecp6k1Total from funext hC,
    secp6k1_total_f2Degree_eq_6] at hle
  omega

/-- **Sketch 13 Exact 5-`AND`-Gate, `AND`-Depth-`4` Total `secp6k1` Circuit (`mcSize = 5`):**
Computes `isValidSecp6k1Total` on ALL `64` 6-bit inputs using exactly `5` `AND` gates (and parallel
`AND`-depth `4 < 5`!). -/
def secp6k1TotalCircuit5 : MCCircuit 6 1 :=
  let p1 : MCProgram 6 1 := MCProgram.empty.gate
    ⟨mkAffOfIndices 6 [2, 4, 5], mkAffOfIndices 6 [1, 2, 4]⟩
  let p2 : MCProgram 6 2 := p1.gate
    ⟨mkAffOfIndices 7 [5, 6], mkAffOfIndices 7 [0, 1]⟩
  let p3 : MCProgram 6 3 := p2.gate
    ⟨mkAffOfIndices 8 [1, 3, 4, 5], mkAffOfIndices 8 [1, 2, 3, 5]⟩
  let p4 : MCProgram 6 4 := p3.gate
    ⟨mkAffOfIndices 9 [0, 1, 3, 5, 6], mkAffOfIndices 9 [0, 1, 2, 3, 7, 8]⟩
  let p5 : MCProgram 6 5 := p4.gate
    ⟨mkAffOfIndices 10 [2, 3, 4, 6, 8], mkAffOfIndices 10 [0, 1, 2, 3, 6, 7, 9]⟩
  ⟨5, p5, fun _ => mkAffOfIndices 11 [10]⟩

theorem secp6k1TotalCircuit5_sound (x : Fin 6 → Bool) :
    secp6k1TotalCircuit5.eval x 0 = isValidSecp6k1Total x := by
  have h : ∀ t : Fin 64,
      secp6k1TotalCircuit5.eval (encodeNat 6 t.val) 0 = isValidSecp6k1Nat t.val := by
    decide +kernel
  have ht := h ⟨decodeNat x, decodeNat_lt_64 x⟩
  rw [encodeNat_decodeNat_loc x] at ht
  exact ht

/-- **EXACT TOTAL-BOOLEAN MULTIPLICATIVE COMPLEXITY OF `secp6k1` = `5`:** -/
theorem secp6k1_total_exact_mc_eq_5 :
    (∃ C : MCCircuit 6 1, C.mcSize = 5 ∧ ∀ x, C.eval x 0 = isValidSecp6k1Total x) ∧
    (∀ C : MCCircuit 6 1, (∀ x, C.eval x 0 = isValidSecp6k1Total x) → 5 ≤ C.mcSize) :=
  ⟨⟨secp6k1TotalCircuit5, rfl, secp6k1TotalCircuit5_sound⟩, secp6k1_total_mc_ge_5⟩

end ConcreteAndPeeling

/-! ## Section 3: `AND`-Depth Impossibility Wall, Single-Subspace `≤ n` Ceilings, & `2^{n/2}` Shannon Counting (`Missing Lemma #3`) -/

/-! ### 3.1 Multiplicative (`AND`) Depth (`mcCircuitAndDepth`) & Impossibility of `AND`-Depth `≤ 4` on `secp256k1` -/

/-- Maximum `AND`-depth among all wires referenced by an affine form `a : MCAffine k` (`0` if constant). -/
def affineWireDepth {k : ℕ} (depths : Fin k → ℕ) (a : MCAffine k) : ℕ :=
  Finset.univ.sup fun i : Fin k => if a.mask i then depths i else 0

/-- Exact `AND`-depth of every wire in an `MCProgram n g`: primary inputs have depth `0`, and each
`AND` gate has depth `max (affineWireDepth d lhs) (affineWireDepth d rhs) + 1` (free `XOR` adds `0`!). -/
def mcProgramWireAndDepths {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin (n + g) → ℕ)
  | 0, .empty => fun _ => 0
  | _ + 1, .gate prev line =>
      let d := mcProgramWireAndDepths prev
      Fin.snoc d (max (affineWireDepth d line.lhs) (affineWireDepth d line.rhs) + 1)

/-- Multiplicative (`AND`) depth of an `MCCircuit n m`: maximum `AND`-depth among all wires
feeding any output affine form (with unlimited free `XOR` contributing `0` depth). -/
def mcCircuitAndDepth {n m : ℕ} (C : MCCircuit n m) : ℕ :=
  Finset.univ.sup fun j : Fin m => affineWireDepth (mcProgramWireAndDepths C.program) (C.outputs j)

/-- An affine combination of Boolean wire functions has `f2Degree` at most the maximum `f2Degree`
among its active wires. -/
theorem f2Degree_affine_eval_le {n k : ℕ} (a : MCAffine k)
    (w : (Fin n → Bool) → Fin k → Bool) (D : Fin k → ℕ)
    (hw : ∀ i : Fin k, f2Degree (fun x => w x i) ≤ D i) :
    f2Degree (fun x => a.eval (w x)) ≤ Finset.univ.sup fun i : Fin k => if a.mask i then D i else 0 := by
  rw [f2Degree_le_iff]
  intro S hne
  by_contra hgt
  push Not at hgt
  apply hne
  unfold f2MonomialCoeff
  simp_rw [MCAffine.boolToZ2_eval, MCAffine.evalZ2]
  rw [Finset.sum_add_distrib]
  have hc0 : (∑ _x ∈ f2Cube S, boolToZ2 a.const) = 0 :=
    f2MonomialCoeff_const a.const S (Finset.card_pos.mp (by omega))
  rw [hc0, zero_add, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum]
  cases hm : a.mask i
  · simp [boolToZ2]
  · have hle : D i ≤ Finset.univ.sup fun j : Fin k => if a.mask j then D j else 0 := by
      have hsup := Finset.le_sup (f := fun j : Fin k => if a.mask j then D j else 0) (Finset.mem_univ i)
      simpa [hm] using hsup
    have hcoeff0 : f2MonomialCoeff (fun x => w x i) S = 0 := by
      by_contra hne_i
      have hdeg_i := le_trans (f2Degree_le_iff.mp le_rfl S hne_i) (hw i)
      omega
    change boolToZ2 true * f2MonomialCoeff (fun x => w x i) S = 0
    rw [hcoeff0, mul_zero]

private theorem sup_pow2_le_pow2_affineWireDepth {k : ℕ} (depths : Fin k → ℕ) (a : MCAffine k) :
    (Finset.univ.sup fun i : Fin k => if a.mask i then 2 ^ depths i else 0) ≤
      2 ^ affineWireDepth depths a := by
  refine Finset.sup_le fun i _ => ?_
  cases hm : a.mask i
  · simp
  · simp only [↓reduceIte]
    have hle : depths i ≤ affineWireDepth depths a := by
      have hsup := Finset.le_sup (f := fun j : Fin k => if a.mask j then depths j else 0) (Finset.mem_univ i)
      simpa [affineWireDepth, hm] using hsup
    exact Nat.pow_le_pow_right (by decide) hle

/-- Every wire `i` of an `MCProgram n g` computes a Boolean function of `f2Degree ≤ 2 ^ (wireAndDepths i)`. -/
theorem mcProgram_wire_f2Degree_le_two_pow_andDepth {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (i : Fin (n + g)),
      f2Degree (fun x => P.allWires x i) ≤ 2 ^ (mcProgramWireAndDepths P i)
  | 0, .empty, i => by
      have hvar : (fun x : Fin n → Bool => MCProgram.empty.allWires x i) = (MCAffine.var i).eval := by
        funext x; simp [MCProgram.allWires]
      rw [hvar]
      simpa [mcProgramWireAndDepths] using f2Degree_mcAffine_le_one (MCAffine.var i)
  | _ + 1, .gate prev line, i => by
      cases i using Fin.lastCases with
      | cast i' =>
          simp only [MCProgram.allWires, mcProgramWireAndDepths, Fin.snoc_castSucc]
          exact mcProgram_wire_f2Degree_le_two_pow_andDepth prev i'
      | last =>
          simp only [MCProgram.allWires, mcProgramWireAndDepths, Fin.snoc_last]
          have ih := mcProgram_wire_f2Degree_le_two_pow_andDepth prev
          have hL : f2Degree (fun x => line.lhs.eval (prev.allWires x)) ≤
              2 ^ affineWireDepth (mcProgramWireAndDepths prev) line.lhs :=
            (f2Degree_affine_eval_le line.lhs prev.allWires _ ih).trans
              (sup_pow2_le_pow2_affineWireDepth _ line.lhs)
          have hR : f2Degree (fun x => line.rhs.eval (prev.allWires x)) ≤
              2 ^ affineWireDepth (mcProgramWireAndDepths prev) line.rhs :=
            (f2Degree_affine_eval_le line.rhs prev.allWires _ ih).trans
              (sup_pow2_le_pow2_affineWireDepth _ line.rhs)
          let dM := max (affineWireDepth (mcProgramWireAndDepths prev) line.lhs)
                        (affineWireDepth (mcProgramWireAndDepths prev) line.rhs)
          have hL' : f2Degree (fun x => line.lhs.eval (prev.allWires x)) ≤ 2 ^ dM :=
            hL.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
          have hR' : f2Degree (fun x => line.rhs.eval (prev.allWires x)) ≤ 2 ^ dM :=
            hR.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
          calc f2Degree (fun x => line.lhs.eval (prev.allWires x) && line.rhs.eval (prev.allWires x))
              ≤ f2Degree (fun x => line.lhs.eval (prev.allWires x)) +
                f2Degree (fun x => line.rhs.eval (prev.allWires x)) := f2Degree_and_le_add _ _
            _ ≤ 2 ^ dM + 2 ^ dM := Nat.add_le_add hL' hR'
            _ = 2 ^ (dM + 1) := by rw [pow_succ, mul_two]

/-- **Fundamental `AND`-Depth Degree Bound (`f2Degree_le_two_pow_andDepth`):**
For EVERY `MCCircuit n m` (of ANY size `C.mcSize` and unlimited free `XOR`), every output bit
has `𝔽₂`-ANF degree at most `2 ^ mcCircuitAndDepth C`! -/
theorem f2Degree_le_two_pow_andDepth {n m : ℕ} (C : MCCircuit n m) (j : Fin m) :
    f2Degree (fun x => C.eval x j) ≤ 2 ^ mcCircuitAndDepth C := by
  have h1 : f2Degree (fun x => C.eval x j) ≤
      2 ^ affineWireDepth (mcProgramWireAndDepths C.program) (C.outputs j) :=
    (f2Degree_affine_eval_le (C.outputs j) C.program.allWires _
      (mcProgram_wire_f2Degree_le_two_pow_andDepth C.program)).trans
      (sup_pow2_le_pow2_affineWireDepth _ (C.outputs j))
  have hle : affineWireDepth (mcProgramWireAndDepths C.program) (C.outputs j) ≤ mcCircuitAndDepth C :=
    Finset.le_sup (f := fun j' : Fin m => affineWireDepth (mcProgramWireAndDepths C.program) (C.outputs j'))
      (Finset.mem_univ j)
  exact h1.trans (Nat.pow_le_pow_right (by decide) hle)

/-- Bridge from `HasANFDegreeAtLeast f d` to `d ≤ 2 ^ mcCircuitAndDepth C` (for `f` or `!f`). -/
theorem mcCircuit_anfDegree_le_two_pow_andDepth {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hdeg : HasANFDegreeAtLeast f d) (b : Bool) (C : MCCircuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) :
    d ≤ 2 ^ mcCircuitAndDepth C := by
  obtain ⟨x₀, S, hcard, hne⟩ := hdeg
  have hshift : f2MonomialCoeff (fun x => f (shiftCube x₀ x)) S ≠ 0 := hne
  have hd_le_shift : d ≤ f2Degree (fun x => f (shiftCube x₀ x)) := by
    rw [← hcard]; exact f2Degree_le_iff.mp le_rfl S hshift
  have hf_eq : f = fun x => xor b (C.eval x 0) := by
    funext x; rw [hcomp x]; cases b <;> cases f x <;> rfl
  have hf_deg : f2Degree f ≤ f2Degree (fun x => C.eval x 0) := by
    rw [hf_eq]
    have hmax := f2Degree_xor_le_max (fun _ : Fin n → Bool => b) (fun x => C.eval x 0)
    rw [f2Degree_const] at hmax
    simpa using hmax
  exact hd_le_shift.trans ((f2Degree_shiftCube_le x₀ f).trans (hf_deg.trans (f2Degree_le_two_pow_andDepth C 0)))

private theorem mcProgram_wireAndDepths_le {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (i : Fin (n + g)), mcProgramWireAndDepths P i ≤ g
  | 0, .empty, _ => le_refl 0
  | g + 1, .gate prev line, i => by
      cases i using Fin.lastCases with
      | cast i' =>
          simp only [mcProgramWireAndDepths, Fin.snoc_castSucc]
          exact (mcProgram_wireAndDepths_le prev i').trans (Nat.le_succ g)
      | last =>
          simp only [mcProgramWireAndDepths, Fin.snoc_last]
          have hL : affineWireDepth (mcProgramWireAndDepths prev) line.lhs ≤ g :=
            Finset.sup_le fun j _ => by
              split_ifs
              · exact mcProgram_wireAndDepths_le prev j
              · exact Nat.zero_le g
          have hR : affineWireDepth (mcProgramWireAndDepths prev) line.rhs ≤ g :=
            Finset.sup_le fun j _ => by
              split_ifs
              · exact mcProgram_wireAndDepths_le prev j
              · exact Nat.zero_le g
          exact Nat.succ_le_succ (max_le hL hR)

/-- `AND`-depth is always bounded above by multiplicative size (`mcCircuitAndDepth C ≤ C.mcSize`). -/
theorem mcCircuit_andDepth_le_mcSize {n m : ℕ} (C : MCCircuit n m) :
    mcCircuitAndDepth C ≤ C.mcSize := by
  refine Finset.sup_le fun j _ => Finset.sup_le fun i _ => ?_
  split_ifs
  · exact mcProgram_wireAndDepths_le C.program i
  · exact Nat.zero_le _

/-- **CONCRETE 256-BIT BITCOIN `secp256k1` `AND`-DEPTH WALL (`5 ≤ mcCircuitAndDepth C`):**
Because `19 ≤ deg_{𝔽₂}(isValidSecpXBool)` and `2 ^ 4 = 16 < 19`, EVERY `MCCircuit 256 1`
computing Bitcoin's 256-bit curve-membership predicate (or its negation) MUST have multiplicative
`AND`-depth **at least `5`** — regardless of circuit size (even with `10^{100}` `AND` gates and
unlimited free `XOR`!)! -/
theorem secp256k1_isValidSecpX_andDepth_ge_5 (b : Bool) (C : MCCircuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (MAJ3SpectralPush.isValidSecpXBool xb)) :
    5 ≤ mcCircuitAndDepth C := by
  have h19 := mcCircuit_anfDegree_le_two_pow_andDepth secp256k1_isValidSecpX_anfDegree_ge_19 b C hcomp
  by_contra hlt
  have hle4 : mcCircuitAndDepth C ≤ 4 := by omega
  have hpow : 2 ^ mcCircuitAndDepth C ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hle4
  omega

/-- **Explicit Impossibility of `AND`-Depth `≤ 4` for 256-Bit `secp256k1` Curve Membership:** -/
theorem secp256k1_isValidSecpX_no_andDepth_le_4 (b : Bool) (C : MCCircuit 256 1)
    (hdepth : mcCircuitAndDepth C ≤ 4) :
    ¬ ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (MAJ3SpectralPush.isValidSecpXBool xb) := by
  intro hcomp
  have h5 := secp256k1_isValidSecpX_andDepth_ge_5 b C hcomp
  omega

/-- Total 6-bit `secp6k1` requires `AND`-depth `≥ 3` (`2 ^ 2 = 4 < 6`), while Sketch 13's
5-`AND`-gate circuit achieves parallel `AND`-depth `4 < 5 = mcSize` (and the 4-`AND`-gate in-field
circuit has serial `AND`-depth `4 = mcSize`)! -/
theorem secp6k1_total_andDepth_ge_3 (C : MCCircuit 6 1)
    (hC : ∀ x : Fin 6 → Bool, C.eval x 0 = isValidSecp6k1Total x) :
    3 ≤ mcCircuitAndDepth C := by
  have h6 : 6 ≤ 2 ^ mcCircuitAndDepth C := by
    have h := f2Degree_le_two_pow_andDepth C 0
    rwa [show (fun x => C.eval x 0) = isValidSecp6k1Total from funext hC,
      secp6k1_total_f2Degree_eq_6] at h
  by_contra hlt
  have hle2 : mcCircuitAndDepth C ≤ 2 := by omega
  have hpow : 2 ^ mcCircuitAndDepth C ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hle2
  omega

theorem secp6k1TotalCircuit5_andDepth_eq_4 : mcCircuitAndDepth secp6k1TotalCircuit5 = 4 := by decide
theorem secp6k1InFieldCircuit4_andDepth_eq_4 : mcCircuitAndDepth secp6k1InFieldCircuit4 = 4 := by decide

/-! ### 3.2 Single-Subspace `≤ n` Ceiling Theorems (Degree, Symplectic Rank, Courtois–Meier `AI`, & 1-Dim Lines) -/

/-- **Symplectic-Rank Ceiling:** `(symplecticMatrix f).rank / 2 ≤ n / 2` unconditionally. -/
theorem symplecticRank_half_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (symplecticMatrix f).rank / 2 ≤ n / 2 := by
  have hle : (symplecticMatrix f).rank ≤ n := by
    simpa using Matrix.rank_le_card_width (symplecticMatrix f)
  omega

/-- **Courtois–Meier (2003) Algebraic Immunity Ceiling (`2 * algImmunity f ≤ n + 1`):**
Every `n`-bit Boolean function `f` satisfies `algImmunity f ≤ ⌈n / 2⌉` (`2 * algImmunity f ≤ n + 1`),
proved via elementary `𝔽₂` polynomial counting + pigeonhole (`f2MonomialCoeff_of_anf_sum`). -/
theorem two_mul_algImmunity_le_add_one {n : ℕ} (f : (Fin n → Bool) → Bool) :
    2 * algImmunity f ≤ n + 1 := by
  classical
  cases n with
  | zero =>
      have hann : HasAnnihilatorOfDeg f 0 := by
        let x0 : Fin 0 → Bool := Fin.elim0
        by_cases hf : f x0 = true
        · refine ⟨fun _ => true, ⟨x0, rfl⟩, by rw [f2Degree_const], Or.inr fun x => ?_⟩
          have hx : x = x0 := funext fun i => Fin.elim0 i
          rw [hx, hf]; rfl
        · have hff : f x0 = false := Bool.eq_false_iff.mpr hf
          refine ⟨fun _ => true, ⟨x0, rfl⟩, by rw [f2Degree_const], Or.inl fun x => ?_⟩
          have hx : x = x0 := funext fun i => Fin.elim0 i
          rw [hx, hff]; rfl
      have hle : algImmunity f ≤ 0 := algImmunity_le_iff.mpr hann
      omega
  | succ n' =>
      let m := n' + 1
      let d := (m + 1) / 2
      have h2d_le : 2 * d ≤ m + 1 := by omega
      have hm_le : m ≤ 2 * d := by omega
      have hd_le : d ≤ m := by omega
      let Md : Finset (Finset (Fin m)) := Finset.univ.filter fun S => S.card ≤ d
      let Hi : Finset (Finset (Fin m)) := Finset.univ.filter fun S => ¬ (S.card ≤ d)
      have hMd_add_Hi : Md.card + Hi.card = 2 ^ m := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin m))))
          (p := fun S : Finset (Fin m) => S.card ≤ d)
        simpa [Md, Hi, Finset.card_univ, Fintype.card_finset] using h
      have hsub : Hi.image compl ⊆ Md := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        have hgt : d < S.card := Nat.lt_of_not_ge (Finset.mem_filter.mp hS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hc := Finset.card_compl S
        simp only [Fintype.card_fin] at hc
        omega
      let Sd : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < d
      have hSd_card : Sd.card = d := by
        refine (Finset.card_bij (fun (i : Fin m) _ => i.val) ?_ ?_ ?_).trans (Finset.card_range d)
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ hEq; exact Fin.ext hEq
        · intro k hk
          have hkd : k < d := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkd⟩, rfl⟩
      have hSd_mem : Sd ∈ Md := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hSd_card⟩
      have hSd_not : Sd ∉ Hi.image compl := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨S, hS, hEq⟩
        have hgt : d < S.card := Nat.lt_of_not_ge (Finset.mem_filter.mp hS).2
        have hSc : Sᶜ.card = d := by rw [hEq]; exact hSd_card
        have hc := Finset.card_compl S
        simp only [Fintype.card_fin] at hc
        omega
      have hHi_lt_Md : Hi.card < Md.card := by
        have hinj : (Hi.image compl).card = Hi.card :=
          Finset.card_image_of_injective Hi compl_injective
        rw [← hinj]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hSd_not (heq ▸ hSd_mem)⟩)
      have hpow_lt : 2 ^ n' < Md.card := by
        have hpow : 2 ^ m = 2 * 2 ^ n' := by
          show 2 ^ (n' + 1) = 2 * 2 ^ n'
          rw [pow_succ, mul_comm]
        omega
      have hexists_vanish : ∀ T : Finset (Fin m → Bool), T.card ≤ 2 ^ n' →
          ∃ g : (Fin m → Bool) → Bool, (∃ x, g x = true) ∧ f2Degree g ≤ d ∧ ∀ x ∈ T, g x = false := by
        intro T hT
        have hcard_lt : Fintype.card (T → ZMod 2) < Fintype.card (Md → ZMod 2) := by
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe]
          exact Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt hT hpow_lt)
        let ev : (Md → ZMod 2) → (T → ZMod 2) := fun c x =>
          ∑ S : Md, c S * monomialEvalZ2 S.1 x.1
        obtain ⟨c₁, c₂, hne12, heq12⟩ := Fintype.exists_ne_map_eq_of_card_lt ev hcard_lt
        let c : Finset (Fin m) → ZMod 2 := fun S =>
          if hS : S ∈ Md then c₁ ⟨S, hS⟩ - c₂ ⟨S, hS⟩ else 0
        let g : (Fin m → Bool) → Bool := fun x =>
          z2ToBool (∑ S : Finset (Fin m), c S * monomialEvalZ2 S x)
        have hcoeff : ∀ S : Finset (Fin m), f2MonomialCoeff g S = c S :=
          f2MonomialCoeff_of_anf_sum c g (fun _ => boolToZ2_z2ToBool _)
        have hnz_c : ∃ S₀ : Md, c S₀.1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne12
          funext S
          have hS0 := hall S
          simp only [c, S.2, ↓reduceDIte, sub_eq_zero] at hS0
          exact hS0
        obtain ⟨S₀, hS₀_ne⟩ := hnz_c
        refine ⟨g, ?_, ?_, ?_⟩
        · by_contra hall
          push Not at hall
          have hgf : ∀ x, g x = false := fun x => Bool.eq_false_iff.mpr (hall x)
          have hz : f2MonomialCoeff g S₀.1 = 0 := by
            unfold f2MonomialCoeff
            exact Finset.sum_eq_zero fun x _ => by simp [hgf x, boolToZ2]
          rw [hcoeff S₀.1] at hz
          exact hS₀_ne hz
        · rw [f2Degree_le_iff]
          intro S hneS
          rw [hcoeff S] at hneS
          by_cases hS : S ∈ Md
          · exact (Finset.mem_filter.mp hS).2
          · simp [c, hS] at hneS
        · intro x hx
          have hsum_eq : (∑ S : Finset (Fin m), c S * monomialEvalZ2 S x) =
              ev c₁ ⟨x, hx⟩ - ev c₂ ⟨x, hx⟩ := by
            calc (∑ S : Finset (Fin m), c S * monomialEvalZ2 S x)
                = ∑ S ∈ Md, c S * monomialEvalZ2 S x := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin m) => S ∈ Md)]
                  have hhi0 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S ∉ Md),
                      c S * monomialEvalZ2 S x) = 0 :=
                    Finset.sum_eq_zero fun S hS => by
                      have hnot : S ∉ Md := (Finset.mem_filter.mp hS).2
                      simp [c, hnot]
                  rw [hhi0, add_zero]
                  have hMd_eq : Finset.univ.filter (fun S : Finset (Fin m) => S ∈ Md) = Md := by
                    ext S; simp
                  rw [hMd_eq]
              _ = ∑ S : Md, (c₁ S - c₂ S) * monomialEvalZ2 S.1 x := by
                  rw [← Finset.sum_attach Md (fun S => c S * monomialEvalZ2 S x)]
                  refine Finset.sum_congr rfl fun S _ => by simp [c, S.2]
              _ = (∑ S : Md, c₁ S * monomialEvalZ2 S.1 x) - (∑ S : Md, c₂ S * monomialEvalZ2 S.1 x) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun S _ => sub_mul _ _ _
              _ = ev c₁ ⟨x, hx⟩ - ev c₂ ⟨x, hx⟩ := rfl
          unfold g
          rw [hsum_eq, heq12, sub_self]
          rfl
      let S1 : Finset (Fin m → Bool) := Finset.univ.filter fun x => f x = true
      let S0 : Finset (Fin m → Bool) := Finset.univ.filter fun x => ¬ (f x = true)
      have hS1_add_S0 : S1.card + S0.card = 2 ^ m := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Bool)))
          (p := fun x : Fin m → Bool => f x = true)
        simpa [S1, S0, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
      have hhalf : S1.card ≤ 2 ^ n' ∨ S0.card ≤ 2 ^ n' := by
        have hpow : 2 ^ m = 2 * 2 ^ n' := by
          show 2 ^ (n' + 1) = 2 * 2 ^ n'
          rw [pow_succ, mul_comm]
        omega
      have hann : HasAnnihilatorOfDeg f d := by
        rcases hhalf with h1 | h0
        · obtain ⟨g, hnz, hdeg_g, hvan⟩ := hexists_vanish S1 h1
          refine ⟨g, hnz, hdeg_g, Or.inl fun x => ?_⟩
          cases hfx : f x
          · simp
          · have hx : x ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
            rw [hvan x hx]; rfl
        · obtain ⟨g, hnz, hdeg_g, hvan⟩ := hexists_vanish S0 h0
          refine ⟨g, hnz, hdeg_g, Or.inr fun x => ?_⟩
          cases hfx : f x
          · have hx : x ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfx]⟩
            rw [hvan x hx]; rfl
          · simp
      have hle : algImmunity f ≤ d := algImmunity_le_iff.mpr hann
      omega

/-- **Affine-Subspace Collapse Ceiling (`isAffineOn_of_finrank_le_one`):**
EVERY Boolean function `f : (Fin n → Bool) → Bool` is affine on EVERY affine line (`finrank W ≤ 1`),
capping `mc_ge_of_no_affine_subspace` unconditionally at `d ≥ 2`, i.e., `≤ n - 1`! -/
theorem isAffineOn_of_finrank_le_one {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hdim : Module.finrank (ZMod 2) W ≤ 1) :
    IsAffineOn f x₀ W := by
  let b₀ : Fin n → Bool := z2VecToBool x₀
  by_cases h0 : Module.finrank (ZMod 2) W = 0
  · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
    refine ⟨MCAffine.constForm (f b₀), fun w hw => ?_⟩
    rw [hbot, Submodule.mem_bot] at hw
    subst hw
    simp [b₀]
  · have h1 : Module.finrank (ZMod 2) W = 1 := by omega
    have hne_bot : W ≠ ⊥ := fun h => h0 (by rw [h, finrank_bot])
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hspan_eq : Submodule.span (ZMod 2) {v} = W := by
      have hle : Submodule.span (ZMod 2) {v} ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)
      have hfr : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 1 :=
        finrank_span_singleton hv0
      exact Submodule.eq_of_le_of_finrank_eq hle (hfr.trans h1.symm)
    have hmem_cases : ∀ w ∈ W, w = 0 ∨ w = v := fun w hw => by
      rw [← hspan_eq, Submodule.mem_span_singleton] at hw
      obtain ⟨a, rfl⟩ := hw
      fin_cases a
      · left; exact zero_smul (ZMod 2) v
      · right; exact one_smul (ZMod 2) v
    have hex_i : ∃ i : Fin n, v i = 1 := by
      by_contra hall
      push Not at hall
      apply hv0; funext i
      by_cases hvi : v i = 0
      · exact hvi
      · exact absurd (z2_eq_one_of_ne_zero hvi) (hall i)
    obtain ⟨i, hvi⟩ := hex_i
    let b₁ : Fin n → Bool := z2VecToBool (x₀ + v)
    by_cases hsame : f b₀ = f b₁
    · refine ⟨MCAffine.constForm (f b₀), fun w hw => ?_⟩
      rcases hmem_cases w hw with rfl | rfl
      · simp [b₀]
      · simp [b₁, hsame]
    · let A : MCAffine n := ⟨xor (f b₀) (b₀ i), fun j => decide (j = i)⟩
      refine ⟨A, fun w hw => ?_⟩
      have hA_eval : ∀ x : Fin n → Bool, A.eval x = xor (xor (f b₀) (b₀ i)) (x i) := fun x => by
        have hz : boolToZ2 (A.eval x) = boolToZ2 (xor (xor (f b₀) (b₀ i)) (x i)) := by
          rw [MCAffine.boolToZ2_eval, boolToZ2_xor, boolToZ2_xor]
          unfold MCAffine.evalZ2 A
          rw [boolToZ2_xor]
          congr 1
          have hterm : ∀ j : Fin n, boolToZ2 (decide (j = i)) * boolToZ2 (x j) =
              if j = i then boolToZ2 (x i) else 0 := fun j => by
            by_cases hji : j = i
            · subst hji; simp [boolToZ2]
            · simp [hji, boolToZ2]
          simp_rw [hterm]
          simp
        cases h1 : A.eval x <;> cases h2 : xor (xor (f b₀) (b₀ i)) (x i) <;>
          first | rfl | (rw [h1, h2] at hz; exact absurd hz (by decide))
      rcases hmem_cases w hw with rfl | rfl
      · rw [add_zero]
        change f b₀ = A.eval b₀
        rw [hA_eval b₀]
        cases f b₀ <;> cases b₀ i <;> rfl
      · change f b₁ = A.eval b₁
        rw [hA_eval b₁]
        have hb1i : b₁ i = !(b₀ i) := by
          unfold b₁ b₀ z2VecToBool
          simp only [Pi.add_apply, hvi]
          by_cases hx0i : x₀ i = 0
          · simp [hx0i, z2ToBool]
          · simp [z2_eq_one_of_ne_zero hx0i, z2ToBool]
        rw [hb1i]
        cases hf0 : f b₀ <;> cases hf1 : f b₁ <;> cases b₀ i <;>
          first | rfl | exact absurd (hf0.trans hf1.symm) hsame

/-- **Master Single-Subspace `≤ n` Ceiling Theorem (`single_subspace_mc_barriers_le_n`):**
Every single-subspace / polynomial / algebraic-immunity `MC` lower-bound engine is unconditionally
capped at `≤ n` on `n`-bit Boolean functions (`≤ 256` on Bitcoin `secp256k1`!):
1. Degree ceiling: `f2Degree f - 1 ≤ n`
2. Symplectic-rank ceiling: `(symplecticMatrix f).rank / 2 ≤ n / 2`
3. Courtois–Meier algebraic-immunity ceiling: `2 * algImmunity f ≤ n + 1`
4. Affine-subspace collapse ceiling: every `f` is affine on every 1-dim affine line (`≤ n - 1` codim). -/
theorem single_subspace_mc_barriers_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) :
    f2Degree f - 1 ≤ n ∧
    (symplecticMatrix f).rank / 2 ≤ n / 2 ∧
    2 * algImmunity f ≤ n + 1 ∧
    (∀ (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) W ≤ 1 → IsAffineOn f x₀ W) :=
  ⟨Nat.sub_le_of_le_add ((f2Degree_le_n f).trans (Nat.le_succ n)),
   symplecticRank_half_le f,
   two_mul_algImmunity_le_add_one f,
   fun x₀ W hdim => isAffineOn_of_finrank_le_one f x₀ W hdim⟩

/-! ### 3.3 Exact Boyar–Find–Peralta Shannon Counting (`2^{n/2}` Almost-All `MC` Floor via `Compression` & `Missing Lemma #3`) -/

/-- Pad an `MCCircuit n 1` by one dummy `AND` gate without changing its Boolean function. -/
def mcCircuitPadOne {n : ℕ} (C : MCCircuit n 1) : MCCircuit n 1 :=
  ⟨C.mcSize + 1,
   C.program.gate ⟨MCAffine.constForm false, MCAffine.constForm false⟩,
   fun j => (C.outputs j).castSucc⟩

theorem mcCircuitPadOne_eval {n : ℕ} (C : MCCircuit n 1) (x : Fin n → Bool) :
    (mcCircuitPadOne C).eval x 0 = C.eval x 0 := by
  unfold mcCircuitPadOne MCCircuit.eval
  change (C.outputs 0).castSucc.eval (Fin.snoc (C.program.allWires x) _) =
    (C.outputs 0).eval (C.program.allWires x)
  exact MCAffine.eval_castSucc (C.outputs 0) (C.program.allWires x) _

/-- Pad any `MCCircuit n 1` with `C.mcSize ≤ m` to an equivalent `MCCircuit n 1` of EXACT size `m`. -/
theorem mcCircuit_pad_to_size {n m : ℕ} (C : MCCircuit n 1) (hle : C.mcSize ≤ m) :
    ∃ (P : MCProgram n m) (out : MCAffine (n + m)),
      ∀ x : Fin n → Bool, (⟨m, P, fun _ => out⟩ : MCCircuit n 1).eval x 0 = C.eval x 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  subst hd
  clear hle
  induction d with
  | zero =>
      exact ⟨C.program, C.outputs 0, fun _ => rfl⟩
  | succ d ih =>
      obtain ⟨P, out, hP⟩ := ih
      let C1 : MCCircuit n 1 := mcCircuitPadOne ⟨C.mcSize + d, P, fun _ => out⟩
      refine ⟨C1.program, C1.outputs 0, fun x => ?_⟩
      exact (mcCircuitPadOne_eval ⟨C.mcSize + d, P, fun _ => out⟩ x).trans (hP x)

/-- Canonical bit-tuple encoding of `MCAffine k`: `(const, mask)`. -/
abbrev AffCode (k : ℕ) : Type := Bool × (Fin k → Bool)

/-- Canonical bit-tuple encoding of `MCGate n g`: `(lhs, rhs)`. -/
abbrev GateCode (n g : ℕ) : Type := AffCode (n + g) × AffCode (n + g)

/-- Canonical bit-tuple encoding of `MCProgram n m`. -/
def ProgCode (n : ℕ) : ℕ → Type
  | 0 => Unit
  | g + 1 => ProgCode n g × GateCode n g

/-- Canonical bit-tuple encoding of a fixed-size `MCCircuit n 1` of size `m`. -/
abbrev CircCode (n m : ℕ) : Type := ProgCode n m × AffCode (n + m)

instance instFintypeProgCode (n : ℕ) : ∀ m : ℕ, Fintype (ProgCode n m)
  | 0 => inferInstanceAs (Fintype Unit)
  | g + 1 =>
      letI : Fintype (ProgCode n g) := instFintypeProgCode n g
      inferInstanceAs (Fintype (ProgCode n g × GateCode n g))

private def decodeAff {k : ℕ} (c : AffCode k) : MCAffine k := ⟨c.1, c.2⟩
private def encodeAff {k : ℕ} (a : MCAffine k) : AffCode k := (a.const, a.mask)

private def decodeGate {n g : ℕ} (c : GateCode n g) : MCGate n g :=
  ⟨decodeAff c.1, decodeAff c.2⟩

private def encodeGate {n g : ℕ} (G : MCGate n g) : GateCode n g :=
  (encodeAff G.lhs, encodeAff G.rhs)

private theorem decodeGate_encodeGate {n g : ℕ} (G : MCGate n g) :
    decodeGate (encodeGate G) = G := by
  cases G with
  | mk lhs rhs =>
    cases lhs; cases rhs; rfl

private def decodeProg {n : ℕ} : ∀ {m : ℕ}, ProgCode n m → MCProgram n m
  | 0, _ => .empty
  | _ + 1, (prev, gate) => (decodeProg prev).gate (decodeGate gate)

private def encodeProg {n : ℕ} : ∀ {m : ℕ}, MCProgram n m → ProgCode n m
  | 0, .empty => ()
  | _ + 1, .gate prev gate => (encodeProg prev, encodeGate gate)

private theorem decodeProg_encodeProg {n : ℕ} :
    ∀ {m : ℕ} (P : MCProgram n m), decodeProg (encodeProg P) = P
  | 0, .empty => rfl
  | _ + 1, .gate prev gate => by
      change (decodeProg (encodeProg prev)).gate (decodeGate (encodeGate gate)) = prev.gate gate
      rw [decodeProg_encodeProg prev, decodeGate_encodeGate gate]

private def decodeCirc {n m : ℕ} (c : CircCode n m) : (Fin n → Bool) → Bool :=
  fun x => (⟨m, decodeProg c.1, fun _ => decodeAff c.2⟩ : MCCircuit n 1).eval x 0

private theorem card_affCode (k : ℕ) : Fintype.card (AffCode k) = 2 ^ (k + 1) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    pow_succ, mul_comm]

private theorem card_gateCode (n g : ℕ) : Fintype.card (GateCode n g) = 2 ^ (2 * (n + g + 1)) := by
  rw [Fintype.card_prod, card_affCode, ← pow_add]
  congr 1; omega

private theorem card_progCode (n : ℕ) : ∀ m : ℕ,
    Fintype.card (ProgCode n m) = 2 ^ (m ^ 2 + 2 * m * n + m)
  | 0 => by
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, pow_zero]
      exact Fintype.card_unit
  | g + 1 => by
      have hprod : Fintype.card (ProgCode n (g + 1)) =
          Fintype.card (ProgCode n g) * Fintype.card (GateCode n g) :=
        @Fintype.card_prod (ProgCode n g) (GateCode n g) (instFintypeProgCode n g) _
      rw [hprod, card_progCode n g, card_gateCode n g, ← pow_add]
      congr 1; ring

private theorem card_circCode (n m : ℕ) :
    Fintype.card (CircCode n m) = 2 ^ (m ^ 2 + 2 * m * n + 2 * m + n + 1) := by
  rw [Fintype.card_prod, card_progCode n m, card_affCode (n + m), ← pow_add]
  congr 1; ring

/-- The finite set of all `n`-bit Boolean functions computable by an `MCCircuit n 1` with `≤ m`
`AND` gates (unlimited free `XOR`, unbounded depth). -/
noncomputable def mcEasyFuncs (n m : ℕ) : Finset ((Fin n → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun f : (Fin n → Bool) → Bool =>
    ∃ C : MCCircuit n 1, C.mcSize ≤ m ∧ ∀ x, C.eval x 0 = f x

private theorem mem_mcEasyFuncs {n m : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ mcEasyFuncs n m ↔ ∃ C : MCCircuit n 1, C.mcSize ≤ m ∧ ∀ x, C.eval x 0 = f x := by
  classical
  unfold mcEasyFuncs
  simp

/-- **Exact Boyar–Find–Peralta `MCCircuit` Counting Bound via `RhoFloor.Compression`:**
The number of `n`-bit Boolean functions computable by an `MCCircuit n 1` of size `≤ m` (with
unlimited free `XOR` and unbounded depth!) is at most `2 ^ (m ^ 2 + 2 * m * n + 2 * m + n + 1)`! -/
theorem mcCircuit_counting_bound (n m : ℕ) :
    (mcEasyFuncs n m).card ≤ 2 ^ (m ^ 2 + 2 * m * n + 2 * m + n + 1) := by
  classical
  let defaultCode : CircCode n m := (encodeProg (decodeProg (m := m) (by
    induction m with
    | zero => exact ()
    | succ g ih => exact (ih, ((false, fun _ => false), (false, fun _ => false))))),
    (false, fun _ => false))
  let enc : ((Fin n → Bool) → Bool) → CircCode n m := fun f =>
    if h : ∃ C : MCCircuit n 1, C.mcSize ≤ m ∧ ∀ x, C.eval x 0 = f x then
      let hw := mcCircuit_pad_to_size h.choose h.choose_spec.1
      (encodeProg hw.choose, encodeAff hw.choose_spec.choose)
    else defaultCode
  have hsub : mcEasyFuncs n m ⊆
      Finset.univ.filter fun f : (Fin n → Bool) → Bool => decodeCirc (enc f) = f := by
    intro f hf
    have hex : ∃ C : MCCircuit n 1, C.mcSize ≤ m ∧ ∀ x, C.eval x 0 = f x :=
      mem_mcEasyFuncs.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext x
    unfold decodeCirc enc
    simp only [hex, ↓reduceDIte, decodeProg_encodeProg]
    let hw := mcCircuit_pad_to_size hex.choose hex.choose_spec.1
    exact (hw.choose_spec.choose_spec x).trans (hex.choose_spec.2 x)
  calc (mcEasyFuncs n m).card
      ≤ (Finset.univ.filter fun f : (Fin n → Bool) → Bool => decodeCirc (enc f) = f).card :=
        Finset.card_le_card hsub
    _ ≤ Fintype.card (CircCode n m) := Compression.card_recovered_le enc decodeCirc
    _ = 2 ^ (m ^ 2 + 2 * m * n + 2 * m + n + 1) := card_circCode n m

/-- **Shannon Existence of Exponential-`MC` Boolean Functions (`exists_hard_mc_function`):**
Whenever `m ^ 2 + 2 * m * n + 2 * m + n + 1 < 2 ^ n`, there exists an `n`-bit Boolean function
requiring strictly more than `m` `AND` gates (`m < C.mcSize`). -/
theorem exists_hard_mc_function {n m : ℕ} (h : m ^ 2 + 2 * m * n + 2 * m + n + 1 < 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ∀ C : MCCircuit n 1, (∀ x, C.eval x 0 = f x) → m < C.mcSize := by
  classical
  have hlt : (mcEasyFuncs n m).card < (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
    calc (mcEasyFuncs n m).card
        ≤ 2 ^ (m ^ 2 + 2 * m * n + 2 * m + n + 1) := mcCircuit_counting_bound n m
      _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by decide) h
      _ = (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
          simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
  have hne : (Finset.univ \ mcEasyFuncs n m).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ mcEasyFuncs n m := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨f, hf⟩ := hne
  have hnot : f ∉ mcEasyFuncs n m := (Finset.mem_sdiff.mp hf).2
  refine ⟨f, fun C hC => ?_⟩
  by_contra hle
  exact hnot (mem_mcEasyFuncs.mpr ⟨C, by omega, hC⟩)

/-- **Exact Fractional Shannon Counting Bound (`almost_all_mc_fraction_bound`):**
Whenever `m ^ 2 + 2 * m * n + 2 * m + n + 1 + t ≤ 2 ^ n`, at most a `2 ^ (-t)` fraction of all
`n`-bit Boolean functions have multiplicative complexity `≤ m`. -/
theorem almost_all_mc_fraction_bound {n m t : ℕ}
    (h : m ^ 2 + 2 * m * n + 2 * m + n + 1 + t ≤ 2 ^ n) :
    2 ^ t * (mcEasyFuncs n m).card ≤ 2 ^ (2 ^ n) := by
  calc 2 ^ t * (mcEasyFuncs n m).card
      ≤ 2 ^ t * 2 ^ (m ^ 2 + 2 * m * n + 2 * m + n + 1) :=
        Nat.mul_le_mul_left _ (mcCircuit_counting_bound n m)
    _ = 2 ^ (t + (m ^ 2 + 2 * m * n + 2 * m + n + 1)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem two_mul_add_three_le_pow2 : ∀ k : ℕ, 8 ≤ k → 2 * k + 3 ≤ 2 ^ (k - 2) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => decide
  | succ d ih =>
      have h1 : 8 + (d + 1) - 2 = (8 + d - 2) + 1 := by omega
      rw [h1, pow_succ, mul_two]
      omega

/-- **Boyar–Find–Peralta `2^{n/2}` Almost-All `MC` Shannon Floor (`almost_all_mc_ge_two_pow_half`):**
For EVERY `n ≥ 16`, at most a `2 ^ (-2 ^ (n - 1))` fraction of all `n`-bit Boolean functions can be
computed with `≤ 2 ^ (n / 2 - 1)` `AND` gates (unlimited free `XOR`, unbounded depth)! -/
theorem almost_all_mc_ge_two_pow_half {n : ℕ} (hn : 16 ≤ n) :
    2 ^ (2 ^ (n - 1)) * (mcEasyFuncs n (2 ^ (n / 2 - 1))).card ≤ 2 ^ (2 ^ n) := by
  apply almost_all_mc_fraction_bound (n := n) (m := 2 ^ (n / 2 - 1)) (t := 2 ^ (n - 1))
  let k := n / 2
  have hk8 : 8 ≤ k := by omega
  have h2k_le : 2 * k ≤ n := by omega
  have hn_le : n ≤ 2 * k + 1 := by omega
  have hm_sq : (2 ^ (k - 1)) ^ 2 ≤ 2 ^ (n - 2) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2m : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rw [mul_comm, ← pow_succ]
    congr 1; omega
  have hlin : 2 * 2 ^ (k - 1) * n + 2 * 2 ^ (k - 1) + n + 1 ≤ 2 ^ (n - 2) := by
    rw [h2m]
    have hcoeff : 2 * k + 3 ≤ 2 ^ (k - 2) := two_mul_add_three_le_pow2 k hk8
    have h1 : 2 ^ k * n + 2 ^ k + n + 1 ≤ (2 * k + 3) * 2 ^ k := by
      have hpowk : 2 * k + 2 ≤ 2 ^ k := by
        have hkm : 2 ^ (k - 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hmul : 2 ^ k * n ≤ 2 ^ k * (2 * k + 1) := Nat.mul_le_mul_left _ hn_le
      nlinarith
    have h2 : (2 * k + 3) * 2 ^ k ≤ 2 ^ (k - 2) * 2 ^ k := Nat.mul_le_mul_right _ hcoeff
    have h3 : 2 ^ (k - 2) * 2 ^ k = 2 ^ (2 * k - 2) := by
      rw [← pow_add]; congr 1; omega
    have h4 : 2 ^ (2 * k - 2) ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact h1.trans (h2.trans (h3 ▸ h4))
  have hpow_n : 2 ^ (n - 2) + 2 ^ (n - 2) + 2 ^ (n - 1) = 2 ^ n := by
    have h1 : 2 ^ (n - 2) + 2 ^ (n - 2) = 2 ^ (n - 1) := by
      rw [← mul_two, ← pow_succ]; congr 1; omega
    rw [h1, ← mul_two, ← pow_succ]
    congr 1; omega
  change (2 ^ (k - 1)) ^ 2 + 2 * 2 ^ (k - 1) * n + 2 * 2 ^ (k - 1) + n + 1 + 2 ^ (n - 1) ≤ 2 ^ n
  omega

/-- **Missing Lemma #3 Gap Theorem on 256-Bit Bitcoin `secp256k1` (`secp256k1_missing_lemma_3_gap`):**
Formally diagnoses the exponential chasm on `n = 256` bits between:
1. **The Single-Subspace Ceiling (`≤ 256`):** EVERY `f : (Fin 256 → Bool) → Bool` has
   `f2Degree f - 1 ≤ 256`, `(symplecticMatrix f).rank / 2 ≤ 128`, `algImmunity f ≤ 128`, and is
   affine on every 1-dim affine line;
2. **The Boyar–Find–Peralta Shannon Reality (`> 2 ^ 127`):** at most a **`2 ^ (-2 ^ 255)`** fraction
   of all 256-bit Boolean functions have `MC ≤ 2 ^ 127` (so `> 1 - 2 ^ (-2 ^ 255)` require
   `2 ^ 127 < C.mcSize`, an exponential **`2 ^ 127` vs `256`** gap)! -/
theorem secp256k1_missing_lemma_3_gap :
    (∀ f : (Fin 256 → Bool) → Bool,
      f2Degree f - 1 ≤ 256 ∧
      (symplecticMatrix f).rank / 2 ≤ 128 ∧
      algImmunity f ≤ 128 ∧
      (∀ (x₀ : Fin 256 → ZMod 2) (W : Submodule (ZMod 2) (Fin 256 → ZMod 2)),
        Module.finrank (ZMod 2) W ≤ 1 → IsAffineOn f x₀ W)) ∧
    2 ^ (2 ^ 255) * (mcEasyFuncs 256 (2 ^ 127)).card ≤ 2 ^ (2 ^ 256) ∧
    (∃ f : (Fin 256 → Bool) → Bool, ∀ C : MCCircuit 256 1, (∀ x, C.eval x 0 = f x) → 2 ^ 127 < C.mcSize) := by
  refine ⟨fun f => ?_, ?_, ?_⟩
  · have h := single_subspace_mc_barriers_le_n f
    exact ⟨h.1, h.2.1, by omega, h.2.2.2⟩
  · have h := almost_all_mc_ge_two_pow_half (n := 256) (by decide)
    rw [show 256 - 1 = 255 from rfl, show 256 / 2 - 1 = 127 from rfl] at h
    exact h
  · apply exists_hard_mc_function (n := 256) (m := 2 ^ 127)
    have hsq : (2 ^ 127 : ℕ) ^ 2 = 2 ^ 254 := by rw [← pow_mul]
    have hmul : 2 * 2 ^ 127 * 256 + 2 * 2 ^ 127 + 256 + 1 ≤ 2 ^ 254 := by
      have h1 : 2 * 2 ^ 127 * 256 + 2 * 2 ^ 127 + 256 + 1 ≤ 1024 * 2 ^ 127 := by
        have hpos : 257 ≤ 2 ^ 127 := le_trans (by decide : 257 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by decide))
        omega
      have h2 : 1024 * 2 ^ 127 = 2 ^ 137 := by
        rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add]
      have h3 : (2 ^ 137 : ℕ) ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by decide)
      omega
    have hadd : (2 ^ 254 : ℕ) + 2 ^ 254 = 2 ^ 255 := by rw [← mul_two, ← pow_succ]
    have hlt : (2 ^ 255 : ℕ) < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega

end RhoFloor.BeyondDegreeMCFloor


