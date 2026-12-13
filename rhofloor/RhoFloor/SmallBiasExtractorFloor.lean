module

public import RhoFloor.SubmodularEntropyFloor
public import RhoFloor.GoldreichLevin
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small-Bias Sample Spaces (`AGHP`), Vazirani XOR Lemma, `k`-Wise Independence, Leftover Hash Lemma & Bitcoin `secp256k1` Extraction Floors

This module formalizes four pillars of pseudorandomness and information-theoretic randomness
extraction over finite probability distributions (`SubmodularEntropyFloor.FinDist`), and
instantiates them directly on Bitcoin's `secp256k1` prime-order subgroup:

1. **Part 1 — `ε`-Biased Sample Spaces, Vazirani XOR Lemma & Exact `k`-Wise Independence:**
   * Walsh–Fourier expectations `fourierExp`, biases `fourierBias`, and `IsEpsBiased` /
     `IsEpsBiasedSpace` on `Cube n := Fin n → Bool`.
   * Exact real Parseval identity `finDist_walsh_parseval` and centered Parseval identity
     `finDist_centered_parseval`.
   * **Vazirani XOR Lemma (`vazirani_xor_lemma`)**: every `ε`-biased distribution on `Cube n`
     has total variation distance at most `(1 / 2) · √(2^n - 1) · ε` from uniform; every
     `k`-coordinate projection (`vazirani_proj_almost_kWise`, `vazirani_finset_proj_almost_kWise`)
     is within `(1 / 2) · √(2^k - 1) · ε ≤ (1 / 2) · √(2^k) · ε` of uniform.
   * **Exact `k`-Wise Independence (`IsKWiseIndep`)**: full Fourier characterization
     `kWiseIndep_iff_fourierBias_zero` (exact `k`-wise independence on `Cube n` holds if and only
     if every mask of Hamming weight `1 ≤ |α| ≤ k` has zero Fourier bias), and explicit
     Vandermonde / Lagrange polynomial evaluation `kWiseIndep_poly_eval` over any finite field `F`
     (specialized to `ZMod q` with sample-space size `q^k` and to binary bits over `GF(2^r)`).

2. **Part 2 — Explicit Alon–Goldreich–Håstad–Peralta (`AGHP` 1992) `ε`-Biased Sample Spaces & Two-Sided Size Vise:**
   * Explicit `AGHP` polynomial-evaluation / inner-product construction `aghpGen r n` over
     `GF2 r := GaloisField 2 r` with seed space `GF2 r × GF2 r` of exact size `2^(2r)` (`2r` bits).
   * Exact bias theorem `aghp_poly_isEpsBiased`: every nonzero mask `α ∈ Cube n` has
     `fourierBias ≤ (n - 1) / 2^r` (by root counting of `P_α(X) = ∑_{i : α i} X^i ∈ 𝔽_{2^r}[X]`),
     with explicit seed-size corollary `aghp_explicit_seed_size` (`|Ω| ≤ 4 · ((n - 1) / ε)²`).
   * **Two-sided size lower bounds**:
     - Linear-algebraic rank floor `epsBiased_support_ge_n` (`n ≤ |support D|` whenever `ε < 1`).
     - Parseval / Welch floor `epsBiased_welch_lower` (`2^n / (1 + (2^n - 1) ε²) ≤ |support D|`)
       and `epsBiased_welch_n_lower` (`n / (1 + n ε²) ≤ |support D|`).
     - Alon symmetric-tensor Welch floor `epsBiased_alon_sym_welch_lower`:
       `2^n ≤ Nat.choose (|support D| + k - 1) k · (1 + (2^n - 1) ε^(2k))` for every `k ≥ 1`.

3. **Part 3 — Min-Entropy, Collision Probability, 2-Universal Hashing & Leftover Hash Lemma (ILL 1989):**
   * Min-entropy `HasMinEntropy D k`, collision probability `collProb D`, upper bound
     `collProb_le_of_hasMinEntropy`, and Shannon-entropy bridge `minEntropy_le_shannonEntropy`
     (`k ≤ SubmodularEntropyFloor.shannonEntropy D`).
   * 2-Universal hash families `IsTwoUniversal` with explicit `r`-bit-seed construction
     `gf2Hash r m` over `GF2 r` (`gf2Hash_isTwoUniversal`) and Goldreich–Levin inner-product
     1-bit family `glInnerProdHash` (`glInnerProdHash_isTwoUniversal`).
   * **Leftover Hash Lemma (`leftover_hash_lemma_collProb`, `leftover_hash_lemma`)**:
     `TV((S, H S X), (U_S, U_m)) ≤ (1 / 2) · √(2^m · collProb X) ≤ (1 / 2) · 2^((m - k) / 2)`.
   * Strong seeded `(k, ε)`-extractors `IsStrongExtractor`, explicit `m = k - 2 ⌈log₂(1/(2ε))⌉`
     instantiation `gf2EmbedHash_isStrongExtractor_eps`, unconditional zero-seed impossibility
     `no_seedless_extractor` / `no_seedless_extractor_cube` / `strongExtractor_requires_seed`,
     and output-length ceiling `strongExtractor_output_ceiling`.

4. **Part 4 — Concrete Bitcoin `secp256k1` Small-Bias, Min-Entropy & Seeded Extraction Floors:**
   * `secp256k1_aghp_small_bias_256`: explicit `272`-bit-seed (`r = 136`) `2⁻¹²⁸`-biased generator
     over `{0, 1}²⁵⁶` whose every `k`-bit projection is within `2^(k/2 - 129)` of uniform.
   * `secp256k1_pubkey_minEntropy` (`collProb = 1 / n < 2⁻²⁵⁵`, `HasMinEntropy > 255`) and
     `secp256k1_xCoord_minEntropy` (`collProb ≤ 2 / n < 2⁻²⁵⁴`, `HasMinEntropy > 254`).
   * `secp256k1_lhl_extract_128_bits`, `secp256k1_lhl_extract_xCoord_128_bits`,
     `secp256k1_adversarial_source_extract`, and `secp256k1_gl_seeded_extract`: extracting `128`
     provably near-uniform bits (`TV < 2⁻⁶⁴ < 2⁻⁶³`) from a uniform `secp256k1` public key or
     even just its compressed `x`-coordinate, plus arbitrary `k`-min-entropy key sources and
     Goldreich–Levin seeded 1-bit extraction (`TV < 2⁻¹²⁸`).
   * `secp256k1_no_seedless_extractor`: unconditional impossibility of deterministic 0-seed
     extraction (`TV = 1 / 2`) across `(n - 1) / 2`-sized (`> 254`-bit min-entropy) key subsets
     of `Secp256k1.Subgroup`.
-/

@[expose] public section
noncomputable section

namespace RhoFloor.SmallBiasExtractorFloor

open RhoFloor.SubmodularEntropyFloor
open RhoFloor.GoldreichLevin
open RhoFloor.CircuitDefs
open RhoFloor.Secp256k1
open scoped BigOperators

/-! ## Section 0 — Finite Distribution Toolkit: Expectations, Total Variation & Collision Probability -/

/-- The `n`-dimensional Boolean cube `{0, 1}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The all-`false` (`0`) vector in `Cube n`. -/
def zeroCube (n : ℕ) : Cube n := fun _ => false

/-- Hamming weight (number of `true` coordinates) of a Boolean vector. -/
def hammingWeight {n : ℕ} (α : Cube n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => α i = true).card

theorem hammingWeight_eq_zero_iff {n : ℕ} (α : Cube n) :
    hammingWeight α = 0 ↔ α = zeroCube n := by
  unfold hammingWeight zeroCube
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    have hi := h (Finset.mem_univ i)
    cases hα : α i <;> simp_all
  · rintro rfl i _
    simp

theorem hammingWeight_pos_iff {n : ℕ} (α : Cube n) :
    0 < hammingWeight α ↔ α ≠ zeroCube n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, hammingWeight_eq_zero_iff]

/-- Extensionality for `SubmodularEntropyFloor.FinDist`. -/
theorem finDist_ext {α : Type*} [Fintype α] {D₁ D₂ : FinDist α} (h : ∀ x, D₁.p x = D₂.p x) :
    D₁ = D₂ := by
  cases D₁
  cases D₂
  congr
  funext x
  exact h x

/-- Expectation `𝔼_{x ~ D}[f x]` of a real-valued function under a finite distribution `D`. -/
def expect {α : Type*} [Fintype α] (D : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, D.p x * f x

theorem expect_const {α : Type*} [Fintype α] (D : FinDist α) (c : ℝ) :
    expect D (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, D.sum_eq_one, one_mul]

theorem expect_map {Ω α : Type*} [Fintype Ω] [Fintype α] (D : FinDist Ω) (X : Ω → α)
    (f : α → ℝ) :
    expect (D.map X) f = expect D (fun w => f (X w)) := by
  classical
  unfold expect FinDist.map
  simp only [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp

@[simp] theorem finDist_map_p {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (D : FinDist Ω) (X : Ω → α) (x : α) :
    (D.map X).p x = ∑ w ∈ Finset.univ.filter (fun w => X w = x), D.p w := by
  unfold FinDist.map
  dsimp only
  congr 1
  ext w
  simp

@[simp] theorem uniform_p (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    (uniform α).p x = (Fintype.card α : ℝ)⁻¹ := rfl

theorem finDist_map_comp {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (D : FinDist Ω) (f : Ω → α) (g : α → β) :
    (D.map f).map g = D.map (g ∘ f) := by
  classical
  apply finDist_ext
  intro b
  simp only [finDist_map_p, Function.comp_apply, Finset.sum_filter]
  have hpull : ∀ a : α,
      (if g a = b then ∑ w : Ω, if f w = a then D.p w else 0 else 0) =
        ∑ w : Ω, if g a = b ∧ f w = a then D.p w else 0 := by
    intro a
    by_cases h : g a = b <;> simp [h]
  simp_rw [hpull]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (f w)]
  · simp
  · intro a _ hne
    have hne' : f w ≠ a := Ne.symm hne
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_univ (f w)) hnot

/-- Distribution induced by sampling `ω` uniformly from a finite nonempty seed space `Ω` and
applying `G : Ω → α`. -/
def sampleDist {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] (G : Ω → α) : FinDist α :=
  (uniform Ω).map G

theorem sampleDist_p {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [DecidableEq α]
    (G : Ω → α) (x : α) :
    (sampleDist G).p x =
      ((Finset.univ.filter fun ω : Ω => G ω = x).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold sampleDist
  rw [finDist_map_p]
  simp only [uniform_p, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem expect_sampleDist {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α]
    (G : Ω → α) (f : α → ℝ) :
    expect (sampleDist G) f = (∑ ω : Ω, f (G ω)) / (Fintype.card Ω : ℝ) := by
  unfold sampleDist
  rw [expect_map]
  unfold expect uniform
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- Uniform distribution over a nonempty finite subset `S ⊆ α`. -/
def uniformSubset {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    FinDist α where
  p x := if x ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    simp [hpos]

@[simp] theorem uniformSubset_p {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (x : α) :
    (uniformSubset S hS).p x = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := rfl

/-- Independent product distribution `μ × ν` on `α × β`. -/
def prodDist {α β : Type*} [Fintype α] [Fintype β] (μ : FinDist α) (ν : FinDist β) :
    FinDist (α × β) where
  p z := μ.p z.1 * ν.p z.2
  nonneg z := mul_nonneg (μ.nonneg z.1) (ν.nonneg z.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

@[simp] theorem prodDist_p {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (z : α × β) :
    (prodDist μ ν).p z = μ.p z.1 * ν.p z.2 := rfl

theorem uniform_prod_eq (α β : Type*) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    prodDist (uniform α) (uniform β) = uniform (α × β) := by
  apply finDist_ext
  intro z
  simp [Fintype.card_prod, mul_comm]

/-- Total variation distance `TV(D₁, D₂) = (1 / 2) ∑_x |D₁(x) - D₂(x)|`. -/
def tvDist {α : Type*} [Fintype α] (D₁ D₂ : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |D₁.p x - D₂.p x|

theorem tvDist_nonneg {α : Type*} [Fintype α] (D₁ D₂ : FinDist α) :
    0 ≤ tvDist D₁ D₂ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tvDist_symm {α : Type*} [Fintype α] (D₁ D₂ : FinDist α) :
    tvDist D₁ D₂ = tvDist D₂ D₁ := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

theorem tvDist_eq_zero_iff {α : Type*} [Fintype α] (D₁ D₂ : FinDist α) :
    tvDist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  unfold tvDist
  constructor
  · intro h
    have hsum : ∑ x : α, |D₁.p x - D₂.p x| = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (D₁.p x - D₂.p x))).mp hsum
    apply finDist_ext
    intro x
    exact sub_eq_zero.mp (abs_eq_zero.mp (hall x (Finset.mem_univ x)))
  · rintro rfl
    simp

theorem tvDist_triangle {α : Type*} [Fintype α] (D₁ D₂ D₃ : FinDist α) :
    tvDist D₁ D₃ ≤ tvDist D₁ D₂ + tvDist D₂ D₃ := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum fun x _ => abs_sub_le (D₁.p x) (D₂.p x) (D₃.p x)

/-- Data processing inequality for total variation distance: applying any deterministic function
cannot increase total variation distance. -/
theorem tvDist_map_le {α β : Type*} [Fintype α] [Fintype β]
    (D₁ D₂ : FinDist α) (f : α → β) :
    tvDist (D₁.map f) (D₂.map f) ≤ tvDist D₁ D₂ := by
  classical
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ y : β, |(D₁.map f).p y - (D₂.map f).p y|
      = ∑ y : β, |∑ x ∈ Finset.univ.filter (fun x => f x = y), (D₁.p x - D₂.p x)| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [FinDist.map, Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => f x = y), |D₁.p x - D₂.p x| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |D₁.p x - D₂.p x| := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        simp

/-- Distinguishing-event bound: for every event `A ⊆ α`, `|Pr_{D₁}[A] - Pr_{D₂}[A]| ≤ TV(D₁, D₂)`. -/
theorem prob_event_sub_le_tvDist {α : Type*} [Fintype α] (D₁ D₂ : FinDist α) (A : Finset α) :
    |∑ x ∈ A, D₁.p x - ∑ x ∈ A, D₂.p x| ≤ tvDist D₁ D₂ := by
  classical
  have hcompl :
      (∑ x ∈ A, (D₁.p x - D₂.p x)) + ∑ x ∈ Aᶜ, (D₁.p x - D₂.p x) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, D₁.sum_eq_one, D₂.sum_eq_one, sub_self]
  have h1 : |∑ x ∈ A, (D₁.p x - D₂.p x)| ≤ ∑ x ∈ A, |D₁.p x - D₂.p x| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ A, (D₁.p x - D₂.p x)| ≤ ∑ x ∈ Aᶜ, |D₁.p x - D₂.p x| := by
    have heq : ∑ x ∈ A, (D₁.p x - D₂.p x) = -(∑ x ∈ Aᶜ, (D₁.p x - D₂.p x)) := by linarith
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hadd :
      2 * |∑ x ∈ A, (D₁.p x - D₂.p x)| ≤ ∑ x : α, |D₁.p x - D₂.p x| := by
    have hsplit :
        ∑ x ∈ A, |D₁.p x - D₂.p x| + ∑ x ∈ Aᶜ, |D₁.p x - D₂.p x| =
          ∑ x : α, |D₁.p x - D₂.p x| :=
      Finset.sum_add_sum_compl A _
    linarith
  rw [← Finset.sum_sub_distrib]
  unfold tvDist
  linarith

/-- Collision probability `CP(D) = ∑_x D(x)² = Pr_{x, x' ~ D}[x = x']`. -/
def collProb {α : Type*} [Fintype α] (D : FinDist α) : ℝ :=
  ∑ x : α, (D.p x) ^ 2

theorem collProb_nonneg {α : Type*} [Fintype α] (D : FinDist α) : 0 ≤ collProb D :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem collProb_le_max {α : Type*} [Fintype α] (D : FinDist α) {M : ℝ}
    (hM : ∀ x : α, D.p x ≤ M) :
    collProb D ≤ M := by
  unfold collProb
  calc ∑ x : α, (D.p x) ^ 2
      = ∑ x : α, D.p x * D.p x := Finset.sum_congr rfl fun x _ => sq (D.p x)
    _ ≤ ∑ x : α, D.p x * M := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hM x) (D.nonneg x)
    _ = (∑ x : α, D.p x) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [D.sum_eq_one, one_mul]

/-- Support-size Cauchy–Schwarz lower bound: `1 ≤ |support D| · CP(D)`. -/
theorem one_le_support_mul_collProb {α : Type*} [Fintype α] (D : FinDist α) :
    1 ≤ ((support D).card : ℝ) * collProb D := by
  classical
  have hsum_supp : ∑ x ∈ support D, D.p x = 1 := by
    rw [← D.sum_eq_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (D.nonneg x)
  have hsq_supp : ∑ x ∈ support D, (D.p x) ^ 2 = collProb D := by
    unfold collProb
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    have h0 : D.p x = 0 := le_antisymm hx (D.nonneg x)
    simp [h0]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (support D) (fun _ => (1 : ℝ)) (fun x => D.p x)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_supp, hsq_supp] at hcs
  linarith

/-- Support of any finite distribution is nonempty. -/
theorem support_nonempty {α : Type*} [Fintype α] (D : FinDist α) : (support D).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h1 := one_le_support_mul_collProb D
  rw [hemp] at h1
  norm_num at h1

/-- Cauchy–Schwarz `L₁`-to-`L₂` bound on total variation distance. -/
theorem tvDist_l2_bound {α : Type*} [Fintype α] (D₁ D₂ : FinDist α) :
    tvDist D₁ D₂ ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card α : ℝ) * ∑ x : α, (D₁.p x - D₂.p x) ^ 2) := by
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun _ => (1 : ℝ)) (fun x => |D₁.p x - D₂.p x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hnonneg : 0 ≤ ∑ x : α, |D₁.p x - D₂.p x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hcs

/-- Exact `L₂` distance from uniform in terms of collision probability. -/
theorem l2_uniform_eq_collProb {α : Type*} [Fintype α] [Nonempty α] (D : FinDist α) :
    ∑ x : α, (D.p x - (uniform α).p x) ^ 2 = collProb D - (Fintype.card α : ℝ)⁻¹ := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∀ x : α,
      (D.p x - (uniform α).p x) ^ 2 =
        (D.p x) ^ 2 - 2 * (Fintype.card α : ℝ)⁻¹ * D.p x + ((Fintype.card α : ℝ)⁻¹) ^ 2 := by
    intro x
    simp only [uniform]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    D.sum_eq_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold collProb
  field_simp [hcard]
  ring

/-- Universal `L₁`-to-`L₂` uniformity bound via collision probability:
`TV(D, U_α) ≤ (1 / 2) · √(|α| · CP(D) - 1)`. -/
theorem tvDist_uniform_l2_bound {α : Type*} [Fintype α] [Nonempty α] (D : FinDist α) :
    tvDist D (uniform α) ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card α : ℝ) * collProb D - 1) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := tvDist_l2_bound D (uniform α)
  rw [l2_uniform_eq_collProb D] at h
  have hrw : (Fintype.card α : ℝ) * (collProb D - (Fintype.card α : ℝ)⁻¹) =
      (Fintype.card α : ℝ) * collProb D - 1 := by
    field_simp [hcard]
  rwa [hrw] at h

/-- Any surjective additive homomorphism between finite additive groups pushes the uniform
distribution forward to the exact uniform distribution. -/
theorem surjective_addMonoidHom_sampleDist_eq_uniform
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    (φ : V →+ W) (hφ : Function.Surjective φ) :
    sampleDist φ = uniform W := by
  classical
  have hfiber_card : ∀ w : W,
      (Finset.univ.filter fun v : V => φ v = w).card =
        (Finset.univ.filter fun v : V => φ v = 0).card := by
    intro w
    obtain ⟨v₀, rfl⟩ := hφ w
    refine Finset.card_bij (fun v _ => v - v₀) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [map_sub, hv, sub_self]
    · intro v₁ _ v₂ _ heq
      exact sub_left_inj.mp heq
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨u + v₀, ?_, add_sub_cancel_right u v₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hu, zero_add]
  have htotal :
      Fintype.card W * (Finset.univ.filter fun v : V => φ v = 0).card = Fintype.card V := by
    have hpart :
        ∑ w : W, (Finset.univ.filter fun v : V => φ v = w).card = Fintype.card V := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := φ) (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset W))
        (fun _ _ => Finset.mem_univ _)).symm
    simp_rw [hfiber_card] at hpart
    simpa [Finset.sum_const, smul_eq_mul] using hpart
  have hcardV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardW : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htotalR :
      (Fintype.card W : ℝ) * ((Finset.univ.filter fun v : V => φ v = 0).card : ℝ) =
        (Fintype.card V : ℝ) := by
    exact_mod_cast htotal
  apply finDist_ext
  intro w
  rw [sampleDist_p, hfiber_card w]
  unfold uniform
  rw [div_eq_iff hcardV]
  field_simp [hcardW]
  linarith

/-! ## Part 1 — `ε`-Biased Sample Spaces, Vazirani XOR Lemma & Exact `k`-Wise Independence -/

/-- Real-valued Walsh–Hadamard character `χ_α(x) = (-1)^{⟨α, x⟩}` reusing `GoldreichLevin.walshChar`. -/
def walshCharR {n : ℕ} (α x : Cube n) : ℝ :=
  (GoldreichLevin.walshChar α x : ℝ)

theorem walshCharR_zero_left {n : ℕ} (x : Cube n) : walshCharR (zeroCube n) x = 1 := by
  unfold walshCharR zeroCube
  rw [GoldreichLevin.walshChar_zero_left]
  norm_num

theorem walshCharR_sq {n : ℕ} (α x : Cube n) : (walshCharR α x) ^ 2 = 1 := by
  unfold walshCharR
  exact_mod_cast GoldreichLevin.walshChar_sq α x

theorem walshCharR_mul_left {n : ℕ} (α β x : Cube n) :
    walshCharR α x * walshCharR β x = walshCharR (vecXor α β) x := by
  unfold walshCharR vecXor
  exact_mod_cast GoldreichLevin.walshChar_mul_left α β x

theorem sum_walshCharR {n : ℕ} (α : Cube n) :
    ∑ x : Cube n, walshCharR α x = if α = zeroCube n then (2 : ℝ) ^ n else 0 := by
  unfold walshCharR zeroCube
  have h := GoldreichLevin.sum_walshChar α
  have hcast : ((∑ x : Cube n, GoldreichLevin.walshChar α x : ℤ) : ℝ) =
      ((if α = fun _ => false then (2 : ℤ) ^ n else 0 : ℤ) : ℝ) := by
    exact congrArg (Int.cast (R := ℝ)) h
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

theorem walshCharR_orthogonality_left {n : ℕ} (x y : Cube n) :
    ∑ α : Cube n, walshCharR α x * walshCharR α y = if x = y then (2 : ℝ) ^ n else 0 := by
  unfold walshCharR
  have h := GoldreichLevin.walshChar_orthogonality_left x y
  have hcast : ((∑ α : Cube n, GoldreichLevin.walshChar α x * GoldreichLevin.walshChar α y : ℤ) : ℝ) =
      ((if x = y then (2 : ℤ) ^ n else 0 : ℤ) : ℝ) := by
    exact congrArg (Int.cast (R := ℝ)) h
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

/-- Signed Walsh–Fourier expectation `𝔼_{x ~ D}[(-1)^{⟨α, x⟩}]`. -/
def fourierExp {n : ℕ} (D : FinDist (Cube n)) (α : Cube n) : ℝ :=
  expect D (walshCharR α)

/-- Walsh–Fourier bias `|𝔼_{x ~ D}[(-1)^{⟨α, x⟩}]|`. -/
def fourierBias {n : ℕ} (D : FinDist (Cube n)) (α : Cube n) : ℝ :=
  |fourierExp D α|

theorem fourierExp_zero {n : ℕ} (D : FinDist (Cube n)) :
    fourierExp D (zeroCube n) = 1 := by
  unfold fourierExp
  have h : walshCharR (zeroCube n) = fun _ => (1 : ℝ) := funext walshCharR_zero_left
  rw [h]
  exact expect_const D 1

theorem fourierBias_nonneg {n : ℕ} (D : FinDist (Cube n)) (α : Cube n) :
    0 ≤ fourierBias D α :=
  abs_nonneg _

theorem fourierExp_uniform {n : ℕ} (α : Cube n) :
    fourierExp (uniform (Cube n)) α = if α = zeroCube n then 1 else 0 := by
  unfold fourierExp expect uniform
  rw [← Finset.mul_sum, sum_walshCharR]
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Cube]
  rw [hcard]
  split_ifs
  · have hpos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    exact inv_mul_cancel₀ hpos
  · simp

/-- A distribution `D` on `Cube n` is `ε`-biased if `0 ≤ ε` and every nonzero parity mask `α ≠ 0`
has `fourierBias D α ≤ ε`. -/
def IsEpsBiased {n : ℕ} (D : FinDist (Cube n)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ α : Cube n, α ≠ zeroCube n → fourierBias D α ≤ ε

/-- A finite sample-space generator `G : Ω → Cube n` is `ε`-biased if its induced sample
distribution `sampleDist G` is `ε`-biased. -/
def IsEpsBiasedSpace {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (G : Ω → Cube n) (ε : ℝ) : Prop :=
  IsEpsBiased (sampleDist G) ε

theorem IsEpsBiased.mono {n : ℕ} {D : FinDist (Cube n)} {ε₁ ε₂ : ℝ}
    (h : IsEpsBiased D ε₁) (hle : ε₁ ≤ ε₂) :
    IsEpsBiased D ε₂ :=
  ⟨h.1.trans hle, fun α hα => (h.2 α hα).trans hle⟩

/-- **Exact Parseval Identity for Distributions on `Cube n`:**
`∑_α (𝔼_D[χ_α])² = 2^n · CP(D)`. -/
theorem finDist_walsh_parseval {n : ℕ} (D : FinDist (Cube n)) :
    ∑ α : Cube n, (fourierExp D α) ^ 2 = (2 : ℝ) ^ n * collProb D := by
  unfold fourierExp expect collProb
  calc ∑ α : Cube n, (∑ x : Cube n, D.p x * walshCharR α x) ^ 2
      = ∑ α : Cube n, ∑ x : Cube n, ∑ y : Cube n,
          (D.p x * D.p y) * (walshCharR α x * walshCharR α y) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x : Cube n, ∑ α : Cube n, ∑ y : Cube n,
          (D.p x * D.p y) * (walshCharR α x * walshCharR α y) := Finset.sum_comm
    _ = ∑ x : Cube n, ∑ y : Cube n, ∑ α : Cube n,
          (D.p x * D.p y) * (walshCharR α x * walshCharR α y) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Cube n, ∑ y : Cube n,
          (D.p x * D.p y) * (∑ α : Cube n, walshCharR α x * walshCharR α y) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = ∑ x : Cube n, ∑ y : Cube n,
          (D.p x * D.p y) * (if x = y then (2 : ℝ) ^ n else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [walshCharR_orthogonality_left]
    _ = ∑ x : Cube n, (D.p x * D.p x) * (2 : ℝ) ^ n := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [Finset.sum_ite_eq]
    _ = (2 : ℝ) ^ n * ∑ x : Cube n, (D.p x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring

/-- **Centered Parseval Identity:**
`2^n · ∑_x (D(x) - 2⁻ⁿ)² = ∑_{α ≠ 0} (fourierBias D α)²`. -/
theorem finDist_centered_parseval {n : ℕ} (D : FinDist (Cube n)) :
    (2 : ℝ) ^ n * ∑ x : Cube n, (D.p x - (uniform (Cube n)).p x) ^ 2 =
      ∑ α ∈ Finset.univ.erase (zeroCube n), (fourierBias D α) ^ 2 := by
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by simp [Cube]
  have hpos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [l2_uniform_eq_collProb, hcard]
  have hsplit :
      ∑ α : Cube n, (fourierExp D α) ^ 2 =
        1 + ∑ α ∈ Finset.univ.erase (zeroCube n), (fourierBias D α) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun α => (fourierExp D α) ^ 2)
      (Finset.mem_univ (zeroCube n)), fourierExp_zero, one_pow]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold fourierBias
    exact (sq_abs _).symm
  have hp := finDist_walsh_parseval D
  rw [hsplit] at hp
  have hmul : (2 : ℝ) ^ n * (collProb D - ((2 : ℝ) ^ n)⁻¹) = (2 : ℝ) ^ n * collProb D - 1 := by
    field_simp [hpos]
  linarith

/-- Sharp `L₂` Fourier upper bound on total variation distance from uniform. -/
theorem tvDist_uniform_le_l2_fourier {n : ℕ} (D : FinDist (Cube n)) :
    tvDist D (uniform (Cube n)) ≤
      (1 / 2 : ℝ) * Real.sqrt (∑ α ∈ Finset.univ.erase (zeroCube n), (fourierBias D α) ^ 2) := by
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by simp [Cube]
  have h := tvDist_l2_bound D (uniform (Cube n))
  rw [hcard, finDist_centered_parseval] at h
  exact h

/-- **Vazirani XOR Lemma:**
Every `ε`-biased distribution `D` on `Cube n` has total variation distance at most
`(1 / 2) · √(2^n - 1) · ε` from the uniform distribution on `Cube n`. -/
theorem vazirani_xor_lemma {n : ℕ} {D : FinDist (Cube n)} {ε : ℝ}
    (hD : IsEpsBiased D ε) :
    tvDist D (uniform (Cube n)) ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n - 1) * ε := by
  have hsum :
      ∑ α ∈ Finset.univ.erase (zeroCube n), (fourierBias D α) ^ 2 ≤
        ((2 : ℝ) ^ n - 1) * ε ^ 2 := by
    have hle :
        ∑ α ∈ Finset.univ.erase (zeroCube n), (fourierBias D α) ^ 2 ≤
          ∑ _α ∈ Finset.univ.erase (zeroCube n), ε ^ 2 := by
      refine Finset.sum_le_sum fun α hα => ?_
      have hne : α ≠ zeroCube n := Finset.ne_of_mem_erase hα
      exact pow_le_pow_left₀ (fourierBias_nonneg D α) (hD.2 α hne) 2
    have hcard_erase :
        ((Finset.univ.erase (zeroCube n)).card : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card (Cube n) := Fintype.card_pos
      rw [Nat.cast_sub hpos]
      simp [Cube]
    simpa [Finset.sum_const, nsmul_eq_mul, hcard_erase] using hle
  have hnonneg : 0 ≤ (2 : ℝ) ^ n - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  calc tvDist D (uniform (Cube n))
      ≤ (1 / 2 : ℝ) * Real.sqrt (∑ α ∈ Finset.univ.erase (zeroCube n), (fourierBias D α) ^ 2) :=
        tvDist_uniform_le_l2_fourier D
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (by norm_num)
    _ = (1 / 2 : ℝ) * (Real.sqrt ((2 : ℝ) ^ n - 1) * Real.sqrt (ε ^ 2)) := by
        rw [Real.sqrt_mul hnonneg]
    _ = (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n - 1) * ε := by
        rw [Real.sqrt_sq hD.1]
        ring

/-- Projection of `Cube n` onto `k` distinct coordinates specified by an embedding `ι : Fin k ↪ Fin n`. -/
def projCube {n k : ℕ} (ι : Fin k ↪ Fin n) (x : Cube n) : Cube k :=
  fun j => x (ι j)

/-- Lift a parity mask `β : Cube k` along `ι : Fin k ↪ Fin n` to `Cube n` (zero outside `range ι`). -/
def liftMask {n k : ℕ} (ι : Fin k ↪ Fin n) (β : Cube k) : Cube n := by
  classical
  exact fun i => if h : ∃ j : Fin k, ι j = i then β h.choose else false

private theorem liftMask_apply_emb {n k : ℕ} (ι : Fin k ↪ Fin n) (β : Cube k) (j : Fin k) :
    liftMask ι β (ι j) = β j := by
  classical
  unfold liftMask
  have hex : ∃ j' : Fin k, ι j' = ι j := ⟨j, rfl⟩
  rw [dite_eq_left hex]
  congr 1
  exact ι.injective hex.choose_spec

private theorem liftMask_apply_not_mem {n k : ℕ} (ι : Fin k ↪ Fin n) (β : Cube k) {i : Fin n}
    (hi : ∀ j : Fin k, ι j ≠ i) :
    liftMask ι β i = false := by
  classical
  unfold liftMask
  have hnot : ¬ ∃ j : Fin k, ι j = i := by
    rintro ⟨j, hj⟩
    exact hi j hj
  rw [dite_eq_right hnot]

private theorem walshCharR_projCube {n k : ℕ} (ι : Fin k ↪ Fin n) (β : Cube k) (x : Cube n) :
    walshCharR β (projCube ι x) = walshCharR (liftMask ι β) x := by
  unfold walshCharR
  congr 1
  rw [GoldreichLevin.walshChar_eq_prod, GoldreichLevin.walshChar_eq_prod]
  have hsub :
      (Finset.univ.image (fun j : Fin k => ι j)) ⊆ (Finset.univ : Finset (Fin n)) :=
    Finset.subset_univ _
  symm
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun j₁ _ j₂ _ h => ι.injective h)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [liftMask_apply_emb]
    rfl
  · intro i _ hi
    have hno : ∀ j : Fin k, ι j ≠ i := fun j hj =>
      hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    rw [liftMask_apply_not_mem ι β hno]
    simp

private theorem liftMask_ne_zero {n k : ℕ} (ι : Fin k ↪ Fin n) {β : Cube k}
    (hβ : β ≠ zeroCube k) :
    liftMask ι β ≠ zeroCube n := by
  intro h0
  apply hβ
  funext j
  have hj := congrFun h0 (ι j)
  rwa [liftMask_apply_emb] at hj

private theorem hammingWeight_liftMask {n k : ℕ} (ι : Fin k ↪ Fin n) (β : Cube k) :
    hammingWeight (liftMask ι β) = hammingWeight β := by
  unfold hammingWeight
  refine Finset.card_bij (fun i _ => (by
    classical
    have hex : ∃ j : Fin k, ι j = i := by
      by_contra hno
      push Not at hno
      have hfalse := liftMask_apply_not_mem ι β hno
      simp_all
    exact hex.choose)) ?_ ?_ ?_
  · intro i hi
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hex : ∃ j : Fin k, ι j = i := by
      by_contra hno
      push Not at hno
      have hf := liftMask_apply_not_mem ι β hno
      rw [hf] at hi
      cases hi
    have hspec := hex.choose_spec
    rw [← liftMask_apply_emb ι β hex.choose, hspec]
    exact hi
  · intro i₁ hi₁ i₂ hi₂ heq
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hex₁ : ∃ j : Fin k, ι j = i₁ := by
      by_contra hno; push Not at hno; rw [liftMask_apply_not_mem ι β hno] at hi₁; cases hi₁
    have hex₂ : ∃ j : Fin k, ι j = i₂ := by
      by_contra hno; push Not at hno; rw [liftMask_apply_not_mem ι β hno] at hi₂; cases hi₂
    calc i₁ = ι hex₁.choose := hex₁.choose_spec.symm
      _ = ι hex₂.choose := congrArg ι heq
      _ = i₂ := hex₂.choose_spec
  · intro j hj
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨ι j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, liftMask_apply_emb, hj]
    · have hex : ∃ j' : Fin k, ι j' = ι j := ⟨j, rfl⟩
      exact ι.injective hex.choose_spec

theorem fourierExp_projCube {n k : ℕ} (D : FinDist (Cube n)) (ι : Fin k ↪ Fin n) (β : Cube k) :
    fourierExp (D.map (projCube ι)) β = fourierExp D (liftMask ι β) := by
  unfold fourierExp
  rw [expect_map]
  unfold expect
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [walshCharR_projCube]

/-- Any `k`-coordinate projection of an `ε`-biased distribution remains `ε`-biased. -/
theorem projCube_isEpsBiased {n k : ℕ} {D : FinDist (Cube n)} {ε : ℝ}
    (hD : IsEpsBiased D ε) (ι : Fin k ↪ Fin n) :
    IsEpsBiased (D.map (projCube ι)) ε := by
  refine ⟨hD.1, fun β hβ => ?_⟩
  unfold fourierBias
  rw [fourierExp_projCube]
  exact hD.2 (liftMask ι β) (liftMask_ne_zero ι hβ)

/-- **Almost `k`-Wise Independence of `ε`-Biased Spaces (Sharp Form):**
Every `k`-coordinate projection of an `ε`-biased distribution is within
`(1 / 2) · √(2^k - 1) · ε` of the uniform distribution on `Cube k`. -/
theorem vazirani_proj_almost_kWise {n k : ℕ} {D : FinDist (Cube n)} {ε : ℝ}
    (hD : IsEpsBiased D ε) (ι : Fin k ↪ Fin n) :
    tvDist (D.map (projCube ι)) (uniform (Cube k)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ k - 1) * ε :=
  vazirani_xor_lemma (projCube_isEpsBiased hD ι)

/-- Classic `(k, (1/2) √(2^k) ε)`-almost `k`-wise independence corollary. -/
theorem vazirani_proj_almost_kWise_sqrt {n k : ℕ} {D : FinDist (Cube n)} {ε : ℝ}
    (hD : IsEpsBiased D ε) (ι : Fin k ↪ Fin n) :
    tvDist (D.map (projCube ι)) (uniform (Cube k)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ k) * ε := by
  have h := vazirani_proj_almost_kWise hD ι
  have hsqrt : Real.sqrt ((2 : ℝ) ^ k - 1) ≤ Real.sqrt ((2 : ℝ) ^ k) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul :
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ k - 1) * ε ≤
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ k) * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hD.1
  exact h.trans hmul

/-- Projection of `Cube n` onto the ordered coordinates of a `Finset (Fin n)`. -/
def projFinset {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : Cube S.card :=
  projCube (S.orderEmbOfFin rfl).toEmbedding x

/-- Finset-indexed form of almost `k`-wise independence: for every `S : Finset (Fin n)`,
`TV(D|_S, U_{|S|}) ≤ (1 / 2) · √(2^{|S|}) · ε`. -/
theorem vazirani_finset_proj_almost_kWise {n : ℕ} {D : FinDist (Cube n)} {ε : ℝ}
    (hD : IsEpsBiased D ε) (S : Finset (Fin n)) :
    tvDist (D.map (projFinset S)) (uniform (Cube S.card)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ S.card) * ε :=
  vazirani_proj_almost_kWise_sqrt hD (S.orderEmbOfFin rfl).toEmbedding

/-! ### Exact `k`-Wise Independence & Vandermonde / Polynomial Evaluation Construction -/

/-- Exact `k`-wise independence: every projection onto `m ≤ k` distinct coordinates is
exactly uniform on `Fin m → α`. -/
def IsKWiseIndep {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (D : FinDist (Fin n → α)) (k : ℕ) : Prop :=
  ∀ (m : ℕ), m ≤ k → ∀ (ι : Fin m ↪ Fin n),
    D.map (fun x (j : Fin m) => x (ι j)) = uniform (Fin m → α)

/-- Exact `k`-wise independence implies zero Fourier bias on all masks of Hamming weight
`1 ≤ |α| ≤ k`. -/
theorem kWiseIndep_fourierBias_zero {n k : ℕ} {D : FinDist (Cube n)}
    (hD : IsKWiseIndep D k) {α : Cube n}
    (h1 : 1 ≤ hammingWeight α) (hk : hammingWeight α ≤ k) :
    fourierBias D α = 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => α i = true
  have hScard : S.card = hammingWeight α := rfl
  let ι : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
  let allOnes : Cube S.card := fun _ => true
  have hlift : liftMask ι allOnes = α := by
    funext i
    by_cases hi : α i = true
    · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hrange : i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem
      obtain ⟨j, hj⟩ := hrange
      have hιj : ι j = i := hj
      rw [← hιj, liftMask_apply_emb, hιj, hi]
    · have hnot : ∀ j : Fin S.card, ι j ≠ i := by
        intro j hj
        have hmem : ι j ∈ S := Finset.orderEmbOfFin_mem S rfl j
        rw [hj] at hmem
        exact hi (Finset.mem_filter.mp hmem).2
      rw [liftMask_apply_not_mem ι allOnes hnot]
      cases hα : α i
      · rfl
      · exact absurd hα hi
  have hallNe : allOnes ≠ zeroCube S.card := by
    intro h0
    have hpos : 0 < S.card := by omega
    have hval := congrFun h0 ⟨0, hpos⟩
    simp [allOnes, zeroCube] at hval
  unfold fourierBias
  rw [← hlift, ← fourierExp_projCube]
  have hunif : D.map (projCube ι) = uniform (Cube S.card) := hD S.card (by omega) ι
  rw [hunif, fourierExp_uniform, ite_eq_right hallNe, abs_zero]

/-- **Full Fourier Characterization of Exact `k`-Wise Independence on `Cube n`:**
`D` is `k`-wise independent if and only if every mask of Hamming weight `1 ≤ |α| ≤ k` has
zero Fourier bias. -/
theorem kWiseIndep_iff_fourierBias_zero {n k : ℕ} (D : FinDist (Cube n)) :
    IsKWiseIndep D k ↔
      ∀ α : Cube n, 1 ≤ hammingWeight α → hammingWeight α ≤ k → fourierBias D α = 0 := by
  constructor
  · intro hD α h1 hk
    exact kWiseIndep_fourierBias_zero hD h1 hk
  · intro hbias m hm ι
    have hzero : IsEpsBiased (D.map (projCube ι)) 0 := by
      refine ⟨le_rfl, fun β hβ => ?_⟩
      unfold fourierBias
      rw [fourierExp_projCube]
      have hpos : 1 ≤ hammingWeight (liftMask ι β) := by
        rw [hammingWeight_liftMask]
        exact (hammingWeight_pos_iff β).mpr hβ
      have hle : hammingWeight (liftMask ι β) ≤ k := by
        rw [hammingWeight_liftMask]
        have hcard : hammingWeight β ≤ m := by
          unfold hammingWeight
          calc (Finset.univ.filter fun i : Fin m => β i = true).card
              ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
            _ = m := Fintype.card_fin m
        exact hcard.trans hm
      exact le_of_eq (hbias (liftMask ι β) hpos hle)
    have htv := vazirani_xor_lemma hzero
    rw [mul_zero] at htv
    exact (tvDist_eq_zero_iff _ _).mp (le_antisymm htv (tvDist_nonneg _ _))

/-- Evaluation of the degree-`< k` polynomial `∑_{j < k} c_j X^j` at `n` distinct points
`pts : Fin n ↪ F`. -/
def polyEvalTuple {F : Type*} [CommRing F] {n k : ℕ} (pts : Fin n ↪ F)
    (c : Fin k → F) : Fin n → F :=
  fun i => ∑ j : Fin k, c j * (pts i) ^ (j : ℕ)

/-- Lagrange interpolation surjectivity: for any `m ≤ k` distinct points `pts ∘ ι` in a field `F`,
the evaluation map `(Fin k → F) →+ (Fin m → F)` is surjective. -/
private theorem polyEval_proj_surjective {F : Type*} [Field F] {n k m : ℕ}
    (hm : m ≤ k) (pts : Fin n ↪ F) (ι : Fin m ↪ Fin n) :
    Function.Surjective (fun (c : Fin k → F) (a : Fin m) => polyEvalTuple pts c (ι a)) := by
  classical
  intro v
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨0, ?_⟩
    funext a
    exact Fin.elim0 a
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hk_pos : 0 < k := lt_of_lt_of_le hm_pos hm
    let x : Fin m → F := fun a => pts (ι a)
    have hx_inj : Function.Injective x := pts.injective.comp ι.injective
    let L : Fin m → Polynomial F := fun a =>
      ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b))
    have hL_deg : ∀ a : Fin m, (L a).natDegree ≤ m - 1 := by
      intro a
      calc (L a).natDegree
          ≤ ∑ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ = ∑ _b ∈ Finset.univ.erase a, 1 :=
            Finset.sum_congr rfl fun b _ => Polynomial.natDegree_X_sub_C (x b)
        _ = (Finset.univ.erase a).card := by simp
        _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hL_self_ne : ∀ a : Fin m, (L a).eval (x a) ≠ 0 := by
      intro a
      rw [Polynomial.eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro b hb
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hb).symm (hx_inj heq))
    have hL_other : ∀ a b : Fin m, b ≠ a → (L a).eval (x b) = 0 := by
      intro a b hba
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
      simp
    let P : Polynomial F :=
      ∑ a : Fin m, Polynomial.C (v a * ((L a).eval (x a))⁻¹) * L a
    have hP_deg : P.natDegree < k := by
      have hle : P.natDegree ≤ m - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun a _ => ?_⟩
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hL_deg a)
      omega
    refine ⟨fun j => P.coeff j.val, ?_⟩
    funext a
    change ∑ j : Fin k, P.coeff j.val * (x a) ^ (j : ℕ) = v a
    rw [Fin.sum_univ_eq_sum_range (fun j => P.coeff j * (x a) ^ j),
      ← Polynomial.eval_eq_sum_range' hP_deg (x a)]
    change (Polynomial.evalRingHom (x a)) P = v a
    simp only [P, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [Finset.sum_eq_single a]
    · rw [mul_assoc, inv_mul_cancel₀ (hL_self_ne a), mul_one]
    · intro b _ hba
      rw [hL_other b a hba.symm, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha

/-- **Exact `k`-Wise Independence via Vandermonde / Reed–Solomon Polynomial Evaluation:**
Evaluating a uniform random polynomial of degree `< k` over any finite field `F` at `n` distinct
points yields an exact `k`-wise independent distribution with sample-space size `|F|^k`. -/
theorem kWiseIndep_poly_eval {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (pts : Fin n ↪ F) :
    IsKWiseIndep (sampleDist (polyEvalTuple (k := k) pts)) k := by
  intro m hm ι
  unfold sampleDist
  rw [finDist_map_comp]
  let φ : (Fin k → F) →+ (Fin m → F) :=
    { toFun := fun c a => polyEvalTuple pts c (ι a)
      map_zero' := by funext a; simp [polyEvalTuple]
      map_add' := fun c₁ c₂ => by
        funext a
        simp only [polyEvalTuple, Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  exact surjective_addMonoidHom_sampleDist_eq_uniform φ (polyEval_proj_surjective hm pts ι)

/-- Sample-space cardinality of the degree-`< k` polynomial family over `F`: exact `|F|^k`. -/
theorem kWiseIndep_poly_eval_card {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    Fintype.card (Fin k → F) = (Fintype.card F) ^ k := by
  simp

/-- Explicit `k`-wise independent distribution over `ZMod q` (prime `q`, `n ≤ q`) of sample-space
size `q^k`. -/
def zmodPolyPts (q n : ℕ) [Fact q.Prime] (hn : n ≤ q) : Fin n ↪ ZMod q :=
  (Fin.castLEEmb hn).trans (ZMod.finEquiv q).toEquiv.toEmbedding

theorem kWiseIndep_zmod_poly_eval (q n k : ℕ) [Fact q.Prime] (hn : n ≤ q) :
    IsKWiseIndep (sampleDist (polyEvalTuple (k := k) (zmodPolyPts q n hn))) k ∧
      Fintype.card (Fin k → ZMod q) = q ^ k := by
  refine ⟨kWiseIndep_poly_eval (zmodPolyPts q n hn), ?_⟩
  rw [kWiseIndep_poly_eval_card, ZMod.card]

/-! ## Part 2 — Explicit `AGHP` (1992) `ε`-Biased Sample Spaces & Two-Sided Size Vise -/

/-- The finite field `𝔽_{2^r}` (`GaloisField 2 r`). -/
abbrev GF2 (r : ℕ) := GaloisField 2 r

instance instFintypeGF2 (r : ℕ) : Fintype (GF2 r) :=
  Fintype.ofFinite (GF2 r)

theorem card_gf2 (r : ℕ) (hr : 1 ≤ r) : Fintype.card (GF2 r) = 2 ^ r := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 r (by omega)]

/-- The `𝔽_2`-dimension of `GF2 r` is exactly `r` for all `r ≥ 1`. -/
theorem finrank_gf2 (r : ℕ) (hr : 1 ≤ r) : Module.finrank (ZMod 2) (GF2 r) = r := by
  have h1 : Fintype.card (GF2 r) = (Fintype.card (ZMod 2)) ^ Module.finrank (ZMod 2) (GF2 r) :=
    Module.card_eq_pow_finrank (K := ZMod 2) (V := GF2 r)
  rw [card_gf2 r hr, ZMod.card] at h1
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1).symm

/-- An explicit `Fin r`-indexed `ZMod 2`-basis of `GF2 r`. -/
def gf2Basis (r : ℕ) (hr : 1 ≤ r) : Module.Basis (Fin r) (ZMod 2) (GF2 r) :=
  (Module.finBasis (ZMod 2) (GF2 r)).reindex (finCongr (finrank_gf2 r hr))

/-- Coordinate-`0` `ZMod 2`-linear bit extraction functional on `GF2 r`. -/
def gf2Bit (r : ℕ) (hr : 1 ≤ r) : GF2 r →ₗ[ZMod 2] ZMod 2 :=
  (gf2Basis r hr).coord ⟨0, hr⟩

theorem gf2Bit_exists_one (r : ℕ) (hr : 1 ≤ r) : ∃ u : GF2 r, gf2Bit r hr u = 1 := by
  refine ⟨gf2Basis r hr ⟨0, hr⟩, ?_⟩
  change (gf2Basis r hr).repr (gf2Basis r hr ⟨0, hr⟩) ⟨0, hr⟩ = 1
  rw [(gf2Basis r hr).repr_self]
  simp

/-- Additive `±1` character on `GF2 r` induced by `gf2Bit`. -/
def gf2Sign (r : ℕ) (hr : 1 ≤ r) (z : GF2 r) : ℝ :=
  if gf2Bit r hr z = 0 then 1 else -1

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

private theorem gf2Sign_zero (r : ℕ) (hr : 1 ≤ r) : gf2Sign r hr 0 = 1 := by
  simp [gf2Sign]

private theorem gf2Sign_add (r : ℕ) (hr : 1 ≤ r) (z₁ z₂ : GF2 r) :
    gf2Sign r hr (z₁ + z₂) = gf2Sign r hr z₁ * gf2Sign r hr z₂ := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one (gf2Bit r hr z₁) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (gf2Bit r hr z₂) with h2 | h2 <;>
    simp [gf2Sign, map_add, h1, h2, h11, h10]

private theorem gf2Sign_finset_sum {ι : Type*} (r : ℕ) (hr : 1 ≤ r)
    (s : Finset ι) (f : ι → GF2 r) :
    ∏ i ∈ s, gf2Sign r hr (f i) = gf2Sign r hr (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gf2Sign_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, gf2Sign_add]

private theorem gf2Sign_sum_mul (r : ℕ) (hr : 1 ≤ r) (y : GF2 r) :
    open Classical in
    ∑ b : GF2 r, gf2Sign r hr (b * y) = if y = 0 then (2 : ℝ) ^ r else 0 := by
  classical
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, gf2Sign_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ↓reduceIte, card_gf2 r hr, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hy, ↓reduceIte]
    obtain ⟨u₀, hu₀⟩ := gf2Bit_exists_one r hr
    let b₀ : GF2 r := u₀ * y⁻¹
    have hsign_u₀ : gf2Sign r hr u₀ = -1 := by
      unfold gf2Sign
      rw [hu₀]
      simp
    have hshift :
        ∑ b : GF2 r, gf2Sign r hr (b * y) = -(∑ b : GF2 r, gf2Sign r hr (b * y)) := by
      calc ∑ b : GF2 r, gf2Sign r hr (b * y)
          = ∑ b : GF2 r, gf2Sign r hr ((b + b₀) * y) :=
            (Equiv.sum_comp (Equiv.addRight b₀) _).symm
        _ = ∑ b : GF2 r, gf2Sign r hr (b * y + u₀) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            congr 1
            simp only [b₀, add_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one]
        _ = ∑ b : GF2 r, gf2Sign r hr (b * y) * (-1) := by
            refine Finset.sum_congr rfl fun b _ => by rw [gf2Sign_add, hsign_u₀]
        _ = -(∑ b : GF2 r, gf2Sign r hr (b * y)) := by
            rw [← Finset.sum_mul]; ring
    linarith

/-- Seed space `𝔽_{2^r} × 𝔽_{2^r}` for the AGHP polynomial-evaluation `ε`-biased space (`2r` bits). -/
abbrev AGHPSeed (r : ℕ) := GF2 r × GF2 r

theorem card_aghpSeed (r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (AGHPSeed r) = 2 ^ (2 * r) := by
  rw [Fintype.card_prod, card_gf2 r hr, ← pow_add, two_mul]

/-- **Explicit Alon–Goldreich–Håstad–Peralta (`AGHP` 1992) Polynomial-Evaluation `ε`-Biased Space:**
Given seed `(a, b) ∈ 𝔽_{2^r} × 𝔽_{2^r}`, output the `n`-bit vector
`x_i = gf2Bit(b · a^i)` for `i = 0, ..., n - 1`. -/
def aghpGen (r n : ℕ) (hr : 1 ≤ r) (seed : AGHPSeed r) : Cube n :=
  fun i => decide (gf2Bit r hr (seed.2 * seed.1 ^ (i : ℕ)) = 1)

private theorem aghp_walshCharR (r n : ℕ) (hr : 1 ≤ r) (α : Cube n) (a b : GF2 r) :
    walshCharR α (aghpGen r n hr (a, b)) =
      gf2Sign r hr (b * ∑ i ∈ Finset.univ.filter (fun i : Fin n => α i = true), a ^ (i : ℕ)) := by
  unfold walshCharR
  rw [GoldreichLevin.walshChar_eq_prod]
  push_cast
  have hterm : ∀ i : Fin n,
      (if α i && aghpGen r n hr (a, b) i then (-1 : ℝ) else 1) =
        if α i = true then gf2Sign r hr (b * a ^ (i : ℕ)) else 1 := by
    intro i
    cases hα : α i
    · simp
    · simp only [Bool.true_and, ↓reduceIte, aghpGen, gf2Sign]
      rcases zmod2_eq_zero_or_one (gf2Bit r hr (b * a ^ (i : ℕ))) with h0 | h1
      · simp [h0]
      · simp [h1]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, gf2Sign_finset_sum, ← Finset.mul_sum]

/-- **AGHP (1992) Exact Bias Theorem:**
For every `r ≥ 1` and `n : ℕ`, `aghpGen r n hr` is `((n - 1) / 2^r)`-biased over `Cube n`,
using only `2r` random bits (sample-space size `2^(2r)`). -/
theorem aghp_poly_isEpsBiased (r n : ℕ) (hr : 1 ≤ r) :
    IsEpsBiasedSpace (aghpGen r n hr) (((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ r) := by
  classical
  refine ⟨by positivity, fun α hα => ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => α i = true
  have hSne : S.Nonempty := Finset.card_pos.mp ((hammingWeight_pos_iff α).mpr hα)
  have hn_pos : 1 ≤ n := by
    obtain ⟨i₀, _⟩ := hSne
    exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt i₀.isLt)
  let P : Polynomial (GF2 r) := ∑ i ∈ S, Polynomial.X ^ (i : ℕ)
  have hP_eval : ∀ a : GF2 r, P.eval a = ∑ i ∈ S, a ^ (i : ℕ) := by
    intro a
    change (Polynomial.evalRingHom a) P = ∑ i ∈ S, a ^ (i : ℕ)
    simp [P, map_sum]
  have hP_ne : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hSne
    intro hP0
    have hc : P.coeff i₀.val = 1 := by
      change (Polynomial.lcoeff (GF2 r) i₀.val) P = 1
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        have hval : i₀.val ≠ i.val := fun h => hne (Fin.ext h.symm)
        simp [hval]
      · intro hnot
        exact absurd hi₀ hnot
    rw [hP0, Polynomial.coeff_zero] at hc
    exact zero_ne_one hc
  have hP_deg : P.natDegree ≤ n - 1 := by
    refine (Polynomial.natDegree_sum_le S (fun i : Fin n => (Polynomial.X : Polynomial (GF2 r)) ^ (i : ℕ))).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    dsimp only [Function.comp_apply]
    rw [Polynomial.natDegree_X_pow]
    omega
  have hexp :
      fourierExp (sampleDist (aghpGen r n hr)) α =
        ((Finset.univ.filter fun a : GF2 r => P.eval a = 0).card : ℝ) / (2 : ℝ) ^ r := by
    unfold fourierExp
    rw [expect_sampleDist, card_aghpSeed r hr, Fintype.sum_prod_type]
    have hsum :
        ∑ a : GF2 r, ∑ b : GF2 r, walshCharR α (aghpGen r n hr (a, b)) =
          ((Finset.univ.filter fun a : GF2 r => P.eval a = 0).card : ℝ) * (2 : ℝ) ^ r := by
      have hrew : ∀ a b : GF2 r,
          walshCharR α (aghpGen r n hr (a, b)) = gf2Sign r hr (b * P.eval a) := fun a b => by
        rw [aghp_walshCharR, hP_eval]
      simp_rw [hrew, gf2Sign_sum_mul]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have h2r : ((2 : ℝ) ^ r) ≠ 0 := by positivity
    have hpow : ((2 ^ (2 * r) : ℕ) : ℝ) = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by
      push_cast
      rw [two_mul, pow_add]
    rw [hpow]
    field_simp [h2r]
  have hroots : (Finset.univ.filter fun a : GF2 r => P.eval a = 0).card ≤ n - 1 := by
    have hsub :
        (Finset.univ.filter fun a : GF2 r => P.eval a = 0) ⊆ P.roots.toFinset := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ha)
    exact (Finset.card_le_card hsub).trans <|
      (Multiset.toFinset_card_le _).trans <|
      (Polynomial.card_roots' P).trans hP_deg
  unfold fourierBias
  rw [hexp, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hroots) (by positivity)

/-- **AGHP Explicit Seed-Length & Size-Optimality Corollary:**
For every `n ≥ 2` and inverse-bias parameter `M ≥ 1` (`ε = 1 / M`), setting
`r = max 1 (Nat.clog 2 ((n - 1) * M))` produces an explicit `(1 / M)`-biased space over `Cube n`
of cardinality `2^(2r) ≤ 4 · ((n - 1) · M)²` (seed length `2 ⌈log₂((n - 1) / ε)⌉` bits). -/
theorem aghp_explicit_seed_size (n M : ℕ) (hn : 2 ≤ n) (hM : 1 ≤ M) :
    let r := max 1 (Nat.clog 2 ((n - 1) * M))
    IsEpsBiasedSpace (aghpGen r n (le_max_left 1 _)) (1 / (M : ℝ)) ∧
      Fintype.card (AGHPSeed r) = 2 ^ (2 * r) ∧
      Fintype.card (AGHPSeed r) ≤ 4 * ((n - 1) * M) ^ 2 := by
  intro r
  have hr : 1 ≤ r := le_max_left 1 _
  have hprod_pos : 1 ≤ (n - 1) * M := Nat.mul_pos (by omega) (by omega)
  have hle_pow : (n - 1) * M ≤ 2 ^ r := by
    calc (n - 1) * M ≤ 2 ^ Nat.clog 2 ((n - 1) * M) := Nat.le_pow_clog (by decide) _
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hbias : ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ r ≤ 1 / (M : ℝ) := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    rw [div_le_div_iff₀ h2pos hMpos, one_mul]
    exact_mod_cast hle_pow
  have hpow_le : 2 ^ r ≤ 2 * ((n - 1) * M) := by
    by_cases hc : Nat.clog 2 ((n - 1) * M) = 0
    · have hr1 : r = 1 := by simp [r, hc]
      rw [hr1]
      omega
    · have hpos_c : 0 < Nat.clog 2 ((n - 1) * M) := Nat.pos_of_ne_zero hc
      have hr_eq : r = Nat.clog 2 ((n - 1) * M) := max_eq_right (by omega)
      rw [hr_eq]
      have hnotle : ¬ Nat.clog 2 ((n - 1) * M) ≤ Nat.clog 2 ((n - 1) * M) - 1 := by omega
      have hlt : 2 ^ (Nat.clog 2 ((n - 1) * M) - 1) < (n - 1) * M := by
        by_contra hge
        exact hnotle ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (not_lt.mp hge))
      have h2 : 2 ^ Nat.clog 2 ((n - 1) * M) = 2 * 2 ^ (Nat.clog 2 ((n - 1) * M) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos_c]
      omega
  refine ⟨(aghp_poly_isEpsBiased r n hr).mono hbias, card_aghpSeed r hr, ?_⟩
  rw [card_aghpSeed r hr, two_mul, pow_add]
  have hsq : 2 ^ r * 2 ^ r ≤ (2 * ((n - 1) * M)) * (2 * ((n - 1) * M)) :=
    Nat.mul_le_mul hpow_le hpow_le
  linarith

/-- Explicit almost `k`-wise independence of `aghpGen r n hr` on any `k` coordinates. -/
theorem aghp_almost_kWise (r n k : ℕ) (hr : 1 ≤ r) (ι : Fin k ↪ Fin n) :
    tvDist ((sampleDist (aghpGen r n hr)).map (projCube ι)) (uniform (Cube k)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ k - 1) * (((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ r) :=
  vazirani_proj_almost_kWise (aghp_poly_isEpsBiased r n hr) ι

/-- Explicit binary `k`-wise independent generator over `Cube n` using degree-`< k` polynomials
over `GF2 r` (`n ≤ 2^r`, seed size `2^(r * k)`). -/
def gf2PolyBits (r n k : ℕ) (hr : 1 ≤ r) (hn : n ≤ 2 ^ r) (c : Fin k → GF2 r) : Cube n :=
  let emb : Fin n ↪ GF2 r :=
    (Fin.castLEEmb hn).trans (Fintype.equivFinOfCardEq (card_gf2 r hr)).symm.toEmbedding
  fun i => decide (gf2Bit r hr (polyEvalTuple emb c i) = 1)

theorem kWiseIndep_gf2_bits (r n k : ℕ) (hr : 1 ≤ r) (hn : n ≤ 2 ^ r) :
    IsKWiseIndep (sampleDist (gf2PolyBits r n k hr hn)) k ∧
      Fintype.card (Fin k → GF2 r) = 2 ^ (r * k) := by
  let emb : Fin n ↪ GF2 r :=
    (Fin.castLEEmb hn).trans (Fintype.equivFinOfCardEq (card_gf2 r hr)).symm.toEmbedding
  constructor
  · intro m hm ι
    unfold sampleDist
    rw [finDist_map_comp]
    -- Transport through the bijection `ZMod 2 ≃ Bool` via `fun b => decide (b = 1)`
    let eBool : (Fin m → ZMod 2) ≃ Cube m :=
      Equiv.piCongrRight fun _ =>
        { toFun := fun z => decide (z = 1)
          invFun := fun b => if b then 1 else 0
          left_inv := fun z => by rcases zmod2_eq_zero_or_one z with rfl | rfl <;> rfl
          right_inv := fun b => by cases b <;> rfl }
    let φ : (Fin k → GF2 r) →+ (Fin m → ZMod 2) :=
      { toFun := fun c j => gf2Bit r hr (polyEvalTuple emb c (ι j))
        map_zero' := by funext j; simp [polyEvalTuple]
        map_add' := fun c₁ c₂ => by
          funext j
          simp only [polyEvalTuple, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add] }
    have hφ_surj : Function.Surjective φ := by
      intro w
      obtain ⟨u₀, hu₀⟩ := gf2Bit_exists_one r hr
      let v : Fin m → GF2 r := fun j => if w j = 1 then u₀ else 0
      obtain ⟨c, hc⟩ := polyEval_proj_surjective hm emb ι v
      refine ⟨c, ?_⟩
      funext j
      change gf2Bit r hr (polyEvalTuple emb c (ι j)) = w j
      have hcj : polyEvalTuple emb c (ι j) = v j := congrFun hc j
      rw [hcj]
      dsimp only [v]
      rcases zmod2_eq_zero_or_one (w j) with h0 | h1
      · simp [h0]
      · simp [h1, hu₀]
    have hcomp :
        ((fun x (j : Fin m) => x (ι j)) ∘ gf2PolyBits r n k hr hn) = eBool ∘ φ := by
      funext c j
      rfl
    rw [hcomp, ← finDist_map_comp]
    have hU : (uniform (Fin k → GF2 r)).map φ = uniform (Fin m → ZMod 2) :=
      surjective_addMonoidHom_sampleDist_eq_uniform φ hφ_surj
    rw [hU]
    apply finDist_ext
    intro y
    classical
    rw [finDist_map_p, uniform_p]
    have hfilt :
        Finset.univ.filter (fun z : Fin m → ZMod 2 => eBool z = y) = {eBool.symm y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (eBool.eq_symm_apply).symm
    rw [hfilt, Finset.sum_singleton, uniform_p, Fintype.card_congr eBool]
  · rw [kWiseIndep_poly_eval_card, card_gf2 r hr, ← pow_mul]

/-! ### Two-Sided Size Vise — Lower Bounds on `ε`-Biased Sample Space Size -/

/-- **Linear-Algebraic Rank Lower Bound (`ε < 1`):**
Every `ε`-biased distribution on `Cube n` with `ε < 1` must have support size at least `n`.
Proof: if `|support D| < n`, the `𝔽_2`-linear map `α ↦ (⟨α, x⟩)_{x ∈ support D}` has a nonzero
kernel vector `α ≠ 0`, forcing `fourierBias D α = 1 > ε`. -/
theorem epsBiased_support_ge_n {n : ℕ} {D : FinDist (Cube n)} {ε : ℝ}
    (hD : IsEpsBiased D ε) (hε : ε < 1) :
    n ≤ (support D).card := by
  classical
  by_contra hlt
  push Not at hlt
  let S := support D
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun a x => ∑ i : Fin n, a i * (if x.1 i then 1 else 0)
      map_add' := fun a b => by
        funext x
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fin_fun (ZMod 2)] at hrn
    have hrange : Module.finrank (ZMod 2) (LinearMap.range L) ≤ S.card := by
      calc Module.finrank (ZMod 2) (LinearMap.range L)
          ≤ Module.finrank (ZMod 2) (S → ZMod 2) := Submodule.finrank_le _
        _ = Fintype.card S := Module.finrank_fintype_fun_eq_card (ZMod 2)
        _ = S.card := Fintype.card_coe S
    have hSlt : S.card < n := hlt
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let α : Cube n := fun i => decide (a i = 1)
  have hα_ne : α ≠ zeroCube n := by
    intro h0
    apply ha_ne
    funext i
    have hi := congrFun h0 i
    simp only [α, zeroCube, decide_eq_false_iff_not] at hi
    rcases zmod2_eq_zero_or_one (a i) with h0 | h1
    · exact h0
    · exact absurd h1 hi
  have hpar : ∀ x ∈ S, walshCharR α x = 1 := by
    intro x hx
    have hLx : ∑ i : Fin n, a i * (if x i then 1 else 0) = 0 :=
      congrFun (LinearMap.mem_ker.mp ha_ker) ⟨x, hx⟩
    have hcnt :
        (((Finset.univ.filter fun i : Fin n => α i && x i).card : ℕ) : ZMod 2) = 0 := by
      have hterm : ∀ i : Fin n,
          (if α i && x i then (1 : ZMod 2) else 0) = a i * (if x i then 1 else 0) := by
        intro i
        dsimp only [α]
        rcases zmod2_eq_zero_or_one (a i) with h | h <;> cases x i <;> simp [h]
      calc (((Finset.univ.filter fun i : Fin n => α i && x i).card : ℕ) : ZMod 2)
          = ∑ i : Fin n, if α i && x i then (1 : ZMod 2) else 0 := by
            simp
        _ = ∑ i : Fin n, a i * (if x i then 1 else 0) := Finset.sum_congr rfl fun i _ => hterm i
        _ = 0 := hLx
    have hdvd : 2 ∣ (Finset.univ.filter fun i : Fin n => α i && x i).card :=
      (ZMod.natCast_eq_zero_iff _ 2).mp hcnt
    have hmod : (Finset.univ.filter fun i : Fin n => α i && x i).card % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd hdvd
    unfold walshCharR GoldreichLevin.walshChar GoldreichLevin.innerProdMod2
    rw [hmod]
    norm_num
  have hexp1 : fourierExp D α = 1 := by
    unfold fourierExp expect
    calc ∑ x : Cube n, D.p x * walshCharR α x
        = ∑ x : Cube n, D.p x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ S
          · rw [hpar x hx, mul_one]
          · simp only [S, support, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
            have h0 : D.p x = 0 := le_antisymm hx (D.nonneg x)
            simp [h0]
      _ = 1 := D.sum_eq_one
  have hbias1 : fourierBias D α = 1 := by
    unfold fourierBias
    rw [hexp1]
    norm_num
  have hle := hD.2 α hα_ne
  linarith

/-- **Parseval / Welch Lower Bound on `ε`-Biased Support Size:**
`2^n ≤ |support D| · (1 + (2^n - 1) · ε²)`. -/
theorem epsBiased_welch_lower {n : ℕ} {D : FinDist (Cube n)} {ε : ℝ}
    (hD : IsEpsBiased D ε) :
    (2 : ℝ) ^ n ≤ ((support D).card : ℝ) * (1 + ((2 : ℝ) ^ n - 1) * ε ^ 2) := by
  have hparseval := finDist_walsh_parseval D
  have hsplit :
      ∑ α : Cube n, (fourierExp D α) ^ 2 ≤ 1 + ((2 : ℝ) ^ n - 1) * ε ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun α => (fourierExp D α) ^ 2)
      (Finset.mem_univ (zeroCube n)), fourierExp_zero, one_pow]
    refine add_le_add le_rfl ?_
    have hle :
        ∑ α ∈ Finset.univ.erase (zeroCube n), (fourierExp D α) ^ 2 ≤
          ∑ _α ∈ Finset.univ.erase (zeroCube n), ε ^ 2 := by
      refine Finset.sum_le_sum fun α hα => ?_
      have hne : α ≠ zeroCube n := Finset.ne_of_mem_erase hα
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD.2 α hne) 2
    have hcard_erase :
        ((Finset.univ.erase (zeroCube n)).card : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card (Cube n) := Fintype.card_pos
      rw [Nat.cast_sub hpos]
      simp [Cube]
    simpa [Finset.sum_const, nsmul_eq_mul, hcard_erase] using hle
  have hcp := one_le_support_mul_collProb D
  have h2cp : (2 : ℝ) ^ n * collProb D ≤ 1 + ((2 : ℝ) ^ n - 1) * ε ^ 2 := by
    linarith
  have hsupp_nonneg : (0 : ℝ) ≤ (support D).card := Nat.cast_nonneg _
  calc (2 : ℝ) ^ n
      = (2 : ℝ) ^ n * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ n * (((support D).card : ℝ) * collProb D) :=
        mul_le_mul_of_nonneg_left hcp (by positivity)
    _ = ((support D).card : ℝ) * ((2 : ℝ) ^ n * collProb D) := by ring
    _ ≤ ((support D).card : ℝ) * (1 + ((2 : ℝ) ^ n - 1) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left h2cp hsupp_nonneg

/-- Welch-style lower bound `n / (1 + n · ε²) ≤ |support D|` for every `n : ℕ`. -/
theorem epsBiased_welch_n_lower {n : ℕ} {D : FinDist (Cube n)} {ε : ℝ}
    (hD : IsEpsBiased D ε) :
    (n : ℝ) / (1 + (n : ℝ) * ε ^ 2) ≤ ((support D).card : ℝ) := by
  have hden_pos : 0 < 1 + (n : ℝ) * ε ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hpow_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
  have hw := epsBiased_welch_lower hD
  have hcard_pos : 1 ≤ (support D).card := Finset.card_pos.mpr (support_nonempty D)
  have hcard_ge1 : (1 : ℝ) ≤ ((support D).card : ℝ) := by exact_mod_cast hcard_pos
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv :
      (n : ℝ) * (1 + ((2 : ℝ) ^ n - 1) * ε ^ 2) ≤ (2 : ℝ) ^ n * (1 + (n : ℝ) * ε ^ 2) := by
    have hdiff :
        (2 : ℝ) ^ n * (1 + (n : ℝ) * ε ^ 2) - (n : ℝ) * (1 + ((2 : ℝ) ^ n - 1) * ε ^ 2) =
          ((2 : ℝ) ^ n - (n : ℝ)) + (n : ℝ) * ε ^ 2 := by ring
    have hnonneg : 0 ≤ ((2 : ℝ) ^ n - (n : ℝ)) + (n : ℝ) * ε ^ 2 := by
      have : 0 ≤ (2 : ℝ) ^ n - (n : ℝ) := by linarith
      positivity
    linarith
  have hmul :
      (2 : ℝ) ^ n * (n : ℝ) ≤
        ((support D).card : ℝ) * ((2 : ℝ) ^ n * (1 + (n : ℝ) * ε ^ 2)) := by
    calc (2 : ℝ) ^ n * (n : ℝ)
        ≤ ((support D).card : ℝ) * (1 + ((2 : ℝ) ^ n - 1) * ε ^ 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg n)
      _ = ((support D).card : ℝ) * ((n : ℝ) * (1 + ((2 : ℝ) ^ n - 1) * ε ^ 2)) := by ring
      _ ≤ ((support D).card : ℝ) * ((2 : ℝ) ^ n * (1 + (n : ℝ) * ε ^ 2)) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
  nlinarith

/-- **Alon Symmetric-Tensor Welch Lower Bound (All Orders `k : ℕ`):**
For every `k : ℕ` and every `ε`-biased distribution `D` on `Cube n`,
`2^n ≤ Nat.choose (|support D| + k - 1) k · (1 + (2^n - 1) · ε^(2k))`.
Proof: apply Cauchy–Schwarz to the diagonal of the symmetric `k`-th tensor-power Gram operator
indexed by unordered `k`-multisets `Sym (support D) k`. -/
theorem epsBiased_alon_sym_welch_lower {n : ℕ} {D : FinDist (Cube n)} {ε : ℝ}
    (hD : IsEpsBiased D ε) (k : ℕ) :
    (2 : ℝ) ^ n ≤
      (Nat.choose ((support D).card + k - 1) k : ℝ) * (1 + ((2 : ℝ) ^ n - 1) * ε ^ (2 * k)) := by
  classical
  let S := support D
  let toSym : (Fin k → S) → Sym S k := fun t => ⟨Multiset.ofList (List.ofFn t), by simp⟩
  let w : Sym S k → ℝ := fun μ =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin k → S => toSym t = μ), ∏ j : Fin k, D.p (t j).1
  let ψ : Sym S k → Cube n → ℝ := fun μ α =>
    (μ.1.map (fun x : S => walshCharR α x.1)).prod
  have hw_nonneg : ∀ μ : Sym S k, 0 ≤ w μ := fun μ =>
    Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun j _ => D.nonneg (t j).1
  have hsum_supp : ∑ x : S, D.p x.1 = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := D.p), ← D.sum_eq_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    simp only [S, support, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (D.nonneg x)
  have hw_sum : ∑ μ : Sym S k, w μ = 1 := by
    have hpart :
        ∑ μ : Sym S k, ∑ t ∈ Finset.univ.filter (fun t : Fin k → S => toSym t = μ),
            ∏ j : Fin k, D.p (t j).1 =
          ∑ t : Fin k → S, ∏ j : Fin k, D.p (t j).1 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    rw [show ∑ μ : Sym S k, w μ = ∑ t : Fin k → S, ∏ j : Fin k, D.p (t j).1 from hpart,
      ← Fintype.prod_sum (fun (_ : Fin k) (x : S) => D.p x.1)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsum_supp, one_pow]
  have hψ_eq : ∀ (t : Fin k → S) (α : Cube n),
      ψ (toSym t) α = ∏ j : Fin k, walshCharR α (t j).1 := by
    intro t α
    unfold ψ toSym
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  have hψ_mul_ms : ∀ (m : Multiset S) (α β : Cube n),
      (m.map (fun x : S => walshCharR α x.1)).prod *
          (m.map (fun x : S => walshCharR β x.1)).prod =
        (m.map (fun x : S => walshCharR (vecXor α β) x.1)).prod := by
    intro m α β
    induction m using Multiset.induction_on with
    | empty => simp
    | cons x m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      calc (walshCharR α x.1 * (m.map (fun x : S => walshCharR α x.1)).prod) *
            (walshCharR β x.1 * (m.map (fun x : S => walshCharR β x.1)).prod)
          = (walshCharR α x.1 * walshCharR β x.1) *
            ((m.map (fun x : S => walshCharR α x.1)).prod *
              (m.map (fun x : S => walshCharR β x.1)).prod) := by ring
        _ = walshCharR (vecXor α β) x.1 * (m.map (fun x : S => walshCharR (vecXor α β) x.1)).prod := by
            rw [walshCharR_mul_left, ih]
  have hψ_mul : ∀ (μ : Sym S k) (α β : Cube n),
      ψ μ α * ψ μ β = ψ μ (vecXor α β) := fun μ α β => hψ_mul_ms μ.1 α β
  have hψ_zero_ms : ∀ (m : Multiset S),
      (m.map (fun x : S => walshCharR (fun _ => false) x.1)).prod = 1 := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons x m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have h0 : walshCharR (fun _ => false) x.1 = 1 := walshCharR_zero_left x.1
      rw [h0, one_mul, ih]
  have hψ_sq : ∀ (μ : Sym S k) (α : Cube n), (ψ μ α) ^ 2 = 1 := by
    intro μ α
    rw [sq, hψ_mul, vecXor_self]
    exact hψ_zero_ms μ.1
  have hmoment : ∀ α : Cube n, ∑ μ : Sym S k, w μ * ψ μ α = (fourierExp D α) ^ k := by
    intro α
    have hexp_supp : fourierExp D α = ∑ x : S, D.p x.1 * walshCharR α x.1 := by
      unfold fourierExp expect
      rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := fun x => D.p x * walshCharR α x)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [S, support, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      have h0 : D.p x = 0 := le_antisymm hx (D.nonneg x)
      simp [h0]
    have hpow : (fourierExp D α) ^ k =
        ∑ t : Fin k → S, ∏ j : Fin k, (D.p (t j).1 * walshCharR α (t j).1) := by
      rw [hexp_supp, ← Fintype.prod_sum (fun (_ : Fin k) (x : S) => D.p x.1 * walshCharR α x.1)]
      simp
    rw [hpow]
    calc ∑ μ : Sym S k, w μ * ψ μ α
        = ∑ μ : Sym S k, ∑ t ∈ Finset.univ.filter (fun t : Fin k → S => toSym t = μ),
            (∏ j : Fin k, D.p (t j).1) * ψ (toSym t) α := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hteq : toSym t = μ := (Finset.mem_filter.mp ht).2
          rw [hteq]
      _ = ∑ t : Fin k → S, (∏ j : Fin k, D.p (t j).1) * ψ (toSym t) α := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          simp
      _ = ∑ t : Fin k → S, ∏ j : Fin k, (D.p (t j).1 * walshCharR α (t j).1) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hψ_eq, Finset.prod_mul_distrib]
  -- Define the symmetric kernel `H μ μ' = ∑ α, √(w μ) √(w μ') ψ μ α ψ μ' α`
  let H : Sym S k → Sym S k → ℝ := fun μ μ' =>
    ∑ α : Cube n, Real.sqrt (w μ) * Real.sqrt (w μ') * (ψ μ α * ψ μ' α)
  have hH_diag : ∀ μ : Sym S k, H μ μ = w μ * (2 : ℝ) ^ n := by
    intro μ
    unfold H
    have hterm : ∀ α : Cube n,
        Real.sqrt (w μ) * Real.sqrt (w μ) * (ψ μ α * ψ μ α) = w μ := by
      intro α
      rw [Real.mul_self_sqrt (hw_nonneg μ), ← sq, hψ_sq, mul_one]
    simp_rw [hterm]
    simp [Cube, mul_comm]
  have htr : ∑ μ : Sym S k, H μ μ = (2 : ℝ) ^ n := by
    simp_rw [hH_diag, ← Finset.sum_mul, hw_sum, one_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Sym S k))
    (fun _ => (1 : ℝ)) (fun μ => H μ μ)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    htr] at hcs
  have hdiag_le_frob :
      ∑ μ : Sym S k, (H μ μ) ^ 2 ≤ ∑ μ : Sym S k, ∑ μ' : Sym S k, (H μ μ') ^ 2 :=
    Finset.sum_le_sum fun μ _ =>
      Finset.single_le_sum (fun μ' _ => sq_nonneg (H μ μ')) (Finset.mem_univ μ)
  have hfrob :
      ∑ μ : Sym S k, ∑ μ' : Sym S k, (H μ μ') ^ 2 =
        ∑ α : Cube n, ∑ β : Cube n, (fourierExp D (vecXor α β)) ^ (2 * k) := by
    have hsqH : ∀ μ μ' : Sym S k,
        (H μ μ') ^ 2 =
          ∑ α : Cube n, ∑ β : Cube n,
            (w μ * ψ μ (vecXor α β)) * (w μ' * ψ μ' (vecXor α β)) := by
      intro μ μ'
      unfold H
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hs1 : Real.sqrt (w μ) * Real.sqrt (w μ) = w μ := Real.mul_self_sqrt (hw_nonneg μ)
      have hs2 : Real.sqrt (w μ') * Real.sqrt (w μ') = w μ' := Real.mul_self_sqrt (hw_nonneg μ')
      rw [← hψ_mul μ α β, ← hψ_mul μ' α β]
      calc (Real.sqrt (w μ) * Real.sqrt (w μ') * (ψ μ α * ψ μ' α)) *
            (Real.sqrt (w μ) * Real.sqrt (w μ') * (ψ μ β * ψ μ' β))
          = (Real.sqrt (w μ) * Real.sqrt (w μ)) * (Real.sqrt (w μ') * Real.sqrt (w μ')) *
              ((ψ μ α * ψ μ β) * (ψ μ' α * ψ μ' β)) := by ring
        _ = (w μ * (ψ μ α * ψ μ β)) * (w μ' * (ψ μ' α * ψ μ' β)) := by rw [hs1, hs2]; ring
    simp_rw [hsqH]
    calc ∑ μ : Sym S k, ∑ μ' : Sym S k, ∑ α : Cube n, ∑ β : Cube n,
          (w μ * ψ μ (vecXor α β)) * (w μ' * ψ μ' (vecXor α β))
        = ∑ μ : Sym S k, ∑ α : Cube n, ∑ μ' : Sym S k, ∑ β : Cube n,
          (w μ * ψ μ (vecXor α β)) * (w μ' * ψ μ' (vecXor α β)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Cube n, ∑ μ : Sym S k, ∑ μ' : Sym S k, ∑ β : Cube n,
          (w μ * ψ μ (vecXor α β)) * (w μ' * ψ μ' (vecXor α β)) := Finset.sum_comm
      _ = ∑ α : Cube n, ∑ μ : Sym S k, ∑ β : Cube n, ∑ μ' : Sym S k,
          (w μ * ψ μ (vecXor α β)) * (w μ' * ψ μ' (vecXor α β)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Cube n, ∑ β : Cube n, ∑ μ : Sym S k, ∑ μ' : Sym S k,
          (w μ * ψ μ (vecXor α β)) * (w μ' * ψ μ' (vecXor α β)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Cube n, ∑ β : Cube n,
          (∑ μ : Sym S k, w μ * ψ μ (vecXor α β)) * (∑ μ' : Sym S k, w μ' * ψ μ' (vecXor α β)) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum ..).symm
      _ = ∑ α : Cube n, ∑ β : Cube n, (fourierExp D (vecXor α β)) ^ (2 * k) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [hmoment, ← pow_add, two_mul]
  have hfrob_le :
      ∑ α : Cube n, ∑ β : Cube n, (fourierExp D (vecXor α β)) ^ (2 * k) ≤
        (2 : ℝ) ^ n * (1 + ((2 : ℝ) ^ n - 1) * ε ^ (2 * k)) := by
    have hinner : ∀ α : Cube n,
        ∑ β : Cube n, (fourierExp D (vecXor α β)) ^ (2 * k) =
          ∑ γ : Cube n, (fourierExp D γ) ^ (2 * k) := by
      intro α
      let e : Cube n ≃ Cube n := (vecXor_involutive_right α).toPerm
      have hcomm : ∀ β : Cube n, vecXor α β = e β := fun β => vecXor_comm α β
      simp_rw [hcomm]
      exact Equiv.sum_comp e (fun γ => (fourierExp D γ) ^ (2 * k))
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcardC : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by simp [Cube]
    rw [hcardC]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.add_sum_erase Finset.univ (fun γ => (fourierExp D γ) ^ (2 * k))
      (Finset.mem_univ (zeroCube n)), fourierExp_zero, one_pow]
    refine add_le_add le_rfl ?_
    have hle :
        ∑ γ ∈ Finset.univ.erase (zeroCube n), (fourierExp D γ) ^ (2 * k) ≤
          ∑ _γ ∈ Finset.univ.erase (zeroCube n), ε ^ (2 * k) := by
      refine Finset.sum_le_sum fun γ hγ => ?_
      have hne : γ ≠ zeroCube n := Finset.ne_of_mem_erase hγ
      have hpow_eq : (fourierExp D γ) ^ (2 * k) = (fourierBias D γ) ^ (2 * k) := by
        unfold fourierBias
        rw [pow_mul, pow_mul, sq_abs]
      rw [hpow_eq]
      exact pow_le_pow_left₀ (fourierBias_nonneg D γ) (hD.2 γ hne) (2 * k)
    have hcard_erase :
        ((Finset.univ.erase (zeroCube n)).card : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card (Cube n) := Fintype.card_pos
      rw [Nat.cast_sub hpos]
      simp [Cube]
    simpa [Finset.sum_const, nsmul_eq_mul, hcard_erase] using hle
  have hcard_sym :
      Fintype.card (Sym S k) = Nat.choose (S.card + k - 1) k := by
    rw [Sym.card_sym_eq_choose, Fintype.card_coe]
  have hcomb :
      ((2 : ℝ) ^ n) ^ 2 ≤
        (Nat.choose (S.card + k - 1) k : ℝ) *
          ((2 : ℝ) ^ n * (1 + ((2 : ℝ) ^ n - 1) * ε ^ (2 * k))) := by
    calc ((2 : ℝ) ^ n) ^ 2
        ≤ (Fintype.card (Sym S k) : ℝ) * ∑ μ : Sym S k, (H μ μ) ^ 2 := hcs
      _ ≤ (Fintype.card (Sym S k) : ℝ) * ∑ μ : Sym S k, ∑ μ' : Sym S k, (H μ μ') ^ 2 :=
          mul_le_mul_of_nonneg_left hdiag_le_frob (Nat.cast_nonneg _)
      _ = (Nat.choose (S.card + k - 1) k : ℝ) *
            ∑ α : Cube n, ∑ β : Cube n, (fourierExp D (vecXor α β)) ^ (2 * k) := by
          rw [hcard_sym, hfrob]
      _ ≤ (Nat.choose (S.card + k - 1) k : ℝ) *
            ((2 : ℝ) ^ n * (1 + ((2 : ℝ) ^ n - 1) * ε ^ (2 * k))) :=
          mul_le_mul_of_nonneg_left hfrob_le (Nat.cast_nonneg _)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith

/-- Support size of `sampleDist G` is at most the sample-space size `|Ω|`. -/
theorem support_sampleDist_card_le {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α]
    (G : Ω → α) :
    (support (sampleDist G)).card ≤ Fintype.card Ω := by
  classical
  have hsub : support (sampleDist G) ⊆ Finset.univ.image G := by
    intro x hx
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [sampleDist_p] at hx
    have hcard_pos : 0 < (Finset.univ.filter fun ω : Ω => G ω = x).card := by
      by_contra h0
      have heq0 : (Finset.univ.filter fun ω : Ω => G ω = x).card = 0 := by omega
      rw [heq0] at hx
      norm_num at hx
    obtain ⟨ω, hω⟩ := Finset.card_pos.mp hcard_pos
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, (Finset.mem_filter.mp hω).2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Sample-space size lower bounds for any `ε`-biased generator `G : Ω → Cube n` (combining the
linear-algebraic rank bound, Parseval/Welch bound, and Alon `k`-th symmetric-tensor bound). -/
theorem epsBiasedSpace_size_lower {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    {G : Ω → Cube n} {ε : ℝ} (hG : IsEpsBiasedSpace G ε) :
    ((2 : ℝ) ^ n ≤ (Fintype.card Ω : ℝ) * (1 + ((2 : ℝ) ^ n - 1) * ε ^ 2)) ∧
      ((n : ℝ) / (1 + (n : ℝ) * ε ^ 2) ≤ (Fintype.card Ω : ℝ)) ∧
      (∀ k : ℕ,
        (2 : ℝ) ^ n ≤ (Nat.choose (Fintype.card Ω + k - 1) k : ℝ) *
          (1 + ((2 : ℝ) ^ n - 1) * ε ^ (2 * k))) := by
  have hle : (support (sampleDist G)).card ≤ Fintype.card Ω := support_sampleDist_card_le G
  have hleR : ((support (sampleDist G)).card : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hle
  refine ⟨?_, ?_, ?_⟩
  · exact (epsBiased_welch_lower hG).trans
      (mul_le_mul_of_nonneg_right hleR (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith [sq_nonneg ε]))
  · exact (epsBiased_welch_n_lower hG).trans hleR
  · intro k
    have hch : Nat.choose ((support (sampleDist G)).card + k - 1) k ≤
        Nat.choose (Fintype.card Ω + k - 1) k :=
      Nat.choose_le_choose k (by omega)
    have hchR : (Nat.choose ((support (sampleDist G)).card + k - 1) k : ℝ) ≤
        (Nat.choose (Fintype.card Ω + k - 1) k : ℝ) := by exact_mod_cast hch
    exact (epsBiased_alon_sym_welch_lower hG k).trans
      (mul_le_mul_of_nonneg_right hchR (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hpow_nn : 0 ≤ ε ^ (2 * k) := by rw [pow_mul]; positivity
        nlinarith))

/-! ## Part 3 — Min-Entropy, Collision Probability, 2-Universal Hashing & Leftover Hash Lemma -/

/-- Min-entropy floor: `D` has min-entropy at least `k` bits (`H_∞(D) ≥ k`) iff every outcome
has probability mass at most `2^(-k)`. -/
def HasMinEntropy {α : Type*} [Fintype α] (D : FinDist α) (k : ℝ) : Prop :=
  ∀ x : α, D.p x ≤ (2 : ℝ) ^ (-k)

theorem HasMinEntropy.mono {α : Type*} [Fintype α] {D : FinDist α} {k₁ k₂ : ℝ}
    (h : HasMinEntropy D k₂) (hle : k₁ ≤ k₂) :
    HasMinEntropy D k₁ := by
  intro x
  exact (h x).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith))

/-- Min-entropy upper-bounds collision probability: `H_∞(D) ≥ k → CP(D) ≤ 2^(-k)`. -/
theorem collProb_le_of_hasMinEntropy {α : Type*} [Fintype α] {D : FinDist α} {k : ℝ}
    (h : HasMinEntropy D k) :
    collProb D ≤ (2 : ℝ) ^ (-k) :=
  collProb_le_max D h

/-- **Min-Entropy Lower-Bounds Shannon Entropy:**
For every finite distribution `D` with `HasMinEntropy D k`, `k ≤ shannonEntropy D`. -/
theorem minEntropy_le_shannonEntropy {α : Type*} [Fintype α] {D : FinDist α} {k : ℝ}
    (h : HasMinEntropy D k) :
    k ≤ SubmodularEntropyFloor.shannonEntropy D := by
  unfold SubmodularEntropyFloor.shannonEntropy
  have hterm : ∀ x : α, D.p x * k ≤ SubmodularEntropyFloor.entTerm (D.p x) := by
    intro x
    unfold SubmodularEntropyFloor.entTerm
    rcases (D.nonneg x).eq_or_lt with hx0 | hxpos
    · simp [← hx0]
    · simp only [not_le.mpr hxpos, ↓reduceIte]
      have hlog : Real.logb 2 (D.p x) ≤ -k := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hxpos (h x)
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
        exact h1
      nlinarith
  calc k = (∑ x : α, D.p x) * k := by rw [D.sum_eq_one, one_mul]
    _ = ∑ x : α, D.p x * k := Finset.sum_mul _ _ _
    _ ≤ ∑ x : α, SubmodularEntropyFloor.entTerm (D.p x) := Finset.sum_le_sum fun x _ => hterm x

/-- Exact min-entropy and collision probability of a uniform distribution over a nonempty subset
`S ⊆ α`. -/
theorem uniformSubset_minEntropy_and_collProb {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) :
    HasMinEntropy (uniformSubset S hS) (Real.logb 2 (S.card : ℝ)) ∧
      collProb (uniformSubset S hS) = (S.card : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hrpow : (2 : ℝ) ^ (-(Real.logb 2 (S.card : ℝ))) = (S.card : ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hpos]
  constructor
  · intro x
    rw [hrpow, uniformSubset_p]
    split_ifs
    · exact le_rfl
    · positivity
  · unfold collProb
    simp_rw [uniformSubset_p]
    have hsq : ∀ x : α,
        (if x ∈ S then (S.card : ℝ)⁻¹ else 0) ^ 2 =
          if x ∈ S then ((S.card : ℝ)⁻¹) ^ 2 else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hpos.ne']

/-- Helper: if every point mass is at most `1 / N` and `2^k ≤ N`, then `HasMinEntropy D k`. -/
theorem hasMinEntropy_of_le_inv {α : Type*} [Fintype α] {D : FinDist α} {N k : ℝ}
    (hN : 0 < N) (hk : (2 : ℝ) ^ k ≤ N) (hp : ∀ x : α, D.p x ≤ N⁻¹) :
    HasMinEntropy D k := by
  intro x
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (hp x).trans ((inv_le_inv₀ hN h2pos).mpr hk)

/-! ### 2-Universal Hash Families & Explicit Constructions -/

/-- A hash family `H : S → X → Y` is 2-universal if for all distinct `x₁ ≠ x₂`,
`Pr_{s ~ U_S}[H s x₁ = H s x₂] ≤ 1 / |Y|`. -/
def IsTwoUniversal {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype Y]
    (H : S → X → Y) : Prop :=
  open Classical in
  ∀ x₁ x₂ : X, x₁ ≠ x₂ →
    ((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) / (Fintype.card S : ℝ) ≤
      (Fintype.card Y : ℝ)⁻¹

theorem isTwoUniversal_iff_nat {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (H : S → X → Y) :
    IsTwoUniversal H ↔
      ∀ x₁ x₂ : X, x₁ ≠ x₂ →
        Fintype.card Y * (Finset.univ.filter fun s : S => H s x₁ = H s x₂).card ≤
          Fintype.card S := by
  have hS : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hfilt_eq : ∀ x₁ x₂ : X,
      @Finset.filter S (fun s => H s x₁ = H s x₂) (fun _ => Classical.propDecidable _) Finset.univ =
        Finset.univ.filter (fun s : S => H s x₁ = H s x₂) := by
    intro x₁ x₂; ext s; simp
  constructor
  · intro h x₁ x₂ hne
    have h1 := h x₁ x₂ hne
    rw [hfilt_eq] at h1
    have h2 : (Fintype.card Y : ℝ) *
        ((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) ≤
        (Fintype.card S : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hY.le
      rw [mul_inv_cancel₀ hY.ne'] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul hS.le
      have hrew : (Fintype.card Y : ℝ) *
          (((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) / (Fintype.card S : ℝ)) *
          (Fintype.card S : ℝ) =
          (Fintype.card Y : ℝ) *
            ((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) := by
        field_simp [hS.ne']
      linarith
    exact_mod_cast h2
  · intro h x₁ x₂ hne
    rw [hfilt_eq]
    have hR : (Fintype.card Y : ℝ) *
        ((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) ≤
        (Fintype.card S : ℝ) := by
      exact_mod_cast h x₁ x₂ hne
    rw [div_le_iff₀ hS]
    have hinv : ((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) ≤
        (Fintype.card Y : ℝ)⁻¹ * (Fintype.card S : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hY]
      linarith
    linarith

/-- `𝔽_2`-linear truncation of `GF2 r` to its first `m ≤ r` basis coordinates. -/
def gf2Trunc (r m : ℕ) (hr : 1 ≤ r) (hm : m ≤ r) : GF2 r →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun z j := (gf2Basis r hr).repr z ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  map_add' z₁ z₂ := by
    funext j
    simp [map_add]
  map_smul' c z := by
    funext j
    simp [map_smul]

/-- **Explicit 2-Universal Hash Family over `GF2 r` (`r`-bit seed):**
`gf2Hash r m hr hm a x` multiplies `a * x` in `𝔽_{2^r}` and truncates to the first `m` bits. -/
def gf2Hash (r m : ℕ) (hr : 1 ≤ r) (hm : m ≤ r) (a : GF2 r) (x : GF2 r) : Cube m :=
  fun j => decide (gf2Trunc r m hr hm (a * x) j = 1)

private theorem gf2Trunc_surjective (r m : ℕ) (hr : 1 ≤ r) (hm : m ≤ r) :
    Function.Surjective (gf2Trunc r m hr hm) := by
  intro y
  let f : Fin r → ZMod 2 := fun i =>
    if h : i.val < m then y ⟨i.val, h⟩ else 0
  refine ⟨(gf2Basis r hr).equivFun.symm f, ?_⟩
  funext j
  change (gf2Basis r hr).equivFun ((gf2Basis r hr).equivFun.symm f)
    ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ = y j
  rw [(gf2Basis r hr).equivFun.apply_symm_apply]
  simp [f, j.isLt]

/-- **Exact 2-Universality of `gf2Hash`:** for `x₁ ≠ x₂` in `GF2 r`,
`Pr_{a ~ U_{GF2 r}}[gf2Hash a x₁ = gf2Hash a x₂] = 2^(-m)`. -/
theorem gf2Hash_isTwoUniversal (r m : ℕ) (hr : 1 ≤ r) (hm : m ≤ r) :
    IsTwoUniversal (gf2Hash r m hr hm) := by
  classical
  rw [isTwoUniversal_iff_nat]
  intro x₁ x₂ hne
  have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have heq_iff : ∀ a : GF2 r,
      gf2Hash r m hr hm a x₁ = gf2Hash r m hr hm a x₂ ↔
        gf2Trunc r m hr hm (a * (x₁ - x₂)) = 0 := by
    intro a
    constructor
    · intro h
      funext j
      have hj := congrFun h j
      simp only [gf2Hash] at hj
      have hEq : gf2Trunc r m hr hm (a * x₁) j = gf2Trunc r m hr hm (a * x₂) j := by
        rcases zmod2_eq_zero_or_one (gf2Trunc r m hr hm (a * x₁) j) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (gf2Trunc r m hr hm (a * x₂) j) with h2 | h2 <;>
          simp_all
      rw [mul_sub, map_sub, Pi.sub_apply, hEq, sub_self]
      rfl
    · intro h
      funext j
      have hj := congrFun h j
      rw [mul_sub, map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hj
      simp [gf2Hash, hj]
  let mulEquiv : GF2 r ≃ GF2 r := Equiv.mulRight₀ (x₁ - x₂) hsub_ne
  have hcard_eq :
      (Finset.univ.filter fun a : GF2 r => gf2Hash r m hr hm a x₁ = gf2Hash r m hr hm a x₂).card =
        (Finset.univ.filter fun z : GF2 r => gf2Trunc r m hr hm z = 0).card := by
    refine Finset.card_bij (fun a _ => mulEquiv a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (heq_iff a).mp ha
    · intro a₁ _ a₂ _ h
      exact mulEquiv.injective h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨mulEquiv.symm z, ?_, mulEquiv.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq_iff]
      change gf2Trunc r m hr hm (z * (x₁ - x₂)⁻¹ * (x₁ - x₂)) = 0
      rw [mul_assoc, inv_mul_cancel₀ hsub_ne, mul_one]
      exact hz
  -- Since `gf2Trunc` is surjective, all fibers have equal size so `|Fin m → ZMod 2| * |ker| = |GF2 r|`
  have hker_mul :
      Fintype.card (Fin m → ZMod 2) *
          (Finset.univ.filter fun z : GF2 r => gf2Trunc r m hr hm z = 0).card =
        Fintype.card (GF2 r) := by
    have hunif := surjective_addMonoidHom_sampleDist_eq_uniform
      (gf2Trunc r m hr hm).toAddMonoidHom (gf2Trunc_surjective r m hr hm)
    have hp0 := congrArg (fun d => d.p 0) hunif
    rw [sampleDist_p, uniform_p] at hp0
    have hGF : (Fintype.card (GF2 r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hM : (Fintype.card (Fin m → ZMod 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hR :
        (Fintype.card (Fin m → ZMod 2) : ℝ) *
            ((Finset.univ.filter fun z : GF2 r => gf2Trunc r m hr hm z = 0).card : ℝ) =
          (Fintype.card (GF2 r) : ℝ) := by
      have h1 := (div_eq_iff hGF).mp hp0
      have h2 := congrArg (fun t => (Fintype.card (Fin m → ZMod 2) : ℝ) * t) h1
      field_simp [hM] at h2
      convert h2 using 2
      congr 1
    exact_mod_cast hR
  have hcard_cube : Fintype.card (Cube m) = Fintype.card (Fin m → ZMod 2) := by
    simp [Cube]
  rw [hcard_eq, hcard_cube, hker_mul]

/-- Explicit 2-universal hash family on any finite domain `X` with `|X| ≤ 2^r`, using `r` seed bits. -/
def gf2EmbedHash {X : Type*} [Fintype X] (r m : ℕ) (hr : 1 ≤ r) (hm : m ≤ r)
    (hX : Fintype.card X ≤ 2 ^ r) (a : GF2 r) (x : X) : Cube m :=
  let emb : X ↪ GF2 r :=
    ((Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb hX)).trans
      (Fintype.equivFinOfCardEq (card_gf2 r hr)).symm.toEmbedding
  gf2Hash r m hr hm a (emb x)

theorem gf2EmbedHash_isTwoUniversal {X : Type*} [Fintype X] (r m : ℕ) (hr : 1 ≤ r) (hm : m ≤ r)
    (hX : Fintype.card X ≤ 2 ^ r) :
    IsTwoUniversal (gf2EmbedHash (X := X) r m hr hm hX) := by
  let emb : X ↪ GF2 r :=
    ((Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb hX)).trans
      (Fintype.equivFinOfCardEq (card_gf2 r hr)).symm.toEmbedding
  intro x₁ x₂ hne
  exact gf2Hash_isTwoUniversal r m hr hm (emb x₁) (emb x₂) (fun h => hne (emb.injective h))

/-- Composing a 2-universal hash family with an injective encoding preserves 2-universality. -/
theorem isTwoUniversal_comp_inj {S X₁ X₂ Y : Type*} [Fintype S] [Nonempty S] [Fintype Y]
    {H : S → X₂ → Y} (hH : IsTwoUniversal H) {f : X₁ → X₂} (hf : Function.Injective f) :
    IsTwoUniversal (fun s x => H s (f x)) :=
  fun x₁ x₂ hne => hH (f x₁) (f x₂) (fun h => hne (hf h))

/-- **Goldreich–Levin Inner-Product 1-Bit Hash Family:**
`glInnerProdHash w r x = fun _ => innerProdMod2 r x`. -/
def glInnerProdHash (w : ℕ) (r : Cube w) (x : Cube w) : Cube 1 :=
  fun _ => GoldreichLevin.innerProdMod2 r x

/-- The Goldreich–Levin inner-product bit is an exact 2-universal 1-bit hash family. -/
theorem glInnerProdHash_isTwoUniversal (w : ℕ) :
    IsTwoUniversal (glInnerProdHash w) := by
  classical
  rw [isTwoUniversal_iff_nat]
  intro x₁ x₂ hne
  let d : Cube w := vecXor x₁ x₂
  have hd_ne : d ≠ fun _ => false := fun h => hne ((GoldreichLevin.vecXor_eq_zero_iff x₁ x₂).mp h)
  have hsum0 : ∑ r : Cube w, GoldreichLevin.walshChar d r = 0 := by
    rw [GoldreichLevin.sum_walshChar, ite_eq_right hd_ne]
  have heq_iff : ∀ r : Cube w,
      glInnerProdHash w r x₁ = glInnerProdHash w r x₂ ↔ GoldreichLevin.walshChar d r = 1 := by
    intro r
    constructor
    · intro h
      have h0 : GoldreichLevin.innerProdMod2 r x₁ = GoldreichLevin.innerProdMod2 r x₂ :=
        congrFun h ⟨0, by decide⟩
      have hxor : GoldreichLevin.innerProdMod2 d r = false := by
        rw [GoldreichLevin.innerProdMod2_comm, show d = fun i => xor (x₁ i) (x₂ i) from rfl,
          GoldreichLevin.innerProdMod2_xor_right, h0, Bool.xor_self]
      simp [GoldreichLevin.walshChar, hxor]
    · intro h
      funext j
      simp only [glInnerProdHash]
      have hxor : GoldreichLevin.innerProdMod2 d r = false := by
        unfold GoldreichLevin.walshChar at h
        cases hval : GoldreichLevin.innerProdMod2 d r
        · rfl
        · simp [hval] at h
      rw [GoldreichLevin.innerProdMod2_comm, show d = fun i => xor (x₁ i) (x₂ i) from rfl,
        GoldreichLevin.innerProdMod2_xor_right] at hxor
      cases h1 : GoldreichLevin.innerProdMod2 r x₁ <;>
        cases h2 : GoldreichLevin.innerProdMod2 r x₂ <;> simp_all
  have hterm : ∀ r : Cube w,
      GoldreichLevin.walshChar d r =
        (if glInnerProdHash w r x₁ = glInnerProdHash w r x₂ then (2 : ℤ) else 0) - 1 := by
    intro r
    by_cases h : glInnerProdHash w r x₁ = glInnerProdHash w r x₂
    · rw [ite_eq_left h, (heq_iff r).mp h]; norm_num
    · rw [ite_eq_right h]
      unfold GoldreichLevin.walshChar
      cases hval : GoldreichLevin.innerProdMod2 d r
      · exfalso; exact h ((heq_iff r).mpr (by simp [GoldreichLevin.walshChar, hval]))
      · norm_num
  have hsum_eq :
      2 * ((Finset.univ.filter fun r : Cube w => glInnerProdHash w r x₁ = glInnerProdHash w r x₂).card : ℤ) -
          (Fintype.card (Cube w) : ℤ) = 0 := by
    rw [← hsum0]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_comm _ (2 : ℤ)]
  have hcard1 : Fintype.card (Cube 1) = 2 := by simp [Cube]
  rw [hcard1]
  omega

/-! ### The Leftover Hash Lemma (Impagliazzo–Levin–Luby 1989) -/

/-- Joint distribution `(S, H S X)` where seed `S ~ uniform` is independent of source `X ~ D`. -/
def extJointDist {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    (H : S → X → Y) (D : FinDist X) : FinDist (S × Y) :=
  (prodDist (uniform S) D).map (fun p => (p.1, H p.1 p.2))

theorem extJointDist_p {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    [DecidableEq Y] (H : S → X → Y) (D : FinDist X) (s : S) (y : Y) :
    (extJointDist H D).p (s, y) =
      (Fintype.card S : ℝ)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : X => H s x = y), D.p x := by
  classical
  unfold extJointDist
  rw [finDist_map_p, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [prodDist_p, uniform_p]
  have hinner : ∀ s' : S,
      ∑ x : X, (if (s', H s' x) = (s, y) then (Fintype.card S : ℝ)⁻¹ * D.p x else 0) =
        if s' = s then (Fintype.card S : ℝ)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : X => H s x = y), D.p x else 0 := by
    intro s'
    by_cases hs : s' = s
    · subst hs
      simp only [Prod.mk.injEq, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    · simp only [Prod.mk.injEq, hs, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hinner]
  simp

/-- **Exact Collision-Probability Bound for 2-Universal Hashing:**
`CP(S, H S X) ≤ |S|⁻¹ · (CP(X) + |Y|⁻¹ · (1 - CP(X)))`. -/
theorem collProb_extJointDist_le_of_twoUniversal
    {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y] [Nonempty Y]
    {H : S → X → Y} (hH : IsTwoUniversal H) (D : FinDist X) :
    collProb (extJointDist H D) ≤
      (Fintype.card S : ℝ)⁻¹ * (collProb D + (Fintype.card Y : ℝ)⁻¹ * (1 - collProb D)) := by
  classical
  have hSpos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hexact :
      collProb (extJointDist H D) =
        (Fintype.card S : ℝ)⁻¹ *
          ∑ x₁ : X, ∑ x₂ : X,
            D.p x₁ * D.p x₂ *
              (((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) /
                (Fintype.card S : ℝ)) := by
    unfold collProb
    rw [Fintype.sum_prod_type]
    simp_rw [extJointDist_p, mul_pow]
    have hfactor : ∀ s : S,
        ∑ y : Y, ((Fintype.card S : ℝ)⁻¹) ^ 2 *
            (∑ x ∈ Finset.univ.filter (fun x : X => H s x = y), D.p x) ^ 2 =
          ((Fintype.card S : ℝ)⁻¹) ^ 2 *
            ∑ x₁ : X, ∑ x₂ : X, (if H s x₁ = H s x₂ then D.p x₁ * D.p x₂ else 0) := by
      intro s
      rw [← Finset.mul_sum]
      congr 1
      have hsq : ∀ y : Y,
          (∑ x ∈ Finset.univ.filter (fun x : X => H s x = y), D.p x) ^ 2 =
            ∑ x₁ : X, ∑ x₂ : X, (if H s x₁ = y ∧ H s x₂ = y then D.p x₁ * D.p x₂ else 0) := by
        intro y
        rw [sq, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        by_cases h1 : H s x₁ = y <;> by_cases h2 : H s x₂ = y <;> simp [h1, h2]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_eq_single (H s x₁)]
      · by_cases h12 : H s x₁ = H s x₂
        · simp [h12]
        · have hne : H s x₂ ≠ H s x₁ := Ne.symm h12
          simp [h12, hne]
      · intro y _ hy
        have hne : H s x₁ ≠ y := Ne.symm hy
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hfactor, ← Finset.mul_sum]
    calc ((Fintype.card S : ℝ)⁻¹) ^ 2 *
          (∑ s : S, ∑ x₁ : X, ∑ x₂ : X, if H s x₁ = H s x₂ then D.p x₁ * D.p x₂ else 0)
        = ((Fintype.card S : ℝ)⁻¹) ^ 2 *
          (∑ x₁ : X, ∑ s : S, ∑ x₂ : X, if H s x₁ = H s x₂ then D.p x₁ * D.p x₂ else 0) := by
          rw [Finset.sum_comm]
      _ = ((Fintype.card S : ℝ)⁻¹) ^ 2 *
          (∑ x₁ : X, ∑ x₂ : X, ∑ s : S, if H s x₁ = H s x₂ then D.p x₁ * D.p x₂ else 0) := by
          congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ((Fintype.card S : ℝ)⁻¹) ^ 2 *
          ∑ x₁ : X, ∑ x₂ : X,
            (D.p x₁ * D.p x₂) * ((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
      _ = (Fintype.card S : ℝ)⁻¹ *
          ∑ x₁ : X, ∑ x₂ : X,
            D.p x₁ * D.p x₂ *
              (((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) /
                (Fintype.card S : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          field_simp [hSpos.ne']
  rw [hexact]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbound :
      ∑ x₁ : X, ∑ x₂ : X,
          D.p x₁ * D.p x₂ *
            (((Finset.univ.filter fun s : S => H s x₁ = H s x₂).card : ℝ) /
              (Fintype.card S : ℝ)) ≤
        ∑ x₁ : X, ∑ x₂ : X,
          if x₁ = x₂ then (D.p x₁) ^ 2 else D.p x₁ * D.p x₂ * (Fintype.card Y : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => ?_
    by_cases heq : x₁ = x₂
    · subst heq
      simp only [↓reduceIte, Finset.filter_true, Finset.card_univ, div_self hSpos.ne', mul_one, sq]
      exact le_rfl
    · simp only [heq, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hH x₁ x₂ heq) (mul_nonneg (D.nonneg x₁) (D.nonneg x₂))
  have hrhs :
      ∑ x₁ : X, ∑ x₂ : X,
          (if x₁ = x₂ then (D.p x₁) ^ 2 else D.p x₁ * D.p x₂ * (Fintype.card Y : ℝ)⁻¹) =
        collProb D + (Fintype.card Y : ℝ)⁻¹ * (1 - collProb D) := by
    have hsplit : ∀ x₁ x₂ : X,
        (if x₁ = x₂ then (D.p x₁) ^ 2 else D.p x₁ * D.p x₂ * (Fintype.card Y : ℝ)⁻¹) =
          (if x₁ = x₂ then (D.p x₁) ^ 2 * (1 - (Fintype.card Y : ℝ)⁻¹) else 0) +
            D.p x₁ * D.p x₂ * (Fintype.card Y : ℝ)⁻¹ := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq; simp; ring
      · simp [heq]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag :
        ∑ x₁ : X, ∑ x₂ : X,
            (if x₁ = x₂ then (D.p x₁) ^ 2 * (1 - (Fintype.card Y : ℝ)⁻¹) else 0) =
          collProb D * (1 - (Fintype.card Y : ℝ)⁻¹) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
      rfl
    have hall :
        ∑ x₁ : X, ∑ x₂ : X, D.p x₁ * D.p x₂ * (Fintype.card Y : ℝ)⁻¹ =
          (Fintype.card Y : ℝ)⁻¹ := by
      calc ∑ x₁ : X, ∑ x₂ : X, D.p x₁ * D.p x₂ * (Fintype.card Y : ℝ)⁻¹
          = ∑ x₁ : X, (D.p x₁ * ∑ x₂ : X, D.p x₂) * (Fintype.card Y : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (∑ x₁ : X, D.p x₁) * (Fintype.card Y : ℝ)⁻¹ := by
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [D.sum_eq_one, mul_one]
        _ = (Fintype.card Y : ℝ)⁻¹ := by rw [D.sum_eq_one, one_mul]
    rw [hdiag, hall]
    ring
  exact hbound.trans_eq hrhs

/-- **Leftover Hash Lemma (Impagliazzo–Levin–Luby 1989 — Collision-Probability Form):**
For ANY 2-universal hash family `H : S → X → Y` and ANY source `D : FinDist X`,
`TV((S, H S X), (U_S, U_Y)) ≤ (1 / 2) · √(|Y| · CP(X))`. -/
theorem leftover_hash_lemma_collProb
    {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y] [Nonempty Y]
    {H : S → X → Y} (hH : IsTwoUniversal H) (D : FinDist X) :
    tvDist (extJointDist H D) (uniform (S × Y)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * collProb D) := by
  have hS : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcp := collProb_extJointDist_le_of_twoUniversal hH D
  have hsub :
      (Fintype.card (S × Y) : ℝ) * collProb (extJointDist H D) - 1 ≤
        (Fintype.card Y : ℝ) * collProb D := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have hmul :
        (Fintype.card S : ℝ) * (Fintype.card Y : ℝ) * collProb (extJointDist H D) ≤
          (Fintype.card S : ℝ) * (Fintype.card Y : ℝ) *
            ((Fintype.card S : ℝ)⁻¹ * (collProb D + (Fintype.card Y : ℝ)⁻¹ * (1 - collProb D))) :=
      mul_le_mul_of_nonneg_left hcp (by positivity)
    have hsimp :
        (Fintype.card S : ℝ) * (Fintype.card Y : ℝ) *
            ((Fintype.card S : ℝ)⁻¹ * (collProb D + (Fintype.card Y : ℝ)⁻¹ * (1 - collProb D))) =
          (Fintype.card Y : ℝ) * collProb D + (1 - collProb D) := by
      field_simp [hS, hY]
    have hcp_nn := collProb_nonneg D
    linarith
  calc tvDist (extJointDist H D) (uniform (S × Y))
      ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card (S × Y) : ℝ) * collProb (extJointDist H D) - 1) :=
        tvDist_uniform_l2_bound (extJointDist H D)
    _ ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * collProb D) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (by norm_num)

/-- **Leftover Hash Lemma (Impagliazzo–Levin–Luby 1989 — Min-Entropy Form on `Cube m`):**
For ANY 2-universal hash family `H : S → X → Cube m` and ANY `k`-min-entropy source `D`,
`TV((S, H S X), (U_S, U_m)) ≤ (1 / 2) · √(2^m · CP(D)) ≤ (1 / 2) · 2^((m - k) / 2)`. -/
theorem leftover_hash_lemma
    {S X : Type*} [Fintype S] [Nonempty S] [Fintype X] {m : ℕ}
    {H : S → X → Cube m} (hH : IsTwoUniversal H) {D : FinDist X} {k : ℝ}
    (hD : HasMinEntropy D k) :
    tvDist (extJointDist H D) (uniform (S × Cube m)) ≤
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ m * collProb D) ∧
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ m * collProb D) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (((m : ℝ) - k) / 2) := by
  have hcard : (Fintype.card (Cube m) : ℝ) = (2 : ℝ) ^ m := by simp [Cube]
  have h1 := leftover_hash_lemma_collProb hH D
  rw [hcard] at h1
  refine ⟨h1, ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hprod : (2 : ℝ) ^ m * collProb D ≤ (2 : ℝ) ^ ((m : ℝ) - k) := by
    calc (2 : ℝ) ^ m * collProb D
        ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-k) :=
          mul_le_mul_of_nonneg_left (collProb_le_of_hasMinEntropy hD) (by positivity)
      _ = (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-k) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((m : ℝ) + (-k)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ ((m : ℝ) - k) := by rw [sub_eq_add_neg]
  calc Real.sqrt ((2 : ℝ) ^ m * collProb D)
      ≤ Real.sqrt ((2 : ℝ) ^ ((m : ℝ) - k)) := Real.sqrt_le_sqrt hprod
    _ = ((2 : ℝ) ^ ((m : ℝ) - k)) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow _
    _ = (2 : ℝ) ^ (((m : ℝ) - k) * (1 / 2 : ℝ)) := (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    _ = (2 : ℝ) ^ (((m : ℝ) - k) / 2) := by ring_nf

/-! ### Strong Seeded `(k, ε)`-Extractors, Explicit Instantiation & Impossibility Floors -/

/-- A seeded function `E : S → X → Cube m` is a **strong `(k, ε)`-extractor** if for every
source `D` with `HasMinEntropy D k`, the joint output `(S, E S X)` is within `ε` in total
variation distance of `(U_S, U_m)`. -/
def IsStrongExtractor {S X : Type*} [Fintype S] [Nonempty S] [Fintype X] {m : ℕ}
    (E : S → X → Cube m) (k ε : ℝ) : Prop :=
  ∀ D : FinDist X, HasMinEntropy D k →
    tvDist (extJointDist E D) (uniform (S × Cube m)) ≤ ε

theorem twoUniversal_isStrongExtractor
    {S X : Type*} [Fintype S] [Nonempty S] [Fintype X] {m : ℕ}
    {H : S → X → Cube m} (hH : IsTwoUniversal H) (k : ℝ) :
    IsStrongExtractor H k ((1 / 2 : ℝ) * (2 : ℝ) ^ (((m : ℝ) - k) / 2)) :=
  fun _D hD => (leftover_hash_lemma hH hD).1.trans (leftover_hash_lemma hH hD).2

/-- **Explicit `GF2` 2-Universal Strong Extractor Achieving `m = k - 2 ⌈log₂(1 / (2ε))⌉` Bits:**
For any domain `X` with `|X| ≤ 2^r`, target error `0 < ε`, and integer min-entropy `k`,
extracting `m = k - 2 · ⌈log₂(1 / (2ε))⌉` bits (`m ≤ r`) via `gf2EmbedHash` yields a strong
`(k, ε)`-extractor using an `r`-bit seed. -/
theorem gf2EmbedHash_isStrongExtractor_eps
    {X : Type*} [Fintype X] (r k : ℕ) (hr : 1 ≤ r) (hX : Fintype.card X ≤ 2 ^ r)
    {ε : ℝ} (hε : 0 < ε)
    (hm : k - 2 * Nat.ceil (Real.logb 2 (1 / (2 * ε))) ≤ r) :
    IsStrongExtractor
      (gf2EmbedHash (X := X) r (k - 2 * Nat.ceil (Real.logb 2 (1 / (2 * ε)))) hr hm hX)
      (k : ℝ) ε := by
  set c := Nat.ceil (Real.logb 2 (1 / (2 * ε))) with hc_def
  set m := k - 2 * c with hm_def
  intro D hD
  by_cases h2c : 2 * c ≤ k
  · have hlhl := twoUniversal_isStrongExtractor
      (gf2EmbedHash_isTwoUniversal (X := X) r m hr hm hX) (k : ℝ) D hD
    refine hlhl.trans ?_
    have hc_ge : Real.logb 2 (1 / (2 * ε)) ≤ (c : ℝ) := Nat.le_ceil _
    have hsub : (m : ℝ) = (k : ℝ) - 2 * (c : ℝ) := by
      rw [hm_def, Nat.cast_sub h2c, Nat.cast_mul, Nat.cast_ofNat]
    have hexp : ((m : ℝ) - (k : ℝ)) / 2 ≤ -Real.logb 2 (1 / (2 * ε)) := by
      linarith
    have hrpow : (2 : ℝ) ^ (((m : ℝ) - (k : ℝ)) / 2) ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / (2 * ε))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hval : (2 : ℝ) ^ (-Real.logb 2 (1 / (2 * ε))) = 2 * ε := by
      have hpos : (0 : ℝ) < 1 / (2 * ε) := by positivity
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hpos]
      field_simp [hε.ne']
    rw [hval] at hrpow
    linarith
  · -- When `k < 2 * c`, `m = 0`, so `Cube 0` is a singleton and `(S, E S X) = uniform (S × Cube 0)`
    have hm0 : m = 0 := by omega
    have heq : extJointDist (gf2EmbedHash (X := X) r m hr hm hX) D = uniform (GF2 r × Cube m) := by
      apply finDist_ext
      intro p
      rcases p with ⟨s, y⟩
      rw [extJointDist_p]
      have hall : ∀ x : X, gf2EmbedHash (X := X) r m hr hm hX s x = y := by
        intro x
        funext j
        have hlt : j.val < 0 := by omega
        exact absurd hlt (Nat.not_lt_zero _)
      simp only [hall, Finset.filter_true, D.sum_eq_one, mul_one, uniform, Fintype.card_prod]
      have hcard0 : Fintype.card (Cube m) = 1 := by simp [Cube, hm0]
      rw [hcard0]
      simp
    rw [heq, (tvDist_eq_zero_iff _ _).mpr rfl]
    exact hε.le

/-- **Zero-Seed Deterministic Extractor Impossibility (General Finite Domain):**
For ANY finite domain `X` with `2 ≤ |X|` and ANY deterministic function `E : X → Bool`, there
exists a flat `(log₂ |X| - 1)`-min-entropy source `D` on `X` whose output `E(D)` is constant,
giving exact total variation distance `TV(E(D), U_1) = 1 / 2`. -/
theorem no_seedless_extractor {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 2 ≤ Fintype.card X) (E : X → Bool) :
    ∃ (D : FinDist X),
      HasMinEntropy D (Real.logb 2 (Fintype.card X : ℝ) - 1) ∧
        tvDist (D.map E) (uniform Bool) = 1 / 2 := by
  let Strue : Finset X := Finset.univ.filter fun x => E x = true
  let Sfalse : Finset X := Finset.univ.filter fun x => E x = false
  have hdisj : Disjoint Strue Sfalse := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Strue, Sfalse, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    cases h2
  have hunion : Strue ∪ Sfalse = Finset.univ := by
    ext x
    simp only [Strue, Sfalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases E x
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hsum_card : Strue.card + Sfalse.card = Fintype.card X := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hex : ∃ b : Bool, Fintype.card X ≤ 2 * (Finset.univ.filter fun x : X => E x = b).card := by
    by_cases h : Sfalse.card ≤ Strue.card
    · exact ⟨true, by change Fintype.card X ≤ 2 * Strue.card; omega⟩
    · exact ⟨false, by change Fintype.card X ≤ 2 * Sfalse.card; omega⟩
  obtain ⟨b, hb⟩ := hex
  let S : Finset X := Finset.univ.filter fun x : X => E x = b
  have hSb : Fintype.card X ≤ 2 * S.card := hb
  have hS_pos : 0 < S.card := by omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
  refine ⟨uniformSubset S hS_ne, ?_, ?_⟩
  · have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr (by omega)
    have hrpow : (2 : ℝ) ^ (Real.logb 2 (Fintype.card X : ℝ) - 1) = (Fintype.card X : ℝ) / 2 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) hXpos, Real.rpow_one]
    have hle : (2 : ℝ) ^ (Real.logb 2 (Fintype.card X : ℝ) - 1) ≤ (S.card : ℝ) := by
      rw [hrpow]
      have hbR : (Fintype.card X : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hSb
      linarith
    exact (uniformSubset_minEntropy_and_collProb S hS_ne).1.mono
      (by
        have hlog : Real.logb 2 (Fintype.card X : ℝ) - 1 ≤ Real.logb 2 (S.card : ℝ) := by
          have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
            (Real.rpow_pos_of_pos (by norm_num) _) hle
          rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
          exact h1
        exact hlog)
  · have hmap : ∀ y : Bool, ((uniformSubset S hS_ne).map E).p y = if y = b then 1 else 0 := by
      intro y
      rw [finDist_map_p]
      simp_rw [uniformSubset_p]
      by_cases hy : y = b
      · subst hy
        rw [ite_eq_left rfl]
        have hfilt : (Finset.univ.filter fun x : X => E x = y) = S := rfl
        rw [hfilt]
        have hSposR : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS_ne)
        simp [hSposR]
      · rw [ite_eq_right hy]
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hnot : x ∉ S := by
          intro hmem
          have hEb : E x = b := (Finset.mem_filter.mp hmem).2
          exact hy (hx.symm.trans hEb)
        simp [hnot]
    unfold tvDist
    rw [Fintype.sum_bool]
    simp only [hmap, uniform_p, Fintype.card_bool]
    cases b <;> norm_num

/-- **Zero-Seed Deterministic Extractor Impossibility on `Cube n` (`(n - 1)`-Min-Entropy Sources):**
For every `n ≥ 1`, NO deterministic 0-seed function `E : Cube n → Bool` can extract even 1
near-uniform bit across all `(n - 1)`-min-entropy sources on `Cube n`. -/
theorem no_seedless_extractor_cube {n : ℕ} (hn : 1 ≤ n) (E : Cube n → Bool) :
    ∃ (D : FinDist (Cube n)),
      HasMinEntropy D ((n - 1 : ℕ) : ℝ) ∧
        tvDist (D.map E) (uniform Bool) = 1 / 2 := by
  have hcard : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]
  have h2 : 2 ≤ Fintype.card (Cube n) := by
    rw [hcard]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  obtain ⟨D, hmin, htv⟩ := no_seedless_extractor h2 E
  have hlog : Real.logb 2 (Fintype.card (Cube n) : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub hn, Nat.cast_one]
  rw [hlog] at hmin
  exact ⟨D, hmin, htv⟩

/-- Multi-bit zero-seed impossibility: for `n ≥ 1` and `m ≥ 1`, NO deterministic `E : Cube n → Cube m`
achieves `TV < 1 / 2` across all `(n - 1)`-min-entropy sources. -/
theorem no_seedless_extractor_cube_multi {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (E : Cube n → Cube m) :
    ∃ (D : FinDist (Cube n)),
      HasMinEntropy D ((n - 1 : ℕ) : ℝ) ∧
        1 / 2 ≤ tvDist (D.map E) (uniform (Cube m)) := by
  let bit0 : Cube m → Bool := fun y => y ⟨0, hm⟩
  obtain ⟨D, hmin, htv⟩ := no_seedless_extractor_cube hn (bit0 ∘ E)
  refine ⟨D, hmin, ?_⟩
  have hproj_unif : (uniform (Cube m)).map bit0 = uniform Bool := by
    apply finDist_ext
    intro b
    rw [finDist_map_p, uniform_p]
    simp_rw [uniform_p]
    have hcard_filt :
        (Finset.univ.filter fun y : Cube m => bit0 y = b).card = 2 ^ (m - 1) := by
      have hbij :
          (Finset.univ.filter fun y : Cube m => bit0 y = b).card =
            Fintype.card ({i : Fin m // i ≠ ⟨0, hm⟩} → Bool) := by
        refine Finset.card_bij
          (fun y _ i => y i.1) ?_ ?_ ?_
        · intro y _ ; exact Finset.mem_univ _
        · intro y₁ hy₁ y₂ hy₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
          funext i
          by_cases hi : i = ⟨0, hm⟩
          · subst hi; exact hy₁.trans hy₂.symm
          · exact congrFun heq ⟨i, hi⟩
        · intro f _
          refine ⟨fun i => if h : i = ⟨0, hm⟩ then b else f ⟨i, h⟩, ?_, ?_⟩
          · simp [bit0]
          · funext i
            simp [i.2]
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]
    have hcard_m : Fintype.card (Cube m) = 2 ^ m := by simp [Cube]
    rw [Finset.sum_const, nsmul_eq_mul, hcard_filt, hcard_m, Fintype.card_bool]
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    push_cast
    rw [hpow]
    have hpos : ((2 : ℝ) ^ (m - 1)) ≠ 0 := by positivity
    field_simp [hpos]
  have hdp := tvDist_map_le (D.map E) (uniform (Cube m)) bit0
  rw [finDist_map_comp, hproj_unif, htv] at hdp
  exact hdp

/-- Any strong `((n - 1), ε)`-extractor with `ε < 1 / 2` and `m ≥ 1` output bits MUST use a
nontrivial seed space (`2 ≤ |S|`, i.e., at least 1 bit of seed). -/
theorem strongExtractor_requires_seed {S : Type*} [Fintype S] [Nonempty S] {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {E : S → Cube n → Cube m} {ε : ℝ}
    (hE : IsStrongExtractor E ((n - 1 : ℕ) : ℝ) ε) (hε : ε < 1 / 2) :
    2 ≤ Fintype.card S := by
  by_contra hlt
  have hcard1 : Fintype.card S = 1 := by
    have hpos : 0 < Fintype.card S := Fintype.card_pos
    omega
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have huniq : ∀ s : S, s = s₀ := fun s =>
    Fintype.card_le_one_iff.mp (le_of_eq hcard1) s s₀
  obtain ⟨D, hmin, htv⟩ := no_seedless_extractor_cube_multi hn hm (E s₀)
  have hbound := hE D hmin
  have hdp := tvDist_map_le (extJointDist E D) (uniform (S × Cube m)) Prod.snd
  have hsnd_ext : (extJointDist E D).map Prod.snd = D.map (E s₀) := by
    apply finDist_ext
    intro y
    rw [finDist_map_p, finDist_map_p]
    have honly :
        ∑ s : S, ∑ z : Cube m, (if z = y then (extJointDist E D).p (s, z) else 0) =
          (extJointDist E D).p (s₀, y) := by
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hne; exact absurd (huniq s) hne
      · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
    calc ∑ p ∈ Finset.univ.filter (fun p : S × Cube m => p.2 = y), (extJointDist E D).p p
        = ∑ s : S, ∑ z : Cube m, (if z = y then (extJointDist E D).p (s, z) else 0) := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
      _ = (extJointDist E D).p (s₀, y) := honly
      _ = ∑ x ∈ Finset.univ.filter (fun x : Cube n => E s₀ x = y), D.p x := by
          rw [extJointDist_p, hcard1]; simp
  have hsnd_unif : (uniform (S × Cube m)).map Prod.snd = uniform (Cube m) := by
    apply finDist_ext
    intro y
    rw [finDist_map_p, uniform_p, Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [uniform_p]
    rw [Finset.sum_eq_single s₀]
    · simp [Fintype.card_prod, hcard1]
    · intro s _ hne; exact absurd (huniq s) hne
    · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
  rw [hsnd_ext, hsnd_unif] at hdp
  linarith

/-- **Information-Theoretic Output Ceiling for Strong Extractors:**
If `E : S → X → Cube m` is a strong `(k, ε)`-extractor and `T ⊆ X` is any nonempty subset with
`2^k ≤ |T|`, then `(1 - ε) · 2^m ≤ |T|` (regardless of seed length `|S|`, a strong extractor
cannot exceed `k + log₂(1 / (1 - ε))` output bits). -/
theorem strongExtractor_output_ceiling {S X : Type*} [Fintype S] [Nonempty S] [Fintype X]
    [DecidableEq X] {m : ℕ} {E : S → X → Cube m} {k ε : ℝ}
    (hE : IsStrongExtractor E k ε) (T : Finset X) (hT : T.Nonempty)
    (hTcard : (2 : ℝ) ^ k ≤ (T.card : ℝ)) :
    (1 - ε) * (2 : ℝ) ^ m ≤ (T.card : ℝ) := by
  classical
  let D := uniformSubset T hT
  have hD : HasMinEntropy D k := by
    have hlog : k ≤ Real.logb 2 (T.card : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Real.rpow_pos_of_pos (by norm_num) k) hTcard
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
      exact h1
    exact (uniformSubset_minEntropy_and_collProb T hT).1.mono hlog
  let A : Finset (S × Cube m) :=
    (Finset.univ ×ˢ T).image (fun p : S × X => (p.1, E p.1 p.2))
  have hA_card : A.card ≤ Fintype.card S * T.card := by
    calc A.card ≤ (Finset.univ ×ˢ T).card := Finset.card_image_le
      _ = Fintype.card S * T.card := by rw [Finset.card_product, Finset.card_univ]
  have hA_mass1 : ∑ z ∈ A, (extJointDist E D).p z = 1 := by
    rw [← (extJointDist E D).sum_eq_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    rcases z with ⟨s, y⟩
    rw [extJointDist_p]
    have hsum0 : ∑ x ∈ Finset.univ.filter (fun x : X => E s x = y), D.p x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hEx : E s x = y := (Finset.mem_filter.mp hx).2
      have hxT : x ∉ T := by
        intro hmem
        apply hz
        exact Finset.mem_image.mpr
          ⟨(s, x), Finset.mem_product.mpr ⟨Finset.mem_univ s, hmem⟩, by simp [hEx]⟩
      simp [D, uniformSubset, hxT]
    rw [hsum0, mul_zero]
  have hA_unif :
      ∑ z ∈ A, (uniform (S × Cube m)).p z =
        (A.card : ℝ) / ((Fintype.card S : ℝ) * (2 : ℝ) ^ m) := by
    unfold uniform
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
    have hcard_m : Fintype.card (Cube m) = 2 ^ m := by simp [Cube]
    rw [hcard_m]
    push_cast
    rw [div_eq_mul_inv]
  have htv := (prob_event_sub_le_tvDist (extJointDist E D) (uniform (S × Cube m)) A).trans (hE D hD)
  rw [hA_mass1, hA_unif] at htv
  have hle1 : 1 - (A.card : ℝ) / ((Fintype.card S : ℝ) * (2 : ℝ) ^ m) ≤ ε :=
    (le_abs_self _).trans htv
  have hSpos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : (0 : ℝ) < (Fintype.card S : ℝ) * (2 : ℝ) ^ m := by positivity
  have hA_cardR : (A.card : ℝ) ≤ (Fintype.card S : ℝ) * (T.card : ℝ) := by exact_mod_cast hA_card
  have hmul : (1 - ε) * ((Fintype.card S : ℝ) * (2 : ℝ) ^ m) ≤ (A.card : ℝ) := by
    have hsub : 1 - ε ≤ (A.card : ℝ) / ((Fintype.card S : ℝ) * (2 : ℝ) ^ m) := by linarith
    exact (le_div_iff₀ hden_pos).mp hsub
  have hcomb : (Fintype.card S : ℝ) * ((1 - ε) * (2 : ℝ) ^ m) ≤ (Fintype.card S : ℝ) * (T.card : ℝ) := by
    linarith
  nlinarith

/-! ## Part 4 — Concrete Bitcoin `secp256k1` Small-Bias, Min-Entropy & Seeded Extraction Floors -/

/-- Explicit `272`-bit-seed (`r = 136`) AGHP small-bias generator on `Cube 256` for `secp256k1`
bit-width `256`. -/
def secp256k1AGHP : AGHPSeed 136 → Cube 256 :=
  aghpGen 136 256 (by omega)

theorem secp256k1_aghp_seed_card : Fintype.card (AGHPSeed 136) = 2 ^ 272 := by
  have h := card_aghpSeed 136 (by omega)
  rwa [show 2 * 136 = 272 by decide] at h

/-- **Concrete `secp256k1` 256-Bit AGHP Small-Bias Generator (`r = 136`, `272`-bit seed):**
1. `secp256k1AGHP` is strictly `2⁻¹²⁸`-biased over `{0, 1}²⁵⁶` (`255 / 2¹³⁶ < 2⁻¹²⁸`).
2. Every `k`-coordinate projection (`ι : Fin k ↪ Fin 256`) has total variation distance at most
   `2^(k / 2 - 129)` from `uniform (Cube k)`. -/
theorem secp256k1_aghp_small_bias_256 :
    IsEpsBiasedSpace secp256k1AGHP ((2 : ℝ) ^ (-(128 : ℝ))) ∧
      ∀ (k : ℕ) (ι : Fin k ↪ Fin 256),
        tvDist ((sampleDist secp256k1AGHP).map (projCube ι)) (uniform (Cube k)) ≤
          (2 : ℝ) ^ ((k : ℝ) / 2 - 129) := by
  have hbias_le : (((256 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (136 : ℕ)) ≤ (2 : ℝ) ^ (-(128 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) ^ (128 : ℝ) = (2 : ℝ) ^ (128 : ℕ) by exact_mod_cast Real.rpow_natCast (2 : ℝ) 128]
    norm_num
  have hbiased : IsEpsBiasedSpace secp256k1AGHP ((2 : ℝ) ^ (-(128 : ℝ))) :=
    (aghp_poly_isEpsBiased 136 256 (by omega)).mono hbias_le
  refine ⟨hbiased, fun k ι => ?_⟩
  have htv := vazirani_proj_almost_kWise_sqrt hbiased ι
  refine htv.trans ?_
  have hsqrt : Real.sqrt ((2 : ℝ) ^ k) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]; norm_num
  rw [hsqrt, hhalf, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine le_of_eq (congrArg ((2 : ℝ) ^ ·) ?_)
  ring

/-- Uniform `secp256k1` public-key distribution `k • G` (`k ~ U_{ZMod n}`). -/
def secpPubKeyDist : FinDist Secp256k1.Subgroup :=
  SubmodularEntropyFloor.secpUniform.map SubmodularEntropyFloor.secpPublicKey

/-- Uniform `secp256k1` compressed `x`-coordinate distribution `pointX (k • G)` (`k ~ U_{ZMod n}`). -/
def secpXCoordDist : FinDist (Option (ZMod Secp256k1.p)) :=
  SubmodularEntropyFloor.secpUniform.map SubmodularEntropyFloor.keyX

theorem secpPubKeyDist_eq_uniform :
    secpPubKeyDist = uniform Secp256k1.Subgroup := by
  classical
  apply finDist_ext
  intro P
  obtain ⟨k, rfl⟩ := Secp256k1.smul_gen_bijective.surjective P
  unfold secpPubKeyDist SubmodularEntropyFloor.secpUniform
  rw [finDist_map_p, uniform_p]
  have hfilt :
      Finset.univ.filter (fun t : ZMod Secp256k1.n =>
        SubmodularEntropyFloor.secpPublicKey t = k • Secp256k1.gen) = {k} := by
    ext t
    simp [SubmodularEntropyFloor.secpPublicKey, Secp256k1.smul_gen_bijective.injective.eq_iff]
  change ∑ w ∈ Finset.univ.filter (fun t : ZMod Secp256k1.n =>
      SubmodularEntropyFloor.secpPublicKey t = k • Secp256k1.gen), (uniform (ZMod Secp256k1.n)).p w =
    (Fintype.card Secp256k1.Subgroup : ℝ)⁻¹
  rw [hfilt, Finset.sum_singleton, uniform_p, ZMod.card, Secp256k1.card_subgroup]

/-- **Concrete `secp256k1` Public-Key Min-Entropy & Collision-Probability Floor:**
The uniform `secp256k1` public-key distribution has exact collision probability `1 / n < 2⁻²⁵⁵`
and min-entropy `log₂ n > 255` bits. -/
theorem secp256k1_pubkey_minEntropy :
    collProb secpPubKeyDist = (Secp256k1.n : ℝ)⁻¹ ∧
      collProb secpPubKeyDist < (2 : ℝ) ^ (-(255 : ℝ)) ∧
      HasMinEntropy secpPubKeyDist (Real.logb 2 (Secp256k1.n : ℝ)) ∧
      HasMinEntropy secpPubKeyDist 255 ∧
      (255 : ℝ) < Real.logb 2 (Secp256k1.n : ℝ) := by
  have hn_gt : (2 : ℝ) ^ (255 : ℕ) < (Secp256k1.n : ℝ) := by
    exact_mod_cast (show 2 ^ 255 < Secp256k1.n by decide)
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := Nat.cast_pos.mpr Secp256k1.n_prime.pos
  have hcp : collProb secpPubKeyDist = (Secp256k1.n : ℝ)⁻¹ := by
    rw [secpPubKeyDist_eq_uniform]
    unfold collProb
    simp only [uniform_p, Finset.sum_const, Finset.card_univ, Secp256k1.card_subgroup, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hcp_lt : collProb secpPubKeyDist < (2 : ℝ) ^ (-(255 : ℝ)) := by
    rw [hcp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) ^ (255 : ℝ) = (2 : ℝ) ^ (255 : ℕ) by exact_mod_cast Real.rpow_natCast (2 : ℝ) 255]
    exact (inv_lt_inv₀ hn_pos (by positivity)).mpr hn_gt
  have hlog_gt : (255 : ℝ) < Real.logb 2 (Secp256k1.n : ℝ) := by
    have h1 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hn_gt
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h1
  have hmin_log : HasMinEntropy secpPubKeyDist (Real.logb 2 (Secp256k1.n : ℝ)) := by
    intro P
    rw [secpPubKeyDist_eq_uniform, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    simp [uniform_p, Secp256k1.card_subgroup]
  exact ⟨hcp, hcp_lt, hmin_log, hmin_log.mono hlog_gt.le, hlog_gt⟩

/-- **Concrete `secp256k1` Compressed `x`-Coordinate Min-Entropy & Collision-Probability Floor:**
Even after discarding the `y`-coordinate sign bit (collapsing `k • G` and `(-k) • G` into 2-to-1
fibers), `secpXCoordDist` retains collision probability `≤ 2 / n < 2⁻²⁵⁴` and min-entropy
`log₂ n - 1 > 254` bits. -/
theorem secp256k1_xCoord_minEntropy :
    collProb secpXCoordDist ≤ 2 / (Secp256k1.n : ℝ) ∧
      collProb secpXCoordDist < (2 : ℝ) ^ (-(254 : ℝ)) ∧
      HasMinEntropy secpXCoordDist (Real.logb 2 (Secp256k1.n : ℝ) - 1) ∧
      HasMinEntropy secpXCoordDist 254 ∧
      (254 : ℝ) < Real.logb 2 (Secp256k1.n : ℝ) - 1 := by
  classical
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := Nat.cast_pos.mpr Secp256k1.n_prime.pos
  have hn_gt : (2 : ℝ) ^ (255 : ℕ) < (Secp256k1.n : ℝ) := by
    exact_mod_cast (show 2 ^ 255 < Secp256k1.n by decide)
  have hpoint_le : ∀ y : Option (ZMod Secp256k1.p), secpXCoordDist.p y ≤ 2 / (Secp256k1.n : ℝ) := by
    intro y
    unfold secpXCoordDist SubmodularEntropyFloor.secpUniform
    rw [finDist_map_p]
    simp_rw [uniform_p]
    rw [Finset.sum_const, nsmul_eq_mul, ZMod.card, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases hex : ∃ k : ZMod Secp256k1.n, SubmodularEntropyFloor.keyX k = y
    · obtain ⟨k, rfl⟩ := hex
      have hcard_le : (Finset.univ.filter fun t : ZMod Secp256k1.n =>
          SubmodularEntropyFloor.keyX t = SubmodularEntropyFloor.keyX k).card ≤ 2 := by
        rw [SubmodularEntropyFloor.keyX_fiber]
        exact (Finset.card_insert_le _ _).trans (by simp)
      exact_mod_cast hcard_le
    · have hemp : Finset.univ.filter (fun t : ZMod Secp256k1.n =>
          SubmodularEntropyFloor.keyX t = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _ ht
        exact hex ⟨t, ht⟩
      rw [hemp]
      norm_num
  have hcp_le : collProb secpXCoordDist ≤ 2 / (Secp256k1.n : ℝ) :=
    collProb_le_max secpXCoordDist hpoint_le
  have htwo_div_lt : 2 / (Secp256k1.n : ℝ) < (2 : ℝ) ^ (-(254 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) ^ (254 : ℝ) = (2 : ℝ) ^ (254 : ℕ) by exact_mod_cast Real.rpow_natCast (2 : ℝ) 254,
      div_eq_mul_inv]
    have hmul : 2 * (2 : ℝ) ^ (254 : ℕ) < (Secp256k1.n : ℝ) := by
      have hpow : 2 * (2 : ℝ) ^ (254 : ℕ) = (2 : ℝ) ^ (255 : ℕ) := by norm_num
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (254 : ℕ) := by positivity
    have hstep := (inv_lt_inv₀ hn_pos (show (0 : ℝ) < 2 * (2 : ℝ) ^ (254 : ℕ) by positivity)).mpr hmul
    have hmul2 := mul_lt_mul_of_pos_left hstep (by norm_num : (0 : ℝ) < 2)
    have hrew : 2 * (2 * (2 : ℝ) ^ (254 : ℕ))⁻¹ = ((2 : ℝ) ^ (254 : ℕ))⁻¹ := by
      field_simp [h2pos.ne']
    linarith
  have hlog_gt : (254 : ℝ) < Real.logb 2 (Secp256k1.n : ℝ) - 1 := by
    have h255 := secp256k1_pubkey_minEntropy.2.2.2.2
    linarith
  have hmin_log : HasMinEntropy secpXCoordDist (Real.logb 2 (Secp256k1.n : ℝ) - 1) := by
    intro y
    have hrpow : (2 : ℝ) ^ (-(Real.logb 2 (Secp256k1.n : ℝ) - 1)) = 2 / (Secp256k1.n : ℝ) := by
      have hexp : -(Real.logb 2 (Secp256k1.n : ℝ) - 1) = 1 - Real.logb 2 (Secp256k1.n : ℝ) := by ring
      rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    rw [hrpow]
    exact hpoint_le y
  exact ⟨hcp_le, hcp_le.trans_lt htwo_div_lt, hmin_log, hmin_log.mono hlog_gt.le, hlog_gt⟩

/-- Explicit `256`-bit-seed 2-universal extractor on Bitcoin's `Secp256k1.Subgroup`
(`|Subgroup| = n < 2²⁵⁶`). -/
def secp256k1PubKeyExtractor (m : ℕ) (hm : m ≤ 256) :
    GF2 256 → Secp256k1.Subgroup → Cube m :=
  gf2EmbedHash 256 m (by omega) hm (by rw [Secp256k1.card_subgroup]; exact le_of_lt Secp256k1.n_bit_bounds.2)

/-- Explicit `256`-bit-seed 2-universal extractor on compressed `secp256k1` `x`-coordinates
(`|Option (ZMod p)| = p + 1 < 2²⁵⁶`). -/
def secp256k1XCoordExtractor (m : ℕ) (hm : m ≤ 256) :
    GF2 256 → Option (ZMod Secp256k1.p) → Cube m :=
  gf2EmbedHash 256 m (by omega) hm (by
    rw [Fintype.card_option, ZMod.card]
    decide)

theorem secp256k1PubKeyExtractor_isTwoUniversal (m : ℕ) (hm : m ≤ 256) :
    IsTwoUniversal (secp256k1PubKeyExtractor m hm) :=
  gf2EmbedHash_isTwoUniversal 256 m (by omega) hm _

theorem secp256k1XCoordExtractor_isTwoUniversal (m : ℕ) (hm : m ≤ 256) :
    IsTwoUniversal (secp256k1XCoordExtractor m hm) :=
  gf2EmbedHash_isTwoUniversal 256 m (by omega) hm _

/-- **Concrete `secp256k1` Leftover Hash Lemma (128-Bit Public-Key Extraction):**
Applying ANY 2-universal hash family `H : S → Secp256k1.Subgroup → Cube 128` to a uniform
`secp256k1` public key extracts `128` bits within total variation distance `< 2⁻⁶⁴ < 2⁻⁶³` of
uniform, even jointly with the public hash seed `S`. -/
theorem secp256k1_lhl_extract_128_bits {S : Type*} [Fintype S] [Nonempty S]
    (H : S → Secp256k1.Subgroup → Cube 128) (hH : IsTwoUniversal H) :
    tvDist (extJointDist H secpPubKeyDist) (uniform (S × Cube 128)) < (2 : ℝ) ^ (-(63 : ℝ)) := by
  have hlhl := (leftover_hash_lemma hH secp256k1_pubkey_minEntropy.2.2.2.1).1
  have hcp := secp256k1_pubkey_minEntropy.2.1
  have hprod_lt : (2 : ℝ) ^ (128 : ℕ) * collProb secpPubKeyDist < (2 : ℝ) ^ (-(126 : ℝ)) := by
    calc (2 : ℝ) ^ (128 : ℕ) * collProb secpPubKeyDist
        < (2 : ℝ) ^ (128 : ℕ) * (2 : ℝ) ^ (-(255 : ℝ)) :=
          mul_lt_mul_of_pos_left hcp (by positivity)
      _ = (2 : ℝ) ^ (128 : ℝ) * (2 : ℝ) ^ (-(255 : ℝ)) := by
          rw [show (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ (128 : ℝ) by
            exact_mod_cast (Real.rpow_natCast (2 : ℝ) 128).symm]
      _ = (2 : ℝ) ^ ((128 : ℝ) + -(255 : ℝ)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ < (2 : ℝ) ^ (-(126 : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hsqrt_lt : Real.sqrt ((2 : ℝ) ^ (128 : ℕ) * collProb secpPubKeyDist) < (2 : ℝ) ^ (-(63 : ℝ)) := by
    calc Real.sqrt ((2 : ℝ) ^ (128 : ℕ) * collProb secpPubKeyDist)
        < Real.sqrt ((2 : ℝ) ^ (-(126 : ℝ))) :=
          Real.sqrt_lt_sqrt (mul_nonneg (by positivity) (collProb_nonneg _)) hprod_lt
      _ = ((2 : ℝ) ^ (-(126 : ℝ))) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow _
      _ = (2 : ℝ) ^ ((-(126 : ℝ)) * (1 / 2 : ℝ)) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ (-(63 : ℝ)) := by congr 1; norm_num
  have hpos63 : (0 : ℝ) < (2 : ℝ) ^ (-(63 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  calc tvDist (extJointDist H secpPubKeyDist) (uniform (S × Cube 128))
      ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (128 : ℕ) * collProb secpPubKeyDist) := hlhl
    _ < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(63 : ℝ)) := mul_lt_mul_of_pos_left hsqrt_lt (by norm_num)
    _ < (2 : ℝ) ^ (-(63 : ℝ)) := by linarith

/-- Explicit 256-bit-seed instantiation of `secp256k1_lhl_extract_128_bits`. -/
theorem secp256k1_explicit_extract_128_bits :
    tvDist (extJointDist (secp256k1PubKeyExtractor 128 (by omega)) secpPubKeyDist)
      (uniform (GF2 256 × Cube 128)) < (2 : ℝ) ^ (-(63 : ℝ)) :=
  secp256k1_lhl_extract_128_bits _ (secp256k1PubKeyExtractor_isTwoUniversal 128 (by omega))

/-- **Concrete `secp256k1` Leftover Hash Lemma (128-Bit Compressed `x`-Coordinate Extraction):**
Even hashing ONLY the compressed `x`-coordinate of a uniform `secp256k1` public key with ANY
2-universal hash family extracts `128` near-uniform bits with statistical distance `< 2⁻⁶⁴ < 2⁻⁶³`
from `(U_S, U₁₂₈)`. -/
theorem secp256k1_lhl_extract_xCoord_128_bits {S : Type*} [Fintype S] [Nonempty S]
    (H : S → Option (ZMod Secp256k1.p) → Cube 128) (hH : IsTwoUniversal H) :
    tvDist (extJointDist H secpXCoordDist) (uniform (S × Cube 128)) < (2 : ℝ) ^ (-(63 : ℝ)) := by
  have hlhl := (leftover_hash_lemma hH secp256k1_xCoord_minEntropy.2.2.2.1).1
  have hcp := secp256k1_xCoord_minEntropy.2.1
  have hprod_lt : (2 : ℝ) ^ (128 : ℕ) * collProb secpXCoordDist < (2 : ℝ) ^ (-(126 : ℝ)) := by
    calc (2 : ℝ) ^ (128 : ℕ) * collProb secpXCoordDist
        < (2 : ℝ) ^ (128 : ℕ) * (2 : ℝ) ^ (-(254 : ℝ)) :=
          mul_lt_mul_of_pos_left hcp (by positivity)
      _ = (2 : ℝ) ^ (128 : ℝ) * (2 : ℝ) ^ (-(254 : ℝ)) := by
          rw [show (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ (128 : ℝ) by
            exact_mod_cast (Real.rpow_natCast (2 : ℝ) 128).symm]
      _ = (2 : ℝ) ^ ((128 : ℝ) + -(254 : ℝ)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ (-(126 : ℝ)) := by congr 1; norm_num
  have hsqrt_lt : Real.sqrt ((2 : ℝ) ^ (128 : ℕ) * collProb secpXCoordDist) < (2 : ℝ) ^ (-(63 : ℝ)) := by
    calc Real.sqrt ((2 : ℝ) ^ (128 : ℕ) * collProb secpXCoordDist)
        < Real.sqrt ((2 : ℝ) ^ (-(126 : ℝ))) :=
          Real.sqrt_lt_sqrt (mul_nonneg (by positivity) (collProb_nonneg _)) hprod_lt
      _ = ((2 : ℝ) ^ (-(126 : ℝ))) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow _
      _ = (2 : ℝ) ^ ((-(126 : ℝ)) * (1 / 2 : ℝ)) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ (-(63 : ℝ)) := by congr 1; norm_num
  have hpos63 : (0 : ℝ) < (2 : ℝ) ^ (-(63 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  calc tvDist (extJointDist H secpXCoordDist) (uniform (S × Cube 128))
      ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (128 : ℕ) * collProb secpXCoordDist) := hlhl
    _ < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(63 : ℝ)) := mul_lt_mul_of_pos_left hsqrt_lt (by norm_num)
    _ < (2 : ℝ) ^ (-(63 : ℝ)) := by linarith

/-- Explicit 256-bit-seed instantiation of `secp256k1_lhl_extract_xCoord_128_bits`. -/
theorem secp256k1_explicit_extract_xCoord_128_bits :
    tvDist (extJointDist (secp256k1XCoordExtractor 128 (by omega)) secpXCoordDist)
      (uniform (GF2 256 × Cube 128)) < (2 : ℝ) ^ (-(63 : ℝ)) :=
  secp256k1_lhl_extract_xCoord_128_bits _ (secp256k1XCoordExtractor_isTwoUniversal 128 (by omega))

/-- **Adversarial `secp256k1` Key-Source Extraction Floor:**
For ANY adversarial key distribution `D : FinDist Secp256k1.Subgroup` retaining `k` bits of
min-entropy (`HasMinEntropy D k`), `secp256k1PubKeyExtractor m` (`m ≤ 256`) is a strong
`(k, (1 / 2) · 2^((m - k) / 2))`-extractor. -/
theorem secp256k1_adversarial_source_extract (m : ℕ) (hm : m ≤ 256) (k : ℝ) :
    IsStrongExtractor (secp256k1PubKeyExtractor m hm) k
      ((1 / 2 : ℝ) * (2 : ℝ) ^ (((m : ℝ) - k) / 2)) :=
  twoUniversal_isStrongExtractor (secp256k1PubKeyExtractor_isTwoUniversal m hm) k

/-- **Goldreich–Levin Seeded 1-Bit Extraction on `secp256k1` Private Keys:**
Using `GoldreichLevin.innerProdMod2` directly on the 256-bit encoding `encodeNat 256 x.val` of
`secp256k1` scalars `x : ZMod Secp256k1.n` yields a strong `(k, (1 / 2) · 2^((1 - k) / 2))`-extractor;
for a uniform `secp256k1` key, `(r, ⟨r, x⟩)` is within `< 2⁻¹²⁸` of `(U₂₅₆, U₁)`. -/
def secp256k1GLHash (r : Cube 256) (x : ZMod Secp256k1.n) : Cube 1 :=
  glInnerProdHash 256 r (CircuitDefs.encodeNat 256 x.val)

theorem secp256k1_gl_seeded_extract :
    (∀ k : ℝ, IsStrongExtractor secp256k1GLHash k
      ((1 / 2 : ℝ) * (2 : ℝ) ^ ((1 - k) / 2))) ∧
      tvDist (extJointDist secp256k1GLHash SubmodularEntropyFloor.secpUniform)
        (uniform (Cube 256 × Cube 1)) < (2 : ℝ) ^ (-(128 : ℝ)) := by
  have henc_inj : Function.Injective (fun x : ZMod Secp256k1.n => CircuitDefs.encodeNat 256 x.val) := by
    intro x y h
    have hx : x.val < 2 ^ 256 := lt_trans (ZMod.val_lt x) Secp256k1.n_bit_bounds.2
    have hy : y.val < 2 ^ 256 := lt_trans (ZMod.val_lt y) Secp256k1.n_bit_bounds.2
    exact ZMod.val_injective Secp256k1.n (CircuitDefs.encodeNat_injective_on hx hy h)
  have h2u : IsTwoUniversal secp256k1GLHash :=
    isTwoUniversal_comp_inj (glInnerProdHash_isTwoUniversal 256) henc_inj
  refine ⟨fun k => by simpa using twoUniversal_isStrongExtractor h2u k, ?_⟩
  have hcp_unif : collProb SubmodularEntropyFloor.secpUniform = (Secp256k1.n : ℝ)⁻¹ := by
    have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := Nat.cast_pos.mpr Secp256k1.n_prime.pos
    unfold collProb SubmodularEntropyFloor.secpUniform
    simp only [uniform_p, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hn_gt : (2 : ℝ) ^ (255 : ℕ) < (Secp256k1.n : ℝ) := by
    exact_mod_cast (show 2 ^ 255 < Secp256k1.n by decide)
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := Nat.cast_pos.mpr Secp256k1.n_prime.pos
  have hcp_lt : collProb SubmodularEntropyFloor.secpUniform < (2 : ℝ) ^ (-(255 : ℝ)) := by
    rw [hcp_unif, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) ^ (255 : ℝ) = (2 : ℝ) ^ (255 : ℕ) by exact_mod_cast Real.rpow_natCast (2 : ℝ) 255]
    exact (inv_lt_inv₀ hn_pos (by positivity)).mpr hn_gt
  have hlhl := leftover_hash_lemma_collProb h2u SubmodularEntropyFloor.secpUniform
  have hcard1 : (Fintype.card (Cube 1) : ℝ) = 2 := by simp [Cube]
  rw [hcard1] at hlhl
  have hprod_lt : 2 * collProb SubmodularEntropyFloor.secpUniform < (2 : ℝ) ^ (-(254 : ℝ)) := by
    calc 2 * collProb SubmodularEntropyFloor.secpUniform
        < 2 * (2 : ℝ) ^ (-(255 : ℝ)) := mul_lt_mul_of_pos_left hcp_lt (by norm_num)
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(255 : ℝ)) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((1 : ℝ) + -(255 : ℝ)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ (-(254 : ℝ)) := congrArg ((2 : ℝ) ^ ·) (by norm_num)
  have hsqrt_lt :
      Real.sqrt (2 * collProb SubmodularEntropyFloor.secpUniform) < (2 : ℝ) ^ (-(127 : ℝ)) := by
    calc Real.sqrt (2 * collProb SubmodularEntropyFloor.secpUniform)
        < Real.sqrt ((2 : ℝ) ^ (-(254 : ℝ))) :=
          Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) (collProb_nonneg _)) hprod_lt
      _ = ((2 : ℝ) ^ (-(254 : ℝ))) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow _
      _ = (2 : ℝ) ^ ((-(254 : ℝ)) * (1 / 2 : ℝ)) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ (-(127 : ℝ)) := congrArg ((2 : ℝ) ^ ·) (by norm_num)
  have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(127 : ℝ)) = (2 : ℝ) ^ (-(128 : ℝ)) := by
    have h1 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
    rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact congrArg ((2 : ℝ) ^ ·) (by norm_num)
  calc tvDist (extJointDist secp256k1GLHash SubmodularEntropyFloor.secpUniform)
        (uniform (Cube 256 × Cube 1))
      ≤ (1 / 2 : ℝ) * Real.sqrt (2 * collProb SubmodularEntropyFloor.secpUniform) := hlhl
    _ < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(127 : ℝ)) := mul_lt_mul_of_pos_left hsqrt_lt (by norm_num)
    _ = (2 : ℝ) ^ (-(128 : ℝ)) := hhalf

/-- **Zero-Seed Deterministic Extractor Impossibility on Bitcoin's `secp256k1` Subgroup:**
Unconditionally, for EVERY deterministic seedless function `E : Secp256k1.Subgroup → Bool`,
there exists a nonempty key subset `T ⊆ Secp256k1.Subgroup` of **exact size `(n - 1) / 2`**
(with `2²⁵⁴ < T.card` and min-entropy `log₂ T.card > 254` bits) on which `E` is constant, so
`TV(E(U_T), U₁) = 1 / 2` (ruling out any seedless extractor with `TV < 1 / 2`). -/
theorem secp256k1_no_seedless_extractor (E : Secp256k1.Subgroup → Bool) :
    ∃ (T : Finset Secp256k1.Subgroup) (hT : T.Nonempty),
      T.card = (Secp256k1.n - 1) / 2 ∧
        2 ^ 254 < T.card ∧
        HasMinEntropy (uniformSubset T hT) 254 ∧
        (254 : ℝ) < Real.logb 2 (T.card : ℝ) ∧
        tvDist ((uniformSubset T hT).map E) (uniform Bool) = 1 / 2 := by
  classical
  let Strue : Finset Secp256k1.Subgroup := Finset.univ.filter fun P => E P = true
  let Sfalse : Finset Secp256k1.Subgroup := Finset.univ.filter fun P => E P = false
  have hdisj : Disjoint Strue Sfalse := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    simp only [Strue, Sfalse, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    cases h2
  have hunion : Strue ∪ Sfalse = Finset.univ := by
    ext P
    simp only [Strue, Sfalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases E P
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hsum_card : Strue.card + Sfalse.card = Secp256k1.n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Secp256k1.card_subgroup]
  have hhalf_lt : 2 ^ 254 < (Secp256k1.n - 1) / 2 := by decide
  have hhalf_ge : 2 * ((Secp256k1.n - 1) / 2) + 1 = Secp256k1.n := by decide
  have hex_b :
      ∃ b : Bool, (Secp256k1.n - 1) / 2 ≤ (Finset.univ.filter fun P : Secp256k1.Subgroup => E P = b).card := by
    by_cases h : Sfalse.card ≤ Strue.card
    · exact ⟨true, by change (Secp256k1.n - 1) / 2 ≤ Strue.card; omega⟩
    · exact ⟨false, by change (Secp256k1.n - 1) / 2 ≤ Sfalse.card; omega⟩
  obtain ⟨b, hb⟩ := hex_b
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hb
  have hT_gt : 2 ^ 254 < T.card := by omega
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hT_gtR : (2 : ℝ) ^ (254 : ℕ) < (T.card : ℝ) := by exact_mod_cast hT_gt
  have hlog_gt : (254 : ℝ) < Real.logb 2 (T.card : ℝ) := by
    have h1 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hT_gtR
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h1
  have hmin : HasMinEntropy (uniformSubset T hT_ne) 254 :=
    (uniformSubset_minEntropy_and_collProb T hT_ne).1.mono hlog_gt.le
  have hconst : ∀ P ∈ T, E P = b := fun P hP => (Finset.mem_filter.mp (hTsub hP)).2
  have hmap : ∀ y : Bool, ((uniformSubset T hT_ne).map E).p y = if y = b then 1 else 0 := by
    intro y
    rw [finDist_map_p]
    simp_rw [uniformSubset_p]
    by_cases hy : y = b
    · subst hy
      rw [ite_eq_left rfl]
      have hsum :
          ∑ P ∈ Finset.univ.filter (fun P : Secp256k1.Subgroup => E P = y),
              (if P ∈ T then (T.card : ℝ)⁻¹ else 0) =
            ∑ _P ∈ T, (T.card : ℝ)⁻¹ := by
        rw [Finset.sum_ite_mem]
        have hinter : (Finset.univ.filter fun P : Secp256k1.Subgroup => E P = y) ∩ T = T :=
          Finset.inter_eq_right.mpr hTsub
        rw [hinter]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hpos : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hT_ne)
      exact mul_inv_cancel₀ hpos
    · rw [ite_eq_right hy]
      apply Finset.sum_eq_zero
      intro P hP
      have hEy : E P = y := (Finset.mem_filter.mp hP).2
      have hnot : P ∉ T := fun hmem => hy (hEy.symm.trans (hconst P hmem))
      simp [hnot]
  have htv : tvDist ((uniformSubset T hT_ne).map E) (uniform Bool) = 1 / 2 := by
    unfold tvDist
    rw [Fintype.sum_bool]
    simp only [hmap, uniform_p, Fintype.card_bool]
    cases b <;> norm_num
  exact ⟨T, hT_ne, hTcard, hT_gt, hmin, hlog_gt, htv⟩

end RhoFloor.SmallBiasExtractorFloor
