module

public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.BooleanFourierFloor
public import RhoFloor.DecisionTreeSpectralFloor
public import RhoFloor.QuantumQueryFloor
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Partitioned pattern matrices and communication lower bounds

Alice supplies one Boolean row per block. Bob selects a coordinate and a mask
bit in each block. The Walsh transform in the mask bits separates the modes.
For mode `S`, selectors that agree on `S` give identical Alice characters,
with exactly `b^(n-S.card)` selectors per fiber.

The operator norm characterization uses the Euclidean norm on both sides.
Approximation of a Boolean value at error `ε/2` corresponds to approximation
of its sign at error `ε`. Public-coin trees have worst-case cost over seeds
and worst-case error over inputs. The disjointness application derives the
OR degree bound from Markov's inequality along a Boolean noise curve.
-/

@[expose] public section

namespace RhoFloor.LiftingQueryCommFloor

open FormulaHittingFloor BooleanFourierFloor ForsterSignRankFloor CommunicationFloor
open scoped BigOperators Matrix

noncomputable section

/-! ## 1. Fourier decomposition and exact spectral norm -/

abbrev Alice (n b : ℕ) := Fin n → Cube b
abbrev Selector (n b : ℕ) := Fin n → Fin b
abbrev Bob (n b : ℕ) := Selector n b × Cube n

def patternInput {n b : ℕ} (x : Alice n b) (y : Bob n b) : Cube n :=
  fun i => xor (x i (y.1 i)) (y.2 i)

def patternMatrix (n b : ℕ) (φ : Cube n → ℝ) : Matrix (Alice n b) (Bob n b) ℝ :=
  Matrix.of fun x y => φ (patternInput x y)

theorem patternMatrix_fourier_expansion (n b : ℕ) (φ : Cube n → ℝ) :
    patternMatrix n b φ = ∑ S, fourierCoeff φ S • patternMatrix n b (chi S) := by
  ext x y
  simpa [Matrix.sum_apply, patternMatrix, synthesis] using
    (fourier_inversion φ (patternInput x y)).symm

private theorem chi_orth {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x, chi S x * chi T x) = if S = T then (2 : ℝ)^n else 0 := by
  have hinj : Function.Injective (@mask n) := by
    intro A B h; ext i; simpa [mask] using congrFun h i
  have h := GoldreichLevin.walshChar_orthogonality (mask S) (mask T)
  simp only [hinj.eq_iff] at h
  unfold chi
  split_ifs at * <;> exact_mod_cast h

def blockMask {n b : ℕ} (S : Finset (Fin n)) (V : Selector n b) (i : Fin n) :
    Finset (Fin b) := if i ∈ S then {V i} else ∅

def rowChar {n b : ℕ} (K : Fin n → Finset (Fin b)) (x : Alice n b) : ℝ :=
  ∏ i, chi (K i) (x i)

private theorem chi_prod {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chi S x = ∏ i ∈ S, (GoldreichLevin.boolSign (x i) : ℝ) := by
  unfold chi
  rw [GoldreichLevin.walshChar_eq_prod, Int.cast_prod, ← Finset.prod_ite_mem_eq S]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> cases h : x i <;> simp [mask, hi, GoldreichLevin.boolSign]

private theorem pattern_chi {n b : ℕ} (S : Finset (Fin n)) (x : Alice n b) (y : Bob n b) :
    patternMatrix n b (chi S) x y = rowChar (blockMask S y.1) x * chi S y.2 := by
  change chi S (patternInput x y) = _
  rw [chi_prod, chi_prod S y.2, rowChar]
  have h (i : Fin n) : chi (blockMask S y.1 i) (x i) =
      if i ∈ S then (GoldreichLevin.boolSign (x i (y.1 i)) : ℝ) else 1 := by
    by_cases hi : i ∈ S <;> simp [blockMask, hi, chi_prod]
  simp_rw [h]
  rw [Finset.prod_ite_mem_eq, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h₁ : x i (y.1 i) <;> cases h₂ : y.2 i <;>
    simp [patternInput, h₁, h₂, GoldreichLevin.boolSign]

private theorem rowChar_orth {n b : ℕ} (K L : Fin n → Finset (Fin b)) :
    (∑ x, rowChar K x * rowChar L x) =
      if K = L then (Fintype.card (Alice n b) : ℝ) else 0 := by
  simp only [rowChar, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (z : Cube b) => chi (K i) z * chi (L i) z)]
  simp_rw [chi_orth]
  split_ifs with he
  · subst L
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem mask_support {n b : ℕ} {S T : Finset (Fin n)} {V W : Selector n b}
    (h : blockMask S V = blockMask T W) : S = T := by
  ext i
  have he := congrFun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [blockMask]

theorem patternMatrix_fourier_orth {n b : ℕ} {S T : Finset (Fin n)} (hst : S ≠ T) :
    (patternMatrix n b (chi S))ᵀ * patternMatrix n b (chi T) = 0 ∧
    patternMatrix n b (chi S) * (patternMatrix n b (chi T))ᵀ = 0 := by
  constructor
  · ext y z
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, pattern_chi]
    simp_rw [mul_mul_mul_comm (rowChar _ _) (chi _ _), ← Finset.sum_mul, rowChar_orth,
      ite_eq_right (fun h => hst (mask_support h)), zero_mul]
  · ext x z
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_prod_type,
      pattern_chi]
    simp_rw [mul_mul_mul_comm (rowChar _ _) (chi _ _), ← Finset.mul_sum, chi_orth,
      ite_eq_right hst, mul_zero, Finset.sum_const_zero]

private theorem fiber_card {n b : ℕ} (S : Finset (Fin n)) (V : Selector n b) :
    (Finset.univ.filter (fun W => blockMask S V = blockMask S W)).card = b ^ (n-S.card) := by
  let t (i : Fin n) : Finset (Fin b) := if i ∈ S then {V i} else Finset.univ
  have he : Finset.univ.filter (fun W => blockMask S V = blockMask S W) = Fintype.piFinset t := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ S <;> simp [t, blockMask, hi, eq_comm]
  rw [he, Fintype.card_piFinset]
  simp only [t, apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
  simp [Finset.prod_ite, Finset.filter_not, Finset.card_sdiff]

/-- Squared energy of a synthesis with repeated orthogonal columns. A fiber of
identical columns contributes its multiplicity, by Cauchy–Schwarz. -/
private theorem repeated_energy {I K X : Type*} [Fintype I] [Fintype X] [DecidableEq K]
    (k : I → K) (q : K → X → ℝ) (a : I → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ho : ∀ u v, (∑ x, q u x * q v x) = if u = v then C else 0) :
    (∑ x, (∑ i, a i * q (k i) x)^2) ≤
      C * ∑ i, ((Finset.univ.filter fun j => k i = k j).card : ℝ) * (a i)^2 := by
  classical
  let D (i j : I) : ℝ := if k i = k j then 1 else 0
  have hs (i j : I) : D i j = D j i := by simp [D, eq_comm]
  have hsum (i : I) : ∑ j, D i j = ((Finset.univ.filter fun j => k i = k j).card : ℝ) := by
    simp [D, Finset.sum_boole]
  have hswap : (∑ i, ∑ j, D i j * (a j)^2) = ∑ i, ∑ j, D i j * (a i)^2 := by
    rw [Finset.sum_comm]
    simp_rw [hs]
  have hle : (∑ i, ∑ j, 2 * (D i j * (a i * a j))) ≤
      ∑ i, ∑ j, (D i j * (a i)^2 + D i j * (a j)^2) := by
    gcongr with i _ j _
    dsimp [D]
    split <;> nlinarith [sq_nonneg (a i - a j)]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hle
  rw [hswap] at hle
  simp_rw [← Finset.sum_mul, hsum] at hle
  calc
    _ = ∑ i, ∑ j, (a i * a j) * ∑ x, q (k i) x * q (k j) x := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    _ = C * ∑ i, ∑ j, D i j * (a i * a j) := by
      simp only [ho, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : k i = k j <;> simp [D, h, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC

private abbrev Mode (n b : ℕ) := Finset (Fin n) × Selector n b

private theorem mode_card {n b : ℕ} (i : Mode n b) :
    (Finset.univ.filter (fun j : Mode n b => blockMask i.1 i.2 = blockMask j.1 j.2)).card =
      b ^ (n-i.1.card) := by
  have he : Finset.univ.filter (fun j : Mode n b => blockMask i.1 i.2 = blockMask j.1 j.2) =
      ({i.1} : Finset _ ) ×ˢ (Finset.univ.filter fun W => blockMask i.1 i.2 = blockMask i.1 W) := by
    ext ⟨T,W⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    constructor
    · intro h
      exact ⟨(mask_support h).symm, (mask_support h) ▸ h⟩
    · rintro ⟨rfl,h⟩
      exact h
  simp [he, fiber_card]

/-- Diagonal norm bound, in squared form. Each selector on the active coordinates
has exactly `b^(n-|S|)` extensions. -/
theorem patternMatrix_spectral {n b : ℕ} (φ : Cube n → ℝ) {L : ℝ}
    (h : ∀ S, (b : ℝ)^(n-S.card) * (fourierCoeff φ S)^2 ≤ L) (hL : 0 ≤ L) :
    HasOpNormLe (patternMatrix n b φ)
      (Real.sqrt (Fintype.card (Alice n b) * (2:ℝ)^n * L)) := by
  classical
  refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
  let g (V : Selector n b) (S : Finset (Fin n)) := ∑ w, v (V,w) * chi S w
  let a (i : Mode n b) := fourierCoeff φ i.1 * g i.2 i.1
  have he (x : Alice n b) : (∑ y, patternMatrix n b φ x y * v y) =
      ∑ i : Mode n b, a i * rowChar (blockMask i.1 i.2) x := by
    rw [patternMatrix_fourier_expansion]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type, pattern_chi, a, g, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun V _ =>
      Finset.sum_congr rfl fun w _ => by ring
  have hp (V : Selector n b) : (∑ S, (g V S)^2) = 2^n * ∑ w, (v (V,w))^2 := by
    have ht := parseval (fun w => v (V,w))
    simp only [fourierCoeff, expCube, div_pow, ← Finset.sum_div] at ht
    field_simp at ht
    dsimp [g]
    ring_nf at ht ⊢
    nlinarith only [ht]
  simp_rw [he]
  refine (repeated_energy (fun i : Mode n b => blockMask i.1 i.2) rowChar a _ (by positivity)
    rowChar_orth).trans ?_
  rw [Real.sq_sqrt (by positivity)]
  simp only [mode_card, Nat.cast_pow, a, mul_pow]
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ i : Mode n b, L * (g i.2 i.1)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h i.1) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hp, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      ring

abbrev volume (n b : ℕ) : ℝ :=
  (Fintype.card (Alice n b) : ℝ) * (Fintype.card (Bob n b) : ℝ)

private theorem volume_pos {n b : ℕ} (hb : 0 < b) : 0 < volume n b := by
  simp [volume]
  positivity

/-- The bound in max form, with `K` any upper bound on the attenuated coefficients. -/
theorem patternMatrix_norm {n b : ℕ} (hb : 0 < b) (φ : Cube n → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ S, |fourierCoeff φ S| / (Real.sqrt b)^S.card ≤ K) :
    HasOpNormLe (patternMatrix n b φ) (Real.sqrt (volume n b) * K) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hs : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb'
  have hsq (S : Finset (Fin n)) : (b : ℝ)^(n-S.card) * (fourierCoeff φ S)^2 ≤ b^n * K^2 := by
    have ht := (div_le_iff₀ (pow_pos hs _)).mp (h S)
    have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, mul_pow, ← pow_mul, Nat.mul_comm S.card, pow_mul, Real.sq_sqrt hb'.le] at ht'
    have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
    calc
      _ ≤ (b:ℝ)^(n-S.card) * (K^2 * b^S.card) := by gcongr
      _ = _ := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hc, mul_comm]
  have ht := patternMatrix_spectral φ hsq (by positivity)
  convert ht using 1
  rw [← Real.sqrt_sq hK, ← Real.sqrt_mul (by positivity : 0 ≤ volume n b)]
  congr 1
  simp [volume, Real.sqrt_sq hK]
  ring

private theorem chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : chi S x ^ 2 = 1 := by
  unfold chi
  exact_mod_cast GoldreichLevin.walshChar_sq (mask S) x

/-- Each mode attains its singular value on a mask character supported on one
fiber of the selector restriction. -/
theorem patternMatrix_mode_lower {n b : ℕ} (hb : 0 < b) (φ : Cube n → ℝ) {B : ℝ}
    (h : HasOpNormLe (patternMatrix n b φ) B) (S : Finset (Fin n)) :
    Real.sqrt (volume n b) * (|fourierCoeff φ S| / (Real.sqrt b)^S.card) ≤ B := by
  classical
  let V : Selector n b := fun _ => ⟨0,hb⟩
  let K := blockMask S V
  let v (y : Bob n b) := if K = blockMask S y.1 then chi S y.2 else 0
  let m := (b:ℝ)^(n-S.card)
  let t := (2:ℝ)^n
  have hcnt : ((Finset.univ.filter fun W => K = blockMask S W).card : ℝ) = m := by
    simp [K, fiber_card, m]
  have hw (x : Alice n b) (W : Selector n b) :
      (∑ w : Cube n, patternMatrix n b φ x (W,w) * chi S w) =
        t * fourierCoeff φ S * rowChar (blockMask S W) x := by
    rw [patternMatrix_fourier_expansion]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, pattern_chi]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc (fourierCoeff φ _) (rowChar _ _) (chi _ _), mul_assoc _ (chi _ _),
      ← Finset.mul_sum, chi_orth]
    simp [t, mul_comm]; ring
  have he (x : Alice n b) : (∑ y, patternMatrix n b φ x y * v y) =
      m * (t * fourierCoeff φ S * rowChar K x) := by
    rw [Fintype.sum_prod_type]
    have hs (W : Selector n b) : (∑ w, patternMatrix n b φ x (W,w) * v (W,w)) =
        if K = blockMask S W then t * fourierCoeff φ S * rowChar K x else 0 := by
      by_cases hh : K = blockMask S W
      · simpa [v, hh] using hw x W
      · simp [v, hh]
    simp_rw [hs]
    simp [← Finset.sum_filter, hcnt]
  have hv : (∑ y, v y ^ 2) = m*t := by
    rw [Fintype.sum_prod_type]
    simp [v, apply_ite (fun a : ℝ => a^2), chi_sq, ← Finset.sum_filter, hcnt, t]
  have hrow (x : Alice n b) : rowChar K x ^2 = 1 := by
    simp [rowChar, ← Finset.prod_pow, chi_sq]
  have ht := h.2 v
  simp_rw [he, mul_pow, hrow, mul_one] at ht
  rw [hv] at ht
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  have hm : 0 < m := pow_pos (Nat.cast_pos.mpr hb) _
  have ht₀ : 0 < t := by positivity
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hh : ((Fintype.card (Alice n b) : ℝ) * m * t * (fourierCoeff φ S)^2) ≤ B^2 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hm ht₀)).mp
    nlinarith only [ht]
  have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hp : m * (b:ℝ)^S.card = b^n := by rw [← pow_add, Nat.sub_add_cancel hc]
  apply le_of_sq_le_sq _ h.1
  rw [mul_pow, Real.sq_sqrt (volume_pos hb).le, div_pow, sq_abs, ← pow_mul, Nat.mul_comm S.card,
    pow_mul, Real.sq_sqrt hb'.le]
  have hvol : volume n b = (Fintype.card (Alice n b) : ℝ) * (b^n*t) := by
    simp [volume,t]
  rw [hvol, ← hp, ← mul_div_assoc]
  calc
    _ = (Fintype.card (Alice n b) : ℝ) * m * t * (fourierCoeff φ S)^2 := by
      field_simp
    _ ≤ _ := hh

/-- Exact characterization of all spectral upper bounds, including the zero matrix. -/
theorem patternMatrix_exact_norm {n b : ℕ} (hb : 0 < b) (φ : Cube n → ℝ) (B : ℝ) :
    HasOpNormLe (patternMatrix n b φ) B ↔
      Real.sqrt (volume n b) * Finset.univ.sup' Finset.univ_nonempty
        (fun S => |fourierCoeff φ S| / (Real.sqrt b)^S.card) ≤ B := by
  classical
  let g (S : Finset (Fin n)) := |fourierCoeff φ S| / (Real.sqrt b)^S.card
  let K := Finset.univ.sup' Finset.univ_nonempty g
  obtain ⟨S,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have hk : 0 ≤ K := by change 0 ≤ Finset.univ.sup' _ g; rw [he]; dsimp [g]; positivity
  constructor
  · intro h
    exact he ▸ patternMatrix_mode_lower hb φ h S
  · intro hB
    have ht := patternMatrix_norm hb φ hk (fun T => Finset.le_sup' g (Finset.mem_univ T))
    have h₀ : 0 ≤ Real.sqrt (volume n b) * K := ht.1
    refine ⟨h₀.trans hB, fun v => (ht.2 v).trans ?_⟩
    gcongr

private theorem coeff_chi {n : ℕ} (S T : Finset (Fin n)) :
    fourierCoeff (chi S) T = if S = T then 1 else 0 := by
  simp only [fourierCoeff, expCube, chi_orth]
  split <;> simp

theorem patternMatrix_chi_gram {n b : ℕ} (hb : 0 < b) (S : Finset (Fin n)) :
    HasOpNormLe (patternMatrix n b (chi S))
      (Real.sqrt (volume n b) * (1 / (Real.sqrt b)^S.card)) := by
  apply patternMatrix_norm hb _ (by positivity)
  intro T
  rw [coeff_chi]
  by_cases he : S = T
  · simp [he]
  · simp [he]

/-- On Alice's blockwise Walsh basis the Gram matrix is diagonal. Its support
consists of exactly one selected coordinate in each block of `S` and none elsewhere. -/
theorem patternMatrix_chi_gram_eigenvector {n b : ℕ} (S : Finset (Fin n))
    (K : Fin n → Finset (Fin b)) :
    (patternMatrix n b (chi S) * (patternMatrix n b (chi S))ᵀ) *ᵥ rowChar K =
      (if ∃ V : Selector n b, K = blockMask S V then
        (Fintype.card (Alice n b) : ℝ) * 2^n * (b:ℝ)^(n-S.card) else 0) • rowChar K := by
  classical
  let M := patternMatrix n b (chi S)
  have ht (y : Bob n b) : (Mᵀ *ᵥ rowChar K) y =
      if K = blockMask S y.1 then (Fintype.card (Alice n b) : ℝ) * chi S y.2 else 0 := by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, pattern_chi]
    simp_rw [mul_right_comm (rowChar _ _) (chi _ _), ← Finset.sum_mul, rowChar_orth]
    by_cases he : K = blockMask S y.1 <;> simp [he, Ne.symm]
  rw [← Matrix.mulVec_mulVec]
  funext x
  change (∑ y, M x y * (Mᵀ *ᵥ rowChar K) y) = _
  simp_rw [ht]
  rw [Fintype.sum_prod_type]
  have hw (V : Selector n b) (w : Cube n) :
      M x (V,w) * (if K = blockMask S V then (Fintype.card (Alice n b) : ℝ) * chi S w else 0) =
      if K = blockMask S V then (Fintype.card (Alice n b) : ℝ) * rowChar K x else 0 := by
    by_cases he : K = blockMask S V
    · simp only [M, pattern_chi, he, ↓reduceIte]
      linear_combination (Fintype.card (Alice n b) : ℝ) * rowChar (blockMask S V) x * chi_sq S w
    · simp [he]
  simp_rw [hw]
  by_cases he : ∃ V : Selector n b, K = blockMask S V
  · obtain ⟨V,hV⟩ := he
    subst K
    simp [← Finset.sum_filter, fiber_card, Finset.sum_const]
    ring
  · simp [not_exists.mp he]

/-! ## 2. Dual polynomials and communication lifting -/

structure HasDualPoly {n : ℕ} (f : Cube n → Bool) (d : ℕ) (ε : ℝ) (ψ : Cube n → ℝ) : Prop where
  normalized : ∑ z, |ψ z| = 1
  correlation : ε ≤ ∑ z, ψ z * boolToSign f z
  pure : ∀ S : Finset (Fin n), S.card < d → fourierCoeff ψ S = 0

theorem HasDualPoly.coeff_bound {n d : ℕ} {ε : ℝ} {f : Cube n → Bool} {ψ : Cube n → ℝ}
    (h : HasDualPoly f d ε ψ) (S : Finset (Fin n)) : |fourierCoeff ψ S| ≤ 1 / 2^n := by
  rw [fourierCoeff, expCube, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, chi, Int.cast_abs.symm, GoldreichLevin.walshChar]
  simpa [apply_ite abs] using h.normalized.le

private theorem separate_cube {n d : ℕ} (f : Cube n → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (L : Submodule ℝ (Cube n → ℝ)) (hm : ∀ S : Finset (Fin n), S.card < d → chi S ∈ L)
    (hn : ∀ g ∈ L, ¬ ∀ z, |g z - boolToSign f z| ≤ ε) :
    ∃ ψ, HasDualPoly f d ε ψ := by
  classical
  let F := boolToSign f
  have dis : Disjoint (L : Set (Cube n → ℝ)) (Metric.closedBall F ε) := by
    apply Set.disjoint_left.mpr
    intro g hg hb
    exact hn g hg ((pi_norm_le_iff_of_nonneg hε).mp (show ‖g-F‖ ≤ ε from hb))
  obtain ⟨l,u,v,hu,huv,hv⟩ := geometric_hahn_banach_closed_compact L.convex
    L.isClosed_of_finiteDimensional (convex_closedBall F ε) (isCompact_closedBall F ε) dis
  have hz (g : Cube n → ℝ) (hg : g ∈ L) : l g = 0 := by
    by_contra he
    have hh := hu _ (L.smul_mem (u / l g) hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ he] at hh
    exact hh.false
  let a (z : Cube n) := l (Pi.single z (1:ℝ))
  have rep (g : Cube n → ℝ) : l g = ∑ z, a z * g z := by
    have he : g = ∑ z, g z • Pi.single z (1:ℝ) := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    calc
      l g = l (∑ z, g z • Pi.single z (1:ℝ)) := congrArg l he
      _ = _ := by simp [a, mul_comm]
  let N := ∑ z, |a z|
  let e (z : Cube n) : ℝ := if 0 ≤ a z then ε else -ε
  have hb : F-e ∈ Metric.closedBall F ε := by
    change ‖F-e-F‖ ≤ ε
    rw [sub_sub_cancel_left, norm_neg]
    apply (pi_norm_le_iff_of_nonneg hε).mpr
    intro z
    simp [e, apply_ite norm, Real.norm_eq_abs, abs_of_nonneg hε]
  have he : l e = ε*N := by
    rw [rep, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : 0 ≤ a z <;> simp [e,abs_of_nonneg,abs_of_neg, lt_of_not_ge, mul_comm, *]
  have hpos := hv _ hb
  rw [map_sub, he, rep] at hpos
  have hu₀ := hu _ L.zero_mem
  rw [map_zero] at hu₀
  have hN : 0 < N := by
    by_contra! h
    have hz' : ∀ z, a z = 0 := fun z => abs_nonpos_iff.mp
      ((Finset.single_le_sum (f := fun t => |a t|) (fun t _ => abs_nonneg _) (Finset.mem_univ z)).trans h)
    simp [N, hz'] at hpos
    linarith
  refine ⟨fun z => a z / N, ⟨?_, ?_, ?_⟩⟩
  · simp only [abs_div, abs_of_pos hN, ← Finset.sum_div]
    exact div_self hN.ne'
  · simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    apply (le_div_iff₀ hN).mpr
    linarith
  · intro S hS
    have hh := hz _ (hm S hS)
    rw [rep] at hh
    simp [fourierCoeff, expCube, div_mul_eq_mul_div, ← Finset.sum_div, hh]

private def lowEval (n k : ℕ) : Submodule ℝ (Cube n → ℝ) where
  carrier := {g | ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ k ∧
    ∀ z, MvPolynomial.eval (QuantumQueryFloor.boolToReal z) P = g z}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P,hP,h⟩ ⟨Q,hQ,h'⟩
    exact ⟨P+Q, (MvPolynomial.totalDegree_add _ _).trans (max_le hP hQ), by simp [h,h']⟩
  smul_mem' := by
    rintro c _ ⟨P,hP,h⟩
    exact ⟨c • P, (MvPolynomial.totalDegree_smul_le _ _).trans hP, by simp [h]⟩

private theorem chi_mem_low {n k : ℕ} (S : Finset (Fin n)) (hs : S.card ≤ k) :
    chi S ∈ lowEval n k := by
  let p (i : Fin n) : MvPolynomial (Fin n) ℝ := 1 + MvPolynomial.C (-2) * MvPolynomial.X i
  refine ⟨∏ i ∈ S, p i, (MvPolynomial.totalDegree_finsetProd _ _).trans ?_, ?_⟩
  · refine (Finset.sum_le_sum (g := fun _ => 1) (fun i _ => ?_)).trans (by simpa using hs)
    apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
  · intro z
    rw [map_prod, chi_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases h : z i <;> simp [p, QuantumQueryFloor.boolToReal, QuantumQueryFloor.bit,
      GoldreichLevin.boolSign,h]; norm_num

/-- A Boolean polynomial at error `ε/2` corresponds to a sign polynomial at error `ε`. -/
theorem exists_dualPoly_of_approxDeg_ge {n d : ℕ} (hd : 0 < d) (f : Cube n → Bool)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdeg : ∀ P, QuantumQueryFloor.ApproxRealPolyRep (ε/2) P f → d ≤ P.totalDegree) :
    ∃ ψ, HasDualPoly f d ε ψ := by
  apply separate_cube f hε (lowEval n (d-1)) (fun S h => chi_mem_low S (by omega))
  rintro g ⟨P,hP,hg⟩ happ
  let Q := MvPolynomial.C (1/2 : ℝ) + MvPolynomial.C (-1/2 : ℝ) * P
  have hQ : Q.totalDegree ≤ d-1 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using hP))
  have ha : QuantumQueryFloor.ApproxRealPolyRep (ε/2) Q f := by
    intro z
    have hz := abs_le.mp (happ z)
    apply abs_le.mpr
    cases h : f z <;>
      simp [boolToSign, GoldreichLevin.boolSign, h, Q, QuantumQueryFloor.bit, hg] at hz ⊢ <;>
      constructor <;> linarith
  have := hdeg Q ha
  omega

def dualMatrix {n : ℕ} (b : ℕ) (ψ : Cube n → ℝ) :=
  patternMatrix n b (fun z => (2:ℝ)^n * ψ z)

theorem dualMatrix_norm {n b d : ℕ} (hb : 1 ≤ b) {ε : ℝ} {f : Cube n → Bool}
    {ψ : Cube n → ℝ} (h : HasDualPoly f d ε ψ) :
    HasOpNormLe (dualMatrix b ψ) (Real.sqrt (volume n b) * (1 / (Real.sqrt b)^d)) := by
  apply patternMatrix_norm hb _ (by positivity)
  intro S
  have he : fourierCoeff (fun z => 2^n * ψ z) S = (2:ℝ)^n * fourierCoeff ψ S := by
    simp only [fourierCoeff, expCube, mul_assoc, ← Finset.mul_sum]
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  by_cases hl : S.card < d
  · rw [h.pure S hl, abs_zero, mul_zero, zero_div]
    positivity
  · have hs : (1:ℝ) ≤ Real.sqrt b := (Real.one_le_sqrt).mpr (by exact_mod_cast hb)
    have hc := h.coeff_bound S
    have ht := (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp hc
    exact div_le_div₀ zero_le_one (by linarith) (by positivity : 0 < (Real.sqrt (b:ℝ))^d)
      (pow_le_pow_right₀ hs (by omega))

private theorem lift_sum {n b : ℕ} (g : Cube n → ℝ) :
    (∑ x : Alice n b, ∑ y : Bob n b, g (patternInput x y)) =
      (Fintype.card (Alice n b) : ℝ) * Fintype.card (Selector n b) * ∑ z, g z := by
  have he (x : Alice n b) (V : Selector n b) :
      (∑ w, g (patternInput x (V,w))) = ∑ z, g z := by
    let e : Cube n ≃ Cube n := {
      toFun := fun w => patternInput x (V,w)
      invFun := fun w => patternInput x (V,w)
      left_inv := fun w => by funext i; simp [patternInput]
      right_inv := fun w => by funext i; simp [patternInput] }
    exact e.sum_comp g
  simp [Fintype.sum_prod_type, he, mul_assoc]

theorem dualMatrix_mass {n b d : ℕ} {ε : ℝ} {f : Cube n → Bool} {ψ : Cube n → ℝ}
    (h : HasDualPoly f d ε ψ) : ∑ x, ∑ y, |dualMatrix b ψ x y| = volume n b := by
  change (∑ x, ∑ y, (fun z => |(2:ℝ)^n * ψ z|) (patternInput x y)) = _
  rw [lift_sum (fun z => |(2:ℝ)^n * ψ z|)]
  simp [abs_mul, ← Finset.mul_sum, h.normalized, volume, mul_assoc]

theorem dualMatrix_correlation {n b d : ℕ} {ε : ℝ} {f : Cube n → Bool} {ψ : Cube n → ℝ}
    (h : HasDualPoly f d ε ψ) : volume n b * ε ≤
      ∑ x, ∑ y, dualMatrix b ψ x y * boolToSign f (patternInput x y) := by
  change _ ≤ ∑ x, ∑ y, (fun z => (2:ℝ)^n * ψ z * boolToSign f z) (patternInput x y)
  rw [lift_sum (fun z => (2:ℝ)^n * ψ z * boolToSign f z)]
  simp only [mul_assoc, ← Finset.mul_sum]
  simp [mul_assoc]
  gcongr
  exact h.correlation

theorem sherstov_pattern_gen_discrepancy {n b d : ℕ} (hb : 1 ≤ b) {ε : ℝ}
    {f : Cube n → Bool} {ψ : Cube n → ℝ} (h : HasDualPoly f d ε ψ)
    (A : Finset (Alice n b)) (B : Finset (Bob n b)) :
    |∑ x ∈ A, ∑ y ∈ B, dualMatrix b ψ x y| ≤ volume n b / (Real.sqrt b)^d := by
  refine (rect_sum_abs_le_of_hasOpNormLe (dualMatrix_norm hb h) A B).trans ?_
  have hc : (A.card : ℝ) * B.card ≤ volume n b := by
    unfold volume
    gcongr <;> exact_mod_cast Finset.card_le_univ _
  calc
    _ ≤ Real.sqrt (volume n b) * (1 / (Real.sqrt b)^d) * Real.sqrt (volume n b) := by gcongr
    _ = _ := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt (volume_pos hb).le]
      ring

/-- Public coins choose a deterministic tree with an arbitrary finite seed distribution. -/
structure RandomizedProtocol (R X Y : Type*) [Fintype R] where
  tree : R → CommProtocol X Y Bool
  weight : R → ℝ
  weight_nonneg : ∀ r, 0 ≤ weight r
  weight_sum : ∑ r, weight r = 1

def RandomizedProtocol.ErrorLe {R X Y : Type*} [Fintype R] (P : RandomizedProtocol R X Y)
    (f : X → Y → Bool) (δ : ℝ) : Prop :=
  ∀ x y, (∑ r, if (P.tree r).eval x y = f x y then 0 else P.weight r) ≤ δ

private abbrev sgn (a : Bool) : ℝ := GoldreichLevin.boolSign a

private theorem leaf_bound {X Y : Type*} [Fintype X] [Fintype Y] (P : CommProtocol X Y Bool)
    (M : Matrix X Y ℝ) (D : ℝ) (h : ∀ A B, |∑ x ∈ A, ∑ y ∈ B, M x y| ≤ D) :
    (∑ x, ∑ y, M x y * sgn (P.eval x y)) ≤ P.leafCount * D := by
  classical
  let A (j : P.Leaf) := Finset.univ.filter fun x => x ∈ P.left j
  let B (j : P.Leaf) := Finset.univ.filter fun y => y ∈ P.right j
  have he (x y) : M x y * sgn (P.eval x y) =
      ∑ j, if x ∈ P.left j ∧ y ∈ P.right j then M x y * sgn (P.label j) else 0 := by
    simp only [P.mem_rectangle_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, P.eval_eq_label]
  have hr (j : P.Leaf) : (∑ x, ∑ y, if x ∈ P.left j ∧ y ∈ P.right j then
      M x y * sgn (P.label j) else 0) = (∑ x ∈ A j, ∑ y ∈ B j, M x y) * sgn (P.label j) := by
    simp only [A, B, Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ P.left j <;> simp [hx, Finset.sum_mul, ite_mul]
  simp_rw [he]
  conv => lhs; arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [hr]
  calc
    _ ≤ ∑ _ : P.Leaf, D := by
      apply Finset.sum_le_sum
      intro j _
      have hh := abs_le.mp (h (A j) (B j))
      cases hj : P.label j <;> simp [sgn, GoldreichLevin.boolSign] <;> linarith
    _ = _ := by simp [P.card_leaf]

private theorem rand_bound {R X Y : Type*} [Fintype R] [Fintype X] [Fintype Y]
    (P : RandomizedProtocol R X Y) (f : X → Y → Bool) {δ D : ℝ} {c : ℕ}
    (hc : ∀ r, (P.tree r).depth ≤ c) (herr : P.ErrorLe f δ)
    (M : Matrix X Y ℝ) (hD : 0 ≤ D) (hrect : ∀ A B, |∑ x ∈ A, ∑ y ∈ B, M x y| ≤ D) :
    (∑ x, ∑ y, M x y * sgn (f x y)) - 2*δ*(∑ x, ∑ y, |M x y|) ≤ 2^c * D := by
  have hp (x y) : M x y * sgn (f x y) - 2*δ*|M x y| ≤
      ∑ r, P.weight r * (M x y * sgn ((P.tree r).eval x y)) := by
    calc
      _ ≤ (∑ r, P.weight r) * (M x y * sgn (f x y)) -
          (∑ r, if (P.tree r).eval x y = f x y then 0 else P.weight r) * (2*|M x y|) := by
            rw [P.weight_sum, one_mul]
            nlinarith [mul_le_mul_of_nonneg_right (herr x y) (abs_nonneg (M x y))]
      _ ≤ _ := by
        simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro r _
        have hw := P.weight_nonneg r
        have ha := mul_le_mul_of_nonneg_left (le_abs_self (M x y)) hw
        have hb := mul_le_mul_of_nonneg_left (neg_le_abs (M x y)) hw
        cases h₁ : f x y <;> cases h₂ : (P.tree r).eval x y <;>
          simp [sgn, GoldreichLevin.boolSign] <;> linarith
  calc
    _ = ∑ x, ∑ y, (M x y * sgn (f x y) - 2*δ*|M x y|) := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hp x y
    _ = ∑ r, P.weight r * ∑ x, ∑ y, M x y * sgn ((P.tree r).eval x y) := by
      conv => lhs; arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ ≤ ∑ r, P.weight r * (2^c * D) := by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg r)
      refine (leaf_bound _ _ _ hrect).trans (mul_le_mul_of_nonneg_right ?_ hD)
      exact_mod_cast ((P.tree r).leafCount_le_two_pow_depth.trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (hc r)))
    _ = _ := by rw [← Finset.sum_mul, P.weight_sum, one_mul]

theorem sherstov_pattern_rand_comm_lower {n b d c : ℕ} (hb : 1 ≤ b) {ε δ : ℝ}
    {f : Cube n → Bool} {ψ : Cube n → ℝ} (h : HasDualPoly f d ε ψ)
    {R : Type*} [Fintype R] (P : RandomizedProtocol R (Alice n b) (Bob n b))
    (hc : ∀ r, (P.tree r).depth ≤ c) (herr : P.ErrorLe (fun x y => f (patternInput x y)) δ) :
    (ε-2*δ) * (Real.sqrt b)^d ≤ (2:ℝ)^c := by
  have ht := rand_bound P _ hc herr (dualMatrix b ψ) (by positivity)
    (sherstov_pattern_gen_discrepancy hb h)
  rw [dualMatrix_mass h] at ht
  have hcor := dualMatrix_correlation (b := b) h
  change volume n b * ε ≤ ∑ x, ∑ y, dualMatrix b ψ x y * sgn (f (patternInput x y)) at hcor
  have hs : 0 < (Real.sqrt (b:ℝ))^d := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hb)) _
  have he : volume n b * (ε - 2*δ) ≤ volume n b * (2^c / (Real.sqrt b)^d) := by
    simp only [div_eq_mul_inv] at ht ⊢
    linarith
  exact (le_div_iff₀ hs).mp ((mul_le_mul_iff_right₀ (volume_pos hb)).mp he)

theorem sherstov_pattern_signRank_lower {n b : ℕ} (f : Cube n → Bool) {B : ℝ}
    (h : HasOpNormLe (patternMatrix n b (boolToSign f)) B) :
    Real.sqrt (volume n b) ≤ (signRank (patternMatrix n b (boolToSign f)) : ℝ) * B :=
  forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix (fun x y => f (patternInput x y))) h

theorem sherstov_pattern_upp_lower {n b : ℕ} (f : Cube n → Bool) {B : ℝ}
    (h : HasOpNormLe (patternMatrix n b (boolToSign f)) B) (P : UPPProtocol (Alice n b) (Bob n b))
    (hp : P.Computes (fun x y => f (patternInput x y))) :
    Real.sqrt (volume n b) ≤ (2:ℝ)^P.depth * B := by
  obtain ⟨h₁,h₂⟩ := upp_signRank_le P _ hp
  exact (sherstov_pattern_signRank_lower f h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h₁.trans h₂) h.1)

/-- For an individual parity character the unweighted sign matrix is a single mode. -/
theorem parity_pattern_signRank_lower {n b : ℕ} (hb : 0 < b) (S : Finset (Fin n)) :
    (Real.sqrt b)^S.card ≤ (signRank (patternMatrix n b (chi S)) : ℝ) := by
  have hs : IsSignMatrix (patternMatrix n b (chi S)) :=
    isSignMatrix_boolSignMatrix (fun x y => linearFn S (patternInput x y))
  have ht := forster_signRank_lower_bound_signRank hs (patternMatrix_chi_gram hb S)
  have hv := Real.sqrt_pos.mpr (volume_pos (n := n) hb)
  have hp := pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb : 0 < (b:ℝ))) S.card
  change Real.sqrt (volume n b) ≤ _ at ht
  rw [mul_left_comm, ← div_eq_mul_one_div] at ht
  have he : 1 ≤ (signRank (patternMatrix n b (chi S)) : ℝ) / (Real.sqrt b)^S.card :=
    (mul_le_mul_iff_right₀ hv).mp (by simpa using ht)
  simpa using (le_div_iff₀ hp).mp he

theorem parity_pattern_upp_lower {n b : ℕ} (hb : 0 < b) (S : Finset (Fin n))
    (P : UPPProtocol (Alice n b) (Bob n b)) (hp : P.Computes (fun x y => linearFn S (patternInput x y))) :
    (Real.sqrt b)^S.card ≤ (2:ℝ)^P.depth := by
  obtain ⟨h₁,h₂⟩ := upp_signRank_le P _ hp
  exact (parity_pattern_signRank_lower hb S).trans (by exact_mod_cast h₁.trans h₂)

theorem dualMatrix_distribution {n b d : ℕ} (hb : 0 < b) {ε : ℝ}
    {f : Cube n → Bool} {ψ : Cube n → ℝ} (h : HasDualPoly f d ε ψ) :
    (∀ x y, 0 ≤ |dualMatrix b ψ x y| / volume n b) ∧
      ∑ x, ∑ y, |dualMatrix b ψ x y| / volume n b = 1 := by
  refine ⟨fun _ _ => by positivity, ?_⟩
  simp_rw [← Finset.sum_div]
  rw [dualMatrix_mass h, div_self (volume_pos hb).ne']

private theorem dot_bound {I : Type*} [Fintype I] (u v : I → ℝ) {a b : ℝ}
    (hu : ∑ i, (u i)^2 ≤ a) (hv : ∑ i, (v i)^2 ≤ b) :
    |∑ i, u i * v i| ≤ Real.sqrt (a*b) := by
  have ha := (Finset.sum_nonneg fun i _ => sq_nonneg (u i)).trans hu
  have hb := (Finset.sum_nonneg fun i _ => sq_nonneg (v i)).trans hv
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg ha hb)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hu hv (Finset.sum_nonneg fun i _ => sq_nonneg _) ha)

private theorem coord_energy {k : ℕ} {Z : Type*} [Fintype Z] (g : Z → Fin k → ℝ) (hg : ∀ z, ∑ i, (g z i)^2 ≤ 1) :
      (∑ i, Real.sqrt (∑ z, (g z i)^2)^2) ≤ Fintype.card Z := by
    simp_rw [Real.sq_sqrt (Finset.sum_nonneg (fun z _ => sq_nonneg (g z _)))]
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun z _ => hg z)

private theorem trace_bound {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {B : ℝ}
    (hM : HasOpNormLe M B) {k : ℕ} (u : X → Fin k → ℝ) (v : Y → Fin k → ℝ)
    (hu : ∀ x, ∑ i, (u x i)^2 ≤ 1) (hv : ∀ y, ∑ i, (v y i)^2 ≤ 1) :
    (∑ x, ∑ y, M x y * ∑ i, u x i * v y i) ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * Fintype.card Y) := by
  let a (i : Fin k) := Real.sqrt (∑ x, (u x i)^2)
  let b (i : Fin k) := Real.sqrt (∑ y, (v y i)^2)
  simp only [Finset.mul_sum, ← mul_assoc]
  conv => lhs; arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, B * a i * b i := by
      apply Finset.sum_le_sum
      intro i _
      exact (le_abs_self _).trans (bilinear_abs_le_of_hasOpNormLe hM _ _)
    _ ≤ _ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dot_bound a b (coord_energy u hu) (coord_energy v hv))) hM.1

/-- For a perfectly sign-aligned witness (`ε=1`) this gives the margin bound
`γ ≤ b^(-d/2)`. For a general witness the correlation deficit appears explicitly. -/
theorem sherstov_pattern_margin_lower {n b d k : ℕ} (hb : 1 ≤ b) {ε γ : ℝ}
    {f : Cube n → Bool} {ψ : Cube n → ℝ} (h : HasDualPoly f d ε ψ)
    {u : Alice n b → Fin k → ℝ} {v : Bob n b → Fin k → ℝ}
    (hm : MarginRealizes k (patternMatrix n b (boolToSign f)) u v γ) :
    (ε + γ - 1) * (Real.sqrt b)^d ≤ 1 := by
  let D := dualMatrix b ψ
  let G (x : Alice n b) (y : Bob n b) := ∑ i, u x i * v y i
  let F := patternMatrix n b (boolToSign f)
  have ha (x y) : |F x y - G x y| ≤ 1-γ := by
    have hs : |G x y| ≤ 1 := by simpa [G] using dot_bound (u x) (v y) (hm.1 x) (hm.2.1 y)
    have ht : γ ≤ F x y * G x y := hm.2.2 x y
    have hf : F x y = 1 ∨ F x y = -1 := isSignMatrix_boolSignMatrix
      (fun x y => f (patternInput x y)) x y
    rcases hf with he | he <;> rw [he] at ht ⊢ <;> apply abs_le.mpr <;>
      constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
  have he (x y) : D x y * F x y - D x y * G x y ≤ |D x y| * (1-γ) := by
    rw [← mul_sub]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (ha x y) (abs_nonneg _)))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun y _ => he x y))
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at ht
  have hm' : ∑ x, ∑ y, |D x y| = volume n b := dualMatrix_mass h
  rw [hm'] at ht
  have hcor : volume n b * ε ≤ ∑ x, ∑ y, D x y * F x y := dualMatrix_correlation h
  have htrace : (∑ x, ∑ y, D x y * G x y) ≤ volume n b * (1/(Real.sqrt b)^d) := by
    refine (trace_bound (dualMatrix_norm hb h) u v hm.1 hm.2.1).trans_eq ?_
    rw [mul_right_comm, ← sq, Real.sq_sqrt (volume_pos hb).le]
  apply (le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hb : 0 < (b:ℝ))) d)).mp
  apply (mul_le_mul_iff_right₀ (volume_pos (n := n) hb)).mp
  linarith

/-! ## 3. Disjointness and rectangle covers -/

def disjFn (n : ℕ) (x y : Cube n) : Bool := decide (∀ i, x i = true → y i = false)

private def negBits {n : ℕ} (x : Cube n) : Cube n := fun i => !(x i)

private theorem diag {n : ℕ} (x : Cube n) : disjFn n x (negBits x) = true := by
  simp [disjFn, negBits]

private theorem cross {n : ℕ} (x y : Cube n) (hne : x ≠ y) :
    disjFn n x (negBits y) ≠ true ∨ disjFn n y (negBits x) ≠ true := by
  by_contra! h
  simp [disjFn, negBits] at h
  apply hne
  funext i
  have h₁ := h.1 i
  have h₂ := h.2 i
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem disj_det_comm_ge_n {n : ℕ} (P : CommProtocol (Cube n) (Cube n) Bool)
    (h : ∀ x y, P.eval x y = disjFn n x y) : n ≤ P.depth := by
  have hc := (fooling_family_lower_bound P _ h id negBits true diag cross).2
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [Fintype.card_fun] using hc)

/-- A family of accepting rectangles covers precisely the true entries. -/
def OneCover {X Y I : Type*} (f : X → Y → Bool) (A : I → Set X) (B : I → Set Y) : Prop :=
  ∀ x y, f x y = true ↔ ∃ j, x ∈ A j ∧ y ∈ B j

theorem nondet_comm_notDisj_le_log (n : ℕ) :
    ∃ A B : Fin n → Set (Cube n), OneCover (fun x y => !(disjFn n x y)) A B := by
  refine ⟨fun i => {x | x i = true}, fun i => {y | y i = true}, ?_⟩
  intro x y
  simp [disjFn]

theorem nondet_comm_disj_ge_n {n : ℕ} {I : Type*} [Fintype I] {A B : I → Set (Cube n)}
    (h : OneCover (disjFn n) A B) : 2 ^ n ≤ Fintype.card I := by
  classical
  choose j hj using fun x => (h x (negBits x)).mp (diag x)
  have inj : Function.Injective j := by
    intro x y e
    by_contra hn
    obtain ha | hb := cross x y hn
    · exact ha ((h _ _).mpr ⟨j x, (hj x).1, e ▸ (hj y).2⟩)
    · exact hb ((h _ _).mpr ⟨j y, (hj y).1, e ▸ (hj x).2⟩)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective j inj

private def lowModes (n k : ℕ) : Submodule ℝ (Cube n → ℝ) where
  carrier := {g | ∀ S : Finset (Fin n), k < S.card → fourierCoeff g S = 0}
  zero_mem' := by simp [fourierCoeff, expCube]
  add_mem' := by
    intro g h hg hh S hS
    simpa [fourierCoeff, expCube, add_mul, Finset.sum_add_distrib, add_div] using
      congrArg₂ (·+·) (hg S hS) (hh S hS)
  smul_mem' := by
    intro c g hg S hS
    change fourierCoeff (c • g) S = 0
    simpa [fourierCoeff, expCube, mul_assoc, ← Finset.mul_sum, mul_div_assoc] using
      congrArg (c * ·) (hg S hS)

private theorem bernoulli_decay {n : ℕ} {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (1-p)^n * (1+n*p) ≤ 1 := by
  calc
    _ ≤ (1-p)^n * (1+p)^n := by
      apply mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n)
        (pow_nonneg (by linarith) n)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg p])

open Polynomial in
private theorem or_degree {n k : ℕ} (hn : 8 ≤ n) (g : Cube n → ℝ) (hg : g ∈ lowModes n k)
    (ha : ∀ z, |g z - boolToSign (QuantumQueryFloor.queryOR n) z| ≤ 3/4) : n ≤ 140*k^2 := by
  classical
  let o : Cube n := fun _ => false
  let F := boolToSign (QuantumQueryFloor.queryOR n)
  let q : ℝ[X] := ∑ S : Finset (Fin n), C (fourierCoeff g S * chi S o) * X^S.card
  have hd : q.natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro S _
    by_cases hs : S.card ≤ k
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hs)
    · have ht := hg S (lt_of_not_ge hs)
      simp [ht]
  have hq (t : ℝ) : q.eval t = noiseOp t g o := by
    simp [q, eval_finsetSum, noiseOp, synthesis]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hsgn (z : Cube n) : F z = (if z = o then 2 else 0) - 1 := by
    have he : (∃ i, z i = true) ↔ z ≠ o := by
      simp [funext_iff, o]
    by_cases hz : z = o <;> simp [F, boolToSign, QuantumQueryFloor.queryOR, he, hz,
      GoldreichLevin.boolSign]
    norm_num
  have hclose (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      |q.eval t - (2*((1+t)/2)^n-1)| ≤ 3/4 := by
    let p := (1-t)/2
    let K := PTFSensitivityFloor.noiseKernel n p o
    have hk (z) : 0 ≤ K z := by
      have h₀ : 0 ≤ p := by dsimp [p]; linarith [ht.2]
      have h₁ : 0 ≤ 1-p := by dsimp [p]; linarith [ht.1]
      dsimp [K, PTFSensitivityFloor.noiseKernel]
      positivity
    have hmass : ∑ z, K z = 1 := PTFSensitivityFloor.sum_noiseKernel n p o
    have hF : (∑ z, K z * F z) = 2*((1+t)/2)^n-1 := by
      simp_rw [hsgn, mul_sub, mul_ite, mul_zero, mul_one, Finset.sum_sub_distrib]
      rw [hmass]
      simp [K, PTFSensitivityFloor.noiseKernel, p, show 1-(1-t)/2 = (1+t)/2 by ring,
        mul_comm]
    rw [hq, noiseOp_eq_kernel, ← hF]
    change |(∑ z, K z * g z) - ∑ z, K z * F z| ≤ _
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ ∑ z, |K z * (g z-F z)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, K z * (3/4) := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul, abs_of_nonneg (hk z)]
        exact mul_le_mul_of_nonneg_left (ha z) (hk z)
      _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]
  have hb (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : |q.eval t| ≤ 7/4 := by
    have hp : 0 ≤ (1+t)/2 := by linarith [ht.1]
    have hp' : (1+t)/2 ≤ 1 := by linarith [ht.2]
    have hh := abs_le.mp (hclose t ht)
    exact abs_le.mpr ⟨by linarith [pow_nonneg hp n], by linarith [pow_le_one₀ hp hp' (n := n)]⟩
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  let t : ℝ := 1-8/n
  have ht₁ : t < 1 := by dsimp [t]; linarith [div_pos (by norm_num : (0:ℝ)<8) hn₀]
  have ht₀ : -1 ≤ t := by dsimp [t]; have := (div_le_one hn₀).mpr hn'; linarith
  have hb₁ := abs_le.mp (hclose 1 (by constructor <;> norm_num))
  norm_num at hb₁
  have hh := abs_le.mp (hclose t ⟨ht₀,ht₁.le⟩)
  have he : (1+t)/2 = 1-4/n := by dsimp [t]; ring
  rw [he] at hh
  have hdec := bernoulli_decay (n := n) (p := 4/(n:ℝ)) (by positivity) ((div_le_one hn₀).mpr (by linarith))
  rw [show (n:ℝ)*(4/n) = 4 by field_simp] at hdec
  obtain ⟨ξ,hξ,hslope⟩ := exists_hasDerivAt_eq_slope (fun s => q.eval s)
    (fun s => q.derivative.eval s) ht₁ q.continuous.continuousOn (fun s _ => q.hasDerivAt s)
  have hmark := (abs_le.mp (DecisionTreeSpectralFloor.markov_brothers_inequality hd hb
    (x := ξ) ⟨ht₀.trans hξ.1.le,hξ.2.le⟩)).2
  rw [hslope] at hmark
  have hdiff := (div_le_iff₀ (sub_pos.mpr ht₁)).mp hmark
  have hdif : 1-t = 8/(n:ℝ) := by dsimp [t]; ring
  rw [hdif] at hdiff
  have hdiff' : (q.eval 1 - q.eval t) * n ≤ (k:ℝ)^2 * (7/4) * 8 := by
    apply (le_div_iff₀ hn₀).mp
    simpa [mul_div_assoc] using hdiff
  have hlow : (1/10:ℝ) ≤ q.eval 1 - q.eval t := by linarith
  have hnat : (n:ℝ) ≤ 140*(k:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hlow hn₀.le]
  exact_mod_cast hnat

/-- At error 1/3 and width four, `c + 3 ≥ floor(sqrt(n/141))`. -/
theorem disj_pattern_rand_comm_omega_sqrt {n c : ℕ} (hn : 8 ≤ n) {R : Type*} [Fintype R]
    (P : RandomizedProtocol R (Alice n 4) (Bob n 4)) (hc : ∀ r, (P.tree r).depth ≤ c)
    (hp : P.ErrorLe (fun x y => QuantumQueryFloor.queryOR n (patternInput x y)) (1/3)) :
    (n/141).sqrt ≤ c+3 := by
  let k := (n/141).sqrt
  obtain ⟨ψ,h⟩ := separate_cube (d := k+1) (QuantumQueryFloor.queryOR n)
    (by norm_num : (0:ℝ) ≤ 3/4) (lowModes n k) (fun S hS T hT => by
      have he : S ≠ T := by rintro rfl; omega
      simp [coeff_chi, he]) (fun g hg ha => by
        have hm := or_degree hn g hg ha
        have hs : k^2 ≤ n/141 := Nat.sqrt_le' _
        omega)
  have hl := sherstov_pattern_rand_comm_lower (by decide) h P hc hp
  norm_num [Real.sqrt_eq_iff_eq_sq] at hl
  have hs : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hs] at hl
  by_contra! hlt
  have ht : (2:ℝ)^(c+4+1) ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (by dsimp [k]; omega)
  rw [show c+4+1 = c+5 by omega, pow_add] at ht
  nlinarith [pow_pos (by norm_num : (0:ℝ)<2) c]

/-- Local encodings use two coordinates per Alice bit, one for each possible Bob mask bit. -/
theorem disj_pattern_embedding {n N : ℕ} (hN : n*8 ≤ N) :
    ∃ (a : Alice n 4 → Cube N) (b : Bob n 4 → Cube N), ∀ x y,
      QuantumQueryFloor.queryOR n (patternInput x y) = !(disjFn N (a x) (b y)) := by
  classical
  let code (i : Fin n) (v : Fin 4) (w : Bool) : Fin N :=
    Fin.castLE hN (finProdFinEquiv (i, finProdFinEquiv (v, finTwoEquiv.symm w)))
  have inj {i j : Fin n} {v u : Fin 4} {w t : Bool} (he : code i v w = code j u t) :
      i = j ∧ v = u ∧ w = t := by
    have hh := finProdFinEquiv.injective (Fin.castLE_injective _ he)
    have hi := congrArg Prod.fst hh
    have ht := finProdFinEquiv.injective (congrArg Prod.snd hh)
    exact ⟨hi, congrArg Prod.fst ht, finTwoEquiv.symm.injective (congrArg Prod.snd ht)⟩
  let a (x : Alice n 4) (j : Fin N) :=
    decide (∃ i v w, code i v w = j ∧ xor (x i v) w = true)
  let b (y : Bob n 4) (j : Fin N) := decide (∃ i, code i (y.1 i) (y.2 i) = j)
  refine ⟨a,b,fun x y => Bool.eq_iff_iff.mpr ?_⟩
  simp only [QuantumQueryFloor.queryOR, decide_eq_true_eq, Bool.not_eq_true', disjFn,
    decide_eq_false_iff_not, not_forall, Bool.not_eq_false]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨code i (y.1 i) (y.2 i), decide_eq_true ⟨i,_,_,rfl,hi⟩, decide_eq_true ⟨i,rfl⟩⟩
  · rintro ⟨j,hx,hy⟩
    obtain ⟨i,v,w,he,hi⟩ := of_decide_eq_true hx
    obtain ⟨i',he'⟩ := of_decide_eq_true hy
    obtain ⟨rfl,rfl,rfl⟩ := inj (he.trans he'.symm)
    exact ⟨_,hi⟩

private def flipLabels {X Y : Type*} : CommProtocol X Y Bool → CommProtocol X Y Bool
  | .leaf b => .leaf (!b)
  | .alice s p q => .alice s (flipLabels p) (flipLabels q)
  | .bob s p q => .bob s (flipLabels p) (flipLabels q)

private theorem flip_eval {X Y : Type*} (p : CommProtocol X Y Bool) (x : X) (y : Y) :
    (flipLabels p).eval x y = !(p.eval x y) := by
  induction p with
  | leaf => rfl
  | alice s p q hp hq => cases h : s x <;> simp [flipLabels, CommProtocol.eval,h,hp,hq]
  | bob s p q hp hq => cases h : s y <;> simp [flipLabels, CommProtocol.eval,h,hp,hq]

private theorem flip_depth {X Y : Type*} (p : CommProtocol X Y Bool) :
    (flipLabels p).depth = p.depth := by induction p <;> simp_all [flipLabels, CommProtocol.depth]

/-- Ordinary disjointness on arbitrary input lengths, with worst-case public-coin error 1/3. -/
theorem disj_rand_comm_omega_sqrt {N c : ℕ} {R : Type*} [Fintype R]
    (P : RandomizedProtocol R (Cube N) (Cube N)) (hc : ∀ r, (P.tree r).depth ≤ c)
    (hp : P.ErrorLe (disjFn N) (1/3)) : (N/1128).sqrt ≤ c+3 := by
  let n := N/8
  by_cases hn : 8 ≤ n
  · obtain ⟨a,b,he⟩ := disj_pattern_embedding (n := n) (N := N) (Nat.div_mul_le_self N 8)
    let Q : RandomizedProtocol R (Alice n 4) (Bob n 4) :=
      { P with tree := fun r => flipLabels ((P.tree r).comap a b) }
    have hQ : Q.ErrorLe (fun x y => QuantumQueryFloor.queryOR n (patternInput x y)) (1/3) := by
      intro x y
      simpa [Q, he, flip_eval] using hp (a x) (b y)
    have ht := disj_pattern_rand_comm_omega_sqrt hn Q (fun r => by simpa [Q,flip_depth] using hc r) hQ
    simpa [n, Nat.div_div_eq_div_mul] using ht
  · have he : N/1128 = 0 := by dsimp [n] at hn; omega
    simp [he]

/-! ## 4. secp256k1 validity and iterated addition -/

def secp256k1PatternValid (b : ℕ) (x : Alice 256 b) (y : Bob 256 b) : Bool :=
  MAJ3SpectralPush.isValidSecpXBool (patternInput x y)

theorem secp256k1_isValidSecpX_pattern_rand_comm_lower {b c : ℕ} (hb : 1 ≤ b)
    {δ ε : ℝ} (hε : 0 ≤ ε) (h₁ : ε < 1) {R : Type*} [Fintype R]
    (P : RandomizedProtocol R (Alice 256 b) (Bob 256 b))
    (hc : ∀ r, (P.tree r).depth ≤ c) (herr : P.ErrorLe (secp256k1PatternValid b) δ) :
    (ε-2*δ) * (b:ℝ)^3 ≤ (2:ℝ)^c := by
  obtain ⟨ψ,h⟩ := exists_dualPoly_of_approxDeg_ge (by decide : 0 < 6) _
    hε (QuantumQueryFloor.secp256k1_isValidSecpX_approx_real_deg_ge_6 (by linarith))
  have hl := sherstov_pattern_rand_comm_lower hb h P hc herr
  rwa [show 6 = 2*3 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)] at hl

theorem secp256k1_pattern_width_65536 {c : ℕ} {δ : ℝ} (hδ : δ < 1/6)
    {R : Type*} [Fintype R] (P : RandomizedProtocol R (Alice 256 65536) (Bob 256 65536))
    (hc : ∀ r, (P.tree r).depth ≤ c) (herr : P.ErrorLe (secp256k1PatternValid 65536) δ) :
    48 ≤ c := by
  have hl := secp256k1_isValidSecpX_pattern_rand_comm_lower (by decide)
    (ε := 5/6) (by norm_num) (by norm_num) P hc herr
  by_contra! hn
  have ht : (2:ℝ)^c ≤ 2^47 := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hl ht
  linarith

open AC0Floor AC0ECBridge CircuitDefs in
theorem secp256k1_iterAdd_pattern_rand_comm_lower {m b c : ℕ} (hm : m < Secp256k1.n)
    (hb : 1 ≤ b) {δ ε : ℝ} (hε : 0 ≤ ε) (h₁ : ε < 1) {R : Type*} [Fintype R]
    (P : RandomizedProtocol R (Alice m b) (Bob m b)) (hc : ∀ r, (P.tree r).depth ≤ c)
    (herr : P.ErrorLe (fun x y => decide (secpDlog (secpIterAdd m
      (fun i => bitToSecp (patternInput x y i))) % 2 = 1)) δ) :
    (ε-2*δ) * (Real.sqrt b)^m ≤ (2:ℝ)^c := by
  by_cases hm₀ : m = 0
  · have hδ := herr (fun _ _ => false) ((fun _ => ⟨0,hb⟩), fun _ => false)
    have hδ₀ : 0 ≤ δ := le_trans (Finset.sum_nonneg (fun r _ => by
      split <;> simp [P.weight_nonneg])) hδ
    rw [hm₀, pow_zero, mul_one]
    exact (by linarith : ε-2*δ ≤ 1).trans (one_le_pow₀ (by norm_num))
  obtain ⟨ψ,h⟩ := exists_dualPoly_of_approxDeg_ge (Nat.pos_of_ne_zero hm₀) (parityFn m)
    hε (QuantumQueryFloor.parity_approx_real_deg_ge_n (by linarith))
  apply sherstov_pattern_rand_comm_lower hb h P hc
  have he (z : Cube m) : parityFn m z =
      decide (secpDlog (secpIterAdd m (fun i => bitToSecp (z i))) % 2 = 1) := by
    rw [secpIterAdd_bitToSecp, secpDlog_nsmul_gen (lt_of_le_of_lt
      (le_trans List.countP_le_length (by simp)) hm)]
    unfold parityFn
    have he' (l : List (Fin m)) (a : Bool) :
        l.foldl (fun t i => xor t (z i)) a =
        decide ((l.countP z + if a then 1 else 0) % 2 = 1) := by
      induction l generalizing a with
      | nil => cases a <;> simp
      | cons i l ih =>
        simp only [List.foldl_cons, ih, List.countP_cons]
        cases a <;> cases z i <;> simp; omega
    simpa using he' (List.finRange m) false
  simpa only [he] using (show P.ErrorLe (fun x y => decide
    (secpDlog (secpIterAdd m (fun i => bitToSecp (patternInput x y i))) % 2 = 1)) δ from herr)

end

end RhoFloor.LiftingQueryCommFloor
