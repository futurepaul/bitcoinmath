module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Interval
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.NormNum.Prime
public import AlgebraicRigidityIPS.CharacterSums
public import AlgebraicRigidityIPS.Statements.Rigidity

@[expose] public section

set_option maxRecDepth 65536

set_option maxHeartbeats 1600000

set_option exponentiation.threshold 1024

namespace AlgebraicRigidityIPS.Rigidity

open scoped BigOperators Matrix Polynomial

open Finset

section Section1RigidityAndLemma2

/-- Number of nonzero entries (`nnz`) of a matrix `S`. -/
noncomputable def matNnz {ι κ F : Type*} [Fintype ι] [Fintype κ] [Zero F]
    (S : Matrix ι κ F) : ℕ :=
  letI := Classical.decEq F
  (Finset.univ.filter (fun p : ι × κ => S p.1 p.2 ≠ 0)).card

theorem matHammingDist_add_left {ι κ F : Type*} [Fintype ι] [Fintype κ] [AddGroup F]
    (L S : Matrix ι κ F) :
    matHammingDist (L + S) L = matNnz S := by
  classical
  simp only [matHammingDist, matNnz, Matrix.add_apply]
  congr 1
  ext ⟨i, j⟩
  simp [add_eq_left]

theorem matHammingDist_zero_right {ι κ F : Type*} [Fintype ι] [Fintype κ] [Zero F]
    (A : Matrix ι κ F) :
    matHammingDist A 0 = matNnz A := by
  classical
  simp only [matHammingDist, matNnz, Matrix.zero_apply]
  congr 1

theorem matHammingDist_eq_nnz_sub {ι κ F : Type*} [Fintype ι] [Fintype κ] [AddGroup F]
    (A L : Matrix ι κ F) :
    matHammingDist A L = matNnz (A - L) := by
  classical
  simp only [matHammingDist, matNnz, Matrix.sub_apply]
  congr 1
  ext ⟨i, j⟩
  simp [sub_eq_zero]

theorem matrixRigidity_le_of_rank_le {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    {A L : Matrix ι κ F} {r : ℕ} (hr : L.rank ≤ r) :
    matrixRigidity A r ≤ matHammingDist A L := by
  classical
  exact Nat.find_min' (exists_lowRank_approx A r) ⟨L, hr, le_rfl⟩

theorem matrixRigidity_gt_iff {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    (A : Matrix ι κ F) (r s : ℕ) :
    s < matrixRigidity A r ↔ ∀ L : Matrix ι κ F, L.rank ≤ r → s < matHammingDist A L := by
  classical
  constructor
  · intro h L hL
    exact lt_of_lt_of_le h (matrixRigidity_le_of_rank_le hL)
  · intro h
    by_contra hle
    push Not at hle
    obtain ⟨L, hLr, hLs⟩ := Nat.find_spec (exists_lowRank_approx A r)
    have hlt := h L hLr
    exact absurd (hLs.trans hle) (not_le_of_gt hlt)

theorem matrixRigidity_real_gt_of_forall {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    {A : Matrix ι κ F} {r : ℕ} {B : ℝ}
    (h : ∀ L : Matrix ι κ F, L.rank ≤ r → B < (matHammingDist A L : ℝ)) :
    B < (matrixRigidity A r : ℝ) := by
  classical
  obtain ⟨L, hLr, hLs⟩ := Nat.find_spec (exists_lowRank_approx A r)
  have h1 := h L hLr
  have h2 : (matHammingDist A L : ℝ) ≤ (matrixRigidity A r : ℝ) := by
    exact_mod_cast hLs
  linarith

theorem matrixRigidity_zero_le_nnz {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    (A : Matrix ι κ F) :
    matrixRigidity A 0 ≤ matNnz A := by
  have h := matrixRigidity_le_of_rank_le (A := A) (L := (0 : Matrix ι κ F)) (r := 0)
    (by rw [Matrix.rank_zero])
  rwa [matHammingDist_zero_right] at h

theorem matrixRigidity_eq_zero_of_rank_le {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    {A : Matrix ι κ F} {r : ℕ} (h : A.rank ≤ r) :
    matrixRigidity A r = 0 := by
  have hle := matrixRigidity_le_of_rank_le (A := A) (L := A) h
  have h0 : matHammingDist A A = 0 := by classical simp [matHammingDist]
  omega

/-- A depth-2 linear circuit over `F` with `r` middle-layer gates computing `x ↦ (U * V + S) *ᵥ x`. -/
structure Depth2LinearCircuit (ι κ F : Type*) (r : ℕ) where
  U : Matrix ι (Fin r) F
  V : Matrix (Fin r) κ F
  S : Matrix ι κ F

/-- The linear transformation matrix realized by a depth-2 linear circuit. -/
def Depth2LinearCircuit.toMatrix {ι κ F : Type*} [Semiring F] {r : ℕ}
    (C : Depth2LinearCircuit ι κ F r) : Matrix ι κ F :=
  C.U * C.V + C.S

/-- **Valiant's (1977) Depth-2 Linear Circuit Transfer Lemma:**
Every depth-2 linear circuit with `r` middle-layer gates computing `A` must have at least
`matrixRigidity A r` direct input-to-output wires (`matNnz C.S`). -/
theorem valiant_rigidity_to_linear_circuit_lb {ι κ F : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Field F] {r : ℕ} (C : Depth2LinearCircuit ι κ F r)
    {A : Matrix ι κ F} (hC : C.toMatrix = A) :
    matrixRigidity A r ≤ matNnz C.S := by
  subst hC
  have hrank : (C.U * C.V).rank ≤ r := by
    calc (C.U * C.V).rank ≤ C.U.rank := Matrix.rank_mul_le_left C.U C.V
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width C.U
      _ = r := Fintype.card_fin r
  have hle := matrixRigidity_le_of_rank_le (A := C.U * C.V + C.S) (L := C.U * C.V) hrank
  rw [matHammingDist_add_left] at hle
  exact hle

/-- **Finite-Field Rank–Cardinality Bound:** if `L : Matrix ι κ F` has `L.rank ≤ r`, then the
image of `L.mulVecLin` has cardinality at most `|F| ^ r`, so any family of outputs `α ↦ f (L *ᵥ a α)`
takes at most `|F| ^ r` distinct values. -/
theorem card_image_mulVec_le_card_pow_rank {ι κ Ω F α : Type*}
    [Fintype ι] [Fintype κ] [Fintype Ω] [Fintype F] [Field F] [DecidableEq α]
    (L : Matrix ι κ F) {r : ℕ} (hLr : L.rank ≤ r)
    (a : Ω → (κ → F)) (f : (ι → F) → α) :
    (Finset.univ.image (fun ω => f (L.mulVec (a ω)))).card ≤ (Fintype.card F) ^ r := by
  classical
  let R := LinearMap.range L.mulVecLin
  have hcardR : Fintype.card R = (Fintype.card F) ^ L.rank := by
    have h1 := Module.card_eq_pow_finrank (K := F) (V := R)
    simpa [Nat.card_eq_fintype_card, Matrix.rank, R] using h1
  have hsub : (Finset.univ.image (fun ω => f (L.mulVec (a ω)))) ⊆
      (Finset.univ : Finset R).image (fun v : R => f v.1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨ω, _, rfl⟩
    refine Finset.mem_image.mpr ⟨⟨L.mulVec (a ω), ⟨a ω, rfl⟩⟩, Finset.mem_univ _, rfl⟩
  calc (Finset.univ.image (fun ω => f (L.mulVec (a ω)))).card
      ≤ ((Finset.univ : Finset R).image (fun v : R => f v.1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset R).card := Finset.card_image_le
    _ = (Fintype.card F) ^ L.rank := by simpa using hcardR
    _ ≤ (Fintype.card F) ^ r := Nat.pow_le_pow_right Fintype.card_pos hLr

/-- Standard sesquilinear inner product `⟨u, v⟩ = ∑ x, conj(u x) * v x` on `ι → ℂ`. -/
def cInner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ x : ι, starRingEnd ℂ (u x) * v x

/-- Real squared `ℓ₂` norm `‖u‖₂² = ∑ x, ‖u x‖²` on `ι → ℂ`. -/
noncomputable def cNormSq {ι : Type*} [Fintype ι] (u : ι → ℂ) : ℝ :=
  ∑ x : ι, ‖u x‖ ^ 2

theorem cNormSq_nonneg {ι : Type*} [Fintype ι] (u : ι → ℂ) : 0 ≤ cNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cInner_self_eq_cNormSq {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    cInner u u = (cNormSq u : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem cInner_self_re {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (cInner u u).re = cNormSq u := by
  rw [cInner_self_eq_cNormSq, Complex.ofReal_re]

theorem cInner_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (u v : ι → ℂ) :
    cInner u (fun x => c * v x) = c * cInner u v := by
  simp only [cInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem cInner_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (u v : ι → ℂ) :
    cInner (fun x => c * u x) v = starRingEnd ℂ c * cInner u v := by
  simp only [cInner, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem cInner_sum_right {ι α : Type*} [Fintype ι] (S : Finset α) (u : ι → ℂ) (v : α → ι → ℂ) :
    cInner u (fun x => ∑ a ∈ S, v a x) = ∑ a ∈ S, cInner u (v a) := by
  simp only [cInner, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cInner_sum_left {ι α : Type*} [Fintype ι] (S : Finset α) (u : α → ι → ℂ) (v : ι → ℂ) :
    cInner (fun x => ∑ a ∈ S, u a x) v = ∑ a ∈ S, cInner (u a) v := by
  simp only [cInner, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem cInner_conj_symm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    starRingEnd ℂ (cInner u v) = cInner v u := by
  simp only [cInner, map_sum, map_mul, Complex.conj_conj]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Complex Cauchy–Schwarz inequality: `‖⟨u, v⟩‖² ≤ ‖u‖₂² · ‖v‖₂²`. -/
theorem norm_cInner_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖cInner u v‖ ^ 2 ≤ cNormSq u * cNormSq v := by
  have h1 : ‖cInner u v‖ ≤ ∑ x : ι, ‖u x‖ * ‖v x‖ := by
    calc ‖∑ x : ι, starRingEnd ℂ (u x) * v x‖
        ≤ ∑ x : ι, ‖starRingEnd ℂ (u x) * v x‖ := norm_sum_le _ _
      _ = ∑ x : ι, ‖u x‖ * ‖v x‖ := by
          refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, Complex.norm_conj]
  have h2 : (∑ x : ι, ‖u x‖ * ‖v x‖) ^ 2 ≤
      (∑ x : ι, ‖u x‖ ^ 2) * (∑ x : ι, ‖v x‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖) (fun x => ‖v x‖)
  calc ‖cInner u v‖ ^ 2
      ≤ (∑ x : ι, ‖u x‖ * ‖v x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ cNormSq u * cNormSq v := h2

/-- Real Cauchy–Schwarz: `(∑ x ∈ S, f x)² ≤ |S| * ∑ x ∈ S, (f x)²`. -/
theorem finset_sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- Explicit `s`-th tensor power `u^{⊗ s} : (Fin s → ι) → ℂ`. -/
def tensorPow {ι : Type*} (s : ℕ) (u : ι → ℂ) : (Fin s → ι) → ℂ :=
  fun f => ∏ j : Fin s, u (f j)

theorem cInner_tensorPow {ι : Type*} [Fintype ι] (s : ℕ) (u v : ι → ℂ) :
    cInner (tensorPow s u) (tensorPow s v) = (cInner u v) ^ s := by
  simp only [cInner, tensorPow]
  have h1 : ∀ f : Fin s → ι,
      starRingEnd ℂ (∏ j : Fin s, u (f j)) * (∏ j : Fin s, v (f j)) =
      ∏ j : Fin s, (starRingEnd ℂ (u (f j)) * v (f j)) := fun f => by
    rw [map_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin s) (x : ι) => starRingEnd ℂ (u x) * v x)]
  simp

theorem cNormSq_tensorPow {ι : Type*} [Fintype ι] (s : ℕ) (u : ι → ℂ) :
    cNormSq (tensorPow s u) = (cNormSq u) ^ s := by
  have h := cInner_tensorPow s u u
  rw [cInner_self_eq_cNormSq, cInner_self_eq_cNormSq, ← Complex.ofReal_pow] at h
  exact Complex.ofReal_injective h

/-- Uniform-average power-mean (Jensen) inequality on `[0, ∞)`: `((∑ f)/|Ω|)^s ≤ (∑ f^s)/|Ω|`. -/
theorem avg_pow_le_avg_pow_of_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (s : ℕ) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    ((∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)) ^ s ≤
      (∑ ω : Ω, (f ω) ^ s) / (Fintype.card Ω : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ s) := convexOn_pow s
  have hsum_w : ∑ _ω : Ω, ((Fintype.card Ω : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hJ := hconv.map_sum_le (t := Finset.univ)
    (w := fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) (p := f)
    (fun _ _ => inv_nonneg.mpr hcard.le) hsum_w (fun ω _ => hf ω)
  simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using hJ

/-- Even-power Jensen inequality on all of `ℝ`: for even `k`, `((∑ f)/|Ω|)^k ≤ (∑ f^k)/|Ω|`. -/
theorem avg_even_pow_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {k : ℕ} (hk : Even k) (f : Ω → ℝ) :
    ((∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)) ^ k ≤
      (∑ ω : Ω, (f ω) ^ k) / (Fintype.card Ω : ℝ) := by
  rcases hk with ⟨m, rfl⟩
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : ((∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)) ^ 2 ≤
      (∑ ω : Ω, (f ω) ^ 2) / (Fintype.card Ω : ℝ) := by
    have hsq := finset_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset Ω) f
    rw [Finset.card_univ] at hsq
    rw [div_pow, div_le_div_iff₀ (pow_pos hcard 2) hcard]
    nlinarith
  have hJ := avg_pow_le_avg_pow_of_nonneg m (fun ω => (f ω) ^ 2) (fun ω => sq_nonneg _)
  have hm : m + m = 2 * m := by omega
  rw [hm, pow_mul]
  calc (((∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)) ^ 2) ^ m
      ≤ ((∑ ω : Ω, (f ω) ^ 2) / (Fintype.card Ω : ℝ)) ^ m :=
        pow_le_pow_left₀ (sq_nonneg _) hcs m
    _ ≤ (∑ ω : Ω, ((f ω) ^ 2) ^ m) / (Fintype.card Ω : ℝ) := hJ
    _ = (∑ ω : Ω, (f ω) ^ (2 * m)) / (Fintype.card Ω : ℝ) := by
        simp_rw [← pow_mul]

/-- **Josh Alman's Lemma 2 (`arXiv:2608.06592`, Section 2 & 4 — Small Output Set vs. Small Average Overlap):**
For any nonempty finite `Ω`, unit vectors `p, q : Ω → (ι → ℂ)` where `q` takes at most `M`
distinct values, and any positive integer `s`:
`‖E_α ⟨q_α, p_α⟩‖^(2s) ≤ M * max_γ E_β ‖⟨p_γ, p_β⟩‖^s`. -/
theorem alman_lemma_few_outputs {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (p q : Ω → (ι → ℂ))
    (hq : ∀ α, cNormSq (q α) = 1)
    {M s : ℕ} (hM : (Finset.univ.image q).card ≤ M) :
    ∃ γ : Ω,
      ‖(∑ α : Ω, cInner (q α) (p α)) / (Fintype.card Ω : ℂ)‖ ^ (2 * s) ≤
        (M : ℝ) * ((∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) / (Fintype.card Ω : ℝ)) := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set C : Finset (ι → ℂ) := Finset.univ.image q
  set P : Ω → (Fin s → ι) → ℂ := fun α => tensorPow s (p α)
  set Q : (ι → ℂ) → (Fin s → ι) → ℂ := fun v => tensorPow s v
  -- Phase factor aligning `⟨Q (q α), P α⟩` to its nonnegative norm
  let ph : Ω → ℂ := fun α =>
    let z := cInner (Q (q α)) (P α)
    if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)
  have hph_norm : ∀ α, ‖ph α‖ = 1 := fun α => by
    dsimp only [ph]
    split_ifs with hz
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
  let Ptilde : Ω → (Fin s → ι) → ℂ := fun α f => ph α * P α f
  have halign : ∀ α, cInner (Q (q α)) (Ptilde α) = (‖cInner (q α) (p α)‖ ^ s : ℂ) := fun α => by
    have hinner : cInner (Q (q α)) (P α) = (cInner (q α) (p α)) ^ s := cInner_tensorPow s (q α) (p α)
    rw [cInner_smul_right]
    dsimp only [ph]
    split_ifs with hz
    · have h0 : ‖cInner (q α) (p α)‖ ^ s = 0 := by
        rw [← norm_pow, ← hinner, hz, norm_zero]
      rw [hz, mul_zero, ← Complex.ofReal_pow, h0, Complex.ofReal_zero]
    · have hz_norm : (‖cInner (Q (q α)) (P α)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hmul : starRingEnd ℂ (cInner (Q (q α)) (P α)) / (‖cInner (Q (q α)) (P α)‖ : ℂ) *
          cInner (Q (q α)) (P α) = (‖cInner (Q (q α)) (P α)‖ : ℂ) := by
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hz_norm]
      rw [hmul, hinner, norm_pow, Complex.ofReal_pow]
  -- Bucket sums `S_v = (1 / |Ω|) ∑_{α : q α = v} Ptilde α`
  let S : (ι → ℂ) → (Fin s → ι) → ℂ := fun v f =>
    ((Fintype.card Ω : ℂ)⁻¹) * ∑ α : Ω, if q α = v then Ptilde α f else 0
  set b : ℝ := ‖(∑ α : Ω, cInner (q α) (p α)) / (Fintype.card Ω : ℂ)‖
  -- Step 1: `b ^ s ≤ (1/|Ω|) ∑ α, ‖⟨q α, p α⟩‖ ^ s`
  have hb_s : b ^ s ≤ (∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s) / (Fintype.card Ω : ℝ) := by
    have hb_le : b ≤ (∑ α : Ω, ‖cInner (q α) (p α)‖) / (Fintype.card Ω : ℝ) := by
      dsimp only [b]
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) hcard_pos.le
    calc b ^ s ≤ ((∑ α : Ω, ‖cInner (q α) (p α)‖) / (Fintype.card Ω : ℝ)) ^ s :=
          pow_le_pow_left₀ (norm_nonneg _) hb_le s
      _ ≤ (∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s) / (Fintype.card Ω : ℝ) :=
          avg_pow_le_avg_pow_of_nonneg s _ (fun _ => norm_nonneg _)
  -- Step 2: `(1/|Ω|) ∑ α, ‖⟨q α, p α⟩‖^s = ∑ v ∈ C, (cInner (Q v) (S v)).re`
  have hbucket_sum : ((∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s) / (Fintype.card Ω : ℝ)) =
      ∑ v ∈ C, (cInner (Q v) (S v)).re := by
    have hEqC : ((∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s : ℝ) : ℂ) / (Fintype.card Ω : ℂ) =
        ∑ v ∈ C, cInner (Q v) (S v) := by
      have hterm : ∀ v ∈ C, cInner (Q v) (S v) =
          (Fintype.card Ω : ℂ)⁻¹ * ∑ α : Ω, if q α = v then (‖cInner (q α) (p α)‖ ^ s : ℂ) else 0 := by
        intro v _
        dsimp only [S]
        rw [cInner_smul_right, cInner_sum_right]
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with hqv
        · rw [← hqv, halign α]
        · simp [cInner]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      rw [div_eq_inv_mul]
      congr 1
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hmem : q α ∈ C := Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩
      rw [Finset.sum_ite_eq C (q α) (fun _ => (‖cInner (q α) (p α)‖ ^ s : ℂ)),
        ite_eq_left hmem, Complex.ofReal_pow]
    have hre := congrArg Complex.re hEqC
    rw [Complex.re_sum] at hre
    have hlhs : (((∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s : ℝ) : ℂ) / (Fintype.card Ω : ℂ)).re =
        (∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s) / (Fintype.card Ω : ℝ) := by
      rw [show (Fintype.card Ω : ℂ) = ((Fintype.card Ω : ℝ) : ℂ) by simp,
        ← Complex.ofReal_div, Complex.ofReal_re]
    linarith
  -- Step 3: Cauchy–Schwarz across `v ∈ C`: `b^(2s) ≤ |C| * ∑ v ∈ C, cNormSq (S v)`
  have hCS : b ^ (2 * s) ≤ (C.card : ℝ) * ∑ v ∈ C, cNormSq (S v) := by
    have hstep1 : b ^ s ≤ ∑ v ∈ C, Real.sqrt (cNormSq (S v)) := by
      calc b ^ s ≤ ∑ v ∈ C, (cInner (Q v) (S v)).re := by linarith
        _ ≤ ∑ v ∈ C, ‖cInner (Q v) (S v)‖ := Finset.sum_le_sum fun v _ => Complex.re_le_norm _
        _ ≤ ∑ v ∈ C, Real.sqrt (cNormSq (S v)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rcases Finset.mem_image.mp hv with ⟨α, _, rfl⟩
            have hQ1 : cNormSq (Q (q α)) = 1 := by
              rw [cNormSq_tensorPow, hq α, one_pow]
            have hsq := norm_cInner_sq_le (Q (q α)) (S (q α))
            rw [hQ1, one_mul] at hsq
            exact Real.le_sqrt_of_sq_le hsq
    have hsq1 : b ^ (2 * s) ≤ (∑ v ∈ C, Real.sqrt (cNormSq (S v))) ^ 2 := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) s) hstep1 2
    have hsq2 := finset_sq_sum_le_card_mul_sum_sq C (fun v => Real.sqrt (cNormSq (S v)))
    have hsq3 : ∑ v ∈ C, (Real.sqrt (cNormSq (S v))) ^ 2 = ∑ v ∈ C, cNormSq (S v) :=
      Finset.sum_congr rfl fun v _ => Real.sq_sqrt (cNormSq_nonneg _)
    rw [hsq3] at hsq2
    exact hsq1.trans hsq2
  -- Step 4: Expand `∑ v ∈ C, cNormSq (S v) ≤ (1/|Ω|^2) ∑_{α, β} ‖⟨p α, p β⟩‖^s`
  have hexpand : ∑ v ∈ C, cNormSq (S v) ≤
      (∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s) / ((Fintype.card Ω : ℝ) ^ 2) := by
    have hsum_eq : ((∑ v ∈ C, cNormSq (S v) : ℝ) : ℂ) =
        ((Fintype.card Ω : ℂ) ^ 2)⁻¹ *
          ∑ α : Ω, ∑ β : Ω, if q α = q β then cInner (Ptilde α) (Ptilde β) else 0 := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ v ∈ C, (cNormSq (S v) : ℂ) =
          ((Fintype.card Ω : ℂ) ^ 2)⁻¹ *
            ∑ α : Ω, ∑ β : Ω, if q α = v ∧ q β = v then cInner (Ptilde α) (Ptilde β) else 0 := by
        intro v _
        rw [← cInner_self_eq_cNormSq]
        dsimp only [S]
        rw [cInner_smul_left, cInner_smul_right, cInner_sum_left]
        have hinv : starRingEnd ℂ ((Fintype.card Ω : ℂ)⁻¹) * (Fintype.card Ω : ℂ)⁻¹ =
            ((Fintype.card Ω : ℂ) ^ 2)⁻¹ := by
          simp [sq]
        rw [← mul_assoc, hinv]
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [cInner_sum_right]
        refine Finset.sum_congr rfl fun β _ => ?_
        by_cases hα : q α = v <;> by_cases hβ : q β = v <;> simp [hα, hβ, cInner]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      by_cases hαβ : q α = q β
      · rw [ite_eq_left hαβ]
        have hmem : q α ∈ C := Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩
        rw [Finset.sum_eq_single (q α)]
        · simp [hαβ]
        · intro v _ hne
          rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hne h1.symm
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right hαβ]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hαβ (h1.trans h2.symm)
    have hre := congrArg Complex.re hsum_eq
    rw [Complex.ofReal_re] at hre
    have hfac : ((Fintype.card Ω : ℂ) ^ 2)⁻¹ = ((((Fintype.card Ω : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hfac, Complex.re_ofReal_mul, Complex.re_sum] at hre
    rw [hre, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    split_ifs
    · calc (cInner (Ptilde α) (Ptilde β)).re
          ≤ ‖cInner (Ptilde α) (Ptilde β)‖ := Complex.re_le_norm _
        _ = ‖cInner (p α) (p β)‖ ^ s := by
            dsimp only [Ptilde]
            rw [cInner_smul_left, cInner_smul_right, cInner_tensorPow, norm_mul, norm_mul,
              Complex.norm_conj, hph_norm α, hph_norm β, one_mul, one_mul, norm_pow]
    · simp only [Complex.zero_re]
      positivity
  -- Step 5: Pick `γ` maximizing `∑ β, ‖⟨p γ, p β⟩‖^s`
  obtain ⟨γ, _, hγ_max⟩ := Finset.exists_max_image (Finset.univ : Finset Ω)
    (fun α => ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s) Finset.univ_nonempty
  have havg_le_max :
      (∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s) / ((Fintype.card Ω : ℝ) ^ 2) ≤
        (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) / (Fintype.card Ω : ℝ) := by
    have hsum_le : ∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s ≤
        (Fintype.card Ω : ℝ) * (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) := by
      calc ∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s
          ≤ ∑ _α : Ω, (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) :=
            Finset.sum_le_sum fun α _ => hγ_max α (Finset.mem_univ _)
        _ = (Fintype.card Ω : ℝ) * (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos]
    nlinarith
  refine ⟨γ, ?_⟩
  have hC_le : (C.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS_nonneg : 0 ≤ ∑ v ∈ C, cNormSq (S v) := Finset.sum_nonneg fun _ _ => cNormSq_nonneg _
  calc b ^ (2 * s)
      ≤ (C.card : ℝ) * ∑ v ∈ C, cNormSq (S v) := hCS
    _ ≤ (M : ℝ) * ∑ v ∈ C, cNormSq (S v) := mul_le_mul_of_nonneg_right hC_le hS_nonneg
    _ ≤ (M : ℝ) * ((∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) / (Fintype.card Ω : ℝ)) :=
        mul_le_mul_of_nonneg_left (hexpand.trans havg_le_max) (Nat.cast_nonneg M)

end Section1RigidityAndLemma2

section Section2AlmanTheorem1

private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem card_filter_add_card_filter_not_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun x => ¬ p x)).card = Fintype.card α := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) p (fun _ => (1 : ℕ))
  simpa [Finset.sum_const, smul_eq_mul] using h

/-- Elementary product bound: if `0 ≤ f i ≤ c` on `S`, then `∏ i ∈ S, f i ≤ c ^ S.card`. -/
theorem finset_prod_le_pow {α : Type*} (S : Finset α) (f : α → ℝ) {c : ℝ}
    (hf0 : ∀ i ∈ S, 0 ≤ f i) (hfc : ∀ i ∈ S, f i ≤ c) :
    ∏ i ∈ S, f i ≤ c ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfc i (Finset.mem_insert_of_mem hi))
      have ha0 := hf0 a (Finset.mem_insert_self a s)
      have hac := hfc a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hac hih hs0 (ha0.trans hac)

/-- Elementary union bound: `1 - ∏ (1 - a_j) ≤ ∑ a_j` for `a_j ∈ [0, 1]`. -/
theorem one_sub_prod_one_sub_le_sum {k : ℕ} (a : Fin k → ℝ)
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) :
    1 - ∏ j : Fin k, (1 - a j) ≤ ∑ j : Fin k, a j := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := ih (fun j => a j.castSucc) (fun j => ha0 _) (fun j => ha1 _)
      have hprod_le : ∏ j : Fin k, (1 - a j.castSucc) ≤ 1 := by
        simpa using finset_prod_le_pow (Finset.univ : Finset (Fin k))
          (fun j => 1 - a j.castSucc) (c := 1)
          (fun j _ => by linarith [ha1 j.castSucc])
          (fun j _ => by linarith [ha0 j.castSucc])
      have ha_last0 := ha0 (Fin.last k)
      nlinarith

end Section2AlmanTheorem1


section Section4F2WeilBreakthrough

open scoped Polynomial

/-- Phase sign `(-1)^a ∈ {1, -1} ⊂ ℝ` for `a : ZMod 2`. -/
def zmod2SignR (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

lemma zmod2SignR_zero : zmod2SignR 0 = 1 := rfl

lemma zmod2SignR_one : zmod2SignR 1 = -1 := by simp [zmod2SignR]

lemma zmod2SignR_add (a b : ZMod 2) : zmod2SignR (a + b) = zmod2SignR a * zmod2SignR b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    norm_num [zmod2SignR, zmod2_one_ne_zero]
  decide

lemma zmod2SignR_sub (a b : ZMod 2) : zmod2SignR (a - b) = zmod2SignR a * zmod2SignR b := by
  have hsub : a - b = a + b := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
  rw [hsub, zmod2SignR_add]

lemma zmod2SignR_sum {α : Type*} (S : Finset α) (f : α → ZMod 2) :
    zmod2SignR (∑ a ∈ S, f a) = ∏ a ∈ S, zmod2SignR (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zmod2SignR_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, zmod2SignR_add, ih, Finset.prod_insert ha]

lemma zmod2SignR_sq (a : ZMod 2) : (zmod2SignR a) ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [zmod2SignR, zmod2_one_ne_zero]

lemma zmod2SignR_le_one (a : ZMod 2) : zmod2SignR a ≤ 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [zmod2SignR, zmod2_one_ne_zero]

lemma abs_zmod2SignR (a : ZMod 2) : |zmod2SignR a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [zmod2SignR, zmod2_one_ne_zero]

/-- Phase encoding `encF2(v)_x = |ι|^{-1/2} (-1)^{v_x} ∈ ℂ^ι` (unit-norm when `Nonempty ι`). -/
noncomputable def encF2 {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : ι → ℂ :=
  fun x => (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (v x) : ℂ)

lemma cNormSq_encF2 {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ZMod 2) :
    cNormSq (encF2 v) = 1 := by
  unfold cNormSq encF2
  have hM : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : ι, ‖(((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (v x) : ℂ)‖ ^ 2 =
      ((Fintype.card ι : ℝ))⁻¹ := fun x => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_zmod2SignR, mul_one, sq_abs, inv_pow, Real.sq_sqrt hM.le]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hM.ne']

lemma cInner_encF2 {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ZMod 2) :
    cInner (encF2 u) (encF2 v) =
      (((∑ x : ι, zmod2SignR (u x + v x)) / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
  unfold cInner encF2
  have hM : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : ι,
      starRingEnd ℂ ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (u x) : ℂ)) *
        ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (v x) : ℂ)) =
      (((Fintype.card ι : ℝ))⁻¹ * zmod2SignR (u x + v x) : ℝ) := fun x => by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) * (Real.sqrt (Fintype.card ι : ℝ))⁻¹ =
        ((Fintype.card ι : ℝ))⁻¹ := by
      rw [← sq, inv_pow, Real.sq_sqrt hM.le]
    have hsqC : (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) = (((Fintype.card ι : ℝ))⁻¹ : ℂ) := by
      exact_mod_cast hsq
    calc (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (u x) : ℂ) *
            ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (v x) : ℂ))
        = ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ)) *
            ((zmod2SignR (u x) : ℂ) * (zmod2SignR (v x) : ℂ)) := by ring
      _ = (((Fintype.card ι : ℝ))⁻¹ : ℂ) * ((zmod2SignR (u x) : ℂ) * (zmod2SignR (v x) : ℂ)) := by
          rw [hsqC]
      _ = (((Fintype.card ι : ℝ))⁻¹ * zmod2SignR (u x + v x) : ℝ) := by
          rw [zmod2SignR_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_natCast]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, div_eq_inv_mul]

/-- Binary indicator vector of a finite subset `S ⊆ κ`. -/
def subsetVec {κ : Type*} [DecidableEq κ] (S : Finset κ) : κ → ZMod 2 :=
  fun y => if y ∈ S then 1 else 0

lemma mulVec_subsetVec {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ (ZMod 2)) (S : Finset κ) (x : ι) :
    (M *ᵥ subsetVec S) x = ∑ y ∈ S, M x y := by
  simp only [Matrix.mulVec, dotProduct, subsetVec]
  have hfilt : Finset.univ.filter (fun y : κ => y ∈ S) = S := by ext y; simp
  have h1 : ∑ y : κ, M x y * (if y ∈ S then (1 : ZMod 2) else 0) =
      ∑ y : κ, if y ∈ S then M x y else 0 :=
    Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [h1, ← Finset.sum_filter, hfilt]

/-- Column-sum probe vector associated with a `k`-tuple `y : Fin k → κ`. -/
noncomputable def tupleVec {κ : Type*} [DecidableEq κ] {k : ℕ} (y : Fin k → κ) : κ → ZMod 2 :=
  ∑ j : Fin k, Pi.single (y j) (1 : ZMod 2)

lemma mulVec_tupleVec {ι κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (M : Matrix ι κ (ZMod 2)) (y : Fin k → κ) (x : ι) :
    (M *ᵥ tupleVec y) x = ∑ j : Fin k, M x (y j) := by
  simp only [Matrix.mulVec, dotProduct, tupleVec, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (y j)]
  · simp [Pi.single_eq_same]
  · intro c _ hc; simp [Pi.single_eq_of_ne hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tupleVec_eq_subsetVec_of_injective {κ : Type*} [DecidableEq κ] {k : ℕ}
    (y : Fin k ↪ κ) :
    tupleVec (fun j => y j) = subsetVec (Finset.univ.image y) := by
  funext c
  simp only [tupleVec, subsetVec, Finset.sum_apply]
  by_cases hc : c ∈ Finset.univ.image y
  · rw [ite_eq_left hc]
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hc
    rw [Finset.sum_eq_single j₀]
    · subst hj₀; simp [Pi.single_eq_same]
    · intro j _ hne
      have : c ≠ y j := fun h => hne (y.injective (hj₀.trans h).symm)
      simp [Pi.single_eq_of_ne this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : c ≠ y j := fun h => hc (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
    simp [Pi.single_eq_of_ne this]

lemma choose_ge_pow_div {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hprod : ∏ j ∈ Finset.range k, ((m : ℝ) * ((k - j : ℕ) : ℝ)) ≤
      ∏ j ∈ Finset.range k, (((m - j : ℕ) : ℝ) * (k : ℝ)) := by
    have hpt : ∀ j ∈ Finset.range k, ((m : ℝ) * ((k - j : ℕ) : ℝ)) ≤ (((m - j : ℕ) : ℝ) * (k : ℝ)) := by
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      have hnat : m * (k - j) ≤ (m - j) * k := by
        have h1 : (m - j) * k + j * k = m * k := by
          rw [← add_mul, Nat.sub_add_cancel (le_trans (le_of_lt hjlt) hkm)]
        have h2 : m * (k - j) + m * j = m * k := by
          rw [← mul_add, Nat.sub_add_cancel (le_of_lt hjlt)]
        have h3 : j * k ≤ m * j := by rw [mul_comm m j]; exact Nat.mul_le_mul_left j hkm
        omega
      simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ).mpr hnat)
    have hnat_prod : ∏ j ∈ Finset.range k, (m * (k - j)) ≤ ∏ j ∈ Finset.range k, ((m - j) * k) :=
      Finset.prod_le_prod fun j hj => by
        have h := hpt j hj
        exact_mod_cast h
    have hcast := Nat.cast_le (α := ℝ).mpr hnat_prod
    simpa only [Nat.cast_prod, Nat.cast_mul] using hcast
  have hL : ∏ j ∈ Finset.range k, ((m : ℝ) * ((k - j : ℕ) : ℝ)) =
      (m : ℝ) ^ k * (k.factorial : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hkk : (k.descFactorial k : ℝ) = (k.factorial : ℝ) := by
      rw [Nat.descFactorial_self]
    rw [← hkk, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hR : ∏ j ∈ Finset.range k, (((m - j : ℕ) : ℝ) * (k : ℝ)) =
      (k.factorial : ℝ) * (m.choose k : ℝ) * (k : ℝ) ^ k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hd := Nat.descFactorial_eq_factorial_mul_choose m k
    rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, hd, Nat.cast_mul]
  rw [hL, hR] at hprod
  rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)]
  nlinarith

lemma pow_self_le_three_pow_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hstep : ((k + 1 : ℕ) : ℝ) ^ k ≤ 3 * (k : ℝ) ^ k := by
          have h1 : (1 + (1 : ℝ) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
            have hle : (1 : ℝ) + (1 : ℝ) / (k : ℝ) ≤ Real.exp ((1 : ℝ) / (k : ℝ)) := by
              linarith [Real.add_one_le_exp ((1 : ℝ) / (k : ℝ))]
            calc (1 + (1 : ℝ) / (k : ℝ)) ^ k
                ≤ (Real.exp ((1 : ℝ) / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hle k
              _ = Real.exp ((k : ℝ) * ((1 : ℝ) / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
              _ = Real.exp 1 := by field_simp [hk_pos.ne']
          have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + (1 : ℝ) / (k : ℝ) := by
            push_cast; field_simp [hk_pos.ne']
          have h3 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ 3 := by rw [hdiv]; linarith
          rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)] at h3
          exact h3
        rw [pow_succ ((k + 1 : ℕ) : ℝ) k, Nat.factorial_succ, Nat.cast_mul, pow_succ (3 : ℝ) k]
        calc ((k + 1 : ℕ) : ℝ) ^ k * ((k + 1 : ℕ) : ℝ)
            ≤ (3 * (k : ℝ) ^ k) * ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hstep (by positivity)
          _ ≤ (3 * ((3 : ℝ) ^ k * (k.factorial : ℝ))) * ((k + 1 : ℕ) : ℝ) := by
              gcongr
          _ = (3 : ℝ) ^ k * 3 * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by ring

lemma choose_le_three_pow_div {m k : ℕ} (hk : 0 < k) :
    (m.choose k : ℝ) ≤ ((3 * (m : ℝ)) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (m.descFactorial k : ℝ) ≤ (m : ℝ) ^ k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc ∏ j ∈ Finset.range k, ((m - j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range k, (m : ℝ) := by
          gcongr with j _
          exact_mod_cast Nat.sub_le m j
      _ = (m : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_range]
  have hd : (k.factorial : ℝ) * (m.choose k : ℝ) = (m.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m k).symm
  have h3 := pow_self_le_three_pow_mul_factorial k
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  have h1 : (k.factorial : ℝ) * ((m.choose k : ℝ) * (k : ℝ) ^ k) ≤
      (k.factorial : ℝ) * ((3 : ℝ) ^ k * (m : ℝ) ^ k) := by
    calc (k.factorial : ℝ) * ((m.choose k : ℝ) * (k : ℝ) ^ k)
        = ((k.factorial : ℝ) * (m.choose k : ℝ)) * (k : ℝ) ^ k := by ring
      _ = (m.descFactorial k : ℝ) * (k : ℝ) ^ k := by rw [hd]
      _ ≤ (m : ℝ) ^ k * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul hdesc h3 (by positivity) (by positivity)
      _ = (k.factorial : ℝ) * ((3 : ℝ) ^ k * (m : ℝ) ^ k) := by ring
  exact le_of_mul_le_mul_left h1 hfact_pos

/-- **Master `𝔽₂` Small-Overlap Matrix Rigidity Theorem (`f2_weil_overlap_rigidity_master`):**
If `A : Matrix ι κ (ZMod 2)` has uniform off-subset overlap `≤ ε` across all distinct `k`-subsets
of columns (`k` even), and the pair-collision and `s`-th moment inequalities hold, then
`matrixRigidity A r > δ * |ι| * |κ|`! -/
theorem f2_weil_overlap_rigidity_master {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq κ]
    (A : Matrix ι κ (ZMod 2)) (δ ε : ℝ) (r k s : ℕ)
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2) (hε : 0 ≤ ε)
    (hk_even : Even k) (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card κ) (hs_pos : 0 < s)
    (hoverlap : ∀ (S₁ S₂ : Finset κ), S₁.card = k → S₂.card = k → S₁ ≠ S₂ →
      ‖cInner (encF2 (A *ᵥ subsetVec S₁)) (encF2 (A *ᵥ subsetVec S₂))‖ ≤ ε)
    (hcond : ((k * (k - 1) : ℕ) : ℝ) < (Fintype.card κ : ℝ) * (1 - 2 * δ) ^ k)
    (hfinal : (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ s) ≤
      ((1 / 2 : ℝ) * (1 - 2 * δ) ^ k) ^ (2 * s)) :
    δ * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) < (matrixRigidity A r : ℝ) := by
  classical
  have _ := hδ0
  have _ := hk_pos
  have hM_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1m2d_pos : 0 < 1 - 2 * δ := by linarith
  apply matrixRigidity_real_gt_of_forall
  intro L hLrank
  by_contra hdist_le
  push Not at hdist_le
  -- Probe space: `Ω := Fin k ↪ κ` (all injective `k`-tuples of column indices)
  have hdesc_pos : 0 < (Fintype.card κ).descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hk_le)
  have hΩ_card : Fintype.card (Fin k ↪ κ) = (Fintype.card κ).descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
  have : Nonempty (Fin k ↪ κ) := Fintype.card_pos_iff.mp (by omega)
  let pvec : (Fin k ↪ κ) → (ι → ℂ) := fun α => encF2 (A *ᵥ tupleVec (fun j => α j))
  let qvec : (Fin k ↪ κ) → (ι → ℂ) := fun α => encF2 (L *ᵥ tupleVec (fun j => α j))
  have hqnorm : ∀ α : Fin k ↪ κ, cNormSq (qvec α) = 1 := fun α => cNormSq_encF2 _
  -- 1. Output cardinality of `qvec` is `≤ 2 ^ r`
  have hcard_range : (Finset.univ.image qvec).card ≤ 2 ^ r := by
    simpa [qvec, ZMod.card] using
      card_image_mulVec_le_card_pow_rank L hLrank (fun α : Fin k ↪ κ => tupleVec (fun j => α j)) encF2
  -- 2. Apply Alman's Lemma 2 (`alman_lemma_few_outputs`)
  obtain ⟨γ, hlem2⟩ := alman_lemma_few_outputs pvec qvec hqnorm (s := s) hcard_range
  -- 3. Signal Lower Bound via Even-Power Jensen + Conditioning on Injectivity
  have hsig : ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k <
      ((∑ α : Fin k ↪ κ, cInner (qvec α) (pvec α)) / (Fintype.card (Fin k ↪ κ) : ℂ)).re := by
    let zR : (Fin k → κ) → ℝ := fun y =>
      (∑ x : ι, zmod2SignR (((A - L) *ᵥ tupleVec y) x)) / (Fintype.card ι : ℝ)
    have hz_eq : ∀ α : Fin k ↪ κ,
        (cInner (qvec α) (pvec α)).re = zR (fun j => α j) := fun α => by
      dsimp only [qvec, pvec, zR]
      rw [cInner_encF2, Complex.ofReal_re]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      have hdiff : (L *ᵥ tupleVec (fun j => α j)) x + (A *ᵥ tupleVec (fun j => α j)) x =
          ((A - L) *ᵥ tupleVec (fun j => α j)) x := by
        rw [Matrix.sub_mulVec, Pi.sub_apply]
        rcases zmod2_eq_zero_or_one ((L *ᵥ tupleVec (fun j => α j)) x) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one ((A *ᵥ tupleVec (fun j => α j)) x) with h2 | h2 <;>
          rw [h1, h2] <;> decide
      rw [hdiff]
    have hzR_le_one : ∀ y : Fin k → κ, zR y ≤ 1 := fun y => by
      dsimp only [zR]
      rw [div_le_one hM_pos]
      calc ∑ x : ι, zmod2SignR (((A - L) *ᵥ tupleVec y) x)
          ≤ ∑ _x : ι, (1 : ℝ) := Finset.sum_le_sum fun x _ => zmod2SignR_le_one _
        _ = (Fintype.card ι : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    -- Full average over ALL `k`-tuples `Fin k → κ` is `≥ (1 - 2δ)^k`
    let μ : ι → ℝ := fun x =>
      (∑ c : κ, zmod2SignR ((A - L) x c)) / (Fintype.card κ : ℝ)
    have hfull_eq : (∑ y : Fin k → κ, zR y) / (Fintype.card (Fin k → κ) : ℝ) =
        (∑ x : ι, (μ x) ^ k) / (Fintype.card ι : ℝ) := by
      have hcard_tup : (Fintype.card (Fin k → κ) : ℝ) = (Fintype.card κ : ℝ) ^ k := by
        simp [Fintype.card_pi]
      rw [hcard_tup]
      dsimp only [zR, μ]
      rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (Fintype.card ι : ℝ), ← div_div,
        Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_pow]
      congr 1
      have hterm : ∀ y : Fin k → κ,
          zmod2SignR (((A - L) *ᵥ tupleVec y) x) = ∏ j : Fin k, zmod2SignR ((A - L) x (y j)) :=
        fun y => by rw [mulVec_tupleVec, zmod2SignR_sum]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_j : Fin k) (c : κ) => zmod2SignR ((A - L) x c)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have havg_μ : 1 - 2 * δ ≤ (∑ x : ι, μ x) / (Fintype.card ι : ℝ) := by
      have hrow : ∀ x : ι,
          ∑ c : κ, zmod2SignR ((A - L) x c) =
            (Fintype.card κ : ℝ) - 2 * ((Finset.univ.filter (fun c : κ => A x c ≠ L x c)).card : ℝ) := fun x => by
        have h1 : ∀ c : κ, zmod2SignR ((A - L) x c) = 1 - 2 * (if A x c ≠ L x c then (1 : ℝ) else 0) := fun c => by
          by_cases heq : A x c = L x c
          · have h0 : (A - L) x c = 0 := by simp [Matrix.sub_apply, heq]
            rw [h0, zmod2SignR_zero, ite_eq_right (not_not.mpr heq)]; ring
          · have h1' : (A - L) x c ≠ 0 := by
              intro hz; apply heq; exact sub_eq_zero.mp (by simpa [Matrix.sub_apply] using hz)
            have hval1 : (A - L) x c = 1 := by
              rcases zmod2_eq_zero_or_one ((A - L) x c) with h | h
              · exact absurd h h1'
              · exact h
            rw [hval1, zmod2SignR_one, ite_eq_left heq]; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, Finset.sum_boole]
      have hsum_dist : ∑ x : ι, ((Finset.univ.filter (fun c : κ => A x c ≠ L x c)).card : ℝ) =
          (matHammingDist A L : ℝ) := by
        rw [← Nat.cast_sum]
        congr 1
        unfold matHammingDist
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h : A x c ≠ L x c
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h]
      dsimp only [μ]
      rw [← Finset.sum_div]
      simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hsum_dist]
      have hdiv : ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) - 2 * (matHammingDist A L : ℝ)) /
            (Fintype.card κ : ℝ) / (Fintype.card ι : ℝ) =
          1 - 2 * ((matHammingDist A L : ℝ) / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) := by
        field_simp [hM_pos.ne', hK_pos.ne']
      rw [hdiv]
      have hfrac : (matHammingDist A L : ℝ) / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) ≤ δ :=
        (div_le_iff₀ (mul_pos hM_pos hK_pos)).mpr hdist_le
      linarith
    have hfull_ge : (1 - 2 * δ) ^ k ≤ (∑ y : Fin k → κ, zR y) / (Fintype.card (Fin k → κ) : ℝ) := by
      rw [hfull_eq]
      calc (1 - 2 * δ) ^ k
          ≤ ((∑ x : ι, μ x) / (Fintype.card ι : ℝ)) ^ k := pow_le_pow_left₀ h1m2d_pos.le havg_μ k
        _ ≤ (∑ x : ι, (μ x) ^ k) / (Fintype.card ι : ℝ) := avg_even_pow_le hk_even μ
    -- Condition on injectivity (`Fin k ↪ κ` vs `Fin k → κ`)
    set tot : ℝ := (Fintype.card (Fin k → κ) : ℝ)
    set injC : ℝ := (Fintype.card (Fin k ↪ κ) : ℝ)
    have htot_pos : 0 < tot := Nat.cast_pos.mpr Fintype.card_pos
    have hinj_pos : 0 < injC := by dsimp only [injC]; exact_mod_cast (by omega : 0 < Fintype.card (Fin k ↪ κ))
    have hinj_le_tot : injC ≤ tot := by
      dsimp only [injC, tot]; rw [hΩ_card]
      have hcard_fn : Fintype.card (Fin k → κ) = (Fintype.card κ) ^ k := by simp [Fintype.card_pi]
      rw [hcard_fn, Nat.descFactorial_eq_prod_range]
      exact_mod_cast (Finset.prod_le_prod fun j _ => Nat.sub_le (Fintype.card κ) j).trans_eq
        (by rw [Finset.prod_const, Finset.card_range])
    set η : ℝ := 1 - injC / tot
    have hη_lt : η < ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k := by
      have hdiv : injC / tot = ∏ j : Fin k, (1 - (j.val : ℝ) / (Fintype.card κ : ℝ)) := by
        dsimp only [injC, tot]
        rw [hΩ_card, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        have hcard_fn : (Fintype.card (Fin k → κ) : ℝ) = (Fintype.card κ : ℝ) ^ k := by
          simp [Fintype.card_pi]
        rw [hcard_fn, show (Fintype.card κ : ℝ) ^ k = ∏ _j ∈ Finset.range k, (Fintype.card κ : ℝ) by
            rw [Finset.prod_const, Finset.card_range],
          ← Finset.prod_div_distrib, ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hjle : j.val ≤ Fintype.card κ := le_trans (le_of_lt j.isLt) hk_le
        rw [Nat.cast_sub hjle, sub_div, div_self hK_pos.ne']
      have hη_le : η ≤ ∑ j : Fin k, (j.val : ℝ) / (Fintype.card κ : ℝ) := by
        dsimp only [η]; rw [hdiv]
        refine one_sub_prod_one_sub_le_sum _ (fun j => by positivity) (fun j => ?_)
        rw [div_le_one hK_pos]
        exact_mod_cast le_trans (le_of_lt j.isLt) hk_le
      have hsum_j : ∑ j : Fin k, (j.val : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
        have hnat : 2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := by
          rw [mul_comm, Finset.sum_range_id_mul_two]
        have hr : ∑ j : Fin k, (j.val : ℝ) = ((∑ j ∈ Finset.range k, j : ℕ) : ℝ) := by
          rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range]
        rw [hr]
        have h2 : (2 : ℝ) * ((∑ j ∈ Finset.range k, j : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [← Finset.sum_div, hsum_j] at hη_le
      have hlt' : (((k * (k - 1) : ℕ) : ℝ) / 2) / (Fintype.card κ : ℝ) <
          ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k := by
        rw [div_div, div_lt_iff₀ (by positivity)]
        linarith
      linarith
    let fullInj : Finset (Fin k → κ) := Finset.univ.filter Function.Injective
    have hsum_inj : (∑ α : Fin k ↪ κ, zR (fun j => α j)) = ∑ y ∈ fullInj, zR y := by
      refine Finset.sum_bij (fun α _ => fun j => α j) ?_ ?_ ?_ ?_
      · intro α _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.injective⟩
      · intro α₁ _ α₂ _ h; ext j; exact congrFun h j
      · intro y hy; exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hcard_fullInj : (fullInj.card : ℝ) = injC := by
      dsimp only [injC]
      exact_mod_cast (Finset.card_bij (s := (Finset.univ : Finset (Fin k ↪ κ))) (t := fullInj)
        (fun α _ => fun j => α j)
        (fun α _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.injective⟩)
        (fun α₁ _ α₂ _ h => by ext j; exact congrFun h j)
        (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)).symm
    have hcompl_card : ((Finset.univ.filter (fun y : Fin k → κ => ¬ Function.Injective y)).card : ℝ) =
        tot - injC := by
      have h1 := card_filter_add_card_filter_not_eq (fun y : Fin k → κ => Function.Injective y)
      have h1r : (fullInj.card : ℝ) +
          ((Finset.univ.filter (fun y : Fin k → κ => ¬ Function.Injective y)).card : ℝ) = tot := by
        rw [← Nat.cast_add]; dsimp only [fullInj, tot]; exact_mod_cast h1
      linarith
    have hcompl_le : ∑ y ∈ Finset.univ.filter (fun y : Fin k → κ => ¬ Function.Injective y), zR y ≤
        tot - injC := by
      calc ∑ y ∈ Finset.univ.filter _, zR y
          ≤ ∑ _y ∈ Finset.univ.filter _, (1 : ℝ) := Finset.sum_le_sum fun y _ => hzR_le_one y
        _ = tot - injC := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcompl_card]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k → κ))
      Function.Injective zR).symm
    have havg_re :
        ((∑ α : Fin k ↪ κ, cInner (qvec α) (pvec α)) / (Fintype.card (Fin k ↪ κ) : ℂ)).re =
        (∑ α : Fin k ↪ κ, zR (fun j => α j)) / injC := by
      have hre_div : ∀ (w : ℂ) (d : ℝ), (w / (d : ℂ)).re = w.re / d := fun w d => by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]
      rw [show (Fintype.card (Fin k ↪ κ) : ℂ) = (injC : ℂ) by simp [injC], hre_div, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun α _ => hz_eq α
    rw [havg_re]
    set E_inj : ℝ := (∑ α : Fin k ↪ κ, zR (fun j => α j)) / injC
    have hsplit_ineq : (∑ y : Fin k → κ, zR y) / tot ≤ (injC / tot) * E_inj + η := by
      rw [hsplit, add_div]
      have h1 : (∑ y ∈ fullInj, zR y) / tot = (injC / tot) * E_inj := by
        rw [← hsum_inj]; dsimp only [E_inj]; field_simp [hinj_pos.ne', htot_pos.ne']
      have h2 : (∑ y ∈ Finset.univ.filter (fun y : Fin k → κ => ¬ Function.Injective y), zR y) / tot ≤ η := by
        dsimp only [η]
        rw [show 1 - injC / tot = (tot - injC) / tot by field_simp [htot_pos.ne']]
        exact div_le_div_of_nonneg_right hcompl_le htot_pos.le
      linarith
    have hprod_gt : ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k < (injC / tot) * E_inj := by linarith
    have hfrac_le_one : injC / tot ≤ 1 := (div_le_one htot_pos).mpr hinj_le_tot
    have hfrac_pos : 0 < injC / tot := div_pos hinj_pos htot_pos
    have hE_pos : 0 < E_inj := by
      by_contra hE; push Not at hE
      have : (injC / tot) * E_inj ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfrac_pos.le hE
      have : (0 : ℝ) < ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k := by positivity
      linarith
    nlinarith
  -- 4. Overlap Moment Bound: `(∑ β, ‖⟨pvec γ, pvec β⟩‖^s) / |Ω| ≤ 1 / C(K, k) + ε^s`
  have hov : (∑ β : Fin k ↪ κ, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (Fin k ↪ κ) : ℝ) ≤
      1 / ((Fintype.card κ).choose k : ℝ) + ε ^ s := by
    let sameSet : Finset (Fin k ↪ κ) :=
      Finset.univ.filter (fun β : Fin k ↪ κ => Finset.univ.image β = Finset.univ.image γ)
    let diffSet : Finset (Fin k ↪ κ) :=
      Finset.univ.filter (fun β : Fin k ↪ κ => Finset.univ.image β ≠ Finset.univ.image γ)
    -- `sameSet.card = k!` via bijection with `Equiv.Perm (Fin k)`
    have hsame_card : sameSet.card = k.factorial := by
      have hbij : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = sameSet.card := by
        refine Finset.card_bij (fun σ _ => σ.toEmbedding.trans γ) ?_ ?_ ?_
        · intro σ _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding]
          exact ⟨fun ⟨j, hj⟩ => ⟨σ j, hj⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
        · intro σ₁ _ σ₂ _ h
          exact Equiv.ext fun j => γ.injective (congrFun (congrArg DFunLike.coe h) j)
        · intro β hβ
          have himg : Finset.univ.image β = Finset.univ.image γ := (Finset.mem_filter.mp hβ).2
          have hex : ∀ j : Fin k, ∃ i : Fin k, γ i = β j := fun j => by
            have hm : β j ∈ Finset.univ.image γ := by
              rw [← himg]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
            exact ⟨i, hi⟩
          choose f hf using hex
          have hfinj : Function.Injective f := fun j₁ j₂ h =>
            β.injective ((hf j₁).symm.trans ((congrArg γ h).trans (hf j₂)))
          let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
          refine ⟨σ, Finset.mem_univ _, ?_⟩
          ext j; exact hf j
      rw [← hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hnorm_le_one : ∀ β : Fin k ↪ κ, ‖cInner (pvec γ) (pvec β)‖ ≤ 1 := fun β => by
      have hcs := norm_cInner_sq_le (pvec γ) (pvec β)
      rw [cNormSq_encF2, cNormSq_encF2, mul_one] at hcs
      nlinarith [norm_nonneg (cInner (pvec γ) (pvec β))]
    have hsplit_sum := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k ↪ κ))
      (fun β : Fin k ↪ κ => Finset.univ.image β = Finset.univ.image γ)
      (fun β => ‖cInner (pvec γ) (pvec β)‖ ^ s)).symm
    have hsum_same : ∑ β ∈ sameSet, ‖cInner (pvec γ) (pvec β)‖ ^ s ≤ (k.factorial : ℝ) := by
      calc ∑ β ∈ sameSet, ‖cInner (pvec γ) (pvec β)‖ ^ s
          ≤ ∑ _β ∈ sameSet, (1 : ℝ) := Finset.sum_le_sum fun β _ => by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_one β) s
            simpa using h1
        _ = (sameSet.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (k.factorial : ℝ) := by exact_mod_cast hsame_card
    have hsum_diff : ∑ β ∈ diffSet, ‖cInner (pvec γ) (pvec β)‖ ^ s ≤
        (Fintype.card (Fin k ↪ κ) : ℝ) * ε ^ s := by
      have hterm : ∀ β ∈ diffSet, ‖cInner (pvec γ) (pvec β)‖ ^ s ≤ ε ^ s := fun β hβ => by
        have hne : Finset.univ.image γ ≠ Finset.univ.image β := (Finset.mem_filter.mp hβ).2.symm
        have hcardγ : (Finset.univ.image γ).card = k := by
          rw [Finset.card_image_of_injective _ γ.injective, Finset.card_univ, Fintype.card_fin]
        have hcardβ : (Finset.univ.image β).card = k := by
          rw [Finset.card_image_of_injective _ β.injective, Finset.card_univ, Fintype.card_fin]
        have hle := hoverlap (Finset.univ.image γ) (Finset.univ.image β) hcardγ hcardβ hne
        have hpγ : pvec γ = encF2 (A *ᵥ subsetVec (Finset.univ.image γ)) := by
          dsimp only [pvec]; rw [tupleVec_eq_subsetVec_of_injective γ]
        have hpβ : pvec β = encF2 (A *ᵥ subsetVec (Finset.univ.image β)) := by
          dsimp only [pvec]; rw [tupleVec_eq_subsetVec_of_injective β]
        rw [hpγ, hpβ]
        exact pow_le_pow_left₀ (norm_nonneg _) hle s
      calc ∑ β ∈ diffSet, ‖cInner (pvec γ) (pvec β)‖ ^ s
          ≤ ∑ _β ∈ diffSet, ε ^ s := Finset.sum_le_sum hterm
        _ = (diffSet.card : ℝ) * ε ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (Fin k ↪ κ) : ℝ) * ε ^ s := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε s)
            exact_mod_cast Finset.card_le_univ diffSet
    have hΩ_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ κ) : ℝ) := by
      rw [hΩ_card]; exact Nat.cast_pos.mpr hdesc_pos
    have hratio : (k.factorial : ℝ) / (Fintype.card (Fin k ↪ κ) : ℝ) =
        1 / ((Fintype.card κ).choose k : ℝ) := by
      rw [hΩ_card, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hfp : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hcp : (0 : ℝ) < ((Fintype.card κ).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk_le)
      field_simp [hfp.ne', hcp.ne']
    rw [hsplit_sum, add_div]
    have h1 : (∑ β ∈ sameSet, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (Fin k ↪ κ) : ℝ) ≤
        1 / ((Fintype.card κ).choose k : ℝ) := by
      rw [← hratio]; exact div_le_div_of_nonneg_right hsum_same hΩ_pos.le
    have h2 : (∑ β ∈ diffSet, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (Fin k ↪ κ) : ℝ) ≤ ε ^ s := by
      rw [div_le_iff₀ hΩ_pos, mul_comm]; exact hsum_diff
    linarith
  -- 5. Combine Lemma 2 + Signal + Overlap to contradict `hfinal`!
  have hsig_norm : ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k <
      ‖(∑ α : Fin k ↪ κ, cInner (qvec α) (pvec α)) / (Fintype.card (Fin k ↪ κ) : ℂ)‖ :=
    lt_of_lt_of_le hsig (Complex.re_le_norm _)
  have hlhs_lt : (((1 : ℝ) / 2) * (1 - 2 * δ) ^ k) ^ (2 * s) <
      ‖(∑ α : Fin k ↪ κ, cInner (qvec α) (pvec α)) / (Fintype.card (Fin k ↪ κ) : ℂ)‖ ^ (2 * s) :=
    pow_lt_pow_left₀ hsig_norm (by positivity) (by omega)
  have hrhs_le : ((2 ^ r : ℕ) : ℝ) *
      ((∑ β : Fin k ↪ κ, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (Fin k ↪ κ) : ℝ)) ≤
      (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ s) := by
    have hcast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by norm_cast
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hov (by positivity)
  linarith

/-- **Zero-Factorial Dyadic Certificate Wrapper (`f2_weil_overlap_rigidity_of_dyadic_cert`):**
Turns `f2_weil_overlap_rigidity_master` into pure `ℕ` exponent inequalities (zero factorials,
zero transcendental logs) handling both matrices (`e = 1, B_K = B`) and 3-tensors (`e = 2, B_K = 2*B - 2`). -/
theorem f2_weil_overlap_rigidity_of_dyadic_cert {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq κ]
    (A : Matrix ι κ (ZMod 2)) (p : ℕ) (δ : ℝ) (D_deg e B B_K k m u v c_k_lo c_k_hi c_dk r : ℕ)
    (hp_B : 2 ^ B ≤ p) (hK_lo : 2 ^ B_K ≤ Fintype.card κ) (hK_hi : Fintype.card κ ≤ p ^ e)
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hk_even : Even k) (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card κ)
    (hm_gt : e * k < m)
    (hc_k_lo : 2 ^ c_k_lo ≤ k) (hc_k_hi : k ≤ 2 ^ c_k_hi) (hc_k_hi_le : c_k_hi ≤ B_K)
    (hc_dk : D_deg * k ≤ 2 ^ c_dk)
    (hcond_nat : k * (k - 1) * 2 ^ ((k * v + u - 1) / u) < 2 ^ B_K)
    (htail_nat : 2 * k + 2 * m * c_dk ≤ k * c_k_lo + B * (m - e * k))
    (hrank_nat : r + 1 + 4 * m + (4 * m * k * v + u - 1) / u ≤ k * (B_K - c_k_hi))
    (hoverlap : ∀ (S₁ S₂ : Finset κ), S₁.card = k → S₂.card = k → S₁ ≠ S₂ →
      ‖cInner (encF2 (A *ᵥ subsetVec S₁)) (encF2 (A *ᵥ subsetVec S₂))‖ ≤
        ((D_deg * k : ℕ) : ℝ) / Real.sqrt p) :
    δ * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) < (matrixRigidity A r : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hp_B
    exact Nat.cast_pos.mpr this
  have h1m2d_pos : 0 < 1 - 2 * δ := by linarith
  -- General dyadic lower bound: `(1 - 2δ) ^ t ≥ (1 / 2) ^ ((t * v + u - 1) / u)` for any `t : ℕ`
  have hpow_lb : ∀ t : ℕ, ((2 : ℝ) ^ ((t * v + u - 1) / u))⁻¹ ≤ (1 - 2 * δ) ^ t := fun t => by
    set q := (t * v + u - 1) / u
    have htv_le : t * v ≤ q * u := by
      have hdiv : q * u + (t * v + u - 1) % u = t * v + u - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (t * v + u - 1) u
      have hmod : (t * v + u - 1) % u < u := Nat.mod_lt _ hu_pos
      omega
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ v * (1 - 2 * δ) ^ u) ^ t :=
      one_le_pow₀ hdyadic
    rw [mul_pow, ← pow_mul, ← pow_mul] at h1
    have h2 : (2 : ℝ) ^ (v * t) ≤ (2 : ℝ) ^ (q * u) :=
      pow_le_pow_right₀ (by norm_num) (by rw [mul_comm]; exact htv_le)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (q * u) * (1 - 2 * δ) ^ (u * t) := by
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (v * t) * (1 - 2 * δ) ^ (u * t) := h1
        _ ≤ (2 : ℝ) ^ (q * u) * (1 - 2 * δ) ^ (u * t) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : (1 : ℝ) ≤ ((2 : ℝ) ^ q * (1 - 2 * δ) ^ t) ^ u := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t u]; exact h3
    have hbase_ge : 1 ≤ (2 : ℝ) ^ q * (1 - 2 * δ) ^ t := by
      by_contra hlt; push Not at hlt
      have hlt_pow : ((2 : ℝ) ^ q * (1 - 2 * δ) ^ t) ^ u < 1 := by
        simpa using pow_lt_pow_left₀ hlt (by positivity) (Nat.ne_of_gt hu_pos)
      linarith
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
    exact hbase_ge
  -- 1. Check conditioning inequality `k*(k-1) < K * (1 - 2δ)^k`
  have hcond : ((k * (k - 1) : ℕ) : ℝ) < (Fintype.card κ : ℝ) * (1 - 2 * δ) ^ k := by
    have h1 : ((k * (k - 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((k * v + u - 1) / u) < (2 : ℝ) ^ B_K := by
      exact_mod_cast hcond_nat
    have h2 : (2 : ℝ) ^ B_K ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hK_lo
    have h3 : ((k * (k - 1) : ℕ) : ℝ) < (Fintype.card κ : ℝ) * ((2 : ℝ) ^ ((k * v + u - 1) / u))⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]; linarith
    have h4 := mul_le_mul_of_nonneg_left (hpow_lb k) (show (0 : ℝ) ≤ (Fintype.card κ : ℝ) by positivity)
    linarith
  -- 2. Check tail inequality `ε^(2*m) ≤ 1 / C(K, k)`
  set ε : ℝ := ((D_deg * k : ℕ) : ℝ) / Real.sqrt p
  have hchoose_pos : (0 : ℝ) < ((Fintype.card κ).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk_le)
  have htail : ε ^ (2 * m) ≤ 1 / ((Fintype.card κ).choose k : ℝ) := by
    rw [le_div_iff₀ hchoose_pos, mul_comm]
    have hch := choose_le_three_pow_div (m := Fintype.card κ) hk_pos
    have hε_pow : ε ^ (2 * m) = (((D_deg * k : ℕ) : ℝ) ^ (2 * m)) / (p : ℝ) ^ m := by
      dsimp only [ε]
      rw [div_pow, pow_mul (Real.sqrt p) 2 m, Real.sq_sqrt hp_pos.le]
    have hK_real : (Fintype.card κ : ℝ) ≤ (p : ℝ) ^ e := by exact_mod_cast hK_hi
    have h3_le : (3 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hdk_le : ((D_deg * k : ℕ) : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m * c_dk) := by
      have h1 : ((D_deg * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ c_dk := by exact_mod_cast hc_dk
      calc ((D_deg * k : ℕ) : ℝ) ^ (2 * m) ≤ ((2 : ℝ) ^ c_dk) ^ (2 * m) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = (2 : ℝ) ^ (2 * m * c_dk) := by rw [← pow_mul, mul_comm]
    have hk_lo_pow : (2 : ℝ) ^ (k * c_k_lo) ≤ (k : ℝ) ^ k := by
      have h1 : (2 : ℝ) ^ c_k_lo ≤ (k : ℝ) := by exact_mod_cast hc_k_lo
      calc (2 : ℝ) ^ (k * c_k_lo) = ((2 : ℝ) ^ c_k_lo) ^ k := by rw [← pow_mul, mul_comm]
        _ ≤ (k : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    have hp_diff : (2 : ℝ) ^ (B * (m - e * k)) ≤ (p : ℝ) ^ (m - e * k) := by
      have h1 : (2 : ℝ) ^ B ≤ (p : ℝ) := by exact_mod_cast hp_B
      calc (2 : ℝ) ^ (B * (m - e * k)) = ((2 : ℝ) ^ B) ^ (m - e * k) := by rw [← pow_mul]
        _ ≤ (p : ℝ) ^ (m - e * k) := pow_le_pow_left₀ (by positivity) h1 _
    have hp_split : (p : ℝ) ^ m = (p : ℝ) ^ (e * k) * (p : ℝ) ^ (m - e * k) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hm_gt)]
    have hnum_le : ((Fintype.card κ).choose k : ℝ) * ε ^ (2 * m) ≤
        ((3 : ℝ) ^ k * ((D_deg * k : ℕ) : ℝ) ^ (2 * m)) / ((k : ℝ) ^ k * (p : ℝ) ^ (m - e * k)) := by
      rw [hε_pow]
      calc ((Fintype.card κ).choose k : ℝ) * (((D_deg * k : ℕ) : ℝ) ^ (2 * m) / (p : ℝ) ^ m)
          ≤ ((3 * (Fintype.card κ : ℝ)) / (k : ℝ)) ^ k *
              (((D_deg * k : ℕ) : ℝ) ^ (2 * m) / (p : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right hch (by positivity)
        _ ≤ ((3 * (p : ℝ) ^ e) / (k : ℝ)) ^ k *
              (((D_deg * k : ℕ) : ℝ) ^ (2 * m) / (p : ℝ) ^ m) := by
            gcongr
        _ = ((3 : ℝ) ^ k * ((D_deg * k : ℕ) : ℝ) ^ (2 * m)) / ((k : ℝ) ^ k * (p : ℝ) ^ (m - e * k)) := by
            rw [div_pow, mul_pow, ← pow_mul, hp_split]
            have hpe_ne : (p : ℝ) ^ (e * k) ≠ 0 := by positivity
            have hk_ne : (k : ℝ) ^ k ≠ 0 := by positivity
            have hpm_ne : (p : ℝ) ^ (m - e * k) ≠ 0 := by positivity
            field_simp [hpe_ne, hk_ne, hpm_ne]
    have hquot_le : ((3 : ℝ) ^ k * ((D_deg * k : ℕ) : ℝ) ^ (2 * m)) /
        ((k : ℝ) ^ k * (p : ℝ) ^ (m - e * k)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc (3 : ℝ) ^ k * ((D_deg * k : ℕ) : ℝ) ^ (2 * m)
          ≤ (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * m * c_dk) :=
            mul_le_mul h3_le hdk_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * k + 2 * m * c_dk) := (pow_add _ _ _).symm
        _ ≤ (2 : ℝ) ^ (k * c_k_lo + B * (m - e * k)) :=
            pow_le_pow_right₀ (by norm_num) htail_nat
        _ = (2 : ℝ) ^ (k * c_k_lo) * (2 : ℝ) ^ (B * (m - e * k)) := pow_add _ _ _
        _ ≤ (k : ℝ) ^ k * (p : ℝ) ^ (m - e * k) :=
            mul_le_mul hk_lo_pow hp_diff (by positivity) (by positivity)
    exact hnum_le.trans hquot_le
  -- 3. Check final inequality `2^r * (1 / C(K,k) + ε^(2*m)) ≤ ((1/2) * (1 - 2δ)^k)^(4*m)`
  have hfinal : (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ (2 * m)) ≤
      ((1 / 2 : ℝ) * (1 - 2 * δ) ^ k) ^ (2 * (2 * m)) := by
    have hch_lb : (2 : ℝ) ^ (k * (B_K - c_k_hi)) ≤ ((Fintype.card κ).choose k : ℝ) := by
      have h1 := choose_ge_pow_div hk_pos hk_le
      have hK_div : (2 : ℝ) ^ (B_K - c_k_hi) ≤ (Fintype.card κ : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hk_pos)]
        calc (2 : ℝ) ^ (B_K - c_k_hi) * (k : ℝ)
            ≤ (2 : ℝ) ^ (B_K - c_k_hi) * (2 : ℝ) ^ c_k_hi :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hc_k_hi) (by positivity)
          _ = (2 : ℝ) ^ B_K := by rw [← pow_add, Nat.sub_add_cancel hc_k_hi_le]
          _ ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hK_lo
      calc (2 : ℝ) ^ (k * (B_K - c_k_hi))
          = ((2 : ℝ) ^ (B_K - c_k_hi)) ^ k := by rw [← pow_mul, mul_comm]
        _ ≤ ((Fintype.card κ : ℝ) / (k : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hK_div k
        _ ≤ ((Fintype.card κ).choose k : ℝ) := h1
    have hL : (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ (2 * m)) ≤
        (2 : ℝ) ^ (r + 1) / (2 : ℝ) ^ (k * (B_K - c_k_hi)) := by
      have hsum : 1 / ((Fintype.card κ).choose k : ℝ) + ε ^ (2 * m) ≤
          2 / ((Fintype.card κ).choose k : ℝ) := by
        rw [show (2 : ℝ) / ((Fintype.card κ).choose k : ℝ) =
          1 / ((Fintype.card κ).choose k : ℝ) + 1 / ((Fintype.card κ).choose k : ℝ) by ring]
        linarith
      have hinv : 2 / ((Fintype.card κ).choose k : ℝ) ≤ 2 / (2 : ℝ) ^ (k * (B_K - c_k_hi)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hch_lb
      calc (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ (2 * m))
          ≤ (2 : ℝ) ^ r * (2 / (2 : ℝ) ^ (k * (B_K - c_k_hi))) :=
            mul_le_mul_of_nonneg_left (hsum.trans hinv) (by positivity)
        _ = (2 : ℝ) ^ (r + 1) / (2 : ℝ) ^ (k * (B_K - c_k_hi)) := by rw [pow_succ, mul_div_assoc]
    have hR : ((2 : ℝ) ^ (4 * m + (4 * m * k * v + u - 1) / u))⁻¹ ≤
        ((1 / 2 : ℝ) * (1 - 2 * δ) ^ k) ^ (2 * (2 * m)) := by
      rw [mul_pow, ← pow_mul, one_div, inv_pow, pow_add, mul_inv]
      have h4mk : k * (2 * (2 * m)) = 4 * m * k := by ring
      have h4m : 2 * (2 * m) = 4 * m := by ring
      rw [h4mk, h4m]
      exact mul_le_mul_of_nonneg_left (hpow_lb (4 * m * k)) (by positivity)
    have hmid : (2 : ℝ) ^ (r + 1) / (2 : ℝ) ^ (k * (B_K - c_k_hi)) ≤
        ((2 : ℝ) ^ (4 * m + (4 * m * k * v + u - 1) / u))⁻¹ := by
      rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
      have hcomb : r + 1 + (4 * m + (4 * m * k * v + u - 1) / u) ≤ k * (B_K - c_k_hi) := by omega
      exact pow_le_pow_right₀ (by norm_num) hcomb
    exact (hL.trans hmid).trans hR
  exact f2_weil_overlap_rigidity_master A δ ε r k (2 * m) hδ0 hδhalf (by positivity)
    hk_even hk_pos hk_le (by omega) hoverlap hcond hfinal

/-- **Asymptotic Superlogarithmic `𝔽₂`-Rigidity Theorem (`f2_weil_overlap_superlog_asymptotic`):**
For every error fraction `δ ∈ [0, 1/2)` with positive integers `(u, v)` satisfying
`2^v (1 - 2δ)^u ≥ 1`, every matrix `A : Matrix ι κ (ZMod 2)` with nonempty rows/columns
(`Nonempty ι`, `|κ| = p ≥ 2^B`), `1 ≤ D_deg`, and off-subset overlap `≤ (D_deg * k)/√p`:
whenever `B ≥ 64`, `32 * v ≤ B * u`, and `D_deg * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)`,
`matrixRigidity A ((B * u / (32 * v)) * (B / 2) - 1) > δ * |ι| * |κ|`.
For any fixed positive `δ ∈ (0, 1/2)`, choosing `B = ⌊log₂ p⌋` and fixed admissible `(u, v)` gives
a rank threshold of order `Θ(log² p / log(1 / (1 - 2δ)))` (the cap `hDk_le` prevents vacuous
thresholds as `δ → 0`). -/
theorem f2_weil_overlap_superlog_asymptotic {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq κ]
    (A : Matrix ι κ (ZMod 2)) (p : ℕ) (δ : ℝ) (D_deg B u v : ℕ)
    (hp_B : 2 ^ B ≤ p) (hK_eq : Fintype.card κ = p)
    (hD_pos : 1 ≤ D_deg)
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hB64 : 64 ≤ B) (hBu : 32 * v ≤ B * u)
    (hDk_le : D_deg * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8))
    (hoverlap : ∀ (S₁ S₂ : Finset κ), S₁.card = 2 * (B * u / (32 * v)) →
      S₂.card = 2 * (B * u / (32 * v)) → S₁ ≠ S₂ →
      ‖cInner (encF2 (A *ᵥ subsetVec S₁)) (encF2 (A *ᵥ subsetVec S₂))‖ ≤
        ((D_deg * (2 * (B * u / (32 * v))) : ℕ) : ℝ) / Real.sqrt p) :
    δ * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) <
      (matrixRigidity A ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  set q : ℕ := B * u / (32 * v)
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  set k : ℕ := 2 * q
  set m : ℕ := 2 * k
  have hk_even : Even k := ⟨q, by omega⟩
  have hk_pos : 0 < k := by omega
  have h32vq : 32 * v * q ≤ B * u := by
    simpa only [mul_comm, q] using Nat.div_mul_le_self (B * u) (32 * v)
  have h16vk : 16 * (k * v) ≤ B * u := by
    calc 16 * (k * v) = 32 * v * q := by dsimp only [k]; ring
      _ ≤ B * u := h32vq
  have hk_le_2B8 : k ≤ 2 ^ (B / 8) :=
    (Nat.le_mul_of_pos_left k hD_pos).trans hDk_le
  have hk_le_K : k ≤ Fintype.card κ := by
    rw [hK_eq]
    calc k ≤ 2 ^ (B / 8) := hk_le_2B8
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p := hp_B
  have hcond_nat : k * (k - 1) * 2 ^ ((k * v + u - 1) / u) < 2 ^ B := by
    have hek_le : (k * v + u - 1) / u ≤ B / 16 + 1 := by
      have hle : k * v + u - 1 < (B / 16 + 2) * u := by
        have h1 : 16 * (k * v) ≤ B * u := h16vk
        have h2 : B < 16 * (B / 16 + 1) := by omega
        have h3 : B * u < 16 * ((B / 16 + 1) * u) := by
          calc B * u < 16 * (B / 16 + 1) * u := Nat.mul_lt_mul_of_pos_right h2 hu_pos
            _ = 16 * ((B / 16 + 1) * u) := by ring
        have hkv : k * v < (B / 16 + 1) * u := by omega
        have hexp : (B / 16 + 2) * u = (B / 16 + 1) * u + u := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hu_pos).mpr hle)
    have hkk : k * (k - 1) < 2 ^ (2 * (B / 8)) := by
      have h1 : k * (k - 1) < k * k := Nat.mul_lt_mul_of_pos_left (by omega) hk_pos
      have h2 : k * k ≤ 2 ^ (B / 8) * 2 ^ (B / 8) := Nat.mul_le_mul hk_le_2B8 hk_le_2B8
      rw [← pow_add, show B / 8 + B / 8 = 2 * (B / 8) by omega] at h2
      exact lt_of_lt_of_le h1 h2
    calc k * (k - 1) * 2 ^ ((k * v + u - 1) / u)
        < 2 ^ (2 * (B / 8)) * 2 ^ ((k * v + u - 1) / u) :=
          Nat.mul_lt_mul_of_pos_right hkk (by positivity)
      _ ≤ 2 ^ (2 * (B / 8)) * 2 ^ (B / 16 + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hek_le)
      _ = 2 ^ (2 * (B / 8) + (B / 16 + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htail_nat : 2 * k + 2 * m * (B / 8) ≤ k * 0 + B * (m - 1 * k) := by
    have hmk : m - 1 * k = k := by dsimp only [m]; omega
    rw [hmk, mul_zero, zero_add]
    have h4 : 2 * m * (B / 8) = 4 * k * (B / 8) := by dsimp only [m]; ring
    rw [h4]
    have hB8 : 4 * (B / 8) + 2 ≤ B := by omega
    calc 2 * k + 4 * k * (B / 8) = (4 * (B / 8) + 2) * k := by ring
      _ ≤ B * k := Nat.mul_le_mul_right k hB8
  have hrank_nat : (q * (B / 2) - 1) + 1 + 4 * m + (4 * m * k * v + u - 1) / u ≤
      k * (B - B / 8) := by
    have hsig_le : (4 * m * k * v + u - 1) / u ≤ q * B := by
      have hnum : 4 * m * k * v ≤ q * B * u := by
        calc 4 * m * k * v = q * (16 * (k * v)) := by dsimp only [m, k]; ring
          _ ≤ q * (B * u) := Nat.mul_le_mul_left q h16vk
          _ = q * B * u := by ring
      have hlt : 4 * m * k * v + u - 1 < (q * B + 1) * u := by
        have hexp : (q * B + 1) * u = q * B * u + u := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hu_pos).mpr hlt)
    have hqB_pos : 1 ≤ q * (B / 2) := Nat.mul_pos hq_pos (by omega)
    have hsub : q * (B / 2) - 1 + 1 = q * (B / 2) := Nat.sub_add_cancel hqB_pos
    have h4m : 4 * m = 16 * q := by dsimp only [m, k]; omega
    have hB_gap : B / 2 + 16 + B ≤ 2 * (B - B / 8) := by omega
    calc (q * (B / 2) - 1) + 1 + 4 * m + (4 * m * k * v + u - 1) / u
        ≤ q * (B / 2) + 16 * q + q * B := by omega
      _ = q * (B / 2 + 16 + B) := by ring
      _ ≤ q * (2 * (B - B / 8)) := Nat.mul_le_mul_left q hB_gap
      _ = k * (B - B / 8) := by dsimp only [k]; ring
  exact f2_weil_overlap_rigidity_of_dyadic_cert A p δ D_deg 1 B B k m u v 0 (B / 8) (B / 8)
    (q * (B / 2) - 1) hp_B (by rw [hK_eq]; exact hp_B) (by rw [hK_eq, pow_one])
    hδ0 hδhalf hu_pos hdyadic hk_even hk_pos hk_le_K (by dsimp only [m]; omega)
    (by simp; omega) hk_le_2B8 (by omega) hDk_le hcond_nat htail_nat hrank_nat hoverlap

lemma prime_dvd_finset_prod_iff {R : Type*} [CommSemiring R] [IsDomain R] {α : Type*}
    {p : R} (hp : Prime p) (S : Finset α) (f : α → R) :
    p ∣ ∏ a ∈ S, f a ↔ ∃ a ∈ S, p ∣ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, hp.dvd_mul, ih]
      constructor
      · rintro (h | ⟨b, hb, h⟩)
        · exact ⟨a, Finset.mem_insert_self a s, h⟩
        · exact ⟨b, Finset.mem_insert_of_mem hb, h⟩
      · rintro ⟨b, hb, h⟩
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl h
        · exact Or.inr ⟨b, hb', h⟩

/-- **Universal Non-Square Lemma (`prod_monic_irreducible_not_isSquare`):**
Over ANY field `K`, the product of ANY nonempty finite set of distinct monic irreducible
polynomials is NEVER a square in `K[X]`. -/
theorem prod_monic_irreducible_not_isSquare {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    (P : α → Polynomial K) (hmonic : ∀ y, (P y).Monic) (hirred : ∀ y, Irreducible (P y))
    (hinj : Function.Injective P) {S : Finset α} (hS : S.Nonempty) :
    ¬ IsSquare (∏ y ∈ S, P y) := by
  rintro ⟨g, hg⟩
  obtain ⟨y₀, hy₀⟩ := hS
  have hsplit : ∏ y ∈ S, P y = P y₀ * ∏ y ∈ S.erase y₀, P y :=
    (Finset.mul_prod_erase S P hy₀).symm
  have hprime : Prime (P y₀) := (hirred y₀).prime
  have hdvd_gg : P y₀ ∣ g * g := ⟨∏ y ∈ S.erase y₀, P y, hg.symm.trans hsplit⟩
  have hdvd_g : P y₀ ∣ g := (hprime.dvd_mul.mp hdvd_gg).elim id id
  obtain ⟨h, rfl⟩ := hdvd_g
  have hcancel : ∏ y ∈ S.erase y₀, P y = P y₀ * (h * h) := by
    have hmul : P y₀ * ∏ y ∈ S.erase y₀, P y = P y₀ * (P y₀ * (h * h)) := by
      calc P y₀ * ∏ y ∈ S.erase y₀, P y = ∏ y ∈ S, P y := hsplit.symm
        _ = (P y₀ * h) * (P y₀ * h) := hg
        _ = P y₀ * (P y₀ * (h * h)) := by ring
    exact mul_left_cancel₀ (hirred y₀).ne_zero hmul
  have hdvd_rest : P y₀ ∣ ∏ y ∈ S.erase y₀, P y := ⟨h * h, hcancel⟩
  obtain ⟨y₁, hy₁, hdvd₁⟩ := (prime_dvd_finset_prod_iff hprime (S.erase y₀) P).mp hdvd_rest
  have hassoc : Associated (P y₀) (P y₁) := by
    obtain ⟨c, hc⟩ := hdvd₁
    rcases (hirred y₁).isUnit_or_isUnit hc with h | h
    · exact absurd h (hirred y₀).not_isUnit
    · exact ⟨h.unit, hc.symm⟩
  have heq : P y₀ = P y₁ := Polynomial.eq_of_monic_of_associated (hmonic y₀) (hmonic y₁) hassoc
  exact (Finset.mem_erase.mp hy₁).1 (hinj heq).symm

lemma zmod2SignR_polyLegendreMatrix_eq_char {p : ℕ} [Fact p.Prime] {κ : Type*}
    (P : κ → Polynomial (ZMod p)) (x : ZMod p) (y : κ) (hne : (P y).eval x ≠ 0) :
    zmod2SignR (polyLegendreMatrix p P x y) = (quadraticChar (ZMod p) ((P y).eval x) : ℝ) := by
  unfold polyLegendreMatrix
  have hsq := quadraticChar_sq_one hne
  have hcases : quadraticChar (ZMod p) ((P y).eval x) = 1 ∨
      quadraticChar (ZMod p) ((P y).eval x) = -1 := sq_eq_one_iff.mp hsq
  rcases hcases with h1 | hm1
  · rw [h1]; norm_num [zmod2SignR]
  · rw [hm1]; norm_num [zmod2SignR, zmod2_one_ne_zero]

lemma sum_subset_add_zmod2 {κ : Type*} [DecidableEq κ] (S₁ S₂ : Finset κ) (f : κ → ZMod 2) :
    (∑ y ∈ S₁, f y) + (∑ y ∈ S₂, f y) = ∑ y ∈ symmDiff S₁ S₂, f y := by
  have hd1 : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (S₂ \ S₁) (S₂ ∩ S₁) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have h1 : ∑ y ∈ S₁, f y = (∑ y ∈ S₁ \ S₂, f y) + ∑ y ∈ S₁ ∩ S₂, f y := by
    rw [← Finset.sum_union hd1, Finset.sdiff_union_inter]
  have h2 : ∑ y ∈ S₂, f y = (∑ y ∈ S₂ \ S₁, f y) + ∑ y ∈ S₂ ∩ S₁, f y := by
    rw [← Finset.sum_union hd2, Finset.sdiff_union_inter]
  have hself : ∀ a : ZMod 2, a + a = 0 := fun a => by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  rw [h1, h2, Finset.inter_comm S₂ S₁, Finset.symmDiff_def, Finset.sum_union hdisj]
  have hrearr : (∑ y ∈ S₁ \ S₂, f y) + (∑ y ∈ S₁ ∩ S₂, f y) +
      ((∑ y ∈ S₂ \ S₁, f y) + ∑ y ∈ S₁ ∩ S₂, f y) =
      (∑ y ∈ S₁ \ S₂, f y) + (∑ y ∈ S₂ \ S₁, f y) +
        ((∑ y ∈ S₁ ∩ S₂, f y) + ∑ y ∈ S₁ ∩ S₂, f y) := by ring
  rw [hrearr, hself, add_zero]

/-- **Weil Overlap Bound for Root-Free Monic Irreducible Families (`polyLegendreMatrix_overlap_le_of_no_roots`):**
For ANY odd prime `p ≥ 3` and ANY injective family `P : κ → 𝔽_p[X]` of degree-`d` monic irreducible
polynomials with NO roots in `𝔽_p`, every two distinct `k`-subsets `S₁ ≠ S₂` satisfy
`‖⟨encF2(A *ᵥ 1_{S₁}), encF2(A *ᵥ 1_{S₂})⟩‖ ≤ (2 * d * k) / √p`. -/
theorem polyLegendreMatrix_overlap_le_of_no_roots {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : κ → Polynomial (ZMod p)) (d : ℕ)
    (hmonic : ∀ y, (P y).Monic) (hdeg : ∀ y, (P y).natDegree = d)
    (hirred : ∀ y, Irreducible (P y)) (hinj : Function.Injective P)
    (hno_roots : ∀ y x, (P y).eval x ≠ 0)
    {k : ℕ} {S₁ S₂ : Finset κ} (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) (hne : S₁ ≠ S₂) :
    ‖cInner (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₁))
            (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₂))‖ ≤
      ((2 * d * k : ℕ) : ℝ) / Real.sqrt p := by
  set T : Finset κ := symmDiff S₁ S₂
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hne (symmDiff_eq_bot.mp h)
  have hT_card : T.card ≤ 2 * k := by
    dsimp only [T]
    rw [Finset.symmDiff_def]
    calc ((S₁ \ S₂) ∪ (S₂ \ S₁)).card
        ≤ (S₁ \ S₂).card + (S₂ \ S₁).card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₂.card :=
          Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
            (Finset.card_le_card Finset.sdiff_subset)
      _ = 2 * k := by omega
  set f : Polynomial (ZMod p) := ∏ y ∈ T, P y
  have hf_monic : f.Monic := Polynomial.monic_prod_of_monic T P (fun y _ => hmonic y)
  have hf_nsq : ¬ IsSquare f := prod_monic_irreducible_not_isSquare P hmonic hirred hinj hT_ne
  have hf_deg : f.natDegree = T.card * d := by
    rw [Polynomial.natDegree_prod_of_monic T P (fun y _ => hmonic y)]
    simp_rw [hdeg, Finset.sum_const, smul_eq_mul]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hinner : cInner (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₁))
      (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₂)) =
      (∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)) / (p : ℂ) := by
    rw [cInner_encF2, ZMod.card, Complex.ofReal_div, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_subsetVec, mulVec_subsetVec, sum_subset_add_zmod2, zmod2SignR_sum]
    have hprod : ∏ y ∈ T, zmod2SignR (polyLegendreMatrix p P x y) =
        (quadraticChar (ZMod p) (f.eval x) : ℝ) := by
      have h1 : ∏ y ∈ T, zmod2SignR (polyLegendreMatrix p P x y) =
          ∏ y ∈ T, (quadraticChar (ZMod p) ((P y).eval x) : ℝ) :=
        Finset.prod_congr rfl fun y _ => zmod2SignR_polyLegendreMatrix_eq_char P x y (hno_roots y x)
      rw [h1, Polynomial.eval_prod, map_prod, Int.cast_prod]
    rw [hprod]
    norm_cast
  rw [hinner, norm_div, Complex.norm_natCast]
  have hweil := AlgebraicRigidityIPS.CharacterSums.norm_sum_quadraticChar_eval_le hp3 hf_monic hf_nsq
  have hdeg_le : ((f.natDegree - 1 : ℕ) : ℝ) ≤ ((2 * d * k : ℕ) : ℝ) := by
    have : f.natDegree - 1 ≤ 2 * d * k := by
      rw [hf_deg]
      calc T.card * d - 1 ≤ T.card * d := Nat.sub_le _ _
        _ ≤ 2 * k * d := Nat.mul_le_mul_right d hT_card
        _ = 2 * d * k := by ring
    exact_mod_cast this
  calc ‖∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)‖ / (p : ℝ)
      ≤ (((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p) / (p : ℝ) :=
        div_le_div_of_nonneg_right hweil hp_pos.le
    _ ≤ (((2 * d * k : ℕ) : ℝ) * Real.sqrt p) / (p : ℝ) := by gcongr
    _ = ((2 * d * k : ℕ) : ℝ) / Real.sqrt p := by
        field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
        rw [Real.sq_sqrt hp_pos.le]

/-- **General Weil Overlap Bound (Allowing `𝔽_p`-Roots, e.g. `L_p` with `P_y(X) = X + y`):**
If `(2 * d * k)^2 ≤ p`, then even with roots of `P_y` in `𝔽_p`, the zero-root discrepancy
`≤ 2 * d * k` is absorbed by `√p`, yielding the clean bound `≤ (2 * d * k) / √p`! -/
theorem polyLegendreMatrix_overlap_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : κ → Polynomial (ZMod p)) (d : ℕ) (hd : 1 ≤ d)
    (hmonic : ∀ y, (P y).Monic) (hdeg : ∀ y, (P y).natDegree = d)
    (hirred : ∀ y, Irreducible (P y)) (hinj : Function.Injective P)
    {k : ℕ} (hsmall : (2 * d * k) ^ 2 ≤ p)
    {S₁ S₂ : Finset κ} (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) (hne : S₁ ≠ S₂) :
    ‖cInner (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₁))
            (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₂))‖ ≤
      ((2 * d * k : ℕ) : ℝ) / Real.sqrt p := by
  set T : Finset κ := symmDiff S₁ S₂
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hne (symmDiff_eq_bot.mp h)
  have hT_card : T.card ≤ 2 * k := by
    dsimp only [T]
    rw [Finset.symmDiff_def]
    calc ((S₁ \ S₂) ∪ (S₂ \ S₁)).card
        ≤ (S₁ \ S₂).card + (S₂ \ S₁).card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₂.card :=
          Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
            (Finset.card_le_card Finset.sdiff_subset)
      _ = 2 * k := by omega
  set f : Polynomial (ZMod p) := ∏ y ∈ T, P y
  have hf_monic : f.Monic := Polynomial.monic_prod_of_monic T P (fun y _ => hmonic y)
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hf_nsq : ¬ IsSquare f := prod_monic_irreducible_not_isSquare P hmonic hirred hinj hT_ne
  have hf_deg : f.natDegree = T.card * d := by
    rw [Polynomial.natDegree_prod_of_monic T P (fun y _ => hmonic y)]
    simp_rw [hdeg, Finset.sum_const, smul_eq_mul]
  have hf_deg_pos : 1 ≤ f.natDegree := by
    rw [hf_deg]; exact Nat.mul_pos hT_ne.card_pos hd
  have hf_deg_le : f.natDegree ≤ 2 * d * k := by
    rw [hf_deg]
    calc T.card * d ≤ 2 * k * d := Nat.mul_le_mul_right d hT_card
      _ = 2 * d * k := by ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  -- Rewrite inner product and compare term-by-term with `quadraticChar (f.eval x)`
  rw [cInner_encF2, ZMod.card, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp_pos]
  let g : ZMod p → ℝ := fun x =>
    ∏ y ∈ T, zmod2SignR (polyLegendreMatrix p P x y)
  have hsum_eq : ∑ x : ZMod p, zmod2SignR ((polyLegendreMatrix p P *ᵥ subsetVec S₁) x +
      (polyLegendreMatrix p P *ᵥ subsetVec S₂) x) = ∑ x : ZMod p, g x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_subsetVec, mulVec_subsetVec, sum_subset_add_zmod2, zmod2SignR_sum]
  rw [hsum_eq]
  let h : ZMod p → ℝ := fun x => (quadraticChar (ZMod p) (f.eval x) : ℝ)
  have hdiff_le : |∑ x : ZMod p, (g x - h x)| ≤ (f.natDegree : ℝ) := by
    have hzero : ∀ x : ZMod p, f.eval x ≠ 0 → g x - h x = 0 := fun x hx => by
      dsimp only [g, h]
      rw [Polynomial.eval_prod] at hx
      have hne_all : ∀ y ∈ T, (P y).eval x ≠ 0 := fun y hy h0 =>
        hx (Finset.prod_eq_zero hy h0)
      have h1 : ∏ y ∈ T, zmod2SignR (polyLegendreMatrix p P x y) =
          ∏ y ∈ T, (quadraticChar (ZMod p) ((P y).eval x) : ℝ) :=
        Finset.prod_congr rfl fun y hy => zmod2SignR_polyLegendreMatrix_eq_char P x y (hne_all y hy)
      rw [h1, Polynomial.eval_prod, map_prod, Int.cast_prod, sub_self]
    have hroot : ∀ x : ZMod p, f.eval x = 0 → |g x - h x| ≤ 1 := fun x hx => by
      dsimp only [g, h]
      rw [hx, MulChar.map_zero, Int.cast_zero, sub_zero, Finset.abs_prod]
      simp_rw [abs_zmod2SignR, Finset.prod_const_one]; exact le_refl 1
    let R := Finset.univ.filter (fun x : ZMod p => f.eval x = 0)
    have hR_card : R.card ≤ f.natDegree := by
      have hsub : R ⊆ f.roots.toFinset := fun x hx => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
        exact (Finset.mem_filter.mp hx).2
      calc R.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' _
    have hsum_R : ∑ x : ZMod p, (g x - h x) = ∑ x ∈ R, (g x - h x) := by
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      intro x _ hxR
      have : f.eval x ≠ 0 := fun h0 => hxR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      exact hzero x this
    rw [hsum_R]
    calc |∑ x ∈ R, (g x - h x)|
        ≤ ∑ x ∈ R, |g x - h x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ R, (1 : ℝ) := Finset.sum_le_sum fun x hx => hroot x (Finset.mem_filter.mp hx).2
      _ = (R.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (f.natDegree : ℝ) := by exact_mod_cast hR_card
  have hweil_real : |∑ x : ZMod p, h x| ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by
    have h1 := AlgebraicRigidityIPS.CharacterSums.norm_sum_quadraticChar_eval_le hp3 hf_monic hf_nsq
    have heq : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)‖ = |∑ x : ZMod p, h x| := by
      dsimp only [h]
      rw [show (∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)) =
          ((∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rwa [heq] at h1
  have htri : |∑ x : ZMod p, g x| ≤ |∑ x : ZMod p, (g x - h x)| + |∑ x : ZMod p, h x| := by
    have hadd : ∑ x : ZMod p, g x = (∑ x : ZMod p, (g x - h x)) + ∑ x : ZMod p, h x := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hadd]; exact abs_add_le _ _
  have hdeg_le_sqrt : (f.natDegree : ℝ) ≤ Real.sqrt p := by
    have hsq : ((f.natDegree : ℝ)) ^ 2 ≤ (p : ℝ) := by
      have h1 : f.natDegree ^ 2 ≤ (2 * d * k) ^ 2 := Nat.pow_le_pow_left hf_deg_le 2
      exact_mod_cast h1.trans hsmall
    calc (f.natDegree : ℝ) = Real.sqrt ((f.natDegree : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hsq
  have hcomb : |∑ x : ZMod p, g x| ≤ ((2 * d * k : ℕ) : ℝ) * Real.sqrt p := by
    have hsub1 : ((f.natDegree - 1 : ℕ) : ℝ) + 1 = (f.natDegree : ℝ) := by
      rw [Nat.cast_sub hf_deg_pos, Nat.cast_one, sub_add_cancel]
    have hle1 : ((f.natDegree : ℝ)) ≤ ((2 * d * k : ℕ) : ℝ) := by exact_mod_cast hf_deg_le
    calc |∑ x : ZMod p, g x|
        ≤ (f.natDegree : ℝ) + ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by linarith
      _ ≤ Real.sqrt p + ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by linarith
      _ = (((f.natDegree - 1 : ℕ) : ℝ) + 1) * Real.sqrt p := by ring
      _ = (f.natDegree : ℝ) * Real.sqrt p := by rw [hsub1]
      _ ≤ ((2 * d * k : ℕ) : ℝ) * Real.sqrt p :=
          mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg _)
  calc |∑ x : ZMod p, g x| / (p : ℝ)
      ≤ (((2 * d * k : ℕ) : ℝ) * Real.sqrt p) / (p : ℝ) :=
        div_le_div_of_nonneg_right hcomb hp_pos.le
    _ = ((2 * d * k : ℕ) : ℝ) / Real.sqrt p := by
        field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
        rw [Real.sq_sqrt hp_pos.le]

lemma rank_submatrix_equiv {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {K : Type*} [Field K] (A : Matrix ι κ K) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  let f₁ : (ι → K) ≃ₗ[K] (ι' → K) := LinearEquiv.funCongrLeft K K e₁
  let f₂ : (κ' → K) ≃ₗ[K] (κ → K) := LinearEquiv.funCongrLeft K K e₂.symm
  have hcomp : (A.submatrix e₁ e₂).mulVecLin =
      f₁.toLinearMap.comp (A.mulVecLin.comp f₂.toLinearMap) := by
    ext v i'
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, f₁, f₂, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply]
    calc ∑ j : κ', A (e₁ i') (e₂ j) * v j
        = ∑ j : κ', A (e₁ i') (e₂ j) * v (e₂.symm (e₂ j)) :=
          Finset.sum_congr rfl fun j _ => by simp
      _ = ∑ c : κ, A (e₁ i') c * v (e₂.symm c) :=
          Equiv.sum_comp e₂ (fun c => A (e₁ i') c * v (e₂.symm c))
  unfold Matrix.rank
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

lemma matHammingDist_submatrix_equiv {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] {R : Type*} (A B : Matrix ι κ R) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    matHammingDist (A.submatrix e₁ e₂) (B.submatrix e₁ e₂) = matHammingDist A B := by
  classical
  unfold matHammingDist
  refine Finset.card_bij (fun (p : ι' × κ') _ => (e₁ p.1, e₂ p.2)) ?_ ?_ ?_
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [Matrix.submatrix_apply] using (Finset.mem_filter.mp hp).2
  · intro p₁ _ p₂ _ h
    ext
    · exact e₁.injective (congrArg Prod.fst h)
    · exact e₂.injective (congrArg Prod.snd h)
  · intro p hp
    refine ⟨(e₁.symm p.1, e₂.symm p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [Matrix.submatrix_apply] using (Finset.mem_filter.mp hp).2
    · ext <;> simp

/-- Matrix rigidity is invariant under arbitrary row and column permutations. -/
theorem matrixRigidity_submatrix_equiv {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] {K : Type*} [Field K]
    (A : Matrix ι κ K) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (r : ℕ) :
    matrixRigidity (A.submatrix e₁ e₂) r = matrixRigidity A r := by
  classical
  apply le_antisymm
  · obtain ⟨L, hLrank, hLdist⟩ := Nat.find_spec (exists_lowRank_approx A r)
    have hL' : (L.submatrix e₁ e₂).rank ≤ r := by rwa [rank_submatrix_equiv]
    calc matrixRigidity (A.submatrix e₁ e₂) r
        ≤ matHammingDist (A.submatrix e₁ e₂) (L.submatrix e₁ e₂) :=
          matrixRigidity_le_of_rank_le hL'
      _ = matHammingDist A L := matHammingDist_submatrix_equiv A L e₁ e₂
      _ ≤ matrixRigidity A r := hLdist
  · obtain ⟨L', hL'rank, hL'dist⟩ := Nat.find_spec (exists_lowRank_approx (A.submatrix e₁ e₂) r)
    let L := L'.submatrix e₁.symm e₂.symm
    have hL : L.rank ≤ r := by rwa [rank_submatrix_equiv]
    have hback : L.submatrix e₁ e₂ = L' := by ext i j; simp [L]
    calc matrixRigidity A r
        ≤ matHammingDist A L := matrixRigidity_le_of_rank_le hL
      _ = matHammingDist (A.submatrix e₁ e₂) L' := by
          rw [← matHammingDist_submatrix_equiv A L e₁ e₂, hback]
      _ ≤ matrixRigidity (A.submatrix e₁ e₂) r := hL'dist

theorem circulantLegendreToeplitzF2_rigidity_eq (p : ℕ) [Fact p.Prime] (r : ℕ) :
    matrixRigidity (circulantLegendreToeplitzF2 p) r = matrixRigidity (legendreHankelF2 p) r := by
  have hsub : circulantLegendreToeplitzF2 p =
      (legendreHankelF2 p).submatrix (Equiv.refl (ZMod p)) (Equiv.neg (ZMod p)) := by
    ext x y
    simp [circulantLegendreToeplitzF2, legendreHankelF2, polyLegendreMatrix, sub_eq_add_neg]
  rw [hsub]
  exact matrixRigidity_submatrix_equiv _ _ _ _

/-- **Explicit Superlogarithmic Constant-Fraction Rigidity Over `𝔽₂` (`legendreHankelF2_superlog_rigidity_any_delta`):**
For EVERY odd prime `p ≥ 2 ^ B` (`B ≥ 64`) and EVERY error fraction `δ ∈ [0, 1/2)` with dyadic
certificate `(u, v)` (`2^v (1 - 2δ)^u ≥ 1`, `32 * v ≤ B * u`, `4 * (B * u / (32 * v)) ≤ 2 ^ (B / 8)`):
`matrixRigidity (legendreHankelF2 p) ((B * u / (32 * v)) * (B / 2) - 1) > δ * p²`! -/
theorem legendreHankelF2_superlog_rigidity_any_delta {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u)
    (hDk_le : 2 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) <
      (matrixRigidity (legendreHankelF2 p) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  have hp3 : 3 ≤ p := by
    have : 2 ^ 64 ≤ p := (Nat.pow_le_pow_right (by norm_num) hB64).trans hp_B
    omega
  let P : ZMod p → Polynomial (ZMod p) := fun y => Polynomial.X + Polynomial.C y
  have hmonic : ∀ y, (P y).Monic := fun y => Polynomial.monic_X_add_C y
  have hdeg : ∀ y, (P y).natDegree = 1 := fun y => Polynomial.natDegree_X_add_C y
  have hirred : ∀ y, Irreducible (P y) := fun y => Polynomial.irreducible_of_degree_eq_one (by
    rw [Polynomial.degree_eq_natDegree (hmonic y).ne_zero, hdeg y]; rfl)
  have hinj : Function.Injective P := fun y₁ y₂ h => by
    have h0 := congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) h
    simpa [P] using h0
  set k := 2 * (B * u / (32 * v))
  have hsmall : (2 * 1 * k) ^ 2 ≤ p := by
    have h1 : 2 * 1 * k ≤ 2 ^ (B / 8) := by simpa [k] using hDk_le
    calc (2 * 1 * k) ^ 2 ≤ (2 ^ (B / 8)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (2 * (B / 8)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p := hp_B
  have hres := f2_weil_overlap_superlog_asymptotic (legendreHankelF2 p) p δ 2 B u v
    hp_B (ZMod.card p) (by norm_num) hδ0 hδhalf hu_pos hv_pos hdyadic hB64 hBu hDk_le
    (fun S₁ S₂ h1 h2 hne => by
      simpa [legendreHankelF2, P, k] using
        polyLegendreMatrix_overlap_le hp3 P 1 (by norm_num) hmonic hdeg hirred hinj hsmall h1 h2 hne)
  simpa [ZMod.card, sq] using hres

/-- Identical superlogarithmic `𝔽₂`-rigidity bound for the circulant Legendre Toeplitz matrix
`T_p[x, y] = 1[χ₂(x - y) = -1]` (yielding `Θ(log² p / log(1 / (1 - 2δ)))` for fixed positive
`δ ∈ (0, 1/2)` with `B = ⌊log₂ p⌋` and fixed admissible positive integers `u, v`). -/
theorem circulantLegendreToeplitzF2_superlog_rigidity_any_delta {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u)
    (hDk_le : 2 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) <
      (matrixRigidity (circulantLegendreToeplitzF2 p) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  rw [circulantLegendreToeplitzF2_rigidity_eq]
  exact legendreHankelF2_superlog_rigidity_any_delta hp_B hB64 hδ0 hδhalf hu_pos hv_pos hdyadic hBu hDk_le

end Section4F2WeilBreakthrough

section Section5ThreeTensors

open scoped Polynomial

/-- Mode-1 matrix flattening `α × (β × γ)` of a 3-tensor `T`. -/
def flattening1 {α β γ F : Type*} (T : Tensor3 α β γ F) : Matrix α (β × γ) F :=
  fun x p => T x p.1 p.2

/-- CP-rank `≤ r` implies mode-1 flattening has matrix rank `≤ r`. -/
theorem cpRankLe3_flattening1_rank_le {α β γ F : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Field F] {T : Tensor3 α β γ F} {r : ℕ} (h : HasCPRankLe3 T r) :
    (flattening1 T).rank ≤ r := by
  obtain ⟨u, v, w, hT⟩ := h
  have hsub : LinearMap.range (flattening1 T).mulVecLin ≤ Submodule.span F (Set.range u) := by
    rintro _ ⟨vec, rfl⟩
    have heq : (flattening1 T).mulVecLin vec =
        ∑ i : Fin r, (∑ p : β × γ, v i p.1 * w i p.2 * vec p) • u i := by
      ext x
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, flattening1, hT,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  unfold Matrix.rank
  classical
  have hfin : (Set.range u).toFinset.card ≤ r := by
    have heq : (Set.range u).toFinset = Finset.univ.image u := by ext w; simp
    rw [heq]
    calc (Finset.univ.image u).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Fintype.card_fin r
  calc Module.finrank F (LinearMap.range (flattening1 T).mulVecLin)
      ≤ Module.finrank F (Submodule.span F (Set.range u)) := Submodule.finrank_mono hsub
    _ ≤ (Set.range u).toFinset.card := finrank_span_le_card (Set.range u)
    _ ≤ r := hfin

/-- Mode-1 flattening rigidity lower-bounds 3-tensor CP-rank rigidity. -/
theorem matrixRigidity_flattening1_le_cpRigidity {α β γ F : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Field F] (T : Tensor3 α β γ F) (r : ℕ) :
    matrixRigidity (flattening1 T) r ≤ tensor3CPRigidity T r := by
  classical
  obtain ⟨L, hLcp, hLdist⟩ := Nat.find_spec (exists_lowCPRank3_approx T r)
  have hrank : (flattening1 L).rank ≤ r := cpRankLe3_flattening1_rank_le hLcp
  have hdist_eq : matHammingDist (flattening1 T) (flattening1 L) = tensor3HammingDist T L := by
    unfold matHammingDist tensor3HammingDist
    refine Finset.card_bij (fun (p : α × (β × γ)) _ => (p.1, p.2.1, p.2.2)) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁, c₁⟩; rcases p₂ with ⟨a₂, b₂, c₂⟩
      cases h; rfl
    · intro p hp
      exact ⟨(p.1, (p.2.1, p.2.2)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
  calc matrixRigidity (flattening1 T) r
      ≤ matHammingDist (flattening1 T) (flattening1 L) := matrixRigidity_le_of_rank_le hrank
    _ = tensor3HammingDist T L := hdist_eq
    _ ≤ tensor3CPRigidity T r := hLdist

/-- Monotonicity of matrix rigidity under restricting columns along an injection `f : κ' → κ`. -/
theorem matrixRigidity_submatrix_inj_le {ι κ κ' F : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    [Field F] (A : Matrix ι κ F) (f : κ' → κ) (hf : Function.Injective f) (r : ℕ) :
    matrixRigidity (A.submatrix id f) r ≤ matrixRigidity A r := by
  classical
  obtain ⟨L, hLrank, hLdist⟩ := Nat.find_spec (exists_lowRank_approx A r)
  have hrank_sub : (L.submatrix id f).rank ≤ L.rank := by
    have hsub : LinearMap.range (L.submatrix id f).mulVecLin ≤ LinearMap.range L.mulVecLin := by
      rintro _ ⟨v', rfl⟩
      refine ⟨fun c => ∑ c' : κ', if f c' = c then v' c' else 0, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        id_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_eq_single (f c')]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact Submodule.finrank_mono hsub
  have hdist_le : matHammingDist (A.submatrix id f) (L.submatrix id f) ≤ matHammingDist A L := by
    unfold matHammingDist
    refine Finset.card_le_card_of_injOn (fun p : ι × κ' => (p.1, f p.2)) ?_ ?_
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [Matrix.submatrix_apply] using (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨i₁, c₁⟩
      rcases p₂ with ⟨i₂, c₂⟩
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (hf h.2)
  calc matrixRigidity (A.submatrix id f) r
      ≤ matHammingDist (A.submatrix id f) (L.submatrix id f) :=
        matrixRigidity_le_of_rank_le (hrank_sub.trans hLrank)
    _ ≤ matHammingDist A L := hdist_le
    _ ≤ matrixRigidity A r := hLdist

/-- The monic quadratic polynomial `X² + yX + z ∈ 𝔽_p[X]` associated with `q = (y, z)`. -/
noncomputable def quadPoly {p : ℕ} [Fact p.Prime] (q : IrredQuad p) : Polynomial (ZMod p) :=
  Polynomial.X ^ 2 + Polynomial.C q.1.1 * Polynomial.X + Polynomial.C q.1.2

lemma quadPoly_natDegree {p : ℕ} [Fact p.Prime] (q : IrredQuad p) : (quadPoly q).natDegree = 2 := by
  unfold quadPoly
  have hCX : (Polynomial.C q.1.1 * Polynomial.X).natDegree ≤ 1 := by
    simpa [Polynomial.natDegree_C, Polynomial.natDegree_X] using
      (Polynomial.natDegree_mul_le (p := Polynomial.C q.1.1) (q := Polynomial.X))
  have hlt : (Polynomial.C q.1.1 * Polynomial.X + Polynomial.C q.1.2).natDegree <
      (Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hCX (by decide)
    · rw [Polynomial.natDegree_C]; decide
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

lemma quadPoly_monic {p : ℕ} [Fact p.Prime] (q : IrredQuad p) : (quadPoly q).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, quadPoly_natDegree]
  unfold quadPoly
  simp [Polynomial.coeff_X_pow]

lemma quadPoly_no_roots {p : ℕ} [Fact p.Prime] (q : IrredQuad p) (x : ZMod p) :
    (quadPoly q).eval x ≠ 0 := by
  intro hx
  unfold quadPoly at hx
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hx
  have hsq : q.1.1 ^ 2 - 4 * q.1.2 = (2 * x + q.1.1) ^ 2 := by linear_combination -4 * hx
  have hchar := q.2
  rw [hsq] at hchar
  by_cases hz : 2 * x + q.1.1 = 0
  · rw [hz, zero_pow (by norm_num), MulChar.map_zero] at hchar
    omega
  · rw [sq, map_mul, ← sq, quadraticChar_sq_one hz] at hchar
    omega

lemma quadPoly_irreducible {p : ℕ} [Fact p.Prime] (q : IrredQuad p) : Irreducible (quadPoly q) := by
  have hdeg := quadPoly_natDegree q
  have hnotunit : ¬ IsUnit (quadPoly q) := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnotunit, fun g h hgh => ?_⟩
  by_contra hneither; push Not at hneither
  rcases hneither with ⟨hg_nu, hh_nu⟩
  have hf_ne : quadPoly q ≠ 0 := (quadPoly_monic q).ne_zero
  have hg_ne : g ≠ 0 := fun h0 => hf_ne (by rw [hgh, h0, zero_mul])
  have hh_ne : h ≠ 0 := fun h0 => hf_ne (by rw [hgh, h0, mul_zero])
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hg_nu hg_ne
    have hc : g.coeff 0 ≠ 0 := fun h => hg_ne (by rw [h, map_zero])
    exact hg_nu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hh_pos : 0 < h.natDegree := by
    by_contra h0
    have hd0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hh_nu hh_ne
    have hc : h.coeff 0 ≠ 0 := fun h => hh_ne (by rw [h, map_zero])
    exact hh_nu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hsum : g.natDegree + h.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hdeg]
  have hg1 : g.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hg_ne, hg1]; rfl)
  exact quadPoly_no_roots q r (by rw [hgh, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul])

lemma quadPoly_injective {p : ℕ} [Fact p.Prime] : Function.Injective (quadPoly (p := p)) := by
  intro q₁ q₂ h
  have h1 := congrArg (fun f : Polynomial (ZMod p) => f.coeff 1) h
  have h0 := congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) h
  simp only [quadPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at h1 h0
  apply Subtype.ext
  ext
  · simpa using h1
  · simpa using h0

/-- Exact count `|I_2(𝔽_p)| = p * (p - 1) / 2` for every odd prime `p ≥ 3`. -/
theorem card_irredQuad_eq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    Fintype.card (IrredQuad p) = p * (p - 1) / 2 := by
  classical
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hp_eq3 : p = 3 := by omega
    rw [hp_eq3] at hdvd; norm_num at hdvd
  -- Count QNRs in `ZMod p` via Weil bound on `f = X` (`∑ d, χ(d) = 0`)
  let QNR := Finset.univ.filter (fun d : ZMod p => quadraticChar (ZMod p) d = -1)
  let QR := Finset.univ.filter (fun d : ZMod p => quadraticChar (ZMod p) d = 1)
  have hX_nsq : ¬ IsSquare (Polynomial.X : Polynomial (ZMod p)) := by
    rintro ⟨g, hg⟩
    have hg_ne : g ≠ 0 := fun h0 => Polynomial.X_ne_zero (by rw [hg, h0, zero_mul])
    have h1 := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hg_ne hg_ne] at h1
    omega
  have hsum0_C : ∑ d : ZMod p, (quadraticChar (ZMod p) d : ℂ) = 0 := by
    have hweil := AlgebraicRigidityIPS.CharacterSums.norm_sum_quadraticChar_eval_le hp3
      (Polynomial.monic_X (R := ZMod p)) hX_nsq
    simp only [Polynomial.eval_X, Polynomial.natDegree_X, Nat.sub_self, Nat.cast_zero, zero_mul] at hweil
    exact norm_le_zero_iff.mp hweil
  have hsum0_Z : ∑ d : ZMod p, quadraticChar (ZMod p) d = 0 := by
    have hre := congrArg Complex.re hsum0_C
    rw [Complex.re_sum, Complex.zero_re] at hre
    have hcast : (∑ d : ZMod p, (quadraticChar (ZMod p) d : ℝ)) = 0 := by
      simpa using hre
    exact_mod_cast hcast
  have hpart_sum : ∑ d : ZMod p, quadraticChar (ZMod p) d = (QR.card : ℤ) - (QNR.card : ℤ) := by
    have hterm : ∀ d : ZMod p, quadraticChar (ZMod p) d =
        (if quadraticChar (ZMod p) d = 1 then (1 : ℤ) else 0) -
        (if quadraticChar (ZMod p) d = -1 then (1 : ℤ) else 0) := fun d => by
      by_cases hd0 : d = 0
      · subst hd0; rw [MulChar.map_zero]; decide
      · rcases sq_eq_one_iff.mp (quadraticChar_sq_one hd0) with h | h <;> simp [h]
    calc ∑ d : ZMod p, quadraticChar (ZMod p) d
        = ∑ d : ZMod p, ((if quadraticChar (ZMod p) d = 1 then (1 : ℤ) else 0) -
            (if quadraticChar (ZMod p) d = -1 then (1 : ℤ) else 0)) :=
          Finset.sum_congr rfl fun d _ => hterm d
      _ = (QR.card : ℤ) - (QNR.card : ℤ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hpart_card : QR.card + QNR.card + 1 = p := by
    have hsum1 : ∑ _d : ZMod p, (1 : ℕ) = p := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
    have hterm : ∀ d : ZMod p, (1 : ℕ) =
        (if quadraticChar (ZMod p) d = 1 then 1 else 0) +
        (if quadraticChar (ZMod p) d = -1 then 1 else 0) +
        (if d = 0 then 1 else 0) := fun d => by
      by_cases hd0 : d = 0
      · subst hd0; rw [MulChar.map_zero]; norm_num
      · rcases sq_eq_one_iff.mp (quadraticChar_sq_one hd0) with h | h <;> simp [h, hd0]
    have hzero_card : (Finset.univ.filter (fun d : ZMod p => d = 0)).card = 1 := by
      have : Finset.univ.filter (fun d : ZMod p => d = 0) = {0} := by ext d; simp
      rw [this, Finset.card_singleton]
    have hcalc : p = QR.card + QNR.card + 1 := by
      calc p = ∑ _d : ZMod p, (1 : ℕ) := hsum1.symm
        _ = ∑ d : ZMod p, ((if quadraticChar (ZMod p) d = 1 then 1 else 0) +
              (if quadraticChar (ZMod p) d = -1 then 1 else 0) +
              (if d = 0 then 1 else 0)) := Finset.sum_congr rfl fun d _ => hterm d
        _ = QR.card + QNR.card + 1 := by
            simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
            rw [hzero_card]
    omega
  have hQNR_card : QNR.card = (p - 1) / 2 := by omega
  -- Bijection `IrredQuad p ≃ ZMod p × {d // d ∈ QNR}`
  have heq_card : Fintype.card (IrredQuad p) = Fintype.card (ZMod p × { d : ZMod p // d ∈ QNR }) := by
    refine Fintype.card_congr
      { toFun := fun q => (q.1.1, ⟨q.1.1 ^ 2 - 4 * q.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩)
        invFun := fun r => ⟨(r.1, (r.1 ^ 2 - r.2.1) * (4 : ZMod p)⁻¹), by
          have h4 : r.1 ^ 2 - 4 * ((r.1 ^ 2 - r.2.1) * (4 : ZMod p)⁻¹) = r.2.1 := by
            have : (4 : ZMod p) * ((r.1 ^ 2 - r.2.1) * (4 : ZMod p)⁻¹) = r.1 ^ 2 - r.2.1 := by
              rw [mul_comm (r.1 ^ 2 - r.2.1), ← mul_assoc, mul_inv_cancel₀ h4_ne, one_mul]
            rw [this]; ring
          rw [h4]; exact (Finset.mem_filter.mp r.2.2).2⟩
        left_inv := fun ⟨⟨y, z⟩, h⟩ => by
          apply Subtype.ext; ext
          · rfl
          · dsimp only
            have : y ^ 2 - (y ^ 2 - 4 * z) = 4 * z := by ring
            rw [this, mul_comm (4 : ZMod p), mul_assoc, mul_inv_cancel₀ h4_ne, mul_one]
        right_inv := fun ⟨y, ⟨d, hd⟩⟩ => by
          ext
          · rfl
          · dsimp only
            have : (4 : ZMod p) * ((y ^ 2 - d) * (4 : ZMod p)⁻¹) = y ^ 2 - d := by
              rw [mul_comm (y ^ 2 - d), ← mul_assoc, mul_inv_cancel₀ h4_ne, one_mul]
            rw [this]; ring }
  rw [heq_card, Fintype.card_prod, ZMod.card, Fintype.card_coe, hQNR_card]
  have heven : 2 ∣ p - 1 := by omega
  exact (Nat.mul_div_assoc p heven).symm

/-- **Explicit Superlogarithmic `𝔽₂` 3-Tensor CP-Rank Rigidity (`tensor3_quad_f2_cp_superlog_rigidity`):**
For EVERY prime `p ≥ 2 ^ B` (`B ≥ 64`) and EVERY `δ ∈ [0, 1/2)` with dyadic certificate `(u, v)`
satisfying `1 ≤ 2^v * (1 - 2δ)^u`, `48 * v ≤ B * u`, and `4 * (2 * (B * u / (48 * v))) ≤ 2 ^ (B / 8)`:
the explicit binary 3-tensor `T_quad^(3)[x, y, z] = 1[χ₂(x² + yx + z) = -1]` over `𝔽₂` has
CP-rank rigidity `> δ * p * (p*(p-1)/2)` at CP-rank threshold `(B * u / (48 * v)) * (2 * B) - 1`
(attaining `Ω(log² p / log(1 / (1 - 2δ)))` for any fixed `0 < δ < 1/2` by taking `B = ⌊log₂ p⌋`
and fixed admissible `u, v`). -/
theorem tensor3_quad_f2_cp_superlog_rigidity {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 48 * v ≤ B * u)
    (hDk_le : 4 * (2 * (B * u / (48 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) * ((p * (p - 1) / 2 : ℕ) : ℝ)) <
      (tensor3CPRigidity (tensor3QuadF2 p) ((B * u / (48 * v)) * (2 * B) - 1) : ℝ) := by
  have hp3 : 3 ≤ p := by
    have : 2 ^ 64 ≤ p := (Nat.pow_le_pow_right (by norm_num) hB64).trans hp_B
    omega
  have hK_eq : Fintype.card (IrredQuad p) = p * (p - 1) / 2 := card_irredQuad_eq hp3
  have hK_lo : 2 ^ (2 * B - 2) ≤ Fintype.card (IrredQuad p) := by
    rw [hK_eq]
    have hpm1 : 2 ^ (B - 1) ≤ p - 1 := by
      have h1 : 2 ^ (B - 1) + 1 ≤ 2 ^ B := by
        have hB1 : B = (B - 1) + 1 := by omega
        have hpos : 1 ≤ 2 ^ (B - 1) := Nat.one_le_pow (B - 1) 2 (by norm_num)
        conv_rhs => rw [hB1, pow_succ', two_mul]
        omega
      omega
    have hmul : 2 ^ (2 * B - 1) ≤ p * (p - 1) := by
      calc 2 ^ (2 * B - 1) = 2 ^ B * 2 ^ (B - 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ p * (p - 1) := Nat.mul_le_mul hp_B hpm1
    have h2 : 2 ^ (2 * B - 2) * 2 = 2 ^ (2 * B - 1) := by
      rw [← pow_succ]; congr 1; omega
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [h2]; exact hmul)
  have hK_hi : Fintype.card (IrredQuad p) ≤ p ^ 2 := by
    rw [hK_eq, sq]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left p (Nat.sub_le p 1))
  have : Nonempty (IrredQuad p) := Fintype.card_pos_iff.mp (by
    have : 0 < 2 ^ (2 * B - 2) := by positivity
    omega)
  set q : ℕ := B * u / (48 * v)
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  set k : ℕ := 2 * q
  set m : ℕ := 3 * k
  have hk_even : Even k := ⟨q, by omega⟩
  have hk_pos : 0 < k := by omega
  have h48vq : 48 * v * q ≤ B * u := by
    simpa only [mul_comm, q] using Nat.div_mul_le_self (B * u) (48 * v)
  have h24vk : 24 * (k * v) ≤ B * u := by
    calc 24 * (k * v) = 48 * v * q := by dsimp only [k]; ring
      _ ≤ B * u := h48vq
  have hk_le_2B8 : k ≤ 2 ^ (B / 8) := (Nat.le_mul_of_pos_left k (by norm_num : 1 ≤ 4)).trans hDk_le
  have hk_le_K : k ≤ Fintype.card (IrredQuad p) := by
    calc k ≤ 2 ^ (B / 8) := hk_le_2B8
      _ ≤ 2 ^ (2 * B - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ Fintype.card (IrredQuad p) := hK_lo
  have hcond_nat : k * (k - 1) * 2 ^ ((k * v + u - 1) / u) < 2 ^ (2 * B - 2) := by
    have hek_le : (k * v + u - 1) / u ≤ B / 24 + 1 := by
      have hle : k * v + u - 1 < (B / 24 + 2) * u := by
        have h2 : B < 24 * (B / 24 + 1) := by omega
        have h3 : B * u < 24 * ((B / 24 + 1) * u) := by
          calc B * u < 24 * (B / 24 + 1) * u := Nat.mul_lt_mul_of_pos_right h2 hu_pos
            _ = 24 * ((B / 24 + 1) * u) := by ring
        have hkv : k * v < (B / 24 + 1) * u := by omega
        have hexp : (B / 24 + 2) * u = (B / 24 + 1) * u + u := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hu_pos).mpr hle)
    have hkk : k * (k - 1) < 2 ^ (2 * (B / 8)) := by
      have h1 : k * (k - 1) < k * k := Nat.mul_lt_mul_of_pos_left (by omega) hk_pos
      have h2 : k * k ≤ 2 ^ (B / 8) * 2 ^ (B / 8) := Nat.mul_le_mul hk_le_2B8 hk_le_2B8
      rw [← pow_add, show B / 8 + B / 8 = 2 * (B / 8) by omega] at h2
      exact lt_of_lt_of_le h1 h2
    calc k * (k - 1) * 2 ^ ((k * v + u - 1) / u)
        < 2 ^ (2 * (B / 8)) * 2 ^ ((k * v + u - 1) / u) :=
          Nat.mul_lt_mul_of_pos_right hkk (by positivity)
      _ ≤ 2 ^ (2 * (B / 8)) * 2 ^ (B / 24 + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hek_le)
      _ = 2 ^ (2 * (B / 8) + (B / 24 + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * B - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htail_nat : 2 * k + 2 * m * (B / 8) ≤ k * 0 + B * (m - 2 * k) := by
    have hmk : m - 2 * k = k := by dsimp only [m]; omega
    rw [hmk, mul_zero, zero_add]
    have h6 : 2 * m * (B / 8) = 6 * k * (B / 8) := by dsimp only [m]; ring
    rw [h6]
    have hB8 : 6 * (B / 8) + 2 ≤ B := by omega
    calc 2 * k + 6 * k * (B / 8) = (6 * (B / 8) + 2) * k := by ring
      _ ≤ B * k := Nat.mul_le_mul_right k hB8
  have hrank_nat : (q * (2 * B) - 1) + 1 + 4 * m + (4 * m * k * v + u - 1) / u ≤
      k * ((2 * B - 2) - B / 8) := by
    have hsig_le : (4 * m * k * v + u - 1) / u ≤ q * B := by
      have hnum : 4 * m * k * v ≤ q * B * u := by
        calc 4 * m * k * v = q * (24 * (k * v)) := by dsimp only [m, k]; ring
          _ ≤ q * (B * u) := Nat.mul_le_mul_left q h24vk
          _ = q * B * u := by ring
      have hlt : 4 * m * k * v + u - 1 < (q * B + 1) * u := by
        have hexp : (q * B + 1) * u = q * B * u + u := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hu_pos).mpr hlt)
    have hqB_pos : 1 ≤ q * (2 * B) := Nat.mul_pos hq_pos (by omega)
    have hsub : q * (2 * B) - 1 + 1 = q * (2 * B) := Nat.sub_add_cancel hqB_pos
    have h4m : 4 * m = 24 * q := by dsimp only [m, k]; omega
    have hB_gap : 2 * B + 24 + B ≤ 2 * ((2 * B - 2) - B / 8) := by omega
    calc (q * (2 * B) - 1) + 1 + 4 * m + (4 * m * k * v + u - 1) / u
        ≤ q * (2 * B) + 24 * q + q * B := by omega
      _ = q * (2 * B + 24 + B) := by ring
      _ ≤ q * (2 * ((2 * B - 2) - B / 8)) := Nat.mul_le_mul_left q hB_gap
      _ = k * ((2 * B - 2) - B / 8) := by dsimp only [k]; ring
  have hmat := f2_weil_overlap_rigidity_of_dyadic_cert
    (polyLegendreMatrix p (quadPoly (p := p))) p δ 4 2 B (2 * B - 2) k m u v 0 (B / 8) (B / 8)
    (q * (2 * B) - 1) hp_B hK_lo hK_hi hδ0 hδhalf hu_pos hdyadic hk_even hk_pos hk_le_K
    (by dsimp only [m]; omega) (by simp; omega) hk_le_2B8 (by omega) hDk_le hcond_nat htail_nat hrank_nat
    (fun S₁ S₂ h1 h2 hne => by
      simpa using polyLegendreMatrix_overlap_le_of_no_roots hp3 (quadPoly (p := p)) 2
        quadPoly_monic quadPoly_natDegree quadPoly_irreducible quadPoly_injective quadPoly_no_roots
        h1 h2 hne)
  have hsub_eq : polyLegendreMatrix p (quadPoly (p := p)) =
      (flattening1 (tensor3QuadF2 p)).submatrix id Subtype.val := by
    ext x q
    simp [polyLegendreMatrix, quadPoly, flattening1, tensor3QuadF2]
  have hrig_le : matrixRigidity (polyLegendreMatrix p (quadPoly (p := p))) (q * (2 * B) - 1) ≤
      tensor3CPRigidity (tensor3QuadF2 p) (q * (2 * B) - 1) := by
    rw [hsub_eq]
    exact (matrixRigidity_submatrix_inj_le _ Subtype.val Subtype.val_injective _).trans
      (matrixRigidity_flattening1_le_cpRigidity _ _)
  have hrig_R : (matrixRigidity (polyLegendreMatrix p (quadPoly (p := p))) (q * (2 * B) - 1) : ℝ) ≤
      (tensor3CPRigidity (tensor3QuadF2 p) (q * (2 * B) - 1) : ℝ) := by exact_mod_cast hrig_le
  rw [ZMod.card, hK_eq] at hmat
  exact lt_of_lt_of_le hmat hrig_R

end Section5ThreeTensors

section Section6BarriersAndFalsifications

namespace SimplicialComplex

end SimplicialComplex

end Section6BarriersAndFalsifications

end AlgebraicRigidityIPS.Rigidity
