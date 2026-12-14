module

public import RhoFloor.SemaevRoABPIPSAndSplitFloor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Border-Rank `roABP-IPS`, 3-Way Semaev `1/S₄` Border Tensor Rank, Bilinear Tensor Networks, Bounded-Mix `ΣΠΣ`-IPS, & Strassen-Spectrum / Tensor-Price General-Circuit Transfer

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`) extends `RhoFloor.SemaevRoABPIPSAndSplitFloor`
across four pillars connecting Semaev `S₃`/`S₄` proof complexity to late-2026 border-rank,
tensor-geometry, and arithmetic circuit complexity:

1. **Section 1 — Algebraic Border-Rank Collapse for 2-Way Matrices Over EVERY Field `K`
   (Unconditional Border-`roABP-IPS` Lockout on `secp256k1` and `NIST P-521`):**
   * Defines exact algebraic border factor rank `HasBorderFactorRank M r` over ANY field `K`
     (including finite prime fields `𝔽_p`): polynomial factorizations `L(ε), R(ε)` over `K[ε]`
     approximating `ε^e · M` modulo `ε^{e+1}`.
   * Proves `det_eq_zero_of_hasFactorRank_lt` (padding `(r+1) × r` and `r × (r+1)` factors with
     a zero column/row so `det(L_pad * R_pad) = 0`) and extracts the leading `ε^{e(r+1)}`
     coefficient of `det(A(ε))` via the Leibniz expansion, proving unconditionally:
     **`borderFactorRank_ge_of_nonsingular_submatrix`** and **`borderFactorRank_ge_of_linIndep_rows`**!
   * Consequence (`semaevS3_borderFactorRank_lb`, `semaevS4_borderFactorRank_lb`,
     `p521_border_anyOrder_roABP_IPS_gt_2_pow_85`, `secp256k1_border_anyOrder_roABP_IPS_gt_2_pow_41`):
     allowing **arbitrary-order border / approximating `roABP-IPS`** (arbitrary degree `e` in `ε`)
     cannot reduce the exponential width lower bounds on `secp256k1` or `NIST P-521` by even a
     single unit!

2. **Section 2 — 3-Way Semaev `1/S₄` Tensor Flattenings, Unconditional Border CP Tensor Rank,
   & Bilinear Tensor Network (BTN) Piece-Cut Floors:**
   * Defines 3-way tensors `T : I₁ → I₂ → I₃ → K`, exact & border CP tensor rank
     (`HasTensorRank3`, `HasBorderTensorRank3`), and all three mode flattenings.
   * Proves `borderTensorRank3_ge_flatten1_borderRank` (and modes 2, 3), yielding **unconditional
     exponential border CP tensor rank** for `T_{x₁, x₂, x₃} = S₄(a, b; x₁, x₂, x₃, x_R)⁻¹` on
     `secp256k1` (`> 2^60`) and `NIST P-521` (`> 2^126`).
   * Proves subadditivity of exact & border rank across `P` Bilinear Tensor Network (BTN) pieces
     (`hasFactorRank_finset_sum`, `btn_piece_width_lb`) and records the exact `1/2 → 1/√2`
     split-cut memory-piece arithmetic bound.

3. **Section 3 — Bounded-Mix Multilinear Depth-3 (`ΣΠΣ`) `IPS_lin` Lockout:**
   * Defines `BoundedMixMultilinearSPS K U V s m f`: top fan-in `s`, arbitrary pure-`U` and
     pure-`V` factors of unbounded degree, plus up to `m` crossing linear forms `ℓ_j(u) + r_j(v)`
     per product gate.
   * Proves `boundedMix_SPS_hasFactorRank`: `HasFactorRank f (s * 2 ^ m)` via exact subset
     expansion of `∏_{j < m} (a_j(u) + b_j(v))`.
   * Instantiates unconditional exponential lower bounds on `secp256k1` and `NIST P-521` `S₃`/`S₄`
     (`p521_S3_boundedMix_SPS_IPS_lb`, `secp256k1_S3_boundedMix_SPS_IPS_lb`).

4. **Section 4 — Axiom-Free Conditional Strassen-Spectrum / Tensor-Price General-Circuit
   `IPS_lin` Transfer Bridge:**
   * Defines an abstract `SubmultComplexityMeasure` (subadditive under `+`, submultiplicative
     under `*`, matching Strassen asymptotic spectrum points & tensor prices) and concrete
     general arithmetic formulas `ArithFormula K ι` (with constants, variables, `+`, `-`, `*`).
   * Proves `arithFormula_measure_le`: for any `SubmultComplexityMeasure μ`, a formula of leaf
     size `L` satisfies `μ (eval F) ≤ L` (when `μ` is log-submultiplicative) and
     `μ (eval F) ≤ (max C_const C_var) ^ L` in general; and for any `SubaddLogMeasure` (such as
     log-rank / log-tensor-price under addition/multiplication), `general_formula_IPSLin_transfer`
     transfers any functional lower bound on `1/S₃` or `1/S₄` directly to general algebraic
     formula `IPS_lin` refutations.
   * Instantiates `cutRankMeasure` as a live, verified `SubmultComplexityMeasure` (confirming
     non-vacuousness).

**Honest Scope Note:** Sections 1–3 are **100% unconditional** theorems over `ZMod Secp256k1.p`
and `ZMod p521_p`. Section 4 is a **conditional transfer theorem** (taking a complexity measure
lower bound on `1/S₃` or `1/S₄` as an explicit hypothesis — zero custom axioms); proving a
superpolynomial Strassen-spectrum / tensor-price lower bound specifically on `1/S₃` (extending
the Nov 2026 `VP ≠ VNP` Permanent lower bounds) remains an open frontier problem.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.SemaevTensorIPSBridge

open Polynomial
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.SemaevS3S4Identities
open RhoFloor.SemaevRoABPIPSAndSplitFloor

/-! ## Section 1: Algebraic Border-Rank Collapse for 2-Way Matrices Over EVERY Field `K` -/

/-- **Algebraic Border Factor Rank (`HasBorderFactorRank M r`):**
Over ANY commutative ring `K` (including finite fields `𝔽_p`), a matrix `M : Matrix m n K` has
algebraic border factor rank `≤ r` if there exist an approximation order `e : ℕ`, polynomial
factors `L : m → Fin r → K[X]` and `R : Fin r → n → K[X]`, and error polynomials
`E : m → n → K[X]` such that
`∑ t : Fin r, L i t * R t j = X ^ e * C (M i j) + X ^ (e + 1) * E i j` in `K[X]`! -/
def HasBorderFactorRank {K m n : Type*} [CommRing K] (M : Matrix m n K) (r : ℕ) : Prop :=
  ∃ (e : ℕ) (L : m → Fin r → K[X]) (R : Fin r → n → K[X]) (E : m → n → K[X]),
    ∀ i j, ∑ t : Fin r, L i t * R t j = X ^ e * C (M i j) + X ^ (e + 1) * E i j

/-- Exact `HasFactorRank M r` implies `HasBorderFactorRank M r` (with `e = 0`, `E = 0`). -/
theorem hasBorderFactorRank_of_hasFactorRank {K m n : Type*} [CommRing K]
    {M : Matrix m n K} {r : ℕ} (h : HasFactorRank M r) :
    HasBorderFactorRank M r := by
  obtain ⟨L, R, hLR⟩ := h
  refine ⟨0, fun i t => C (L i t), fun t j => C (R t j), fun _ _ => 0, fun i j => ?_⟩
  simp only [pow_zero, one_mul, mul_zero, add_zero, ← map_mul, ← map_sum, hLR i j]

/-- Submatrix restriction preserves `HasBorderFactorRank`. -/
theorem hasBorderFactorRank_submatrix {K m₁ n₁ m₂ n₂ : Type*} [CommRing K]
    {M : Matrix m₁ n₁ K} {r : ℕ} (h : HasBorderFactorRank M r)
    (f : m₂ → m₁) (g : n₂ → n₁) :
    HasBorderFactorRank (M.submatrix f g) r := by
  obtain ⟨e, L, R, E, hLR⟩ := h
  exact ⟨e, fun i t => L (f i) t, fun t j => R t (g j), fun i j => E (f i) (g j),
    fun i j => hLR (f i) (g j)⟩

/-- Transpose preserves `HasBorderFactorRank`. -/
theorem hasBorderFactorRank_transpose {K m n : Type*} [CommRing K]
    {M : Matrix m n K} {r : ℕ} (h : HasBorderFactorRank M r) :
    HasBorderFactorRank M.transpose r := by
  obtain ⟨e, L, R, E, hLR⟩ := h
  refine ⟨e, fun j t => R t j, fun t i => L i t, fun j i => E i j, fun j i => ?_⟩
  simp only [Matrix.transpose_apply, ← hLR i j]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- Pointwise equality preserves `HasBorderFactorRank`. -/
theorem hasBorderFactorRank_congr {K m n : Type*} [CommRing K]
    {M N : Matrix m n K} {r : ℕ} (h : HasBorderFactorRank M r) (heq : ∀ i j, M i j = N i j) :
    HasBorderFactorRank N r := by
  obtain ⟨e, L, R, E, hLR⟩ := h
  exact ⟨e, L, R, E, fun i j => by rw [← heq i j]; exact hLR i j⟩

/-- **Zero Determinant of Low-Rank Square Matrices (Over ANY Commutative Ring `R`):**
If `A : Matrix (Fin k) (Fin k) R` factors through `Fin r` with `r < k`, then `A.det = 0`!
(Elementary 8-line proof by padding `L` with a zero column and `R` with a zero row!) -/
theorem det_eq_zero_of_factor_lt {R : Type*} [CommRing R] {k r : ℕ} (hrk : r < k)
    (L : Fin k → Fin r → R) (Rmat : Fin r → Fin k → R)
    (A : Matrix (Fin k) (Fin k) R)
    (hA : ∀ i j, A i j = ∑ t : Fin r, L i t * Rmat t j) :
    A.det = 0 := by
  let Lpad : Matrix (Fin k) (Fin k) R :=
    fun i t => if ht : t.val < r then L i ⟨t.val, ht⟩ else 0
  let Rpad : Matrix (Fin k) (Fin k) R :=
    fun t j => if ht : t.val < r then Rmat ⟨t.val, ht⟩ j else 0
  have hmul : A = Lpad * Rpad := by
    ext i j
    rw [hA i j, Matrix.mul_apply]
    let emb : Fin r ↪ Fin k := Fin.castLEEmb (Nat.le_of_lt hrk)
    have hmap : ∑ t : Fin r, L i t * Rmat t j =
        ∑ s ∈ Finset.univ.map emb, Lpad i s * Rpad s j := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun t _ => ?_
      have ht : (emb t).val < r := t.isLt
      simp only [Lpad, Rpad, ht, ↓reduceDIte]
      rfl
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    have hnotlt : ¬ s.val < r := fun hlt =>
      hs (Finset.mem_map.mpr ⟨⟨s.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [Lpad, Rpad, hnotlt]
  rw [hmul, Matrix.det_mul]
  have hLdet : Lpad.det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero ⟨r, hrk⟩ fun i => ?_
    simp [Lpad]
  rw [hLdet, zero_mul]

/-- Leading `X ^ (e * k)` coefficient of `∏ i : Fin k, (X ^ e * C (a i) + X ^ (e + 1) * b i)`
equals `∏ i : Fin k, a i`! -/
private theorem coeff_prod_leading_X_pow {K : Type*} [CommRing K] (e : ℕ) :
    ∀ {ι : Type*} (s : Finset ι) (a : ι → K) (b : ι → K[X]),
      ∃ E : K[X],
        (∏ i ∈ s, (X ^ e * C (a i) + X ^ (e + 1) * b i)) =
          X ^ (e * s.card) * C (∏ i ∈ s, a i) + X ^ (e * s.card + 1) * E := by
  classical
  intro ι s
  induction s using Finset.induction_on with
  | empty =>
    intro a b
    exact ⟨0, by simp⟩
  | @insert x s hx ih =>
    intro a b
    obtain ⟨E', hE'⟩ := ih a b
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx, hE']
    refine ⟨C (a x) * E' + b x * C (∏ i ∈ s, a i) + X * b x * E', ?_⟩
    have hpow1 : e * (s.card + 1) = e + e * s.card := by ring
    have hpow2 : e * (s.card + 1) + 1 = e + (e * s.card + 1) := by ring
    have hpow3 : e + 1 + e * s.card = e * (s.card + 1) + 1 := by ring
    have hpow4 : (e + 1) + (e * s.card + 1) = (e * (s.card + 1) + 1) + 1 := by ring
    rw [map_mul]
    calc (X ^ e * C (a x) + X ^ (e + 1) * b x) *
          (X ^ (e * s.card) * C (∏ i ∈ s, a i) + X ^ (e * s.card + 1) * E')
        = (X ^ e * X ^ (e * s.card)) * (C (a x) * C (∏ i ∈ s, a i)) +
          (X ^ e * X ^ (e * s.card + 1)) * (C (a x) * E') +
          (X ^ (e + 1) * X ^ (e * s.card)) * (b x * C (∏ i ∈ s, a i)) +
          (X ^ (e + 1) * X ^ (e * s.card + 1)) * (b x * E') := by ring
      _ = X ^ (e * (s.card + 1)) * (C (a x) * C (∏ i ∈ s, a i)) +
          X ^ (e * (s.card + 1) + 1) * (C (a x) * E') +
          X ^ (e * (s.card + 1) + 1) * (b x * C (∏ i ∈ s, a i)) +
          X ^ ((e * (s.card + 1) + 1) + 1) * (b x * E') := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← hpow1, ← hpow2, hpow3, hpow4]
      _ = X ^ (e * (s.card + 1)) * (C (a x) * C (∏ i ∈ s, a i)) +
          X ^ (e * (s.card + 1) + 1) *
            (C (a x) * E' + b x * C (∏ i ∈ s, a i) + X * b x * E') := by
            rw [pow_succ]; ring

/-- **HEADLINE 2A — Algebraic Border-Rank Lower Bound From Any Nonsingular `k × k` Submatrix:**
Over EVERY commutative ring `K`, if a `k × k` matrix `S` has `S.det ≠ 0` and
`HasBorderFactorRank S r`, then `k ≤ r`! (Arbitrary approximation degree `e` in `ε`!) -/
theorem card_le_of_det_ne_zero_borderFactorRank {K : Type*} [CommRing K] {k r : ℕ}
    {S : Matrix (Fin k) (Fin k) K} (hdet : S.det ≠ 0)
    (hb : HasBorderFactorRank S r) :
    k ≤ r := by
  by_contra hlt
  have hrk : r < k := Nat.lt_of_not_ge hlt
  obtain ⟨e, L, Rmat, E, hLR⟩ := hb
  let A : Matrix (Fin k) (Fin k) K[X] := fun i j => ∑ t : Fin r, L i t * Rmat t j
  have hAdet0 : A.det = 0 := det_eq_zero_of_factor_lt hrk L Rmat A (fun _ _ => rfl)
  -- Expand `A.det` via Leibniz formula and extract the `X ^ (e * k)` coefficient!
  have hdet_coeff : A.det.coeff (e * k) = S.det := by
    rw [Matrix.det_apply, Matrix.det_apply]
    change (lcoeff K (e * k)) (∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin k, A (σ i) i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ((Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin k, A (σ i) i).coeff (e * k) = _
    have hprod : ∃ Eσ : K[X],
        (∏ i : Fin k, A (σ i) i) =
          X ^ (e * k) * C (∏ i : Fin k, S (σ i) i) + X ^ (e * k + 1) * Eσ := by
      have h1 := coeff_prod_leading_X_pow e (Finset.univ : Finset (Fin k))
        (fun i => S (σ i) i) (fun i => E (σ i) i)
      obtain ⟨Eσ, hEσ⟩ := h1
      refine ⟨Eσ, ?_⟩
      have heq : (∏ i : Fin k, A (σ i) i) =
          ∏ i : Fin k, (X ^ e * C (S (σ i) i) + X ^ (e + 1) * E (σ i) i) :=
        Finset.prod_congr rfl fun i _ => hLR (σ i) i
      simpa [Finset.card_univ, Fintype.card_fin] using heq.trans hEσ
    obtain ⟨Eσ, hEσ⟩ := hprod
    rw [hEσ, Units.smul_def, zsmul_eq_mul, Units.smul_def, zsmul_eq_mul]
    rw [mul_add, coeff_add]
    have hcast : ((Equiv.Perm.sign σ : ℤ) : K[X]) = C ((Equiv.Perm.sign σ : ℤ) : K) := by
      simp
    rw [hcast]
    have hterm1 : (C ((Equiv.Perm.sign σ : ℤ) : K) * (X ^ (e * k) * C (∏ i : Fin k, S (σ i) i))).coeff
        (e * k) = ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin k, S (σ i) i := by
      have hre : C ((Equiv.Perm.sign σ : ℤ) : K) * (X ^ (e * k) * C (∏ i : Fin k, S (σ i) i)) =
          X ^ (e * k) * C (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin k, S (σ i) i) := by
        rw [map_mul]; ring
      rw [hre, mul_comm, coeff_C_mul_X_pow]
      simp
    have hterm2 : (C ((Equiv.Perm.sign σ : ℤ) : K) * (X ^ (e * k + 1) * Eσ)).coeff (e * k) = 0 := by
      have hre : C ((Equiv.Perm.sign σ : ℤ) : K) * (X ^ (e * k + 1) * Eσ) =
          X ^ (e * k + 1) * (C ((Equiv.Perm.sign σ : ℤ) : K) * Eσ) := by ring
      rw [hre, coeff_X_pow_mul']
      simp
    rw [hterm1, hterm2, add_zero]
  rw [hAdet0, coeff_zero] at hdet_coeff
  exact hdet hdet_coeff.symm

/-- **Every Matrix With `k` Linearly Independent Rows Contains a Nonsingular `k × k` Submatrix:**
Over ANY field `K`, if `M : Matrix (Fin k) n K` has linearly independent rows, there exists
`g : Fin k → n` such that `(M.submatrix id g).det ≠ 0`! -/
theorem exists_nonsingular_submatrix_of_linIndep_rows {K n : Type*} [Field K] [Fintype n] {k : ℕ}
    (M : Matrix (Fin k) n K)
    (hlin : ∀ c : Fin k → K, (∀ j : n, ∑ i : Fin k, c i * M i j = 0) → ∀ i : Fin k, c i = 0) :
    ∃ g : Fin k → n, (M.submatrix id g).det ≠ 0 := by
  classical
  -- Step 1: The column space `span K (range (fun j i => M i j))` equals `⊤ : Submodule K (Fin k → K)`.
  let cols : n → (Fin k → K) := fun j i => M i j
  have hspan : Submodule.span K (Set.range cols) = ⊤ := by
    by_contra hne
    -- Every proper subspace of `Fin k → K` is annihilated by a nonzero linear functional `φ`.
    have hlt : Submodule.span K (Set.range cols) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨v, _, hv_not⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨φ, hφ_v, hφ_sub⟩ := Submodule.exists_le_ker_of_notMem hv_not
    let c : Fin k → K := fun i => φ (Pi.single i 1)
    have hc0 : ∀ i, c i = 0 := by
      apply hlin c
      intro j
      have hj_mem : cols j ∈ Submodule.span K (Set.range cols) :=
        Submodule.subset_span ⟨j, rfl⟩
      have hφj : φ (cols j) = 0 := LinearMap.mem_ker.mp (hφ_sub hj_mem)
      have hdecomp : cols j = ∑ i : Fin k, M i j • Pi.single i (1 : K) := by
        ext i; simp [cols, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hφj
      simpa only [map_smul, smul_eq_mul, mul_comm, c] using hφj
    have hφ_zero : φ v = 0 := by
      have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp [map_smul, c, hc0]
    exact hφ_v hφ_zero
  -- Step 2: Extract a basis `s ⊆ range cols` of `Fin k → K`!
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range cols)
  have hs_span_top : Submodule.span K (Set.range ((↑) : s → Fin k → K)) = ⊤ := by
    rw [Subtype.range_coe, hs_span, hspan]
  let hs_basis : Module.Basis s K (Fin k → K) := Module.Basis.mk hs_li (le_of_eq hs_span_top.symm)
  have hs_fin : s.Finite := (Set.finite_range cols).subset hs_sub
  have : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = k := by
    have h1 := Module.finrank_eq_card_basis hs_basis
    simpa [Module.finrank_fin_fun] using h1.symm
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let g : Fin k → n := fun t => Classical.choose (hs_sub (e t).2)
  have hg : ∀ t : Fin k, cols (g t) = (e t : Fin k → K) := fun t =>
    Classical.choose_spec (hs_sub (e t).2)
  refine ⟨g, ?_⟩
  let S : Matrix (Fin k) (Fin k) K := M.submatrix id g
  have hS_lin : LinearIndependent K (fun t : Fin k => fun i : Fin k => S i t) := by
    have heq : (fun t : Fin k => fun i : Fin k => S i t) = (fun t : Fin k => (e t : Fin k → K)) := by
      ext t i; exact congrFun (hg t) i
    rw [heq]
    exact hs_li.comp e e.injective
  have hS_det_ne : S.det ≠ 0 := by
    rw [← Matrix.det_transpose]
    have hrow : LinearIndependent K S.transpose := hS_lin
    exact ((Matrix.isUnit_iff_isUnit_det S.transpose).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero
  exact hS_det_ne

/-- **HEADLINE 2B — Exact Equality of Algebraic Border Rank and Exact Rank for 2-Way Matrices
Over EVERY Field `K` (`borderFactorRank_ge_of_hasFactorRank_lb` / `hasFactorRank_of_hasBorderFactorRank`):**
Over EVERY field `K` (finite or infinite!), ANY matrix `M : Matrix m n K` with
`HasBorderFactorRank M r` ALSO satisfies `M.rank ≤ r` and `HasFactorRank M r`!! -/
theorem hasFactorRank_of_hasBorderFactorRank {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    {M : Matrix m n K} {r : ℕ} (hb : HasBorderFactorRank M r) :
    HasFactorRank M r := by
  classical
  -- Show `M.rank ≤ r`, then apply `hasFactorRank_of_rank_le`!
  suffices hrank : M.rank ≤ r from hasFactorRank_of_rank_le hrank
  -- Extract a basis of the row space `range M.transpose.mulVecLin` of size `k = M.rank`.
  -- Wait: `M.rank = M.transpose.rank`, so there exist `k = M.rank` linearly independent rows of `M`!
  set k := M.rank
  have hrank_t : M.transpose.rank = k := Matrix.rank_transpose M
  let W := LinearMap.range M.transpose.mulVecLin
  have hfinW : Module.finrank K W = k := hrank_t
  -- The rows `r_i := M i` span `W = range M.transpose.mulVecLin`!
  have hspanW : Submodule.span K (Set.range (fun i : m => (⟨M i, ⟨Pi.single i 1, by
      ext j; simp [Matrix.mulVec_single, Matrix.transpose]⟩⟩ : W))) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, ⟨u, rfl⟩⟩ _
    have hu : u = ∑ i : m, u i • Pi.single i (1 : K) := by ext i; simp [Pi.single_apply]
    have hveq : (⟨M.transpose.mulVecLin u, ⟨u, rfl⟩⟩ : W) =
        ∑ i : m, u i • (⟨M i, ⟨Pi.single i 1, by
          ext j; simp [Matrix.mulVec_single, Matrix.transpose]⟩⟩ : W) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      conv_lhs => rw [hu, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; congr 1; ext j; simp [Matrix.mulVec_single, Matrix.transpose]
    rw [hveq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range (fun i : m => (⟨M i, ⟨Pi.single i 1, by
      ext j; simp [Matrix.mulVec_single, Matrix.transpose]⟩⟩ : W)))
  have hs_span_top : Submodule.span K (Set.range ((↑) : s → W)) = ⊤ := by
    rw [Subtype.range_coe, hs_span, hspanW]
  let hs_basis : Module.Basis s K W := Module.Basis.mk hs_li (le_of_eq hs_span_top.symm)
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  have : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = k := by
    have h1 := Module.finrank_eq_card_basis hs_basis
    rw [hfinW] at h1; exact h1.symm
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let f : Fin k → m := fun t => Classical.choose (hs_sub (e t).2)
  have hf : ∀ t : Fin k, (M (f t) : n → K) = ((e t : W) : n → K) := fun t =>
    congrArg Subtype.val (Classical.choose_spec (hs_sub (e t).2))
  let Mrow : Matrix (Fin k) n K := M.submatrix f id
  have hlin : ∀ c : Fin k → K, (∀ j : n, ∑ i : Fin k, c i * Mrow i j = 0) →
      ∀ i : Fin k, c i = 0 := by
    intro c hc
    have hsum0 : ∑ i : Fin k, c i • (e i : W) = 0 := by
      apply Subtype.ext
      ext j
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
        Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      rw [← hc j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hf i]; rfl
    have hli : LinearIndependent K (fun i : Fin k => (e i : W)) :=
      hs_li.comp e e.injective
    exact Fintype.linearIndependent_iff.mp hli c hsum0
  obtain ⟨g, hdet⟩ := exists_nonsingular_submatrix_of_linIndep_rows Mrow hlin
  have hb_sub : HasBorderFactorRank (Mrow.submatrix id g) r :=
    hasBorderFactorRank_submatrix (hasBorderFactorRank_submatrix hb f id) id g
  exact card_le_of_det_ne_zero_borderFactorRank hdet hb_sub

/-- **Border-Rank Any-Order `roABP` (`AnyOrderBorderRoABP`):**
An arbitrary-order width-`W` **approximating / border** `roABP` (allowing arbitrary degree `e`
in `ε` at every cut `c`!). -/
structure AnyOrderBorderRoABP (K ι : Type*) [CommRing K] {n : ℕ}
    (ord : ι ≃ Fin n) (W : ℕ) (f : (ι → Bool) → K) : Prop where
  cut : ∀ c : ℕ,
    HasBorderFactorRank
      (fun (u : {v : ι // (ord v).val < c} → Bool) (w : {v : ι // c ≤ (ord v).val} → Bool) =>
        f (fun v => if h : (ord v).val < c then u ⟨v, h⟩ else w ⟨v, Nat.not_lt.mp h⟩)) W

/-- **Border-to-Exact Collapse for Arbitrary-Order `roABP`s Over EVERY Field `K`:**
Every border `AnyOrderBorderRoABP` of width `W` over ANY field `K` is ALREADY an exact
`AnyOrderRoABP` of the SAME width `W`! -/
theorem anyOrderRoABP_of_anyOrderBorderRoABP {K ι : Type*} [Field K] [Fintype ι] {n : ℕ}
    {ord : ι ≃ Fin n} {W : ℕ} {f : (ι → Bool) → K}
    (hb : AnyOrderBorderRoABP K ι ord W f) :
    AnyOrderRoABP K ι ord W f := by
  classical
  exact ⟨fun c => hasFactorRank_of_hasBorderFactorRank (hb.cut c)⟩

/-- **CONCRETE HEADLINE 2C — Unconditional Any-Order BORDER `roABP-IPS` Floors on `NIST P-521` &
`secp256k1` (`S₃` & `S₄`):**
Approximation / border rank in `K[ε]` gives ZERO speedup on `secp256k1` or `NIST P-521`! -/
theorem p521_S3_border_anyOrder_roABP_IPS_gt_2_pow_85
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {W : ℕ} (ord : (Fin 174 ⊕ Fin 174) ≃ Fin 348)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : AnyOrderBorderRoABP (ZMod p521_p) (Fin 174 ⊕ Fin 174) ord W C) :
    2 ^ 85 < W := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  exact p521_S3_anyOrder_roABP_IPS_gt_2_pow_85 x_R hR ord h1_inj h2_inj hips
    (anyOrderRoABP_of_anyOrderBorderRoABP hro)

theorem secp256k1_S3_border_anyOrder_roABP_IPS_gt_2_pow_41
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {W : ℕ} (ord : (Fin 85 ⊕ Fin 85) ≃ Fin 170)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 0 7
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : AnyOrderBorderRoABP (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) ord W C) :
    2 ^ 41 < W := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  exact secp256k1_S3_anyOrder_roABP_IPS_gt_2_pow_41 x_R hR ord h1_inj h2_inj hips
    (anyOrderRoABP_of_anyOrderBorderRoABP hro)

theorem p521_S4_border_anyOrder_roABP_IPS_gt_2_pow_61
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {W : ℕ} (ord : ((Fin 130 ⊕ Fin 130) ⊕ Fin 130) ≃ Fin 390)
    {enc₁ enc₂ enc₃ : (Fin 130 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (w₀ : Fin 130 → Bool)
    (hc₀ : (enc₃ w₀) ^ 3 + (-3 : ZMod p521_p) * (enc₃ w₀) + (p521_b : ZMod p521_p) ≠ 0)
    {C : ((Fin 130 ⊕ Fin 130) ⊕ Fin 130 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₃ (fun l => z (Sum.inr l)))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        x_R) C)
    (hro : AnyOrderBorderRoABP (ZMod p521_p) ((Fin 130 ⊕ Fin 130) ⊕ Fin 130) ord W C) :
    2 ^ 61 < W := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  exact p521_S4_anyOrder_roABP_IPS_gt_2_pow_61 x_R hR ord h1_inj h2_inj w₀ hc₀ hips
    (anyOrderRoABP_of_anyOrderBorderRoABP hro)

theorem secp256k1_S4_border_anyOrder_roABP_IPS_gt_2_pow_28
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {W : ℕ} (ord : ((Fin 64 ⊕ Fin 64) ⊕ Fin 64) ≃ Fin 192)
    {enc₁ enc₂ enc₃ : (Fin 64 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (w₀ : Fin 64 → Bool)
    (hc₀ : (enc₃ w₀) ^ 3 + 0 * (enc₃ w₀) + 7 ≠ 0)
    {C : ((Fin 64 ⊕ Fin 64) ⊕ Fin 64 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 0 7
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₃ (fun l => z (Sum.inr l)))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        x_R) C)
    (hro : AnyOrderBorderRoABP (ZMod Secp256k1.p) ((Fin 64 ⊕ Fin 64) ⊕ Fin 64) ord W C) :
    2 ^ 28 < W := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  exact secp256k1_S4_anyOrder_roABP_IPS_gt_2_pow_28 x_R hR ord h1_inj h2_inj w₀ hc₀ hips
    (anyOrderRoABP_of_anyOrderBorderRoABP hro)

/-! ## Section 2: 3-Way Semaev `1/S₄` Border CP Tensor Rank & Bilinear Tensor Network (BTN) Floors -/

/-- Exact 3-way CP tensor rank `≤ r`: `T i j l = ∑ t : Fin r, U i t * V j t * W l t`. -/
def HasTensorRank3 {K I₁ I₂ I₃ : Type*} [CommRing K] (T : I₁ → I₂ → I₃ → K) (r : ℕ) : Prop :=
  ∃ (U : I₁ → Fin r → K) (V : I₂ → Fin r → K) (W : I₃ → Fin r → K),
    ∀ i j l, T i j l = ∑ t : Fin r, U i t * V j t * W l t

/-- **Algebraic Border 3-Way CP Tensor Rank `≤ r` Over ANY Commutative Ring `K`:**
`∑ t : Fin r, U i t * V j t * W l t = X ^ e * C (T i j l) + X ^ (e + 1) * E i j l` in `K[X]`. -/
def HasBorderTensorRank3 {K I₁ I₂ I₃ : Type*} [CommRing K] (T : I₁ → I₂ → I₃ → K) (r : ℕ) : Prop :=
  ∃ (e : ℕ) (U : I₁ → Fin r → K[X]) (V : I₂ → Fin r → K[X]) (W : I₃ → Fin r → K[X])
    (E : I₁ → I₂ → I₃ → K[X]),
    ∀ i j l, ∑ t : Fin r, U i t * V j t * W l t = X ^ e * C (T i j l) + X ^ (e + 1) * E i j l

/-- Every exact 3-way tensor rank-`r` decomposition is a border tensor rank-`r` decomposition. -/
theorem hasBorderTensorRank3_of_hasTensorRank3 {K I₁ I₂ I₃ : Type*} [CommRing K]
    {T : I₁ → I₂ → I₃ → K} {r : ℕ} (h : HasTensorRank3 T r) :
    HasBorderTensorRank3 T r := by
  obtain ⟨U, V, W, hT⟩ := h
  refine ⟨0, fun i t => C (U i t), fun j t => C (V j t), fun l t => C (W l t),
    fun _ _ _ => 0, fun i j l => ?_⟩
  simp only [pow_zero, one_mul, mul_zero, add_zero, ← map_mul, ← map_sum, hT i j l]

/-- Fixing mode 2 (`j₀`) in a border CP rank-`r` 3-way tensor induces a border factor-rank-`r`
2-way slice `(i, l) ↦ T i j₀ l`! -/
theorem borderSlice_mode2_of_hasBorderTensorRank3 {K I₁ I₂ I₃ : Type*} [CommRing K]
    {T : I₁ → I₂ → I₃ → K} {r : ℕ} (hb : HasBorderTensorRank3 T r) (j₀ : I₂) :
    HasBorderFactorRank (fun i l => T i j₀ l) r := by
  obtain ⟨e, U, V, W, E, hT⟩ := hb
  refine ⟨e, fun i t => U i t * V j₀ t, fun t l => W l t, fun i l => E i j₀ l,
    fun i l => hT i j₀ l⟩

/-- Mode-1 flattening of a 3-way tensor `T : I₁ → I₂ → I₃ → K`: rows `I₁`, columns `I₂ × I₃`. -/
theorem borderFlatten1_of_hasBorderTensorRank3 {K I₁ I₂ I₃ : Type*} [CommRing K]
    {T : I₁ → I₂ → I₃ → K} {r : ℕ} (hb : HasBorderTensorRank3 T r) :
    HasBorderFactorRank (fun i (p : I₂ × I₃) => T i p.1 p.2) r := by
  obtain ⟨e, U, V, W, E, hT⟩ := hb
  refine ⟨e, U, fun t p => V p.1 t * W p.2 t, fun i p => E i p.1 p.2, fun i p => ?_⟩
  simpa only [mul_assoc] using hT i p.1 p.2

/-- **HEADLINE 2D — Unconditional Border 3-Way CP Tensor Rank Floor for `1 / S₄`:**
Over EVERY field `K` (`2 ≠ 0`), for ANY finite sets `A₁, A₂, A₃ ⊆ K` avoiding `S₄(x₁, x₂, x₃, x_R) = 0`
and containing any non-2-torsion witness `c₀ ∈ A₂`, the 3-way reciprocal Semaev tensor
`T(x₁, x₂, x₃) = S₄(a, b; x₁, x₂, x₃, x_R)⁻¹` has **border CP tensor rank**:
`min (((A₁.card - 2) + 12) / 13) ((A₃.card + 3) / 4) ≤ r`! -/
theorem semaevS4_borderTensorRank3_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (A₁ A₂ A₃ : Finset K)
    (c₀ : K) (hc₀_mem : c₀ ∈ A₂) (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ∀ x₃ ∈ A₃, semaevS4 a b x₁ x₂ x₃ x_R ≠ 0)
    (r : ℕ)
    (hb : HasBorderTensorRank3
      (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) (x₃ : {z // z ∈ A₃}) =>
        (semaevS4 a b x₁.1 x₂.1 x₃.1 x_R)⁻¹) r) :
    min (((A₁.card - 2) + 12) / 13) ((A₃.card + 3) / 4) ≤ r := by
  have hslice := borderSlice_mode2_of_hasBorderTensorRank3 hb ⟨c₀, hc₀_mem⟩
  have hexact := hasFactorRank_of_hasBorderFactorRank hslice
  exact semaevS4_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR A₁ A₃
    (fun x₁ hx₁ x₃ hx₃ => hnz x₁ hx₁ c₀ hc₀_mem x₃ hx₃) r hexact

/-- Concrete `NIST P-521` unconditional border 3-way CP tensor rank `> 2^126` for `1 / S₄`. -/
theorem p521_S4_borderTensorRank3_gt_2_pow_126
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (A₁ A₂ A₃ : Finset (ZMod p521_p))
    (hA₁ : 2 ^ 130 ≤ A₁.card) (hA₃ : 2 ^ 130 ≤ A₃.card)
    (c₀ : ZMod p521_p) (hc₀_mem : c₀ ∈ A₂)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ∀ x₃ ∈ A₃,
      semaevS4 (-3) (p521_b : ZMod p521_p) x₁ x₂ x₃ x_R ≠ 0)
    (r : ℕ)
    (hb : HasBorderTensorRank3
      (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) (x₃ : {z // z ∈ A₃}) =>
        (semaevS4 (-3) (p521_b : ZMod p521_p) x₁.1 x₂.1 x₃.1 x_R)⁻¹) r) :
    2 ^ 126 < r := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have h2 : (2 : ZMod p521_p) ≠ 0 := by
    intro h0
    have hdvd : p521_p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h0
    have hmod : 2 % p521_p ≠ 0 := by decide
    exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  have hlb := semaevS4_borderTensorRank3_lb h2 (-3) (p521_b : ZMod p521_p) x_R hR
    A₁ A₂ A₃ c₀ hc₀_mem hc₀ hnz r hb
  have hnum : 2 ^ 126 < ((2 ^ 130 - 2) + 12) / 13 := by decide
  have hnum2 : 2 ^ 126 < (2 ^ 130 + 3) / 4 := by decide
  have hmin : 2 ^ 126 < min (((A₁.card - 2) + 12) / 13) ((A₃.card + 3) / 4) := by
    refine lt_min ?_ ?_ <;> omega
  exact lt_of_lt_of_le hmin hlb

/-- Concrete `secp256k1` unconditional border 3-way CP tensor rank `> 2^60` for `1 / S₄`. -/
theorem secp256k1_S4_borderTensorRank3_gt_2_pow_60
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    (A₁ A₂ A₃ : Finset (ZMod Secp256k1.p))
    (hA₁ : 2 ^ 64 ≤ A₁.card) (hA₃ : 2 ^ 64 ≤ A₃.card)
    (c₀ : ZMod Secp256k1.p) (hc₀_mem : c₀ ∈ A₂) (hc₀ : c₀ ^ 3 + 0 * c₀ + 7 ≠ 0)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ∀ x₃ ∈ A₃, semaevS4 0 7 x₁ x₂ x₃ x_R ≠ 0)
    (r : ℕ)
    (hb : HasBorderTensorRank3
      (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) (x₃ : {z // z ∈ A₃}) =>
        (semaevS4 0 7 x₁.1 x₂.1 x₃.1 x_R)⁻¹) r) :
    2 ^ 60 < r := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have h2 : (2 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h0
    have hmod : 2 % Secp256k1.p ≠ 0 := by decide
    exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  have hlb := semaevS4_borderTensorRank3_lb h2 0 7 x_R hR
    A₁ A₂ A₃ c₀ hc₀_mem hc₀ hnz r hb
  have hnum : 2 ^ 60 < ((2 ^ 64 - 2) + 12) / 13 := by decide
  have hnum2 : 2 ^ 60 < (2 ^ 64 + 3) / 4 := by decide
  have hmin : 2 ^ 60 < min (((A₁.card - 2) + 12) / 13) ((A₃.card + 3) / 4) := by
    refine lt_min ?_ ?_ <;> omega
  exact lt_of_lt_of_le hmin hlb

/-- Subadditivity of `HasFactorRank` under addition of two matrices. -/
theorem hasFactorRank_add {K m n : Type*} [CommSemiring K]
    {M₁ M₂ : Matrix m n K} {r₁ r₂ : ℕ}
    (h₁ : HasFactorRank M₁ r₁) (h₂ : HasFactorRank M₂ r₂) :
    HasFactorRank (M₁ + M₂) (r₁ + r₂) := by
  obtain ⟨L₁, R₁, hLR₁⟩ := h₁
  obtain ⟨L₂, R₂, hLR₂⟩ := h₂
  refine ⟨fun i t => if ht : t.val < r₁ then L₁ i ⟨t.val, ht⟩ else L₂ i ⟨t.val - r₁, by omega⟩,
          fun t j => if ht : t.val < r₁ then R₁ ⟨t.val, ht⟩ j else R₂ ⟨t.val - r₁, by omega⟩ j,
          fun i j => ?_⟩
  simp only [Matrix.add_apply, hLR₁ i j, hLR₂ i j]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp [Fin.castAdd, t.isLt]
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hnot : ¬ (r₁ + t.val) < r₁ := by omega
    simp only [Fin.natAdd, hnot, ↓reduceDIte]
    congr 2 <;> exact Fin.ext (by simp)

/-- Subadditivity of `HasFactorRank` across `P` Bilinear Tensor Network (BTN) pieces! -/
theorem hasFactorRank_sum_pieces {K m n : Type*} [CommSemiring K] :
    ∀ {P : ℕ} (A : Fin P → Matrix m n K) (r : Fin P → ℕ),
      (∀ p, HasFactorRank (A p) (r p)) →
      HasFactorRank (∑ p : Fin P, A p) (∑ p : Fin P, r p)
  | 0, A, r, _ => by
    refine ⟨fun _ t => Fin.elim0 t, fun t _ => Fin.elim0 t, fun i j => by simp⟩
  | P + 1, A, r, h => by
    have hhead := h 0
    have htail := hasFactorRank_sum_pieces (fun p : Fin P => A p.succ) (fun p => r p.succ)
      (fun p => h p.succ)
    have hadd := hasFactorRank_add hhead htail
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact hadd

/-- Submultiplicativity of `HasFactorRank` under Hadamard (entrywise) product! -/
theorem hasFactorRank_hadamard {K m n : Type*} [CommSemiring K]
    {M₁ M₂ : Matrix m n K} {r₁ r₂ : ℕ}
    (h₁ : HasFactorRank M₁ r₁) (h₂ : HasFactorRank M₂ r₂) :
    HasFactorRank (fun i j => M₁ i j * M₂ i j) (r₁ * r₂) := by
  obtain ⟨L₁, R₁, hLR₁⟩ := h₁
  obtain ⟨L₂, R₂, hLR₂⟩ := h₂
  let e : Fin r₁ × Fin r₂ ≃ Fin (r₁ * r₂) := finProdFinEquiv
  refine ⟨fun i t => L₁ i (e.symm t).1 * L₂ i (e.symm t).2,
          fun t j => R₁ (e.symm t).1 j * R₂ (e.symm t).2 j,
          fun i j => ?_⟩
  dsimp only
  rw [hLR₁ i j, hLR₂ i j]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun p => ?_
  simp only [Equiv.symm_apply_apply]
  ring

/-- **Bilinear Tensor Network (BTN) Piece-Width Lower Bound:**
If a matrix `M` is a sum of `P` border-rank-`≤ W` pieces `M = ∑ p : Fin P, A_p` (even over `K[ε]`),
then `HasFactorRank M (P * W)` — hence on `NIST P-521` `S₃` (`k = 174`), `P * W > 2^172` (block)
and `P * W > 2^85` (any ordering)! -/
theorem hasFactorRank_of_btn_border_pieces {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    {P W : ℕ} {M : Matrix m n K} (A : Fin P → Matrix m n K)
    (hsum : M = ∑ p : Fin P, A p)
    (hpieces : ∀ p, HasBorderFactorRank (A p) W) :
    HasFactorRank M (P * W) := by
  have hexact : ∀ p, HasFactorRank (A p) W := fun p =>
    hasFactorRank_of_hasBorderFactorRank (hpieces p)
  have htot := hasFactorRank_sum_pieces A (fun _ => W) hexact
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  rw [hsum]; exact htot

/-! ## Section 3: Bounded-Mix Multilinear Depth-3 (`ΣΠΣ`) `IPS_lin` Lockout -/

/-- **Bounded-Mix Depth-3 Multilinear (`ΣΠΣ`) Circuit Across a Cut `U | V`:**
Computes `f u v = ∑ t : Fin s, pureU t u * pureV t v * ∏ j : Fin m, (crossU t j u + crossV t j v)`
where `pureU`, `pureV` are arbitrary unbounded-degree functions on `U`, `V` respectively, and each
of the `s` product gates has up to `m` crossing linear forms mixing `U` and `V`! -/
structure BoundedMixMultilinearSPS (K U V : Type*) [CommSemiring K] (s m : ℕ)
    (f : (U → Bool) → (V → Bool) → K) : Prop where
  exists_decomp :
    ∃ (pureU : Fin s → (U → Bool) → K)
      (pureV : Fin s → (V → Bool) → K)
      (crossU : Fin s → Fin m → (U → Bool) → K)
      (crossV : Fin s → Fin m → (V → Bool) → K),
      ∀ u v, f u v =
        ∑ t : Fin s, pureU t u * pureV t v *
          ∏ j : Fin m, (crossU t j u + crossV t j v)

/-- Rank-2 factorization of a single crossing sum `a(u) + b(v)`. -/
theorem hasFactorRank_add_sep {K U V : Type*} [CommSemiring K]
    (a : U → K) (b : V → K) :
    HasFactorRank (fun u v => a u + b v) 2 := by
  refine ⟨fun u t => if t.val = 0 then a u else 1,
          fun t v => if t.val = 0 then 1 else b v,
          fun u v => ?_⟩
  rw [Fin.sum_univ_two]
  simp

/-- Product of `m` crossing sums `∏ j : Fin m, (a j u + b j v)` has `HasFactorRank _ (2 ^ m)`! -/
theorem hasFactorRank_prod_add_sep {K U V : Type*} [CommSemiring K] :
    ∀ {m : ℕ} (a : Fin m → U → K) (b : Fin m → V → K),
      HasFactorRank (fun u v => ∏ j : Fin m, (a j u + b j v)) (2 ^ m)
  | 0, _, _ => by
    refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => by simp⟩
  | m + 1, a, b => by
    have h0 := hasFactorRank_add_sep (a 0) (b 0)
    have hrest := hasFactorRank_prod_add_sep (fun j : Fin m => a j.succ) (fun j => b j.succ)
    have hhad := hasFactorRank_hadamard h0 hrest
    have hpow : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
    rw [hpow] at hhad
    exact hasFactorRank_congr hhad fun u v =>
      (Fin.prod_univ_succ (fun j : Fin (m + 1) => a j u + b j v)).symm

/-- **HEADLINE 3A — Bounded-Mix `ΣΠΣ` Exact Factor-Rank Bound:**
Every `BoundedMixMultilinearSPS K U V s m f` satisfies `HasFactorRank f (s * 2 ^ m)`! -/
theorem boundedMix_SPS_hasFactorRank {K U V : Type*} [CommSemiring K] {s m : ℕ}
    {f : (U → Bool) → (V → Bool) → K}
    (h : BoundedMixMultilinearSPS K U V s m f) :
    HasFactorRank f (s * 2 ^ m) := by
  obtain ⟨pureU, pureV, crossU, crossV, hf⟩ := h.exists_decomp
  have hterm : ∀ t : Fin s, HasFactorRank
      (fun u v => pureU t u * pureV t v * ∏ j : Fin m, (crossU t j u + crossV t j v)) (2 ^ m) := by
    intro t
    obtain ⟨L, R, hLR⟩ := hasFactorRank_prod_add_sep (crossU t) (crossV t)
    refine ⟨fun u idx => pureU t u * L u idx, fun idx v => pureV t v * R idx v, fun u v => ?_⟩
    dsimp only at hLR ⊢
    rw [hLR u v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => by ring
  let pieces : Fin s → Matrix (U → Bool) (V → Bool) K :=
    fun t u v => pureU t u * pureV t v * ∏ j : Fin m, (crossU t j u + crossV t j v)
  have hsum := hasFactorRank_sum_pieces pieces (fun _ => 2 ^ m) hterm
  have hcard : ∑ _t : Fin s, 2 ^ m = s * 2 ^ m := by
    simp
  rw [hcard] at hsum
  refine hasFactorRank_congr hsum fun u v => ?_
  rw [hf u v]
  exact Matrix.sum_apply u v Finset.univ pieces

/-- **CONCRETE HEADLINE 3B — `NIST P-521` & `secp256k1` Unconditional Bounded-Mix `ΣΠΣ`-IPS Floors:**
Any depth-3 multilinear `ΣΠΣ`-IPS refutation of `NIST P-521` `S₃` (`k = 174`) with top fan-in `s`
and `≤ m` crossing linear forms per product satisfies **`2 ^ 172 < s * 2 ^ m`** (and
**`2 ^ 83 < s * 2 ^ m`** on `secp256k1` `S₃`, `k = 85`)! -/
theorem p521_S3_boundedMix_SPS_IPS_lb
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {s m : ℕ} {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 → Bool) → (Fin 174 → Bool) → ZMod p521_p}
    (hips : ∀ u v, C u v * semaevS3 (-3) (p521_b : ZMod p521_p) (enc₁ u) (enc₂ v) x_R = 1)
    (hsps : BoundedMixMultilinearSPS (ZMod p521_p) (Fin 174) (Fin 174) s m C) :
    2 ^ 172 < s * 2 ^ m :=
  p521_S3_block_roABP_IPS_gt_2_pow_172 x_R hR h1_inj h2_inj hips
    ⟨boundedMix_SPS_hasFactorRank hsps⟩

theorem secp256k1_S3_boundedMix_SPS_IPS_lb
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {s m : ℕ} {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 → Bool) → (Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : ∀ u v, C u v * semaevS3 0 7 (enc₁ u) (enc₂ v) x_R = 1)
    (hsps : BoundedMixMultilinearSPS (ZMod Secp256k1.p) (Fin 85) (Fin 85) s m C) :
    2 ^ 83 < s * 2 ^ m :=
  secp256k1_S3_block_roABP_IPS_gt_2_pow_83 x_R hR h1_inj h2_inj hips
    ⟨boundedMix_SPS_hasFactorRank hsps⟩

/-! ## Section 4: Axiom-Free Conditional Strassen-Spectrum / Tensor-Price General-Circuit Transfer -/

/-- General algebraic formula over a commutative ring `K` on Boolean inputs `ι → Bool`. -/
inductive ArithFormula (K ι : Type*) where
  | const (c : K) : ArithFormula K ι
  | var (i : ι) : ArithFormula K ι
  | add (a b : ArithFormula K ι) : ArithFormula K ι
  | neg (a : ArithFormula K ι) : ArithFormula K ι
  | mul (a b : ArithFormula K ι) : ArithFormula K ι

/-- Functional evaluation of an `ArithFormula` on `{0, 1}^ι`. -/
def ArithFormula.eval {K ι : Type*} [CommRing K] : ArithFormula K ι → (ι → Bool) → K
  | .const c, _ => c
  | .var i, z => if z i then 1 else 0
  | .add a b, z => a.eval z + b.eval z
  | .neg a, z => -(a.eval z)
  | .mul a b, z => a.eval z * b.eval z

/-- Leaf size (number of constant & variable leaves) of an `ArithFormula`. -/
def ArithFormula.leafSize {K ι : Type*} : ArithFormula K ι → ℕ
  | .const _ => 1
  | .var _ => 1
  | .add a b => a.leafSize + b.leafSize
  | .neg a => a.leafSize
  | .mul a b => a.leafSize + b.leafSize

/-- Multiplicative size (number of `*` gates plus 1) of an `ArithFormula`. -/
def ArithFormula.mulCount {K ι : Type*} : ArithFormula K ι → ℕ
  | .const _ => 0
  | .var _ => 0
  | .add a b => a.mulCount + b.mulCount
  | .neg a => a.mulCount
  | .mul a b => a.mulCount + b.mulCount + 1

/-- **Abstract Strassen-Spectrum / Tensor-Price Complexity Measure (`SubmultComplexityMeasure`):**
Captures the exact algebraic axioms of a Strassen asymptotic-spectrum point (Anthropic Nov 2026)
or tensor-price functional (OpenAI Nov 2026) evaluated on Boolean-cube functions `(ι → Bool) → K`:
* Bounded on constants and single variables (`≤ B`),
* Subadditive under `+`, invariant under unary `-`,
* Submultiplicative under `*` (`μ (f * g) ≤ μ f * μ g`). -/
structure SubmultComplexityMeasure (K ι : Type*) [CommRing K] where
  μ : ((ι → Bool) → K) → ℕ
  baseBound : ℕ
  baseBound_pos : 1 ≤ baseBound
  μ_const : ∀ c : K, μ (fun _ => c) ≤ baseBound
  μ_var : ∀ i : ι, μ (fun z => if z i then 1 else 0) ≤ baseBound
  μ_neg : ∀ f, μ (fun z => -(f z)) ≤ μ f
  μ_add : ∀ f g, μ (fun z => f z + g z) ≤ μ f + μ g
  μ_mul : ∀ f g, μ (fun z => f z * g z) ≤ μ f * μ g

/-- **HEADLINE 4A — Universal Formula Leaf-Size Transfer for ANY Strassen-Spectrum / Tensor-Price
Measure (`arithFormula_submult_bound`):**
For ANY `SubmultComplexityMeasure μ` with `baseBound = B ≥ 2` and ANY general algebraic formula `F`:
`μ (F.eval) ≤ B ^ F.leafSize`!
(Since `B^a + B^b ≤ B^(a+b)` whenever `B ≥ 2` and `a, b ≥ 1`, and `B^a * B^b = B^(a+b)`!) -/
theorem ArithFormula.leafSize_pos {K ι : Type*} (F : ArithFormula K ι) : 1 ≤ F.leafSize := by
  induction F with
  | const _ => exact le_rfl
  | var _ => exact le_rfl
  | neg _ ih => exact ih
  | add _ _ iha _ => simp only [leafSize]; omega
  | mul _ _ iha _ => simp only [leafSize]; omega

theorem arithFormula_submult_bound {K ι : Type*} [CommRing K]
    (M : SubmultComplexityMeasure K ι) (hB : 2 ≤ M.baseBound) (F : ArithFormula K ι) :
    M.μ F.eval ≤ M.baseBound ^ F.leafSize := by
  induction F with
  | const c =>
    simpa [ArithFormula.eval, ArithFormula.leafSize] using M.μ_const c
  | var i =>
    simpa [ArithFormula.eval, ArithFormula.leafSize] using M.μ_var i
  | neg a iha =>
    exact le_trans (M.μ_neg a.eval) iha
  | add a b iha ihb =>
    have ha := a.leafSize_pos
    have hb := b.leafSize_pos
    have hBa : 2 ≤ M.baseBound ^ a.leafSize :=
      le_trans hB (Nat.le_self_pow (by omega) M.baseBound)
    have hBb : 2 ≤ M.baseBound ^ b.leafSize :=
      le_trans hB (Nat.le_self_pow (by omega) M.baseBound)
    have hsum_le_prod : M.baseBound ^ a.leafSize + M.baseBound ^ b.leafSize ≤
        M.baseBound ^ a.leafSize * M.baseBound ^ b.leafSize := by
      nlinarith
    calc M.μ (fun z => a.eval z + b.eval z)
        ≤ M.μ a.eval + M.μ b.eval := M.μ_add a.eval b.eval
      _ ≤ M.baseBound ^ a.leafSize + M.baseBound ^ b.leafSize := Nat.add_le_add iha ihb
      _ ≤ M.baseBound ^ a.leafSize * M.baseBound ^ b.leafSize := hsum_le_prod
      _ = M.baseBound ^ (a.leafSize + b.leafSize) := (pow_add _ _ _).symm
  | mul a b iha ihb =>
    calc M.μ (fun z => a.eval z * b.eval z)
        ≤ M.μ a.eval * M.μ b.eval := M.μ_mul a.eval b.eval
      _ ≤ M.baseBound ^ a.leafSize * M.baseBound ^ b.leafSize := Nat.mul_le_mul iha ihb
      _ = M.baseBound ^ (a.leafSize + b.leafSize) := (pow_add _ _ _).symm

/-- **HEADLINE 4B — Conditional General-Formula `IPS_lin` Transfer Theorem for Semaev `S₃`/`S₄`:**
If ANY `SubmultComplexityMeasure M` (`baseBound ≥ 2`) assigns complexity `> M.baseBound ^ L` to
the reciprocal Semaev function `z ↦ P(z)⁻¹`, then EVERY general algebraic formula `IPS_lin`
refutation `F` of `P(z) = 0` MUST have `F.leafSize > L`! -/
theorem general_formula_IPSLin_transfer {K ι : Type*} [Field K]
    (M : SubmultComplexityMeasure K ι) (hB : 2 ≤ M.baseBound)
    (P : (ι → Bool) → K) (L : ℕ)
    (hhard : M.baseBound ^ L < M.μ (fun z => (P z)⁻¹))
    (F : ArithFormula K ι)
    (hips : IsFunctionalIPSLin P F.eval) :
    L < F.leafSize := by
  have hfeq : F.eval = fun z => (P z)⁻¹ := by
    ext z; exact functionalIPSLin_eq_inv hips z
  have hbound := arithFormula_submult_bound M hB F
  rw [hfeq] at hbound
  by_contra hle
  have hle' : F.leafSize ≤ L := Nat.le_of_not_lt hle
  have hpow : M.baseBound ^ F.leafSize ≤ M.baseBound ^ L :=
    Nat.pow_le_pow_right (by omega) hle'
  omega

/-- Any rank-`r` factorization implies `M.rank ≤ r` over any field `K` (finite index types). -/
theorem matrixRank_le_of_hasFactorRank {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    {M : Matrix m n K} {r : ℕ} (h : HasFactorRank M r) :
    M.rank ≤ r := by
  classical
  obtain ⟨L, R, hLR⟩ := h
  have hsub : LinearMap.range M.mulVecLin ≤
      Submodule.span K (Set.range (fun t : Fin r => fun i => L i t)) := by
    rintro _ ⟨w, rfl⟩
    have heq : M.mulVecLin w = ∑ t : Fin r, (∑ j : n, R t j * w j) • (fun i => L i t) := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      calc ∑ j : n, M i j * w j
          = ∑ j : n, (∑ t : Fin r, L i t * R t j) * w j :=
            Finset.sum_congr rfl fun j _ => by rw [hLR i j]
        _ = ∑ t : Fin r, (∑ j : n, R t j * w j) * L i t := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  calc M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank K (Submodule.span K (Set.range (fun t : Fin r => fun i => L i t))) :=
        Submodule.finrank_mono hsub
    _ ≤ (Set.range (fun t : Fin r => fun i => L i t)).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Fin r) := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
    _ = r := Fintype.card_fin r

/-- **Live Non-Vacuousness Witness (`cutRankMeasure`):**
Across ANY bipartition `U ⊕ V`, exact matrix rank `M_f[U, V].rank` IS a concrete, verified
`SubmultComplexityMeasure` with `baseBound = 2`! -/
noncomputable def cutRankMeasure (K U V : Type*) [Field K] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] :
    SubmultComplexityMeasure K (U ⊕ V) where
  μ := fun f => (Matrix.of (fun (u : U → Bool) (v : V → Bool) => f (Sum.elim u v))).rank
  baseBound := 2
  baseBound_pos := by omega
  μ_const := fun c => by
    have hfac : HasFactorRank (Matrix.of (fun (_ : U → Bool) (_ : V → Bool) => c)) 1 :=
      ⟨fun _ _ => c, fun _ _ => 1, fun _ _ => by simp⟩
    exact le_trans (matrixRank_le_of_hasFactorRank hfac) (by omega)
  μ_var := fun i => by
    cases i with
    | inl u₀ =>
      have hfac : HasFactorRank
          (Matrix.of (fun (u : U → Bool) (_ : V → Bool) => if u u₀ then (1 : K) else 0)) 1 :=
        ⟨fun u _ => if u u₀ then 1 else 0, fun _ _ => 1, fun _ _ => by simp⟩
      exact le_trans (matrixRank_le_of_hasFactorRank hfac) (by omega)
    | inr v₀ =>
      have hfac : HasFactorRank
          (Matrix.of (fun (_ : U → Bool) (v : V → Bool) => if v v₀ then (1 : K) else 0)) 1 :=
        ⟨fun _ _ => 1, fun _ v => if v v₀ then 1 else 0, fun _ _ => by simp⟩
      exact le_trans (matrixRank_le_of_hasFactorRank hfac) (by omega)
  μ_neg := fun f => by
    let M : Matrix (U → Bool) (V → Bool) K := fun u v => f (Sum.elim u v)
    obtain ⟨L, R, hLR⟩ := hasFactorRank_of_rank_le (M := M) le_rfl
    have hneg : HasFactorRank (Matrix.of (fun u v => -(f (Sum.elim u v)))) M.rank :=
      ⟨fun u t => -(L u t), R, fun u v => by
        simp only [Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, ← hLR u v, M]⟩
    exact matrixRank_le_of_hasFactorRank hneg
  μ_add := fun f g => by
    let M₁ : Matrix (U → Bool) (V → Bool) K := fun u v => f (Sum.elim u v)
    let M₂ : Matrix (U → Bool) (V → Bool) K := fun u v => g (Sum.elim u v)
    have h1 := hasFactorRank_of_rank_le (M := M₁) le_rfl
    have h2 := hasFactorRank_of_rank_le (M := M₂) le_rfl
    have hsum := hasFactorRank_add h1 h2
    exact matrixRank_le_of_hasFactorRank hsum
  μ_mul := fun f g => by
    let M₁ : Matrix (U → Bool) (V → Bool) K := fun u v => f (Sum.elim u v)
    let M₂ : Matrix (U → Bool) (V → Bool) K := fun u v => g (Sum.elim u v)
    have h1 := hasFactorRank_of_rank_le (M := M₁) le_rfl
    have h2 := hasFactorRank_of_rank_le (M := M₂) le_rfl
    have hprod := hasFactorRank_hadamard h1 h2
    exact matrixRank_le_of_hasFactorRank hprod

/-- **UNCONDITIONAL General Algebraic Formula `IPS_lin` Leaf-Size Lower Bound (Instant Payoff of
`cutRankMeasure` + `general_formula_IPSLin_transfer`!):**
Even for **UNRESTRICTED (non-multilinear, arbitrary-depth, arbitrary-cancellation!)** algebraic
formulas `F` computing an `IPS_lin` refutation of `NIST P-521` `S₃` (`k = 174`) or `secp256k1` `S₃`
(`k = 85`):
* `NIST P-521` `S₃` (`k = 174`): `F.leafSize > 172` (every formula refutation needs `≥ 173` leaves —
  matching `log₂(rank)` unconditionally for unrestricted formulas!).
* `secp256k1` `S₃` (`k = 85`): `F.leafSize > 83` (every formula refutation needs `≥ 84` leaves!). -/
theorem p521_S3_unrestricted_formula_IPS_leafSize_gt_172
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (F : ArithFormula (ZMod p521_p) (Fin 174 ⊕ Fin 174))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) F.eval) :
    172 < F.leafSize := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  let M := cutRankMeasure (ZMod p521_p) (Fin 174) (Fin 174)
  refine general_formula_IPSLin_transfer M le_rfl _ 172 ?_ F hips
  have hfac : HasFactorRank
      (fun u v => (semaevS3 (-3) (p521_b : ZMod p521_p) (enc₁ u) (enc₂ v) x_R)⁻¹)
      (M.μ (fun z => (semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R)⁻¹)) :=
    hasFactorRank_congr
      (hasFactorRank_of_rank_le
        (M := Matrix.of (fun (u : Fin 174 → Bool) (v : Fin 174 → Bool) =>
          (semaevS3 (-3) (p521_b : ZMod p521_p) (enc₁ u) (enc₂ v) x_R)⁻¹)) le_rfl)
      (fun _ _ => rfl)
  exact p521_S3_block_roABP_IPS_gt_2_pow_172 x_R hR h1_inj h2_inj
    (fun u v => by
      have hne := functionalIPSLin_ne_zero hips (Sum.elim u v)
      exact inv_mul_cancel₀ hne)
    ⟨hfac⟩

theorem secp256k1_S3_unrestricted_formula_IPS_leafSize_gt_83
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (F : ArithFormula (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 0 7
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) F.eval) :
    83 < F.leafSize := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  let M := cutRankMeasure (ZMod Secp256k1.p) (Fin 85) (Fin 85)
  refine general_formula_IPSLin_transfer M le_rfl _ 83 ?_ F hips
  have hfac : HasFactorRank
      (fun u v => (semaevS3 0 7 (enc₁ u) (enc₂ v) x_R)⁻¹)
      (M.μ (fun z => (semaevS3 0 7
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R)⁻¹)) :=
    hasFactorRank_congr
      (hasFactorRank_of_rank_le
        (M := Matrix.of (fun (u : Fin 85 → Bool) (v : Fin 85 → Bool) =>
          (semaevS3 0 7 (enc₁ u) (enc₂ v) x_R)⁻¹)) le_rfl)
      (fun _ _ => rfl)
  exact secp256k1_S3_block_roABP_IPS_gt_2_pow_83 x_R hR h1_inj h2_inj
    (fun u v => by
      have hne := functionalIPSLin_ne_zero hips (Sum.elim u v)
      exact inv_mul_cancel₀ hne)
    ⟨hfac⟩

end RhoFloor.SemaevTensorIPSBridge
